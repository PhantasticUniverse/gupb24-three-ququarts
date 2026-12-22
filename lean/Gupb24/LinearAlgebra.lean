import Mathlib
import Gupb24.CertDefs

/-!
General complex linear-algebra reduction and certificate soundness theorems for
establishing genuine unextendibility of a 24-element integer product basis in
`ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴`.
-/

namespace Gupb24

open Complex
open scoped BigOperators Matrix

/-- Lift a 4-component integer vector to `Fin 4 → ℂ`. -/
def lift4 (v : Vec4Z) : Fin 4 → ℂ :=
  fun k => (vec4ZGet v k : ℂ)

@[simp] lemma vec4ZGet_0 (v : Vec4Z) : vec4ZGet v 0 = v.x0 := rfl
@[simp] lemma vec4ZGet_1 (v : Vec4Z) : vec4ZGet v 1 = v.x1 := rfl
@[simp] lemma vec4ZGet_2 (v : Vec4Z) : vec4ZGet v 2 = v.x2 := rfl
@[simp] lemma vec4ZGet_3 (v : Vec4Z) : vec4ZGet v 3 = v.x3 := rfl

lemma conj_lift4 (v : Vec4Z) (k : Fin 4) : starRingEnd ℂ (lift4 v k) = lift4 v k := by
  simp [lift4]

lemma hermInner_lift4 (u v : Vec4Z) :
    ∑ k : Fin 4, starRingEnd ℂ (lift4 u k) * lift4 v k = (dot4Z u v : ℂ) := by
  simp [lift4, dot4Z, Fin.sum_univ_four]

lemma hermInner_tensor3_lift4 (a b c a' b' c' : Vec4Z) :
    (∑ x : Fin 4 × Fin 4 × Fin 4,
      starRingEnd ℂ (lift4 a x.1 * lift4 b x.2.1 * lift4 c x.2.2) *
      (lift4 a' x.1 * lift4 b' x.2.1 * lift4 c' x.2.2)) =
    ((dot4Z a a' * dot4Z b b' * dot4Z c c' : ℤ) : ℂ) := by
  simp only [Fintype.sum_prod_type, map_mul, Fin.sum_univ_four, lift4,
    vec4ZGet_0, vec4ZGet_1, vec4ZGet_2, vec4ZGet_3, map_intCast, dot4Z,
    Int.cast_add, Int.cast_mul]
  ring

lemma tensor3_ne_zero_of_dot_ne_zero {a b c : Vec4Z}
    (ha : dot4Z a a ≠ 0) (hb : dot4Z b b ≠ 0) (hc : dot4Z c c ≠ 0) :
    (fun x : Fin 4 × Fin 4 × Fin 4 => lift4 a x.1 * lift4 b x.2.1 * lift4 c x.2.2) ≠ 0 := by
  intro h0
  have hsum :
      (∑ x : Fin 4 × Fin 4 × Fin 4,
        starRingEnd ℂ (lift4 a x.1 * lift4 b x.2.1 * lift4 c x.2.2) *
        (lift4 a x.1 * lift4 b x.2.1 * lift4 c x.2.2)) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hx : lift4 a x.1 * lift4 b x.2.1 * lift4 c x.2.2 = 0 := congrFun h0 x
    simp [hx]
  rw [hermInner_tensor3_lift4] at hsum
  have hprod : dot4Z a a * dot4Z b b * dot4Z c c ≠ 0 :=
    mul_ne_zero (mul_ne_zero ha hb) hc
  exact hprod (Int.cast_eq_zero.mp hsum)

/-! ### Part 1: Soundness of the mod-23 `16×16` matrix right-inverse checker -/

lemma intToP_cast (z : ℤ) : (intToP z : ZMod P) = (z : ZMod P) := by
  unfold intToP
  have hnn : (0 : ℤ) ≤ z % (P : ℤ) := Int.emod_nonneg z (by decide)
  have hcast : (((z % (P : ℤ)).toNat : ℕ) : ℤ) = z % (P : ℤ) := Int.toNat_of_nonneg hnn
  calc
    (((z % (P : ℤ)).toNat : ℕ) : ZMod P)
        = ((((z % (P : ℤ)).toNat : ℕ) : ℤ) : ZMod P) := (Int.cast_natCast _).symm
    _ = ((z % (P : ℤ)) : ZMod P) := by rw [hcast]
    _ = (z : ZMod P) := ZMod.intCast_mod z P

lemma dot16_cast (a b : Vec16) :
    (dot16 a b : ZMod P) = ∑ t : Fin 16, (vec16Get a t : ZMod P) * (vec16Get b t : ZMod P) := by
  unfold dot16
  rw [ZMod.natCast_mod]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_zero]
  dsimp only [vec16Get, Fin.val_zero, Fin.val_succ, add_zero]
  push_cast
  ring

lemma checkRow_sound :
    ∀ (cols : List Vec16) (r c : Nat) (row : Vec16),
      checkRow r row cols c = true →
      ∀ (j : Nat) (hj : j < cols.length),
        dot16 row cols[j] = if r = c + j then 1 else 0
  | [], _, _, _, _, j, hj => by simp at hj
  | col :: rest, r, c, row, h, j, hj => by
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      by_cases hrc : r = c
      · simp [hrc] at h ⊢; exact h.1
      · simp [hrc] at h ⊢; exact h.1
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have hj' : j' < rest.length := by simpa using hj
      have ih := checkRow_sound rest r (c + 1) row h.2 j' hj'
      have heq : c + 1 + j' = c + (j' + 1) := by omega
      simpa [heq] using ih

lemma checkMat_sound :
    ∀ (rows : List Vec16) (cols : List Vec16) (r : Nat),
      checkMat cols rows r = true →
      ∀ (i : Nat) (hi : i < rows.length) (j : Nat) (hj : j < cols.length),
        dot16 rows[i] cols[j] = if r + i = j then 1 else 0
  | [], _, _, _, i, hi, _, _ => by simp at hi
  | row :: rest, cols, r, h, i, hi, j, hj => by
    simp only [checkMat, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, add_zero]
      simpa using checkRow_sound cols r 0 row h.1 j hj
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have hi' : i' < rest.length := by simpa using hi
      have ih := checkMat_sound rest cols (r + 1) h.2 i' hi' j hj
      have heq : r + 1 + i' = r + (i' + 1) := by omega
      simpa [heq] using ih

lemma checkIndices_sound :
    ∀ (p : List Nat), checkIndices p = true → ∀ i ∈ p, i < 24
  | [], _, _, hi => by simp at hi
  | x :: rest, h, i, hi => by
    simp only [checkIndices, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi'
    · exact h.1
    · exact checkIndices_sound rest h.2 i hi'

lemma vec16Get_tensor2ModP (y z : Vec4Z) (c : Fin 16) :
    (vec16Get (tensor2Vec16ModP y z) c : ZMod P) =
    ((vec4ZGet y ((finProdFinEquiv (m := 4) (n := 4)).symm c).1 *
      vec4ZGet z ((finProdFinEquiv (m := 4) (n := 4)).symm c).2 : ℤ) : ZMod P) := by
  fin_cases c <;>
    simp [tensor2Vec16ModP, vec16Get, vec4ZGet, finProdFinEquiv, intToP_cast]

lemma checkCert_spans_C16
    (Y Z : Nat → Vec4Z) (rowYZ : Nat → Vec16)
    (hrow : ∀ i : Fin 24, rowYZ i.val = tensor2Vec16ModP (Y i.val) (Z i.val))
    {p : List Nat} {cols : List Vec16}
    (hcert : checkCert rowYZ p cols = true) :
    (∀ i ∈ p, i < 24) ∧
    (∀ w : Fin 4 × Fin 4 → ℂ, w ≠ 0 →
      ∃ i ∈ p, ∑ x : Fin 4 × Fin 4,
        starRingEnd ℂ (w x) * (lift4 (Y i) x.1 * lift4 (Z i) x.2) ≠ 0) := by
  simp only [checkCert, Bool.and_eq_true, beq_iff_eq] at hcert
  rcases hcert with ⟨⟨⟨hp_len, hcols_len⟩, hidx⟩, hmat⟩
  have hmem_lt : ∀ i ∈ p, i < 24 := checkIndices_sound p hidx
  refine ⟨hmem_lt, ?_⟩
  let e16 : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv (m := 4) (n := 4)
  let pAt : Fin 16 → Nat := fun r => p[r.val]'(by omega)
  have hpAt_mem : ∀ r : Fin 16, pAt r ∈ p := fun r => List.getElem_mem (by omega)
  have hpAt_lt : ∀ r : Fin 16, pAt r < 24 := fun r => hmem_lt _ (hpAt_mem r)
  let M_Z : Matrix (Fin 16) (Fin 16) ℤ :=
    fun r c => vec4ZGet (Y (pAt r)) (e16.symm c).1 *
               vec4ZGet (Z (pAt r)) (e16.symm c).2
  let N_P : Matrix (Fin 16) (Fin 16) (ZMod P) :=
    fun t c => (vec16Get (cols[c.val]'(by omega)) t : ZMod P)
  have hmul : (M_Z.map (Int.cast : ℤ → ZMod P)) * N_P = 1 := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply]
    have hrow_r : rowYZ (pAt r) = tensor2Vec16ModP (Y (pAt r)) (Z (pAt r)) :=
      hrow ⟨pAt r, hpAt_lt r⟩
    have hdot_eq :
        (∑ t : Fin 16, (M_Z r t : ZMod P) * N_P t c) =
        (dot16 ((p.map rowYZ)[r.val]'(by simp [hp_len])) (cols[c.val]'(by omega)) : ZMod P) := by
      rw [dot16_cast]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [List.getElem_map, M_Z, N_P, pAt]
      rw [hrow_r, vec16Get_tensor2ModP]
    rw [hdot_eq]
    have hchk := checkMat_sound (p.map rowYZ) cols 0 hmat r.val (by simp [hp_len]) c.val (by omega)
    simp only [zero_add] at hchk
    rw [hchk]
    by_cases hrc : r = c
    · subst hrc; simp
    · have hne : r.val ≠ c.val := fun h => hrc (Fin.ext h)
      simp [hrc, hne]
  have hdetP : (M_Z.map (Int.cast : ℤ → ZMod P)).det ≠ 0 := by
    intro h0
    have h1 : ((M_Z.map (Int.cast : ℤ → ZMod P)) * N_P).det = (1 : ZMod P) := by
      rw [hmul, Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    exact (by decide : (0 : ZMod P) ≠ 1) h1
  have hdetZ : M_Z.det ≠ 0 := by
    intro h0
    apply hdetP
    have hmap : (M_Z.map (Int.castRingHom (ZMod P))).det = (Int.castRingHom (ZMod P)) M_Z.det :=
      (RingHom.map_det (Int.castRingHom (ZMod P)) M_Z).symm
    change (M_Z.map (Int.castRingHom (ZMod P))).det = 0
    rw [hmap, h0, map_zero]
  have hdetC : (M_Z.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    have hmap : (M_Z.map (Int.castRingHom ℂ)).det = (Int.castRingHom ℂ) M_Z.det :=
      (RingHom.map_det (Int.castRingHom ℂ) M_Z).symm
    change (M_Z.map (Int.castRingHom ℂ)).det ≠ 0
    rw [hmap]
    exact Int.cast_ne_zero.mpr hdetZ
  intro w hw
  by_contra hall
  push Not at hall
  let M_C : Matrix (Fin 16) (Fin 16) ℂ := M_Z.map (Int.cast : ℤ → ℂ)
  let v : Fin 16 → ℂ := fun c => starRingEnd ℂ (w (e16.symm c))
  have hMv : M_C.mulVec v = 0 := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, M_C, M_Z, v]
    have hr := hall (pAt r) (hpAt_mem r)
    rw [← hr]
    rw [← Equiv.sum_comp e16.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    change ((vec4ZGet (Y (pAt r)) (e16.symm c).1 * vec4ZGet (Z (pAt r)) (e16.symm c).2 : ℤ) : ℂ) *
      starRingEnd ℂ (w (e16.symm c)) =
      starRingEnd ℂ (w (e16.symm c)) *
      (lift4 (Y (pAt r)) (e16.symm c).1 * lift4 (Z (pAt r)) (e16.symm c).2)
    simp [lift4, Int.cast_mul, mul_comm]
  have hv0 : v = 0 := by
    have h1 := congrArg (fun x => M_C⁻¹.mulVec x) hMv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetC),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  apply hw
  ext x
  have hx := congrFun hv0 (e16 x)
  simp only [v, Equiv.symm_apply_apply, Pi.zero_apply] at hx
  exact (map_eq_zero (starRingEnd ℂ)).mp hx

lemma checkCertList_append (rowYZ : Nat → Vec16) (l1 l2 : List (List Nat × List Vec16)) :
    checkCertList rowYZ (l1 ++ l2) = (checkCertList rowYZ l1 && checkCertList rowYZ l2) := by
  induction l1 with
  | nil => simp [checkCertList]
  | cons hd tl ih =>
    rcases hd with ⟨p, cols⟩
    simp [checkCertList, ih, Bool.and_assoc]

lemma checkCertList_mem (rowYZ : Nat → Vec16) :
    ∀ (certs : List (List Nat × List Vec16)),
      checkCertList rowYZ certs = true →
      ∀ pc ∈ certs, checkCert rowYZ pc.1 pc.2 = true
  | [], _, _, h => by simp at h
  | (p, cols) :: rest, h, pc, hmem => by
    simp only [checkCertList, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem'
    · exact h.1
    · exact checkCertList_mem rowYZ rest h.2 pc hmem'

lemma checkSubsetsMatch_sound (subsets : Nat → List Nat) :
    ∀ (certs : List (List Nat × List Vec16)) (base : Nat),
      checkSubsetsMatch subsets certs base = true →
      ∀ (j : Nat), j < certs.length →
        ∃ cols, (subsets (base + j), cols) ∈ certs
  | [], _, _, _, hj => by simp at hj
  | (p, cols) :: rest, base, h, j, hj => by
    simp only [checkSubsetsMatch, Bool.and_eq_true, beq_iff_eq] at h
    cases j with
    | zero =>
      refine ⟨cols, ?_⟩
      simp [h.1]
    | succ j' =>
      have hj' : j' < rest.length := by simpa using hj
      rcases checkSubsetsMatch_sound subsets rest (base + 1) h.2 j' hj' with ⟨c', hc'⟩
      have heq : base + 1 + j' = base + (j' + 1) := by omega
      exact ⟨c', List.mem_cons_of_mem _ (heq ▸ hc')⟩

/-! ### Part 2: Soundness of the mod-65537 triple-covering checker -/

lemma intToQ_cast (z : ℤ) : (intToQ z : ZMod Q) = (z : ZMod Q) := by
  unfold intToQ
  have hnn : (0 : ℤ) ≤ z % (Q : ℤ) := Int.emod_nonneg z (by decide)
  have hcast : (((z % (Q : ℤ)).toNat : ℕ) : ℤ) = z % (Q : ℤ) := Int.toNat_of_nonneg hnn
  calc
    (((z % (Q : ℤ)).toNat : ℕ) : ZMod Q)
        = ((((z % (Q : ℤ)).toNat : ℕ) : ℤ) : ZMod Q) := (Int.cast_natCast _).symm
    _ = ((z % (Q : ℤ)) : ZMod Q) := by rw [hcast]
    _ = (z : ZMod Q) := ZMod.intCast_mod z Q

lemma intToQ_lt (z : ℤ) : intToQ z < Q := by
  unfold intToQ
  have hlt : z % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos z (by decide)
  exact Int.toNat_lt' (by decide : 0 < Q) |>.mpr hlt

lemma det3Q_cast {a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat}
    (hb0 : b0 < Q) (hb1 : b1 < Q) (hb2 : b2 < Q)
    (hc0 : c0 < Q) (hc1 : c1 < Q) (hc2 : c2 < Q) :
    (det3Q a0 a1 a2 b0 b1 b2 c0 c1 c2 : ZMod Q) =
    (a0 : ZMod Q) * ((b1 : ZMod Q) * (c2 : ZMod Q) - (b2 : ZMod Q) * (c1 : ZMod Q)) -
    (a1 : ZMod Q) * ((b0 : ZMod Q) * (c2 : ZMod Q) - (b2 : ZMod Q) * (c0 : ZMod Q)) +
    (a2 : ZMod Q) * ((b0 : ZMod Q) * (c1 : ZMod Q) - (b1 : ZMod Q) * (c0 : ZMod Q)) := by
  unfold det3Q
  rw [ZMod.natCast_mod]
  have h1 : b2 * c1 ≤ b1 * c2 + Q * Q := le_trans (Nat.mul_le_mul hb2.le hc1.le) (Nat.le_add_left _ _)
  have h2 : b0 * c2 ≤ b2 * c0 + Q * Q := le_trans (Nat.mul_le_mul hb0.le hc2.le) (Nat.le_add_left _ _)
  have h3 : b1 * c0 ≤ b0 * c1 + Q * Q := le_trans (Nat.mul_le_mul hb1.le hc0.le) (Nat.le_add_left _ _)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_sub h3,
    ZMod.natCast_self, mul_zero, add_zero]
  ring

lemma negQ_cast (x : Nat) : (negQ x : ZMod Q) = -(x : ZMod Q) := by
  unfold negQ
  rw [ZMod.natCast_mod]
  have hle : x % Q ≤ Q := (Nat.mod_lt x (by decide : 0 < Q)).le
  rw [Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

lemma cross4Q_cast (u v w : Vec4Z) :
    ((cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)).x0 : ZMod Q) = ((cross4Z u v w).x0 : ZMod Q) ∧
    ((cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)).x1 : ZMod Q) = ((cross4Z u v w).x1 : ZMod Q) ∧
    ((cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)).x2 : ZMod Q) = ((cross4Z u v w).x2 : ZMod Q) ∧
    ((cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)).x3 : ZMod Q) = ((cross4Z u v w).x3 : ZMod Q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [cross4Q, cross4Z, vec4ZToQ, det3Z]
    rw [det3Q_cast (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _)]
    simp only [intToQ_cast, Int.cast_add, Int.cast_sub, Int.cast_mul]
  · simp only [cross4Q, cross4Z, vec4ZToQ, det3Z]
    rw [negQ_cast, det3Q_cast (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _)]
    simp only [intToQ_cast, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul]
  · simp only [cross4Q, cross4Z, vec4ZToQ, det3Z]
    rw [det3Q_cast (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _)]
    simp only [intToQ_cast, Int.cast_add, Int.cast_sub, Int.cast_mul]
  · simp only [cross4Q, cross4Z, vec4ZToQ, det3Z]
    rw [negQ_cast, det3Q_cast (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _) (intToQ_lt _)]
    simp only [intToQ_cast, Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul]

lemma dot4Q_ne_zero_implies_dot4Z_ne_zero (u v w x : Vec4Z)
    (h : dot4Q (cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)) (vec4ZToQ x) ≠ 0) :
    dot4Z (cross4Z u v w) x ≠ 0 := by
  intro h0
  apply h
  have hcast : (dot4Q (cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)) (vec4ZToQ x) : ZMod Q) = 0 := by
    unfold dot4Q
    rw [ZMod.natCast_mod]
    rcases cross4Q_cast u v w with ⟨hc0, hc1, hc2, hc3⟩
    simp only [Nat.cast_add, Nat.cast_mul]
    rw [hc0, hc1, hc2, hc3]
    simp only [vec4ZToQ, intToQ_cast]
    have h0c : ((dot4Z (cross4Z u v w) x : ℤ) : ZMod Q) = 0 := by rw [h0, Int.cast_zero]
    simpa [dot4Z, Int.cast_add, Int.cast_mul] using h0c
  have hlt : dot4Q (cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)) (vec4ZToQ x) < Q :=
    Nat.mod_lt _ (by decide)
  have hdvd : Q ∣ dot4Q (cross4Q (vec4ZToQ u) (vec4ZToQ v) (vec4ZToQ w)) (vec4ZToQ x) :=
    (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact Nat.eq_zero_of_dvd_of_lt hdvd hlt

lemma isZero4Z_sound {v : Vec4Z} (h : isZero4Z v = true) : v = ⟨0, 0, 0, 0⟩ := by
  rcases v with ⟨x0, x1, x2, x3⟩
  simp only [isZero4Z, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  rfl

lemma checkSubsetQ_sound (vecQ : Nat → Vec4N) (n : Vec4N) :
    ∀ (l : List Nat), checkSubsetQ vecQ n l = true → ∀ i ∈ l, dot4Q n (vecQ i) ≠ 0
  | [], _, _, h => by simp at h
  | x :: rest, h, i, hi => by
    simp only [checkSubsetQ, Bool.and_eq_true, bne_iff_ne] at h
    simp only [List.mem_cons] at hi
    rcases hi with rfl | hi'
    · exact h.1
    · exact checkSubsetQ_sound vecQ n rest h.2 i hi'

lemma checkLoop3_sound (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat) :
    ∀ (fuel i1 i2 i3 : Nat) (ks : List Nat),
      (checkLoop3 vecZ vecQ subsets K i1 i2 i3 fuel ks).1 = true →
      ∀ j3, i3 ≤ j3 → j3 < i3 + fuel →
        ∃ k, checkOne vecZ vecQ subsets K i1 i2 j3 k = true
  | 0, _, _, i3, _, _, j3, hle, hlt => by omega
  | fuel + 1, i1, i2, i3, [], h, _, _, _ => by simp [checkLoop3] at h
  | fuel + 1, i1, i2, i3, k :: ks, h, j3, hle, hlt => by
    simp only [checkLoop3, Bool.and_eq_true] at h
    by_cases heq : j3 = i3
    · subst heq; exact ⟨k, h.1⟩
    · exact checkLoop3_sound vecZ vecQ subsets K fuel i1 i2 (i3 + 1) ks h.2 j3 (by omega) (by omega)

lemma checkLoop2_sound (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat) :
    ∀ (fuel i1 i2 : Nat) (ks : List Nat),
      (checkLoop2 vecZ vecQ subsets K i1 i2 fuel ks).1 = true →
      ∀ j2 j3, i2 ≤ j2 → j2 < j3 → j3 < i2 + fuel + 1 →
        ∃ k, checkOne vecZ vecQ subsets K i1 j2 j3 k = true
  | 0, _, i2, _, _, j2, j3, hle, hlt1, hlt2 => by omega
  | fuel + 1, i1, i2, ks, h, j2, j3, hle, hlt1, hlt2 => by
    simp only [checkLoop2, Bool.and_eq_true] at h
    by_cases heq : j2 = i2
    · subst heq
      exact checkLoop3_sound vecZ vecQ subsets K (fuel + 1) i1 j2 (j2 + 1) ks h.1 j3 (by omega) (by omega)
    · exact checkLoop2_sound vecZ vecQ subsets K fuel i1 (i2 + 1)
        (checkLoop3 vecZ vecQ subsets K i1 i2 (i2 + 1) (fuel + 1) ks).2 h.2 j2 j3
        (by omega) hlt1 (by omega)

lemma checkLoop1_sound (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat) :
    ∀ (fuel i1 : Nat) (ks : List Nat),
      (checkLoop1 vecZ vecQ subsets K i1 fuel ks).1 = true →
      ∀ j1 j2 j3, i1 ≤ j1 → j1 < j2 → j2 < j3 → j3 < i1 + fuel + 2 →
        ∃ k, checkOne vecZ vecQ subsets K j1 j2 j3 k = true
  | 0, i1, _, _, j1, j2, j3, hle, hlt1, hlt2, hlt3 => by omega
  | fuel + 1, i1, ks, h, j1, j2, j3, hle, hlt1, hlt2, hlt3 => by
    simp only [checkLoop1, Bool.and_eq_true] at h
    by_cases heq : j1 = i1
    · subst heq
      exact checkLoop2_sound vecZ vecQ subsets K (fuel + 1) j1 (j1 + 1) ks h.1 j2 j3
        (by omega) hlt2 (by omega)
    · exact checkLoop1_sound vecZ vecQ subsets K fuel (i1 + 1)
        (checkLoop2 vecZ vecQ subsets K i1 (i1 + 1) (fuel + 1) ks).2 h.2 j1 j2 j3
        (by omega) hlt1 hlt2 (by omega)

/-! ### Part 3: General Complex Linear-Algebra Hyperplane Reduction -/

lemma det4_eq_sum_cross4 (x : Fin 4 → ℂ) (u v w : Vec4Z) :
    (Matrix.of ![x, lift4 u, lift4 v, lift4 w]).det =
    ∑ k : Fin 4, (vec4ZGet (cross4Z u v w) k : ℂ) * x k := by
  have hrow2 : ![x, lift4 u, lift4 v, lift4 w] 2 = lift4 v := rfl
  have hrow3 : ![x, lift4 u, lift4 v, lift4 w] 3 = lift4 w := rfl
  have hv0 : ((0 : Fin 4) : ℕ) = 0 := rfl
  have hv1 : ((1 : Fin 4) : ℕ) = 1 := rfl
  have hv2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hrow2, hrow3,
    Fin.succAbove, Fin.castSucc_zero, Fin.castSucc_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, lt_self_iff_false, ↓reduceIte, Fin.zero_lt_one,
    show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
    show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
    show (2 : Fin 4) < 3 by decide, show ¬((1 : Fin 4) < 0) by decide,
    show ¬((2 : Fin 4) < 0) by decide, show ¬((2 : Fin 4) < 1) by decide,
    show (Fin.succ (2 : Fin 3)) = (3 : Fin 4) by decide,
    show (Fin.castSucc (2 : Fin 3)) = (2 : Fin 4) by decide,
    hv0, hv1, hv2, hv3,
    cross4Z, det3Z, lift4, vec4ZGet_0, vec4ZGet_1, vec4ZGet_2, vec4ZGet_3,
    Int.cast_neg, Int.cast_add, Int.cast_sub, Int.cast_mul]
  ring

lemma dot4Z_cross4Z_self1 (u v w : Vec4Z) : dot4Z (cross4Z u v w) u = 0 := by
  simp [dot4Z, cross4Z, det3Z]; ring

lemma dot4Z_cross4Z_self2 (u v w : Vec4Z) : dot4Z (cross4Z u v w) v = 0 := by
  simp [dot4Z, cross4Z, det3Z]; ring

lemma dot4Z_cross4Z_self3 (u v w : Vec4Z) : dot4Z (cross4Z u v w) w = 0 := by
  simp [dot4Z, cross4Z, det3Z]; ring

lemma span_of_det4_ne_zero (X : Nat → Vec4Z) {i0 i1 i2 i3 : Nat}
    (h0 : i0 < 24) (h1 : i1 < 24) (h2 : i2 < 24) (h3 : i3 < 24)
    (hdet : det4Z (X i0) (X i1) (X i2) (X i3) ≠ 0) :
    Submodule.span ℂ (Set.range (fun i : Fin 24 => lift4 (X i.val))) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![lift4 (X i0), lift4 (X i1), lift4 (X i2), lift4 (X i3)]
  have hMdet : M.det ≠ 0 := by
    rw [det4_eq_sum_cross4]
    have hsum :
        (∑ k : Fin 4, (vec4ZGet (cross4Z (X i1) (X i2) (X i3)) k : ℂ) * lift4 (X i0) k) =
        (det4Z (X i0) (X i1) (X i2) (X i3) : ℂ) := by
      simp [det4Z, dot4Z, lift4, vec4ZGet, Fin.sum_univ_four, Int.cast_add, Int.cast_mul]
    rw [hsum]
    exact Int.cast_ne_zero.mpr hdet
  let c : Fin 4 → ℂ := v ᵥ* M⁻¹
  have hv : v = ∑ r : Fin 4, c r • M r := by
    have h1 : c ᵥ* M = v := by
      simp only [c, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hMdet),
        Matrix.vecMul_one]
    ext k
    have hk := congrFun h1 k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk.symm
  rw [hv]
  refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  fin_cases r
  · exact ⟨⟨i0, h0⟩, rfl⟩
  · exact ⟨⟨i1, h1⟩, rfl⟩
  · exact ⟨⟨i2, h2⟩, rfl⟩
  · exact ⟨⟨i3, h3⟩, rfl⟩

lemma hermInner_self_ne_zero {u : Fin 4 → ℂ} (hu : u ≠ 0) :
    ∑ k : Fin 4, starRingEnd ℂ (u k) * u k ≠ 0 := by
  intro h0
  have hre : (∑ k : Fin 4, starRingEnd ℂ (u k) * u k).re = 0 := by rw [h0]; simp
  have hre' : ∑ k : Fin 4, Complex.normSq (u k) = 0 := by
    have hterm : ∀ k : Fin 4, (starRingEnd ℂ (u k) * u k).re = Complex.normSq (u k) := by
      intro k
      rw [mul_comm, Complex.mul_conj]
      simp
    simpa [Complex.re_sum, hterm] using hre
  have hall : ∀ k ∈ (Finset.univ : Finset (Fin 4)), Complex.normSq (u k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (u k))).mp hre'
  apply hu
  ext k
  exact Complex.normSq_eq_zero.mp (hall k (Finset.mem_univ k))

lemma hyperplane_reduction (X : Nat → Vec4Z)
    (hspan : Submodule.span ℂ (Set.range (fun i : Fin 24 => lift4 (X i.val))) = ⊤)
    (u : Fin 4 → ℂ) (hu : u ≠ 0) :
    ∃ i1 i2 i3 : Nat, i1 < i2 ∧ i2 < i3 ∧ i3 < 24 ∧
      cross4Z (X i1) (X i2) (X i3) ≠ ⟨0, 0, 0, 0⟩ ∧
      ∀ i < 24, dot4Z (cross4Z (X i1) (X i2) (X i3)) (X i) ≠ 0 →
        ∑ k : Fin 4, starRingEnd ℂ (u k) * lift4 (X i) k ≠ 0 := by
  let S_all : Set (Fin 4 → ℂ) := Set.range (fun i : Fin 24 => lift4 (X i.val))
  let φ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ k : Fin 4, starRingEnd ℂ (u k) * v k
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  let Z_set : Set (Fin 4 → ℂ) := {v ∈ S_all | φ v = 0}
  have hZ_sub : Z_set ⊆ S_all := fun _ hv => hv.1
  rcases exists_linearIndependent ℂ Z_set with ⟨s, hs_sub, hs_span, hs_li⟩
  rcases exists_linearIndepOn_id_extension hs_li (hs_sub.trans hZ_sub) with
    ⟨b, hb_sub, hsb, htb, hb_li⟩
  have hb_span_top : Submodule.span ℂ b = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    exact htb
  have hs_ne_top : Submodule.span ℂ s ≠ ⊤ := by
    intro htop
    have hle : Submodule.span ℂ s ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      intro v hv
      exact (hs_sub hv).2
    have hu_mem : u ∈ LinearMap.ker φ := hle (htop ▸ Submodule.mem_top)
    exact hermInner_self_ne_zero hu hu_mem
  have hex_y : ∃ y ∈ b, y ∉ s := by
    by_contra hall
    push Not at hall
    have hle : Submodule.span ℂ b ≤ Submodule.span ℂ s := Submodule.span_mono hall
    rw [hb_span_top, top_le_iff] at hle
    exact hs_ne_top hle
  rcases hex_y with ⟨y, hyb, hys⟩
  have hb_fin : b.Finite := (Set.finite_range _).subset hb_sub
  let bFin : Finset (Fin 4 → ℂ) := hb_fin.toFinset
  have hb_card : bFin.card = 4 := by
    let _ : Fintype b := hb_fin.fintype
    have hrange_id : Set.range (fun x : b => id (x : Fin 4 → ℂ)) = b := by
      ext v; simp
    let B : Module.Basis b ℂ (Fin 4 → ℂ) :=
      Module.Basis.mk hb_li (by rw [hrange_id, hb_span_top])
    have hfr := Module.finrank_eq_card_basis B
    rw [Module.finrank_fin_fun] at hfr
    have hcard_eq : Fintype.card b = bFin.card := by
      simp [bFin]
    omega
  let b'Fin : Finset (Fin 4 → ℂ) := bFin.erase y
  have hy_bFin : y ∈ bFin := hb_fin.mem_toFinset.mpr hyb
  have hb'_card : b'Fin.card = 3 := by
    rw [Finset.card_erase_of_mem hy_bFin, hb_card]
  -- Pick a Fin 24 index for each of the 3 distinct vectors in b'Fin
  have hmem_range : ∀ v ∈ b'Fin, ∃ i : Fin 24, lift4 (X i.val) = v := by
    intro v hv
    have hvb : v ∈ b := hb_fin.mem_toFinset.mp (Finset.mem_of_mem_erase hv)
    exact hb_sub hvb
  choose idx hidx using hmem_range
  let idxFinset : Finset (Fin 24) := b'Fin.attach.image (fun x => idx x.1 x.2)
  have hinj_idx : Set.InjOn (fun x : {v // v ∈ b'Fin} => idx x.1 x.2) (b'Fin.attach : Set _) := by
    intro x _ y' _ hxy
    dsimp only at hxy
    apply Subtype.ext
    rw [← hidx x.1 x.2, ← hidx y'.1 y'.2, hxy]
  have hidx_card : idxFinset.card = 3 := by
    rw [Finset.card_image_of_injOn hinj_idx, Finset.card_attach, hb'_card]
  let emb : Fin 3 ↪o Fin 24 := idxFinset.orderEmbOfFin hidx_card
  let j1 : Fin 24 := emb 0
  let j2 : Fin 24 := emb 1
  let j3 : Fin 24 := emb 2
  have h12 : j1.val < j2.val := emb.strictMono (by decide : (0 : Fin 3) < 1)
  have h23 : j2.val < j3.val := emb.strictMono (by decide : (1 : Fin 3) < 2)
  have h3_lt : j3.val < 24 := j3.isLt
  have hrange_emb : ∀ m : Fin 3, lift4 (X (emb m).val) ∈ b'Fin := by
    intro m
    have hm : emb m ∈ idxFinset := Finset.orderEmbOfFin_mem idxFinset hidx_card m
    rcases Finset.mem_image.mp hm with ⟨x, _, hxm⟩
    rw [← hxm, hidx x.1 x.2]
    exact x.2
  have hb'_eq : (b'Fin : Set (Fin 4 → ℂ)) = {lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)} := by
    ext v
    constructor
    · intro hv
      have hidx_mem : idx v hv ∈ idxFinset :=
        Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_attach _ _, rfl⟩
      have hrange : idx v hv ∈ Set.range emb := by
        rw [Finset.range_orderEmbOfFin]
        exact hidx_mem
      rcases hrange with ⟨m, hm⟩
      have hv_eq : v = lift4 (X (emb m).val) := by rw [hm, hidx v hv]
      fin_cases m
      · exact Or.inl hv_eq
      · exact Or.inr (Or.inl hv_eq)
      · exact Or.inr (Or.inr hv_eq)
    · intro hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with rfl | rfl | rfl
      · exact hrange_emb 0
      · exact hrange_emb 1
      · exact hrange_emb 2
  -- The 4 vectors ![y, X j1, X j2, X j3] are pairwise distinct elements of b, hence linearly independent
  let f4 : Fin 4 → b := fun r =>
    match r with
    | ⟨0, _⟩ => ⟨y, hyb⟩
    | ⟨1, _⟩ => ⟨lift4 (X j1.val), hb_fin.mem_toFinset.mp (Finset.mem_of_mem_erase (hrange_emb 0))⟩
    | ⟨2, _⟩ => ⟨lift4 (X j2.val), hb_fin.mem_toFinset.mp (Finset.mem_of_mem_erase (hrange_emb 1))⟩
    | ⟨3, _⟩ => ⟨lift4 (X j3.val), hb_fin.mem_toFinset.mp (Finset.mem_of_mem_erase (hrange_emb 2))⟩
  have hlift_inj : ∀ m n : Fin 3, lift4 (X (emb m).val) = lift4 (X (emb n).val) → m = n := by
    intro m n hmn
    have hm := Finset.orderEmbOfFin_mem idxFinset hidx_card m
    have hn := Finset.orderEmbOfFin_mem idxFinset hidx_card n
    rcases Finset.mem_image.mp hm with ⟨xm, _, hxm⟩
    rcases Finset.mem_image.mp hn with ⟨xn, _, hxn⟩
    have hval_eq : xm.1 = xn.1 := by
      rw [← hidx xm.1 xm.2, hxm, ← hidx xn.1 xn.2, hxn]
      exact hmn
    have hsub_eq : xm = xn := Subtype.ext hval_eq
    have hemb_eq : emb m = emb n := by rw [← hxm, ← hxn, hsub_eq]
    exact emb.injective hemb_eq
  have hf4_inj : Function.Injective f4 := by
    intro r1 r2 hr
    have hval : (f4 r1).1 = (f4 r2).1 := congrArg Subtype.val hr
    have hne_y : ∀ m : Fin 3, y ≠ lift4 (X (emb m).val) := fun m h =>
      (Finset.mem_erase.mp (hrange_emb m)).1 h.symm
    fin_cases r1 <;> fin_cases r2
    · rfl
    · exact absurd hval (hne_y 0)
    · exact absurd hval (hne_y 1)
    · exact absurd hval (hne_y 2)
    · exact absurd hval.symm (hne_y 0)
    · rfl
    · exact absurd (hlift_inj 0 1 hval) (by decide)
    · exact absurd (hlift_inj 0 2 hval) (by decide)
    · exact absurd hval.symm (hne_y 1)
    · exact absurd (hlift_inj 1 0 hval) (by decide)
    · rfl
    · exact absurd (hlift_inj 1 2 hval) (by decide)
    · exact absurd hval.symm (hne_y 2)
    · exact absurd (hlift_inj 2 0 hval) (by decide)
    · exact absurd (hlift_inj 2 1 hval) (by decide)
    · rfl
  have hli4 : LinearIndependent ℂ ![y, lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)] := by
    have hcomp : ![y, lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)] = (Subtype.val ∘ f4) := by
      ext r k
      fin_cases r <;> rfl
    rw [hcomp]
    exact hb_li.comp f4 hf4_inj
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of ![y, lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)]
  have hMdet : M.det ≠ 0 := by
    intro h0
    have ht : M.transpose.det = 0 := by rwa [Matrix.det_transpose]
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
    have hsum : ∑ r : Fin 4, v r • ![y, lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)] r = 0 := by
      ext k
      have hk := congrFun hMv k
      simpa [Matrix.mulVec, dotProduct, M, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hk
    have hv_all : ∀ r : Fin 4, v r = 0 := Fintype.linearIndependent_iff.mp hli4 v hsum
    exact hv0 (funext hv_all)
  refine ⟨j1.val, j2.val, j3.val, h12, h23, h3_lt, ?_, ?_⟩
  · -- cross4Z ≠ 0
    intro hzero
    apply hMdet
    rw [det4_eq_sum_cross4, hzero]
    simp [Fin.sum_univ_four]
  · -- contrapositive orthogonality
    intro i hi hdot hφ
    apply hdot
    have hi_mem_Z : lift4 (X i) ∈ Z_set := ⟨⟨⟨i, hi⟩, rfl⟩, hφ⟩
    have hi_mem_span_s : lift4 (X i) ∈ Submodule.span ℂ s := by
      rw [hs_span]
      exact Submodule.subset_span hi_mem_Z
    have hs_sub_b' : s ⊆ (b'Fin : Set (Fin 4 → ℂ)) := by
      intro v hv
      simp only [Finset.mem_coe, b'Fin, Finset.mem_erase, bFin, Set.Finite.mem_toFinset]
      exact ⟨fun hvy => hys (hvy ▸ hv), hsb hv⟩
    have hi_mem_span3 :
        lift4 (X i) ∈ Submodule.span ℂ ({lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)} : Set (Fin 4 → ℂ)) := by
      rw [← hb'_eq]
      exact Submodule.span_mono hs_sub_b' hi_mem_span_s
    let n := cross4Z (X j1.val) (X j2.val) (X j3.val)
    let ψ : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ∑ k : Fin 4, (vec4ZGet n k : ℂ) * v k
        map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          simp [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
    have hψ_le : Submodule.span ℂ ({lift4 (X j1.val), lift4 (X j2.val), lift4 (X j3.val)} : Set (Fin 4 → ℂ)) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      intro v hv
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      have hψ_dot : ∀ z : Vec4Z, ψ (lift4 z) = (dot4Z n z : ℂ) := by
        intro z
        simp [ψ, lift4, vec4ZGet, dot4Z, Fin.sum_univ_four]
      rcases hv with rfl | rfl | rfl
      · change ψ (lift4 (X j1.val)) = 0
        rw [hψ_dot, dot4Z_cross4Z_self1, Int.cast_zero]
      · change ψ (lift4 (X j2.val)) = 0
        rw [hψ_dot, dot4Z_cross4Z_self2, Int.cast_zero]
      · change ψ (lift4 (X j3.val)) = 0
        rw [hψ_dot, dot4Z_cross4Z_self3, Int.cast_zero]
    have hψ0 : ψ (lift4 (X i)) = 0 := hψ_le hi_mem_span3
    have hdotC : (dot4Z n (X i) : ℂ) = 0 := by
      simpa [ψ, lift4, vec4ZGet, dot4Z, Fin.sum_univ_four] using hψ0
    exact Int.cast_eq_zero.mp hdotC

/-! ### Part 4: Master Bipartition Unextendibility Theorem -/

theorem bipartition_unextendible
    (X Y Z : Nat → Vec4Z)
    (vecQ : Nat → Vec4N)
    (rowYZ : Nat → Vec16)
    (subsets : Nat → List Nat)
    (K : Nat)
    (certs : List (List Nat × List Vec16))
    (ks : List Nat)
    {s0 s1 s2 s3 : Nat}
    (hs0 : s0 < 24) (hs1 : s1 < 24) (hs2 : s2 < 24) (hs3 : s3 < 24)
    (hspan_det : det4Z (X s0) (X s1) (X s2) (X s3) ≠ 0)
    (hvecQ : ∀ i : Fin 24, vecQ i.val = vec4ZToQ (X i.val))
    (hrowYZ : ∀ i : Fin 24, rowYZ i.val = tensor2Vec16ModP (Y i.val) (Z i.val))
    (hcerts_len : certs.length = K)
    (hcerts_ok : checkCertList rowYZ certs = true)
    (hmatch : checkSubsetsMatch subsets certs 0 = true)
    (htriples : (checkLoop1 X vecQ subsets K 0 22 ks).1 = true) :
    ∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
      ∃ i : Fin 24,
        (∑ k : Fin 4, starRingEnd ℂ (u k) * lift4 (X i.val) k) *
        (∑ x : Fin 4 × Fin 4, starRingEnd ℂ (w x) * (lift4 (Y i.val) x.1 * lift4 (Z i.val) x.2)) ≠ 0 := by
  have hspan := span_of_det4_ne_zero X hs0 hs1 hs2 hs3 hspan_det
  intro u w hu hw
  rcases hyperplane_reduction X hspan u hu with ⟨i1, i2, i3, h12, h23, h3_lt, hcross_ne, hcontra⟩
  rcases checkLoop1_sound X vecQ subsets K 22 0 ks htriples i1 i2 i3 (Nat.zero_le _) h12 h23 (by omega) with
    ⟨k, hk⟩
  unfold checkOne at hk
  by_cases hk255 : k == 255
  · simp [hk255] at hk
    exact absurd (isZero4Z_sound hk) hcross_ne
  · simp only [hk255, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hk
    rcases hk with ⟨hk_lt, hsubQ⟩
    have hsubQ_all := checkSubsetQ_sound vecQ (cross4Q (vecQ i1) (vecQ i2) (vecQ i3)) (subsets k) hsubQ
    rcases checkSubsetsMatch_sound subsets certs 0 hmatch k (by omega) with ⟨cols, hmem_cert⟩
    simp only [zero_add] at hmem_cert
    have hcert_ok : checkCert rowYZ (subsets k) cols = true :=
      checkCertList_mem rowYZ certs hcerts_ok (subsets k, cols) hmem_cert
    rcases checkCert_spans_C16 Y Z rowYZ hrowYZ hcert_ok with ⟨hidx_lt, hspanW⟩
    rcases hspanW w hw with ⟨i, hi_mem, hw_ne⟩
    have hi_lt : i < 24 := hidx_lt i hi_mem
    have hdotQ_ne : dot4Q (cross4Q (vecQ i1) (vecQ i2) (vecQ i3)) (vecQ i) ≠ 0 :=
      hsubQ_all i hi_mem
    have hi1_lt : i1 < 24 := by omega
    have hi2_lt : i2 < 24 := by omega
    rw [hvecQ ⟨i1, hi1_lt⟩, hvecQ ⟨i2, hi2_lt⟩, hvecQ ⟨i3, h3_lt⟩, hvecQ ⟨i, hi_lt⟩] at hdotQ_ne
    have hdotZ_ne : dot4Z (cross4Z (X i1) (X i2) (X i3)) (X i) ≠ 0 :=
      dot4Q_ne_zero_implies_dot4Z_ne_zero (X i1) (X i2) (X i3) (X i) hdotQ_ne
    have hu_ne : ∑ k : Fin 4, starRingEnd ℂ (u k) * lift4 (X i) k ≠ 0 :=
      hcontra i hi_lt hdotZ_ne
    exact ⟨⟨i, hi_lt⟩, mul_ne_zero hu_ne hw_ne⟩

end Gupb24
