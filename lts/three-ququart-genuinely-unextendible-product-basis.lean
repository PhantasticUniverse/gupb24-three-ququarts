import Mathlib

-- ===== BEGIN Gupb24/CertDefs.lean =====
/-!
Pure Lean-4 (`Init`-only) data structures and kernel-reducible checkers for the
three-ququart 24-vector GUPB certificates.
No `Mathlib` import is needed here so all certificate modules compile rapidly in parallel.
-/

namespace Gupb24

structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

structure Vec4N where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  deriving DecidableEq

structure Vec16 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  deriving DecidableEq

def vec4ZGet (v : Vec4Z) (i : Fin 4) : Int :=
  match i.val with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | _ => v.x3

def vec16Get (v : Vec16) (i : Fin 16) : Nat :=
  match i.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | 9 => v.v9
  | 10 => v.v10
  | 11 => v.v11
  | 12 => v.v12
  | 13 => v.v13
  | 14 => v.v14
  | _ => v.v15

def dot4Z (a b : Vec4Z) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def det3Z (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) : Int :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

def cross4Z (u v w : Vec4Z) : Vec4Z :=
  ⟨det3Z u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 w.x1 w.x2 w.x3,
   -det3Z u.x0 u.x2 u.x3 v.x0 v.x2 v.x3 w.x0 w.x2 w.x3,
   det3Z u.x0 u.x1 u.x3 v.x0 v.x1 v.x3 w.x0 w.x1 w.x3,
   -det3Z u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2⟩

def isZero4Z (v : Vec4Z) : Bool :=
  (v.x0 == 0) && (v.x1 == 0) && (v.x2 == 0) && (v.x3 == 0)

def det4Z (r0 r1 r2 r3 : Vec4Z) : Int :=
  dot4Z (cross4Z r1 r2 r3) r0

/-- Modulus `Q = 65537` for fast pure-`Nat` cross-product / dot-product non-vanishing checks. -/
abbrev Q : Nat := 65537

def intToQ (z : Int) : Nat := (z % (Q : Int)).toNat

def vec4ZToQ (v : Vec4Z) : Vec4N :=
  ⟨intToQ v.x0, intToQ v.x1, intToQ v.x2, intToQ v.x3⟩

def dot4Q (a b : Vec4N) : Nat :=
  (a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3) % Q

def det3Q (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  let p1 := a0 * (b1 * c2 + Q * Q - b2 * c1)
  let p2 := a1 * (b2 * c0 + Q * Q - b0 * c2)
  let p3 := a2 * (b0 * c1 + Q * Q - b1 * c0)
  (p1 + p2 + p3) % Q

def negQ (x : Nat) : Nat := (Q - x % Q) % Q

def cross4Q (u v w : Vec4N) : Vec4N :=
  ⟨det3Q u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 w.x1 w.x2 w.x3,
   negQ (det3Q u.x0 u.x2 u.x3 v.x0 v.x2 v.x3 w.x0 w.x2 w.x3),
   det3Q u.x0 u.x1 u.x3 v.x0 v.x1 v.x3 w.x0 w.x1 w.x3,
   negQ (det3Q u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2)⟩

/-- Modulus `P = 23` for `16×16` matrix right-inverse certificates. -/
abbrev P : Nat := 23

def intToP (z : Int) : Nat := (z % (P : Int)).toNat

def tensor2Vec16ModP (y z : Vec4Z) : Vec16 :=
  ⟨intToP (y.x0 * z.x0), intToP (y.x0 * z.x1), intToP (y.x0 * z.x2), intToP (y.x0 * z.x3),
   intToP (y.x1 * z.x0), intToP (y.x1 * z.x1), intToP (y.x1 * z.x2), intToP (y.x1 * z.x3),
   intToP (y.x2 * z.x0), intToP (y.x2 * z.x1), intToP (y.x2 * z.x2), intToP (y.x2 * z.x3),
   intToP (y.x3 * z.x0), intToP (y.x3 * z.x1), intToP (y.x3 * z.x2), intToP (y.x3 * z.x3)⟩

def dot16 (a b : Vec16) : Nat :=
  (a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3 +
   a.v4 * b.v4 + a.v5 * b.v5 + a.v6 * b.v6 + a.v7 * b.v7 +
   a.v8 * b.v8 + a.v9 * b.v9 + a.v10 * b.v10 + a.v11 * b.v11 +
   a.v12 * b.v12 + a.v13 * b.v13 + a.v14 * b.v14 + a.v15 * b.v15) % P

def checkRow (r : Nat) (row : Vec16) : List Vec16 → Nat → Bool
  | [], _ => true
  | col :: rest, c =>
    (dot16 row col == if r == c then 1 else 0) && checkRow r row rest (c + 1)

def checkMat (cols : List Vec16) : List Vec16 → Nat → Bool
  | [], _ => true
  | row :: rest, r =>
    checkRow r row cols 0 && checkMat cols rest (r + 1)

def checkIndices : List Nat → Bool
  | [] => true
  | i :: rest => (i < 24) && checkIndices rest

def checkCert (rowYZ : Nat → Vec16) (p : List Nat) (cols : List Vec16) : Bool :=
  (p.length == 16) && (cols.length == 16) && checkIndices p &&
  checkMat cols (p.map rowYZ) 0

def checkCertList (rowYZ : Nat → Vec16) : List (List Nat × List Vec16) → Bool
  | [] => true
  | (p, cols) :: rest => checkCert rowYZ p cols && checkCertList rowYZ rest

def checkSubsetsMatch (subsets : Nat → List Nat) : List (List Nat × List Vec16) → Nat → Bool
  | [], _ => true
  | (p, _) :: rest, k => (subsets k == p) && checkSubsetsMatch subsets rest (k + 1)

def checkSubsetQ (vecQ : Nat → Vec4N) (n : Vec4N) : List Nat → Bool
  | [] => true
  | i :: rest => (dot4Q n (vecQ i) != 0) && checkSubsetQ vecQ n rest

def checkOne (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 i3 k : Nat) : Bool :=
  if k == 255 then
    isZero4Z (cross4Z (vecZ i1) (vecZ i2) (vecZ i3))
  else
    (k < K) && checkSubsetQ vecQ (cross4Q (vecQ i1) (vecQ i2) (vecQ i3)) (subsets k)

def checkLoop3 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 i3 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, k :: ks =>
    let ok := checkOne vecZ vecQ subsets K i1 i2 i3 k
    let (ok2, ks2) := checkLoop3 vecZ vecQ subsets K i1 i2 (i3 + 1) fuel ks
    (ok && ok2, ks2)
  | _ + 1, [] => (false, [])

def checkLoop2 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, ks =>
    let (ok1, ks1) := checkLoop3 vecZ vecQ subsets K i1 i2 (i2 + 1) (fuel + 1) ks
    let (ok2, ks2) := checkLoop2 vecZ vecQ subsets K i1 (i2 + 1) fuel ks1
    (ok1 && ok2, ks2)

def checkLoop1 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, ks =>
    let (ok1, ks1) := checkLoop2 vecZ vecQ subsets K i1 (i1 + 1) (fuel + 1) ks
    let (ok2, ks2) := checkLoop1 vecZ vecQ subsets K (i1 + 1) fuel ks1
    (ok1 && ok2, ks2)

end Gupb24
-- ===== END Gupb24/CertDefs.lean =====

-- ===== BEGIN Gupb24/LinearAlgebra.lean =====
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
-- ===== END Gupb24/LinearAlgebra.lean =====

-- ===== BEGIN Gupb24/WitnessData.lean =====
/-!
Exact 24-vector real integer witness (`max |entry| = 6`) for the three-ququart GUPB,
along with pre-reduced mod-65537 vectors and mod-23 tensor rows verified equal by `rfl`.
-/

namespace Gupb24

def vecAZ : Nat → Vec4Z
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨1, 2, 0, 0⟩
  | 3 => ⟨0, 1, 0, 1⟩
  | 4 => ⟨1, 0, 1, 0⟩
  | 5 => ⟨2, -1, 2, -1⟩
  | 6 => ⟨1, 1, 0, 0⟩
  | 7 => ⟨1, -1, 0, 0⟩
  | 8 => ⟨1, 3, 0, 0⟩
  | 9 => ⟨1, -1, 1, -1⟩
  | 10 => ⟨1, 1, 1, 1⟩
  | 11 => ⟨3, -1, 3, -1⟩
  | 12 => ⟨0, 0, 2, 1⟩
  | 13 => ⟨0, 0, 1, -2⟩
  | 14 => ⟨0, 0, 3, 1⟩
  | 15 => ⟨1, -2, -1, 2⟩
  | 16 => ⟨2, 1, -2, -1⟩
  | 17 => ⟨1, -3, -1, 3⟩
  | 18 => ⟨0, 0, 3, 2⟩
  | 19 => ⟨0, 0, 2, -3⟩
  | 20 => ⟨0, 0, 1, 4⟩
  | 21 => ⟨2, -3, -2, 3⟩
  | 22 => ⟨3, 2, -3, -2⟩
  | 23 => ⟨4, -1, -4, 1⟩
  | _ => ⟨0, 0, 0, 0⟩

def vecBZ : Nat → Vec4Z
  | 0 => ⟨0, 0, 3, 5⟩
  | 1 => ⟨0, 0, 2, -3⟩
  | 2 => ⟨0, 0, 3, 2⟩
  | 3 => ⟨3, 4, -3, -2⟩
  | 4 => ⟨2, -6, -2, 3⟩
  | 5 => ⟨5, -6, -5, 3⟩
  | 6 => ⟨2, -3, 2, -6⟩
  | 7 => ⟨3, 2, 3, 4⟩
  | 8 => ⟨5, -3, 5, -6⟩
  | 9 => ⟨2, -3, 0, 0⟩
  | 10 => ⟨3, 5, 0, 0⟩
  | 11 => ⟨3, 2, 0, 0⟩
  | 12 => ⟨2, 3, 2, 6⟩
  | 13 => ⟨3, -2, 3, -4⟩
  | 14 => ⟨5, 3, 5, 6⟩
  | 15 => ⟨2, 3, 0, 0⟩
  | 16 => ⟨3, -5, 0, 0⟩
  | 17 => ⟨3, -2, 0, 0⟩
  | 18 => ⟨0, 0, 3, -5⟩
  | 19 => ⟨0, 0, 2, 3⟩
  | 20 => ⟨0, 0, 3, -2⟩
  | 21 => ⟨3, -4, -3, 2⟩
  | 22 => ⟨2, 6, -2, -3⟩
  | 23 => ⟨5, 6, -5, -3⟩
  | _ => ⟨0, 0, 0, 0⟩

def vecCZ : Nat → Vec4Z
  | 0 => ⟨1, -2, 1, -4⟩
  | 1 => ⟨2, 1, 2, 2⟩
  | 2 => ⟨5, 1, 5, 2⟩
  | 3 => ⟨1, -5, 0, 0⟩
  | 4 => ⟨2, 1, 0, 0⟩
  | 5 => ⟨1, -2, 0, 0⟩
  | 6 => ⟨3, 4, -3, -2⟩
  | 7 => ⟨2, -6, -2, 3⟩
  | 8 => ⟨5, -6, -5, 3⟩
  | 9 => ⟨0, 0, 3, 5⟩
  | 10 => ⟨0, 0, 2, -3⟩
  | 11 => ⟨0, 0, 3, 2⟩
  | 12 => ⟨1, -1, 0, 0⟩
  | 13 => ⟨2, 5, 0, 0⟩
  | 14 => ⟨1, 1, 0, 0⟩
  | 15 => ⟨1, -1, 1, -2⟩
  | 16 => ⟨1, 1, 1, 2⟩
  | 17 => ⟨5, -2, 5, -4⟩
  | 18 => ⟨0, 0, 2, 3⟩
  | 19 => ⟨0, 0, 3, -5⟩
  | 20 => ⟨0, 0, 3, -2⟩
  | 21 => ⟨2, 6, -2, -3⟩
  | 22 => ⟨3, -4, -3, 2⟩
  | 23 => ⟨5, 6, -5, -3⟩
  | _ => ⟨0, 0, 0, 0⟩

def vecAQ : Nat → Vec4N
  | 0 => ⟨1, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0⟩
  | 2 => ⟨1, 2, 0, 0⟩
  | 3 => ⟨0, 1, 0, 1⟩
  | 4 => ⟨1, 0, 1, 0⟩
  | 5 => ⟨2, 65536, 2, 65536⟩
  | 6 => ⟨1, 1, 0, 0⟩
  | 7 => ⟨1, 65536, 0, 0⟩
  | 8 => ⟨1, 3, 0, 0⟩
  | 9 => ⟨1, 65536, 1, 65536⟩
  | 10 => ⟨1, 1, 1, 1⟩
  | 11 => ⟨3, 65536, 3, 65536⟩
  | 12 => ⟨0, 0, 2, 1⟩
  | 13 => ⟨0, 0, 1, 65535⟩
  | 14 => ⟨0, 0, 3, 1⟩
  | 15 => ⟨1, 65535, 65536, 2⟩
  | 16 => ⟨2, 1, 65535, 65536⟩
  | 17 => ⟨1, 65534, 65536, 3⟩
  | 18 => ⟨0, 0, 3, 2⟩
  | 19 => ⟨0, 0, 2, 65534⟩
  | 20 => ⟨0, 0, 1, 4⟩
  | 21 => ⟨2, 65534, 65535, 3⟩
  | 22 => ⟨3, 2, 65534, 65535⟩
  | 23 => ⟨4, 65536, 65533, 1⟩
  | _ => ⟨0, 0, 0, 0⟩

def vecBQ : Nat → Vec4N
  | 0 => ⟨0, 0, 3, 5⟩
  | 1 => ⟨0, 0, 2, 65534⟩
  | 2 => ⟨0, 0, 3, 2⟩
  | 3 => ⟨3, 4, 65534, 65535⟩
  | 4 => ⟨2, 65531, 65535, 3⟩
  | 5 => ⟨5, 65531, 65532, 3⟩
  | 6 => ⟨2, 65534, 2, 65531⟩
  | 7 => ⟨3, 2, 3, 4⟩
  | 8 => ⟨5, 65534, 5, 65531⟩
  | 9 => ⟨2, 65534, 0, 0⟩
  | 10 => ⟨3, 5, 0, 0⟩
  | 11 => ⟨3, 2, 0, 0⟩
  | 12 => ⟨2, 3, 2, 6⟩
  | 13 => ⟨3, 65535, 3, 65533⟩
  | 14 => ⟨5, 3, 5, 6⟩
  | 15 => ⟨2, 3, 0, 0⟩
  | 16 => ⟨3, 65532, 0, 0⟩
  | 17 => ⟨3, 65535, 0, 0⟩
  | 18 => ⟨0, 0, 3, 65532⟩
  | 19 => ⟨0, 0, 2, 3⟩
  | 20 => ⟨0, 0, 3, 65535⟩
  | 21 => ⟨3, 65533, 65534, 2⟩
  | 22 => ⟨2, 6, 65535, 65534⟩
  | 23 => ⟨5, 6, 65532, 65534⟩
  | _ => ⟨0, 0, 0, 0⟩

def vecCQ : Nat → Vec4N
  | 0 => ⟨1, 65535, 1, 65533⟩
  | 1 => ⟨2, 1, 2, 2⟩
  | 2 => ⟨5, 1, 5, 2⟩
  | 3 => ⟨1, 65532, 0, 0⟩
  | 4 => ⟨2, 1, 0, 0⟩
  | 5 => ⟨1, 65535, 0, 0⟩
  | 6 => ⟨3, 4, 65534, 65535⟩
  | 7 => ⟨2, 65531, 65535, 3⟩
  | 8 => ⟨5, 65531, 65532, 3⟩
  | 9 => ⟨0, 0, 3, 5⟩
  | 10 => ⟨0, 0, 2, 65534⟩
  | 11 => ⟨0, 0, 3, 2⟩
  | 12 => ⟨1, 65536, 0, 0⟩
  | 13 => ⟨2, 5, 0, 0⟩
  | 14 => ⟨1, 1, 0, 0⟩
  | 15 => ⟨1, 65536, 1, 65535⟩
  | 16 => ⟨1, 1, 1, 2⟩
  | 17 => ⟨5, 65535, 5, 65533⟩
  | 18 => ⟨0, 0, 2, 3⟩
  | 19 => ⟨0, 0, 3, 65532⟩
  | 20 => ⟨0, 0, 3, 65535⟩
  | 21 => ⟨2, 6, 65535, 65534⟩
  | 22 => ⟨3, 65533, 65534, 2⟩
  | 23 => ⟨5, 6, 65532, 65534⟩
  | _ => ⟨0, 0, 0, 0⟩

def rowBC : Nat → Vec16
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 3, 17, 3, 11, 5, 13, 5, 3⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 4, 4, 17, 20, 17, 17⟩
  | 2 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 15, 3, 15, 6, 10, 2, 10, 4⟩
  | 3 => ⟨3, 8, 0, 0, 4, 3, 0, 0, 20, 15, 0, 0, 21, 10, 0, 0⟩
  | 4 => ⟨4, 2, 0, 0, 11, 17, 0, 0, 19, 21, 0, 0, 6, 3, 0, 0⟩
  | 5 => ⟨5, 13, 0, 0, 17, 12, 0, 0, 18, 10, 0, 0, 3, 17, 0, 0⟩
  | 6 => ⟨6, 8, 17, 19, 14, 11, 9, 6, 6, 8, 17, 19, 5, 22, 18, 12⟩
  | 7 => ⟨6, 5, 17, 9, 4, 11, 19, 6, 6, 5, 17, 9, 8, 22, 15, 12⟩
  | 8 => ⟨2, 16, 21, 15, 8, 18, 15, 14, 2, 16, 21, 15, 16, 13, 7, 5⟩
  | 9 => ⟨0, 0, 6, 10, 0, 0, 14, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 10 => ⟨0, 0, 6, 14, 0, 0, 10, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 11 => ⟨0, 0, 9, 6, 0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 12 => ⟨2, 21, 0, 0, 3, 20, 0, 0, 2, 21, 0, 0, 6, 17, 0, 0⟩
  | 13 => ⟨6, 15, 0, 0, 19, 13, 0, 0, 6, 15, 0, 0, 15, 3, 0, 0⟩
  | 14 => ⟨5, 5, 0, 0, 3, 3, 0, 0, 5, 5, 0, 0, 6, 6, 0, 0⟩
  | 15 => ⟨2, 21, 2, 19, 3, 20, 3, 17, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 16 => ⟨3, 3, 3, 6, 18, 18, 18, 13, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 17 => ⟨15, 17, 15, 11, 13, 4, 13, 8, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 18 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 9, 0, 0, 13, 8⟩
  | 19 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 13, 0, 0, 9, 8⟩
  | 20 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 17, 0, 0, 17, 4⟩
  | 21 => ⟨6, 18, 17, 14, 15, 22, 8, 12, 17, 5, 6, 9, 4, 12, 19, 17⟩
  | 22 => ⟨6, 15, 17, 4, 18, 22, 5, 12, 17, 8, 6, 19, 14, 12, 9, 17⟩
  | 23 => ⟨2, 7, 21, 8, 7, 13, 16, 5, 21, 16, 2, 15, 8, 5, 15, 9⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def rowCA : Nat → Vec16
  | 0 => ⟨1, 0, 0, 0, 21, 0, 0, 0, 1, 0, 0, 0, 19, 0, 0, 0⟩
  | 1 => ⟨0, 2, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0⟩
  | 2 => ⟨5, 10, 0, 0, 1, 2, 0, 0, 5, 10, 0, 0, 2, 4, 0, 0⟩
  | 3 => ⟨0, 1, 0, 1, 0, 18, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨2, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨2, 22, 2, 22, 19, 2, 19, 2, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨3, 3, 0, 0, 4, 4, 0, 0, 20, 20, 0, 0, 21, 21, 0, 0⟩
  | 7 => ⟨2, 21, 0, 0, 17, 6, 0, 0, 21, 2, 0, 0, 3, 20, 0, 0⟩
  | 8 => ⟨5, 15, 0, 0, 17, 5, 0, 0, 18, 8, 0, 0, 3, 9, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 3, 20, 3, 20, 5, 18, 5, 18⟩
  | 10 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 20, 20, 20, 20⟩
  | 11 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 9, 20, 9, 20, 6, 21, 6, 21⟩
  | 12 => ⟨0, 0, 2, 1, 0, 0, 21, 22, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 13 => ⟨0, 0, 2, 19, 0, 0, 5, 13, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 14 => ⟨0, 0, 3, 1, 0, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 15 => ⟨1, 21, 22, 2, 22, 2, 1, 21, 1, 21, 22, 2, 21, 4, 2, 19⟩
  | 16 => ⟨2, 1, 21, 22, 2, 1, 21, 22, 2, 1, 21, 22, 4, 2, 19, 21⟩
  | 17 => ⟨5, 8, 18, 15, 21, 6, 2, 17, 5, 8, 18, 15, 19, 12, 4, 11⟩
  | 18 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 0, 0, 9, 6⟩
  | 19 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 14, 0, 0, 13, 15⟩
  | 20 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12, 0, 0, 21, 15⟩
  | 21 => ⟨4, 17, 19, 6, 12, 5, 11, 18, 19, 6, 4, 17, 17, 9, 6, 14⟩
  | 22 => ⟨9, 6, 14, 17, 11, 15, 12, 8, 14, 17, 9, 6, 6, 4, 17, 19⟩
  | 23 => ⟨20, 18, 3, 5, 1, 17, 22, 6, 3, 5, 20, 18, 11, 3, 12, 20⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def rowAB : Nat → Vec16
  | 0 => ⟨0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 0, 0, 0, 0, 0, 2, 20, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 3, 2, 0, 0, 6, 4, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 0, 3, 4, 20, 21, 0, 0, 0, 0, 3, 4, 20, 21⟩
  | 4 => ⟨2, 17, 21, 3, 0, 0, 0, 0, 2, 17, 21, 3, 0, 0, 0, 0⟩
  | 5 => ⟨10, 11, 13, 6, 18, 6, 5, 20, 10, 11, 13, 6, 18, 6, 5, 20⟩
  | 6 => ⟨2, 20, 2, 17, 2, 20, 2, 17, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 7 => ⟨3, 2, 3, 4, 20, 21, 20, 19, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 8 => ⟨5, 20, 5, 17, 15, 14, 15, 5, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 9 => ⟨2, 20, 0, 0, 21, 3, 0, 0, 2, 20, 0, 0, 21, 3, 0, 0⟩
  | 10 => ⟨3, 5, 0, 0, 3, 5, 0, 0, 3, 5, 0, 0, 3, 5, 0, 0⟩
  | 11 => ⟨9, 6, 0, 0, 20, 21, 0, 0, 9, 6, 0, 0, 20, 21, 0, 0⟩
  | 12 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 4, 12, 2, 3, 2, 6⟩
  | 13 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 3, 21, 3, 19, 17, 4, 17, 8⟩
  | 14 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 15, 9, 15, 18, 5, 3, 5, 6⟩
  | 15 => ⟨2, 3, 0, 0, 19, 17, 0, 0, 21, 20, 0, 0, 4, 6, 0, 0⟩
  | 16 => ⟨6, 13, 0, 0, 3, 18, 0, 0, 17, 10, 0, 0, 20, 5, 0, 0⟩
  | 17 => ⟨3, 21, 0, 0, 14, 6, 0, 0, 20, 2, 0, 0, 9, 17, 0, 0⟩
  | 18 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 8, 0, 0, 6, 13⟩
  | 19 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 6, 0, 0, 17, 14⟩
  | 20 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 21, 0, 0, 12, 15⟩
  | 21 => ⟨6, 15, 17, 4, 14, 12, 9, 17, 17, 8, 6, 19, 9, 11, 14, 6⟩
  | 22 => ⟨6, 18, 17, 14, 4, 12, 19, 17, 17, 5, 6, 9, 19, 11, 4, 6⟩
  | 23 => ⟨20, 1, 3, 11, 18, 17, 5, 3, 3, 22, 20, 12, 5, 6, 18, 20⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem vecAQ_eq : ∀ i : Fin 24, vecAQ i.val = vec4ZToQ (vecAZ i.val) := by decide
theorem vecBQ_eq : ∀ i : Fin 24, vecBQ i.val = vec4ZToQ (vecBZ i.val) := by decide
theorem vecCQ_eq : ∀ i : Fin 24, vecCQ i.val = vec4ZToQ (vecCZ i.val) := by decide

theorem rowBC_eq : ∀ i : Fin 24, rowBC i.val = tensor2Vec16ModP (vecBZ i.val) (vecCZ i.val) := by decide
theorem rowCA_eq : ∀ i : Fin 24, rowCA i.val = tensor2Vec16ModP (vecCZ i.val) (vecAZ i.val) := by decide
theorem rowAB_eq : ∀ i : Fin 24, rowAB i.val = tensor2Vec16ModP (vecAZ i.val) (vecBZ i.val) := by decide

theorem witness_nonzero_A : ∀ i : Fin 24, dot4Z (vecAZ i.val) (vecAZ i.val) ≠ 0 := by decide
theorem witness_nonzero_B : ∀ i : Fin 24, dot4Z (vecBZ i.val) (vecBZ i.val) ≠ 0 := by decide
theorem witness_nonzero_C : ∀ i : Fin 24, dot4Z (vecCZ i.val) (vecCZ i.val) ≠ 0 := by decide

theorem witness_ortho :
    ∀ i j : Fin 24, i ≠ j →
      dot4Z (vecAZ i.val) (vecAZ j.val) *
      dot4Z (vecBZ i.val) (vecBZ j.val) *
      dot4Z (vecCZ i.val) (vecCZ j.val) = 0 := by decide

theorem span_det_A : det4Z (vecAZ 0) (vecAZ 1) (vecAZ 3) (vecAZ 4) ≠ 0 := by decide
theorem span_det_B : det4Z (vecBZ 0) (vecBZ 1) (vecBZ 3) (vecBZ 4) ≠ 0 := by decide
theorem span_det_C : det4Z (vecCZ 0) (vecCZ 1) (vecCZ 3) (vecCZ 4) ≠ 0 := by decide

end Gupb24
-- ===== END Gupb24/WitnessData.lean =====

-- ===== BEGIN Gupb24/SubsetsA.lean =====
namespace Gupb24

abbrev numCertsA : Nat := 82

def subsetsA (k : Nat) : List Nat :=
  if k < 41 then
    if k < 20 then
      if k < 10 then
        if k < 5 then
          if k < 2 then
            if k < 1 then
              [3, 4, 5, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
            else
              [3, 4, 5, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23]
          else
            if k < 3 then
              [3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23]
            else
              if k < 4 then
                [3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23]
              else
                [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]
        else
          if k < 7 then
            if k < 6 then
              [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20]
            else
              [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23]
          else
            if k < 8 then
              [0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20]
            else
              if k < 9 then
                [0, 1, 2, 6, 7, 8, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 2, 6, 7, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23]
      else
        if k < 15 then
          if k < 12 then
            if k < 11 then
              [0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23]
            else
              [0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23]
          else
            if k < 13 then
              [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 15, 16, 17, 21, 22, 23]
            else
              if k < 14 then
                [0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 18, 19, 20]
              else
                [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 15, 16, 17, 21, 22, 23]
        else
          if k < 17 then
            if k < 16 then
              [0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20]
            else
              [4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]
          else
            if k < 18 then
              [3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]
            else
              if k < 19 then
                [3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
              else
                [3, 4, 5, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23]
    else
      if k < 30 then
        if k < 25 then
          if k < 22 then
            if k < 21 then
              [3, 4, 5, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              [3, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
          else
            if k < 23 then
              [1, 2, 6, 7, 8, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              if k < 24 then
                [0, 2, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
        else
          if k < 27 then
            if k < 26 then
              [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22]
            else
              [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20]
          else
            if k < 28 then
              [0, 1, 2, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              if k < 29 then
                [0, 1, 2, 6, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 2, 6, 7, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]
      else
        if k < 35 then
          if k < 32 then
            if k < 31 then
              [0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23]
            else
              [0, 1, 2, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22]
          else
            if k < 33 then
              [0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 15, 16, 17, 21, 22, 23]
            else
              if k < 34 then
                [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20]
              else
                [0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 20]
        else
          if k < 38 then
            if k < 36 then
              [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 21, 22, 23]
            else
              if k < 37 then
                [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 21, 22, 23]
              else
                [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 21, 22, 23]
          else
            if k < 39 then
              [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 22, 23]
            else
              if k < 40 then
                [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 23]
              else
                [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20]
  else
    if k < 61 then
      if k < 51 then
        if k < 46 then
          if k < 43 then
            if k < 42 then
              [0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20]
            else
              [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20]
          else
            if k < 44 then
              [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19]
            else
              if k < 45 then
                [1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 20, 21, 22]
              else
                [1, 2, 4, 5, 6, 7, 10, 11, 13, 14, 16, 17, 18, 19, 21, 23]
        else
          if k < 48 then
            if k < 47 then
              [1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 16, 17, 19, 22, 23]
            else
              [1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 20, 21, 22, 23]
          else
            if k < 49 then
              [1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 17, 18, 19, 20, 21, 23]
            else
              if k < 50 then
                [0, 2, 3, 5, 6, 7, 9, 11, 12, 15, 16, 17, 18, 19, 20, 23]
              else
                [0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 21, 22]
      else
        if k < 56 then
          if k < 53 then
            if k < 52 then
              [0, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 18, 19, 20, 22, 23]
            else
              [0, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 17, 20, 21, 22, 23]
          else
            if k < 54 then
              [0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 16, 18, 19, 20, 21, 22]
            else
              if k < 55 then
                [0, 1, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23]
              else
                [0, 1, 2, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22]
        else
          if k < 58 then
            if k < 57 then
              [0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 19, 20, 21, 22]
            else
              [1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 22]
          else
            if k < 59 then
              [0, 1, 4, 5, 6, 7, 10, 11, 12, 15, 17, 18, 19, 20, 21, 23]
            else
              if k < 60 then
                [0, 1, 2, 3, 5, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 23]
              else
                [0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 22, 23]
    else
      if k < 71 then
        if k < 66 then
          if k < 63 then
            if k < 62 then
              [0, 2, 3, 4, 6, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21, 22]
            else
              [2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21]
          else
            if k < 64 then
              [2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 19, 22, 23]
            else
              if k < 65 then
                [1, 3, 4, 5, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21, 22, 23]
              else
                [1, 2, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 18, 20, 21, 23]
        else
          if k < 68 then
            if k < 67 then
              [2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21]
            else
              [1, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 19, 20, 22, 23]
          else
            if k < 69 then
              [2, 3, 4, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 20, 22, 23]
            else
              if k < 70 then
                [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 18, 19, 22]
              else
                [0, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 17, 19, 21, 22, 23]
      else
        if k < 76 then
          if k < 73 then
            if k < 72 then
              [0, 2, 3, 5, 6, 7, 9, 11, 12, 14, 17, 18, 19, 20, 21, 22]
            else
              [0, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 20, 22, 23]
          else
            if k < 74 then
              [0, 1, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19]
            else
              if k < 75 then
                [0, 1, 3, 4, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 23]
              else
                [0, 1, 3, 4, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 21, 22]
        else
          if k < 79 then
            if k < 77 then
              [0, 1, 2, 4, 5, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 23]
            else
              if k < 78 then
                [0, 1, 2, 3, 5, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 2, 3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23]
          else
            if k < 80 then
              [0, 1, 2, 3, 4, 5, 8, 11, 13, 15, 16, 17, 18, 19, 20, 23]
            else
              if k < 81 then
                [0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 20, 21, 22, 23]
              else
                [0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 17, 18, 19, 20, 21, 22]

end Gupb24
-- ===== END Gupb24/SubsetsA.lean =====

-- ===== BEGIN Gupb24/SubsetsB.lean =====
namespace Gupb24

abbrev numCertsB : Nat := 83

def subsetsB (k : Nat) : List Nat :=
  if k < 41 then
    if k < 20 then
      if k < 10 then
        if k < 5 then
          if k < 2 then
            if k < 1 then
              [3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23]
            else
              [3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23]
          else
            if k < 3 then
              [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 21, 22, 23]
            else
              if k < 4 then
                [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 22, 23]
              else
                [1, 2, 4, 5, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
        else
          if k < 7 then
            if k < 6 then
              [0, 2, 3, 5, 6, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23]
            else
              [0, 2, 3, 4, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
          else
            if k < 8 then
              [0, 1, 4, 5, 6, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23]
            else
              if k < 9 then
                [0, 1, 2, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
              else
                [0, 1, 2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
      else
        if k < 15 then
          if k < 12 then
            if k < 11 then
              [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20]
            else
              [0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20]
          else
            if k < 13 then
              [0, 1, 2, 3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 20, 22, 23]
            else
              if k < 14 then
                [0, 1, 2, 3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22]
              else
                [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 18, 20, 21, 23]
        else
          if k < 17 then
            if k < 16 then
              [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 18, 19, 22, 23]
            else
              [4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23]
          else
            if k < 18 then
              [3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23]
            else
              if k < 19 then
                [3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23]
              else
                [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22]
    else
      if k < 30 then
        if k < 25 then
          if k < 22 then
            if k < 21 then
              [3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23]
            else
              [3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23]
          else
            if k < 23 then
              [1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20]
            else
              if k < 24 then
                [1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 18, 19, 20, 21, 22, 23]
              else
                [0, 2, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20]
        else
          if k < 27 then
            if k < 26 then
              [0, 1, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
            else
              [0, 1, 3, 4, 5, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
          else
            if k < 28 then
              [0, 1, 2, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
            else
              if k < 29 then
                [0, 1, 2, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19]
              else
                [0, 1, 2, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20]
      else
        if k < 35 then
          if k < 32 then
            if k < 31 then
              [0, 1, 2, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20]
            else
              [0, 1, 2, 3, 5, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23]
          else
            if k < 33 then
              [0, 1, 2, 3, 4, 6, 7, 8, 13, 14, 18, 19, 20, 21, 22, 23]
            else
              if k < 34 then
                [0, 1, 2, 3, 4, 5, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23]
              else
                [0, 1, 2, 3, 4, 5, 9, 10, 11, 16, 17, 18, 19, 20, 21, 23]
        else
          if k < 38 then
            if k < 36 then
              [0, 2, 3, 4, 5, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23]
            else
              if k < 37 then
                [0, 1, 2, 4, 5, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 19, 20, 21, 22, 23]
          else
            if k < 39 then
              [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 18, 19, 20, 21, 22]
            else
              if k < 40 then
                [1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 18, 19, 20, 21, 22, 23]
              else
                [1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 18, 19, 20, 21, 22, 23]
  else
    if k < 62 then
      if k < 51 then
        if k < 46 then
          if k < 43 then
            if k < 42 then
              [1, 2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23]
            else
              [1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22]
          else
            if k < 44 then
              [1, 2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21, 23]
            else
              if k < 45 then
                [1, 2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 22, 23]
              else
                [2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23]
        else
          if k < 48 then
            if k < 47 then
              [1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23]
            else
              [1, 2, 3, 4, 6, 8, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22]
          else
            if k < 49 then
              [1, 3, 4, 6, 7, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 23]
            else
              if k < 50 then
                [1, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22]
              else
                [2, 3, 4, 5, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 23]
      else
        if k < 56 then
          if k < 53 then
            if k < 52 then
              [2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21]
            else
              [3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23]
          else
            if k < 54 then
              [0, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21, 23]
            else
              if k < 55 then
                [0, 2, 4, 6, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 23]
              else
                [0, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22]
        else
          if k < 59 then
            if k < 57 then
              [0, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23]
            else
              if k < 58 then
                [0, 2, 3, 6, 7, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23]
              else
                [0, 2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23]
          else
            if k < 60 then
              [0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22]
            else
              if k < 61 then
                [0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 23]
              else
                [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 18, 19, 21]
    else
      if k < 72 then
        if k < 67 then
          if k < 64 then
            if k < 63 then
              [0, 2, 3, 4, 5, 6, 7, 9, 12, 13, 15, 16, 17, 20, 22, 23]
            else
              [0, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 21, 23]
          else
            if k < 65 then
              [0, 1, 4, 7, 8, 9, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23]
            else
              if k < 66 then
                [0, 1, 3, 5, 6, 8, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23]
              else
                [0, 1, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23]
        else
          if k < 69 then
            if k < 68 then
              [0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 23]
            else
              [0, 1, 3, 4, 6, 8, 9, 10, 14, 15, 17, 18, 20, 21, 22, 23]
          else
            if k < 70 then
              [0, 1, 3, 4, 5, 6, 7, 9, 10, 13, 15, 17, 19, 20, 21, 22]
            else
              if k < 71 then
                [0, 1, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 19, 20, 23]
              else
                [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 22]
      else
        if k < 77 then
          if k < 74 then
            if k < 73 then
              [0, 1, 2, 5, 8, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23]
            else
              [0, 1, 2, 5, 6, 7, 9, 10, 13, 14, 17, 18, 20, 21, 22, 23]
          else
            if k < 75 then
              [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 22, 23]
            else
              if k < 76 then
                [0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 19, 22, 23]
              else
                [0, 1, 2, 3, 4, 7, 8, 11, 14, 16, 17, 18, 19, 21, 22, 23]
        else
          if k < 80 then
            if k < 78 then
              [0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 15, 16, 19, 20, 21]
            else
              if k < 79 then
                [0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 17, 20, 21, 23]
              else
                [0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 15, 16, 18, 19, 22]
          else
            if k < 81 then
              [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 18, 20, 21]
            else
              if k < 82 then
                [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 16, 17, 18, 22, 23]
              else
                [5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23]

end Gupb24
-- ===== END Gupb24/SubsetsB.lean =====

-- ===== BEGIN Gupb24/SubsetsC.lean =====
namespace Gupb24

abbrev numCertsC : Nat := 83

def subsetsC (k : Nat) : List Nat :=
  if k < 41 then
    if k < 20 then
      if k < 10 then
        if k < 5 then
          if k < 2 then
            if k < 1 then
              [3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23]
            else
              [3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23]
          else
            if k < 3 then
              [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22]
            else
              if k < 4 then
                [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 23]
              else
                [1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
        else
          if k < 7 then
            if k < 6 then
              [1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23]
            else
              [0, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23]
          else
            if k < 8 then
              [0, 1, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
            else
              if k < 9 then
                [0, 1, 2, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23]
              else
                [0, 1, 2, 6, 8, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
      else
        if k < 15 then
          if k < 12 then
            if k < 11 then
              [0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 19, 20, 22, 23]
            else
              [0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23]
          else
            if k < 13 then
              [0, 1, 2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20]
            else
              if k < 14 then
                [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20]
              else
                [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 16, 17, 21, 22, 23]
        else
          if k < 17 then
            if k < 16 then
              [0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 17, 21, 22, 23]
            else
              [4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 23]
          else
            if k < 18 then
              [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23]
            else
              if k < 19 then
                [3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 23]
              else
                [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 21, 22, 23]
    else
      if k < 30 then
        if k < 25 then
          if k < 22 then
            if k < 21 then
              [3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 18, 19, 20, 21, 22, 23]
            else
              [3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23]
          else
            if k < 23 then
              [1, 2, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              if k < 24 then
                [0, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22]
              else
                [0, 2, 3, 4, 5, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20]
        else
          if k < 27 then
            if k < 26 then
              [0, 1, 6, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              [0, 1, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23]
          else
            if k < 28 then
              [0, 1, 2, 6, 7, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23]
            else
              if k < 29 then
                [0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 17, 18, 20, 21, 22, 23]
              else
                [0, 1, 2, 6, 7, 8, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23]
      else
        if k < 35 then
          if k < 32 then
            if k < 31 then
              [0, 1, 2, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 21, 22, 23]
            else
              [0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]
          else
            if k < 33 then
              [0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20]
            else
              if k < 34 then
                [0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19]
              else
                [1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20]
        else
          if k < 38 then
            if k < 36 then
              [0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20]
            else
              if k < 37 then
                [0, 1, 2, 3, 4, 5, 7, 8, 12, 14, 15, 16, 17, 21, 22, 23]
              else
                [0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 21, 22, 23]
          else
            if k < 39 then
              [0, 1, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 22, 23]
            else
              if k < 40 then
                [0, 1, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 23]
              else
                [0, 1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22]
  else
    if k < 62 then
      if k < 51 then
        if k < 46 then
          if k < 43 then
            if k < 42 then
              [1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 19, 20, 21]
            else
              [0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 17, 18, 20, 22, 23]
          else
            if k < 44 then
              [0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 20, 21, 22]
            else
              if k < 45 then
                [0, 2, 4, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23]
              else
                [0, 1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 23]
        else
          if k < 48 then
            if k < 47 then
              [0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 16, 19, 21, 23]
            else
              [1, 2, 4, 5, 6, 7, 8, 11, 12, 14, 16, 17, 18, 19, 20, 21]
          else
            if k < 49 then
              [1, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 19, 21, 22, 23]
            else
              if k < 50 then
                [2, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23]
              else
                [1, 2, 3, 5, 7, 8, 9, 12, 14, 16, 17, 18, 19, 20, 22, 23]
      else
        if k < 56 then
          if k < 53 then
            if k < 52 then
              [1, 2, 3, 5, 6, 10, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23]
            else
              [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22]
          else
            if k < 54 then
              [1, 3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23]
            else
              if k < 55 then
                [2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23]
              else
                [1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 15, 17, 18, 19, 22, 23]
        else
          if k < 59 then
            if k < 57 then
              [1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21]
            else
              if k < 58 then
                [2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23]
              else
                [2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21, 23]
          else
            if k < 60 then
              [0, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 22]
            else
              if k < 61 then
                [0, 2, 3, 5, 7, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 23]
              else
                [0, 3, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23]
    else
      if k < 72 then
        if k < 67 then
          if k < 64 then
            if k < 63 then
              [0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21]
            else
              [0, 3, 4, 5, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 22, 23]
          else
            if k < 65 then
              [0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 17, 19, 21, 22, 23]
            else
              if k < 66 then
                [0, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 20, 21]
              else
                [0, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 19, 20, 22, 23]
        else
          if k < 69 then
            if k < 68 then
              [0, 1, 4, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23]
            else
              [0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22]
          else
            if k < 70 then
              [0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23]
            else
              if k < 71 then
                [0, 1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 22]
              else
                [0, 1, 3, 4, 6, 8, 9, 11, 12, 13, 16, 18, 19, 21, 22, 23]
      else
        if k < 77 then
          if k < 74 then
            if k < 73 then
              [0, 1, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 23]
            else
              [0, 1, 2, 5, 7, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23]
          else
            if k < 75 then
              [0, 1, 2, 5, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23]
            else
              if k < 76 then
                [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 21, 22]
              else
                [0, 1, 2, 3, 4, 7, 9, 11, 12, 13, 14, 15, 18, 19, 21, 22]
        else
          if k < 80 then
            if k < 78 then
              [0, 1, 2, 3, 4, 6, 7, 10, 12, 14, 17, 19, 20, 21, 22, 23]
            else
              if k < 79 then
                [0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17, 20, 22]
              else
                [0, 1, 2, 3, 4, 5, 8, 12, 13, 15, 17, 18, 20, 21, 22, 23]
          else
            if k < 81 then
              [0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 16, 17, 20, 21, 23]
            else
              if k < 82 then
                [0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 17, 18, 19, 22, 23]
              else
                [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23]

end Gupb24
-- ===== END Gupb24/SubsetsC.lean =====

-- ===== BEGIN Gupb24/CertA1.lean =====
namespace Gupb24

def certsA1 : List (List Nat × List Vec16) := [
  ([3, 4, 5, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [⟨12,1,0,9,4,1,9,19,20,7,0,12,11,3,12,13⟩, ⟨5,2,0,3,4,0,3,14,4,17,0,14,12,1,14,19⟩, ⟨0,21,0,6,0,20,6,5,5,10,0,10,18,11,10,7⟩, ⟨10,2,22,15,4,2,21,0,17,3,0,16,6,18,16,2⟩, ⟨7,7,22,4,21,3,21,5,16,5,0,14,0,1,14,19⟩, ⟨1,7,4,18,10,17,18,12,21,0,0,0,11,5,0,0⟩, ⟨20,4,0,0,2,5,0,0,20,4,0,0,4,10,0,0⟩, ⟨1,0,0,0,17,10,0,0,1,0,0,0,11,20,0,0⟩, ⟨1,4,0,0,11,1,0,0,1,4,0,0,22,2,0,0⟩, ⟨17,7,0,0,4,3,0,0,17,7,0,0,8,6,0,0⟩, ⟨19,12,0,12,6,2,12,10,18,2,22,15,9,2,21,16⟩, ⟨6,13,0,13,2,2,13,7,22,12,22,12,6,13,6,12⟩, ⟨14,14,0,14,10,5,14,4,4,6,4,8,13,13,8,21⟩, ⟨1,13,0,13,9,21,13,7,13,18,0,12,8,20,12,13⟩, ⟨20,8,0,8,6,21,8,22,16,14,0,11,0,11,11,10⟩, ⟨6,6,0,6,1,12,6,5,5,19,0,21,22,22,21,17⟩]),
  ([3, 4, 5, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23], [⟨3,17,0,9,13,18,9,19,11,0,0,12,6,14,12,13⟩, ⟨21,22,0,3,9,17,3,14,20,14,0,14,22,12,14,19⟩, ⟨22,13,0,6,9,17,6,5,4,2,0,10,13,5,10,7⟩, ⟨12,14,22,15,6,6,21,0,19,15,0,16,10,3,16,2⟩, ⟨2,14,22,4,15,0,21,5,11,12,0,14,11,18,14,19⟩, ⟨5,19,4,18,5,19,18,12,2,12,0,0,1,9,0,0⟩, ⟨10,13,0,0,15,8,0,0,10,13,0,0,7,16,0,0⟩, ⟨9,8,0,0,18,6,0,0,9,8,0,0,13,12,0,0⟩, ⟨1,4,0,0,11,1,0,0,1,4,0,0,22,2,0,0⟩, ⟨5,18,0,0,14,9,0,0,5,18,0,0,5,18,0,0⟩, ⟨20,2,0,12,18,19,12,10,19,15,22,15,10,13,21,16⟩, ⟨18,9,0,13,3,11,13,7,11,8,22,12,8,8,6,12⟩, ⟨13,8,0,14,9,3,14,4,3,0,4,8,11,9,8,21⟩, ⟨22,12,0,13,21,11,13,7,11,17,0,12,9,0,12,13⟩, ⟨9,0,0,8,4,5,8,22,5,6,0,11,19,2,11,10⟩, ⟨22,10,0,6,17,21,6,5,21,0,0,21,8,17,21,17⟩]),
  ([3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23], [⟨16,6,0,14,7,1,14,4,17,11,17,7,19,12,20,8⟩, ⟨9,22,0,0,19,18,0,0,21,6,0,7,12,17,7,21⟩, ⟨2,21,0,6,11,17,6,5,4,3,19,4,8,22,5,11⟩, ⟨15,7,22,20,1,12,3,8,2,15,15,8,9,21,10,22⟩, ⟨9,0,22,20,8,10,14,3,21,5,7,12,6,21,16,9⟩, ⟨15,9,4,20,15,3,20,6,9,18,5,16,12,17,9,9⟩, ⟨10,9,0,9,7,5,9,19,7,2,2,1,5,4,12,15⟩, ⟨8,16,0,12,10,19,12,10,19,11,15,16,7,14,18,0⟩, ⟨19,1,0,1,11,21,1,20,1,5,15,21,14,6,0,15⟩, ⟨17,22,0,18,3,17,18,15,17,22,12,14,6,11,11,22⟩, ⟨7,5,0,5,8,7,5,8,7,5,11,9,16,14,12,1⟩, ⟨13,17,0,10,13,21,10,16,17,11,12,3,15,4,0,12⟩, ⟨0,0,0,0,0,0,0,0,0,0,15,21,0,0,11,20⟩, ⟨0,0,0,0,0,0,0,0,0,0,8,12,0,0,11,11⟩, ⟨0,0,0,0,0,0,0,0,0,0,6,6,0,0,16,8⟩, ⟨0,0,0,0,0,0,0,0,0,0,5,3,0,0,19,16⟩]),
  ([3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23], [⟨16,6,0,14,7,1,14,4,17,11,6,6,19,12,19,1⟩, ⟨9,22,0,0,19,18,0,0,21,6,8,13,12,17,15,1⟩, ⟨2,21,0,6,11,17,6,5,4,3,18,10,8,22,3,2⟩, ⟨15,7,22,20,1,12,3,8,2,15,15,10,9,21,8,22⟩, ⟨9,0,22,20,8,10,14,3,21,5,14,4,6,21,19,3⟩, ⟨15,9,4,20,15,3,20,6,9,18,22,16,12,17,10,1⟩, ⟨10,9,0,9,7,5,9,19,7,2,13,3,5,4,12,22⟩, ⟨8,16,0,12,10,19,12,10,19,11,4,4,7,14,5,16⟩, ⟨19,1,0,1,11,21,1,20,1,5,18,8,14,6,1,19⟩, ⟨17,22,0,18,3,17,18,15,17,22,13,6,6,11,15,8⟩, ⟨7,5,0,5,8,7,5,8,7,5,10,17,16,14,8,15⟩, ⟨13,17,0,10,13,21,10,16,17,11,19,11,15,4,10,6⟩, ⟨0,0,0,0,0,0,0,0,0,0,15,11,0,0,21,20⟩, ⟨0,0,0,0,0,0,0,0,0,0,8,11,0,0,12,11⟩, ⟨0,0,0,0,0,0,0,0,0,0,6,16,0,0,6,8⟩, ⟨0,0,0,0,0,0,0,0,0,0,5,19,0,0,3,16⟩]),
  ([1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23], [⟨0,0,0,0,0,0,0,0,12,6,12,12,5,14,5,5⟩, ⟨0,0,0,0,0,0,0,0,7,18,7,13,0,5,0,10⟩, ⟨0,0,0,0,0,0,0,0,12,4,12,8,6,15,6,7⟩, ⟨0,0,0,0,0,0,0,0,17,14,17,5,9,2,9,4⟩, ⟨21,13,0,0,6,19,0,0,4,7,16,5,6,20,11,15⟩, ⟨3,16,0,11,3,3,11,13,17,22,1,17,16,17,3,7⟩, ⟨1,16,0,6,14,15,6,5,21,16,17,17,9,0,4,6⟩, ⟨12,10,22,11,19,21,17,12,2,21,10,2,17,16,5,17⟩, ⟨22,4,22,16,19,12,10,15,5,16,3,9,3,10,0,1⟩, ⟨14,3,4,9,6,4,9,16,6,3,11,0,15,20,12,6⟩, ⟨11,12,0,8,8,14,8,22,6,22,10,19,4,16,18,16⟩, ⟨11,9,0,13,11,17,13,7,7,3,14,4,14,8,21,17⟩, ⟨3,9,0,12,18,13,12,10,22,0,12,12,6,7,12,13⟩, ⟨17,1,0,19,22,10,19,12,7,11,1,5,8,4,21,12⟩, ⟨9,8,0,7,12,14,7,2,0,5,14,22,14,14,18,2⟩, ⟨18,7,0,7,8,9,7,2,21,0,16,7,22,3,11,14⟩]),
  ([1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20], [⟨7,5,0,0,5,16,0,0,16,18,0,0,9,15,0,0⟩, ⟨12,7,0,0,16,17,0,0,11,16,0,0,15,3,0,0⟩, ⟨20,15,0,0,19,20,0,0,3,8,0,0,2,13,0,0⟩, ⟨2,15,0,0,10,13,0,0,21,8,0,0,18,5,0,0⟩, ⟨20,16,0,2,8,14,2,17,8,4,0,10,13,5,10,7⟩, ⟨16,8,0,16,18,3,16,21,15,1,0,2,9,20,2,6⟩, ⟨7,20,0,13,14,18,13,7,0,8,0,10,3,17,10,7⟩, ⟨0,22,22,21,12,5,4,5,20,12,0,16,16,11,16,2⟩, ⟨13,2,22,16,14,12,10,15,3,16,0,19,6,14,19,11⟩, ⟨22,7,4,3,21,4,3,11,0,12,0,15,16,14,15,22⟩, ⟨6,13,0,12,6,18,12,10,19,7,0,13,12,19,13,16⟩, ⟨17,22,0,12,0,21,12,10,11,9,0,1,20,20,1,3⟩, ⟨14,18,0,0,13,7,0,0,7,15,0,12,21,20,12,13⟩, ⟨18,17,0,17,8,14,17,18,11,7,22,13,21,12,19,10⟩, ⟨6,14,0,3,20,2,3,14,14,20,22,11,12,1,5,9⟩, ⟨12,14,0,22,1,5,22,3,9,1,4,7,18,18,7,18⟩]),
  ([0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22, 23], [⟨0,0,0,0,0,0,0,0,6,11,6,22,10,3,10,6⟩, ⟨0,0,0,0,0,0,0,0,0,5,0,10,21,15,21,7⟩, ⟨0,0,0,0,0,0,0,0,12,13,12,3,13,22,13,21⟩, ⟨0,0,0,0,0,0,0,0,2,19,2,15,8,7,8,14⟩, ⟨21,13,0,0,6,19,0,0,14,12,3,15,14,1,19,0⟩, ⟨3,16,0,11,3,3,11,13,8,12,15,20,15,15,2,3⟩, ⟨1,16,0,6,14,15,6,5,22,11,18,7,16,2,11,10⟩, ⟨12,10,22,11,19,21,17,12,14,2,22,10,0,8,11,1⟩, ⟨22,4,22,16,19,12,10,15,2,13,0,3,14,13,11,7⟩, ⟨14,3,4,9,6,4,9,16,1,5,6,4,3,10,0,9⟩, ⟨11,12,0,8,8,14,8,22,12,4,16,6,17,22,8,5⟩, ⟨11,9,0,13,11,17,13,7,3,3,10,4,19,10,3,21⟩, ⟨3,9,0,12,18,13,12,10,10,14,0,17,14,6,20,11⟩, ⟨17,1,0,19,22,10,19,12,10,17,4,17,7,11,20,3⟩, ⟨9,8,0,7,12,14,7,2,6,5,20,22,18,11,22,19⟩, ⟨18,7,0,7,8,9,7,2,8,9,3,2,5,5,17,18⟩]),
  ([0, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20], [⟨19,12,0,0,17,8,0,0,4,11,0,0,3,19,0,0⟩, ⟨2,1,0,0,21,22,0,0,21,22,0,0,1,12,0,0⟩, ⟨8,4,0,0,22,11,0,0,15,19,0,0,12,6,0,0⟩, ⟨7,18,0,0,19,22,0,0,16,5,0,0,2,12,0,0⟩, ⟨4,1,0,2,19,14,2,17,1,19,0,10,19,5,10,7⟩, ⟨16,12,0,16,3,20,16,21,15,20,0,2,5,0,2,6⟩, ⟨9,7,0,13,3,13,13,7,21,21,0,10,20,8,10,7⟩, ⟨18,10,22,21,8,21,4,5,2,1,0,16,18,3,16,2⟩, ⟨2,3,22,16,14,13,10,15,14,15,0,19,6,2,19,11⟩, ⟨2,22,4,3,16,8,3,11,20,20,0,15,7,12,15,22⟩, ⟨10,19,0,12,2,6,12,10,15,1,0,13,14,2,13,16⟩, ⟨20,22,0,12,11,13,12,10,8,9,0,1,3,1,1,3⟩, ⟨14,0,0,0,0,11,0,0,7,10,0,12,16,18,12,13⟩, ⟨6,18,0,17,12,10,17,18,0,6,22,13,19,14,19,10⟩, ⟨19,22,0,3,7,9,3,14,1,12,22,11,7,9,5,9⟩, ⟨12,6,0,22,8,17,22,3,9,9,4,7,3,12,7,18⟩]),
  ([0, 1, 2, 6, 7, 8, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [⟨20,22,15,15,11,14,8,16,10,7,0,11,14,1,11,10⟩, ⟨22,7,11,21,10,15,10,1,19,8,0,14,0,6,14,19⟩, ⟨6,7,6,10,17,20,10,10,22,9,0,18,5,5,18,8⟩, ⟨17,16,18,1,18,9,22,2,4,3,0,1,13,13,1,3⟩, ⟨2,5,21,14,8,1,21,3,5,7,0,14,15,3,14,19⟩, ⟨1,13,13,16,0,9,12,18,8,15,0,9,19,7,9,4⟩, ⟨7,1,7,2,17,8,17,16,0,0,0,0,0,0,0,0⟩, ⟨21,13,21,3,20,8,20,16,0,0,0,0,0,0,0,0⟩, ⟨21,2,21,4,20,3,20,6,0,0,0,0,0,0,0,0⟩, ⟨0,15,0,7,9,12,9,1,0,0,0,0,0,0,0,0⟩, ⟨17,15,8,14,13,20,10,7,18,14,22,18,1,2,1,2⟩, ⟨1,17,19,13,21,19,9,17,11,6,22,9,9,7,3,3⟩, ⟨21,16,0,9,20,18,17,9,4,19,4,7,21,2,7,18⟩, ⟨0,5,2,13,6,14,19,15,14,20,0,16,10,5,16,2⟩, ⟨8,10,8,22,19,3,14,10,6,18,0,12,9,14,12,13⟩, ⟨8,5,10,17,15,3,20,9,20,2,0,0,1,3,0,0⟩]),
  ([0, 1, 2, 6, 7, 8, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23], [⟨13,10,8,14,21,5,18,21,10,7,0,11,14,1,11,10⟩, ⟨21,15,10,14,7,14,7,22,19,8,0,14,0,6,14,19⟩, ⟨22,20,22,13,20,7,13,7,22,9,0,18,5,5,18,8⟩, ⟨19,21,20,11,8,15,12,14,4,3,0,1,13,13,1,3⟩, ⟨8,22,4,2,17,15,7,8,5,7,0,14,15,3,14,19⟩, ⟨2,8,14,6,4,4,16,8,8,15,0,9,19,7,9,4⟩, ⟨4,18,4,13,21,19,21,15,0,0,0,0,0,0,0,0⟩, ⟨18,18,18,13,20,20,20,17,0,0,0,0,0,0,0,0⟩, ⟨9,9,9,18,8,8,8,16,0,0,0,0,0,0,0,0⟩, ⟨8,17,8,11,9,3,9,6,0,0,0,0,0,0,0,0⟩, ⟨1,2,15,11,10,10,7,10,18,14,22,18,1,2,1,2⟩, ⟨4,7,22,16,4,17,15,13,11,6,22,9,9,7,3,3⟩, ⟨18,16,20,9,3,17,0,7,4,19,4,7,21,2,7,18⟩, ⟨1,0,3,3,10,9,0,5,14,20,0,16,10,5,16,2⟩, ⟨11,15,11,9,7,17,2,15,6,18,0,12,9,14,12,13⟩, ⟨12,5,14,17,7,12,12,4,20,2,0,0,1,3,0,0⟩]),
  ([0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20, 21, 23], [⟨16,1,22,14,11,0,13,15,14,4,14,18,16,3,3,0⟩, ⟨15,8,7,5,14,4,12,20,12,8,8,6,2,3,4,20⟩, ⟨0,22,14,1,7,17,20,17,17,0,22,13,6,7,19,10⟩, ⟨10,1,2,18,20,20,13,2,4,9,22,6,10,19,12,12⟩, ⟨2,19,20,11,4,22,22,11,19,19,5,17,5,21,10,12⟩, ⟨5,20,7,20,4,2,6,11,13,6,4,22,4,10,21,21⟩, ⟨1,22,18,2,10,20,2,9,10,11,7,8,13,12,12,20⟩, ⟨15,17,8,3,8,20,15,13,12,10,12,10,8,2,7,10⟩, ⟨19,19,11,8,12,20,13,20,7,11,17,21,4,14,11,4⟩, ⟨21,22,13,3,11,10,5,1,20,4,17,1,12,6,14,13⟩, ⟨5,0,19,4,19,4,12,15,9,10,22,0,22,4,6,17⟩, ⟨13,22,19,9,15,3,20,21,12,9,16,13,20,1,9,20⟩, ⟨8,13,15,5,8,14,15,16,15,10,8,18,19,16,4,15⟩, ⟨1,1,22,11,14,14,9,16,22,22,1,12,16,16,7,15⟩, ⟨4,12,19,17,10,7,13,8,19,11,4,6,18,8,5,19⟩, ⟨4,2,19,22,0,16,0,15,19,21,4,1,0,15,0,4⟩]),
  ([0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 20, 22, 23], [⟨11,16,4,18,3,20,21,5,19,12,9,14,20,16,22,5⟩, ⟨3,20,19,22,5,6,21,19,1,19,19,12,18,2,11,9⟩, ⟨15,14,22,5,17,3,10,1,2,8,14,9,1,14,1,18⟩, ⟨14,0,21,7,20,4,13,10,0,10,3,17,10,4,12,8⟩, ⟨11,16,11,1,22,9,4,6,10,22,14,4,19,16,19,3⟩, ⟨1,8,11,3,17,18,16,3,17,18,0,16,9,2,16,2⟩, ⟨20,20,22,3,13,13,22,1,14,13,3,7,0,4,2,1⟩, ⟨5,9,18,7,7,14,16,16,22,18,2,6,20,5,18,20⟩, ⟨0,9,7,13,21,4,4,5,3,21,21,16,11,22,4,0⟩, ⟨1,21,10,15,17,21,22,7,17,5,20,12,9,12,17,10⟩, ⟨3,7,21,12,1,12,7,11,11,3,20,15,8,0,20,19⟩, ⟨10,18,22,11,14,15,21,15,15,13,13,11,9,18,20,0⟩, ⟨8,8,15,19,13,14,10,16,15,15,8,4,5,16,18,15⟩, ⟨1,14,22,16,1,14,22,16,22,9,1,7,11,16,12,15⟩, ⟨4,10,19,18,12,7,11,8,19,13,4,5,17,8,6,19⟩, ⟨4,0,19,0,2,16,21,15,19,0,4,0,22,15,1,4⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 15, 16, 17, 21, 22, 23], [⟨8,19,10,1,0,14,15,11,0,8,9,7,22,12,11,5⟩, ⟨16,11,0,0,21,9,0,0,3,19,22,18,3,15,9,0⟩, ⟨21,2,14,6,12,7,21,20,15,11,1,19,6,2,19,1⟩, ⟨20,20,14,6,15,5,21,20,22,12,14,5,15,22,19,17⟩, ⟨21,9,3,21,4,0,16,1,18,4,8,20,6,20,16,0⟩, ⟨22,1,7,3,6,15,22,10,21,22,14,8,12,12,7,11⟩, ⟨4,11,19,6,18,15,5,4,4,11,19,6,13,7,10,8⟩, ⟨4,21,19,1,0,8,0,19,4,21,19,1,0,16,0,15⟩, ⟨15,13,8,5,4,16,19,15,15,13,8,5,8,9,15,7⟩, ⟨22,1,1,11,7,16,16,15,22,1,1,11,14,9,9,7⟩, ⟨7,4,14,14,3,17,6,19,18,22,20,7,16,10,2,22⟩, ⟨5,14,14,19,12,16,11,4,0,10,17,20,9,22,16,15⟩, ⟨13,18,2,3,2,5,15,3,19,9,11,20,22,22,14,20⟩, ⟨22,7,20,21,9,16,3,11,6,8,15,12,16,0,0,1⟩, ⟨18,12,2,21,22,4,10,18,22,6,21,21,10,16,14,5⟩, ⟨5,12,5,19,13,5,3,19,9,6,7,7,15,18,18,6⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 9, 11, 12, 13, 14, 18, 19, 20], [⟨1,22,8,9,22,12,11,21,18,8,0,4,3,12,4,12⟩, ⟨15,15,7,6,11,22,2,1,7,4,0,20,21,5,20,14⟩, ⟨9,19,5,9,3,5,16,3,7,22,0,5,0,6,5,15⟩, ⟨3,22,3,14,18,4,9,22,12,15,0,0,19,11,0,0⟩, ⟨1,15,11,4,14,1,1,8,20,0,0,1,0,20,1,3⟩, ⟨15,9,9,7,5,19,15,10,0,5,0,9,14,15,9,4⟩, ⟨0,0,17,6,0,0,16,15,0,0,0,0,0,0,0,0⟩, ⟨0,0,18,3,0,0,19,7,0,0,0,0,0,0,0,0⟩, ⟨0,0,15,2,0,0,12,20,0,0,0,0,0,0,0,0⟩, ⟨0,0,8,11,0,0,12,11,0,0,0,0,0,0,0,0⟩, ⟨2,1,11,4,18,4,1,8,14,6,0,0,3,9,0,0⟩, ⟨9,22,15,0,12,11,21,21,4,18,0,5,9,12,5,15⟩, ⟨17,8,4,22,2,9,0,4,17,8,0,21,4,18,21,17⟩, ⟨0,15,19,5,13,13,4,7,18,11,22,8,11,16,14,18⟩, ⟨16,21,7,0,13,14,19,19,15,11,22,9,0,3,3,3⟩, ⟨21,7,12,19,14,11,22,15,16,3,4,11,13,12,11,7⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 15, 16, 17, 21, 22, 23], [⟨16,17,2,2,2,21,13,19,8,6,1,8,3,3,7,21⟩, ⟨2,0,14,17,19,14,2,9,12,8,13,12,22,2,13,18⟩, ⟨15,10,20,2,13,19,20,14,9,19,7,15,8,3,17,12⟩, ⟨12,10,22,11,19,21,17,12,14,2,22,10,0,8,11,1⟩, ⟨10,12,14,8,4,22,16,13,7,7,19,7,6,18,16,1⟩, ⟨19,5,10,1,18,21,10,7,18,3,17,6,13,1,6,5⟩, ⟨4,13,19,5,17,15,6,4,4,13,19,5,11,7,12,8⟩, ⟨4,0,19,0,22,8,1,19,4,0,19,0,21,16,2,15⟩, ⟨15,8,8,19,18,16,5,15,15,8,8,19,13,9,10,7⟩, ⟨22,14,1,16,12,16,11,15,22,14,1,16,1,9,22,7⟩, ⟨20,22,1,5,10,14,22,9,8,17,7,21,7,4,11,2⟩, ⟨14,19,5,5,2,21,21,13,9,15,8,6,12,9,13,10⟩, ⟨13,17,2,15,14,5,3,3,19,8,11,9,0,22,13,20⟩, ⟨16,12,3,7,0,5,12,5,0,13,21,21,21,1,18,12⟩, ⟨16,16,4,19,14,8,18,16,20,10,0,19,17,1,7,1⟩, ⟨21,4,12,0,19,19,20,12,2,21,14,11,4,0,6,15⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 13, 14, 18, 19, 20], [⟨1,22,10,21,22,12,7,16,18,8,0,4,3,12,4,12⟩, ⟨15,15,6,20,11,22,7,15,7,4,0,20,21,5,20,14⟩, ⟨9,19,2,1,3,5,12,22,7,22,0,5,0,6,5,15⟩, ⟨3,22,4,14,18,4,13,8,12,15,0,0,19,11,0,0⟩, ⟨1,15,3,7,14,1,12,5,20,0,0,1,0,20,1,3⟩, ⟨15,9,22,11,5,19,17,12,0,5,0,9,14,15,9,4⟩, ⟨0,0,17,16,0,0,6,15,0,0,0,0,0,0,0,0⟩, ⟨0,0,18,19,0,0,3,7,0,0,0,0,0,0,0,0⟩, ⟨0,0,15,12,0,0,2,20,0,0,0,0,0,0,0,0⟩, ⟨0,0,8,12,0,0,11,11,0,0,0,0,0,0,0,0⟩, ⟨2,1,13,11,18,4,2,3,14,6,0,0,3,9,0,0⟩, ⟨9,22,4,12,12,11,11,14,4,18,0,5,9,12,5,15⟩, ⟨17,8,0,3,2,9,3,14,17,8,0,21,4,18,21,17⟩, ⟨0,15,7,13,13,13,17,14,18,11,22,8,11,16,14,18⟩, ⟨16,21,2,17,13,14,5,20,15,11,22,9,0,3,3,3⟩, ⟨21,7,0,8,14,11,8,22,16,3,4,11,13,12,11,7⟩]),
  ([4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [⟨10,16,0,8,15,18,8,22,16,19,0,13,5,12,13,16⟩, ⟨18,18,0,3,7,1,3,14,5,5,0,6,8,11,6,18⟩, ⟨7,11,22,16,15,3,22,20,20,5,0,2,13,15,2,6⟩, ⟨14,20,22,19,21,15,13,6,21,5,0,11,5,19,11,10⟩, ⟨2,11,4,5,15,0,5,5,13,3,0,21,9,13,21,17⟩, ⟨22,17,0,21,21,13,21,6,10,8,0,5,3,13,5,15⟩, ⟨13,11,0,20,18,10,20,9,18,9,0,19,12,12,19,11⟩, ⟨20,20,0,0,12,12,0,0,20,20,0,0,1,1,0,0⟩, ⟨9,21,0,2,16,19,2,17,21,7,0,18,2,5,18,8⟩, ⟨15,6,0,21,18,5,21,6,3,20,0,5,20,20,5,15⟩, ⟨0,17,0,4,8,4,4,11,20,17,22,12,18,0,18,7⟩, ⟨17,9,0,16,14,18,16,21,5,10,22,16,8,7,10,1⟩, ⟨4,21,0,2,16,16,2,17,14,5,4,15,21,3,15,19⟩, ⟨11,13,0,20,4,1,20,9,19,15,0,6,8,14,6,18⟩, ⟨18,7,0,6,20,0,6,5,2,4,0,16,12,2,16,2⟩, ⟨5,9,0,14,20,20,14,4,6,12,0,1,9,21,1,3⟩]),
  ([3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [⟨14,19,0,14,13,20,14,4,20,2,6,3,1,21,3,16⟩, ⟨6,18,0,6,22,2,6,5,21,21,4,14,21,4,14,16⟩, ⟨15,7,22,20,1,12,3,8,2,15,8,9,9,21,9,21⟩, ⟨4,21,22,20,0,0,14,3,17,17,16,5,7,9,5,3⟩, ⟨16,14,4,20,12,5,20,6,19,11,18,12,21,1,12,11⟩, ⟨12,19,0,9,1,9,9,19,4,11,21,17,0,18,17,18⟩, ⟨6,6,0,12,16,15,12,10,22,2,8,18,12,0,18,2⟩, ⟨7,10,0,1,1,20,1,20,19,20,8,5,21,14,5,9⟩, ⟨13,2,0,18,15,9,18,15,0,4,11,3,16,6,3,18⟩, ⟨11,2,0,5,19,15,5,8,1,0,12,20,6,19,20,5⟩, ⟨8,15,0,10,5,11,10,16,13,0,11,4,16,15,4,21⟩, ⟨9,22,0,0,19,18,0,0,21,6,21,4,12,17,10,1⟩, ⟨14,1,0,0,4,5,0,0,2,17,6,12,11,6,6,1⟩, ⟨1,5,0,0,20,2,0,0,10,16,17,22,9,7,22,13⟩, ⟨22,18,0,0,3,21,0,0,13,7,0,12,14,16,12,13⟩, ⟨0,0,0,0,0,0,0,0,0,0,18,11,0,0,11,8⟩]),
  ([3, 4, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], [⟨17,5,0,17,1,21,17,18,19,1,0,0,0,0,0,0⟩, ⟨2,6,0,2,15,16,2,17,7,7,0,3,7,9,3,9⟩, ⟨15,7,22,20,1,12,3,8,2,15,0,22,9,21,22,20⟩, ⟨0,9,22,16,16,14,10,15,3,3,0,2,16,14,2,6⟩, ⟨3,21,4,7,18,16,7,22,8,0,0,16,10,0,16,2⟩, ⟨9,10,0,6,13,8,6,5,5,12,0,15,1,16,15,22⟩, ⟨9,15,0,15,4,16,15,1,21,1,0,1,11,2,1,3⟩, ⟨2,18,0,19,21,3,19,12,13,14,0,22,15,3,22,20⟩, ⟨19,20,0,1,14,11,1,20,21,2,0,4,14,10,4,12⟩, ⟨5,7,0,22,20,13,22,3,3,2,0,19,8,15,19,11⟩, ⟨4,3,0,6,21,2,6,5,22,9,0,13,2,20,13,16⟩, ⟨7,16,0,21,4,2,21,6,14,22,22,8,5,8,14,18⟩, ⟨16,7,0,2,19,21,2,17,9,1,22,12,18,15,6,12⟩, ⟨0,0,0,0,0,0,0,0,0,0,4,5,0,0,5,12⟩, ⟨11,12,0,10,3,13,10,16,22,5,0,10,21,6,10,7⟩, ⟨12,11,0,13,20,10,13,7,1,18,0,20,2,17,20,14⟩]),
  ([3, 4, 5, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨6,19,14,6,18,2,14,19,8,11,0,18,21,16,18,8⟩, ⟨6,15,5,20,0,17,13,14,16,2,0,3,14,11,3,9⟩, ⟨15,4,20,5,10,14,0,5,18,19,0,12,9,18,12,13⟩, ⟨8,0,14,9,21,11,5,5,4,6,0,4,7,14,4,12⟩, ⟨18,10,14,6,4,17,15,12,14,16,0,1,19,3,1,3⟩, ⟨1,4,21,7,7,21,19,0,15,6,0,9,10,1,9,4⟩, ⟨0,10,20,22,15,17,17,0,21,13,0,2,1,7,2,6⟩, ⟨19,0,2,16,5,9,4,0,5,21,0,14,14,13,14,19⟩, ⟨5,4,21,7,6,15,19,0,19,6,0,9,8,12,9,4⟩, ⟨7,7,0,0,18,18,0,0,7,7,0,0,13,13,0,0⟩, ⟨2,5,15,17,22,14,19,10,11,3,22,5,2,0,11,9⟩, ⟨4,7,3,14,6,0,19,7,22,3,22,10,20,13,4,6⟩, ⟨19,15,11,10,12,6,13,4,1,19,4,16,16,22,16,22⟩, ⟨2,22,7,0,15,4,4,7,11,20,0,15,11,3,15,22⟩, ⟨15,12,21,15,3,5,4,22,2,20,0,20,13,7,20,14⟩, ⟨18,13,8,1,15,19,22,5,7,18,0,8,20,16,8,1⟩]),
  ([3, 4, 5, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨22,11,15,18,11,2,16,13,10,1,0,9,11,11,9,4⟩, ⟨17,14,18,0,17,15,16,16,15,19,0,15,12,6,15,22⟩, ⟨20,18,7,1,14,22,20,16,8,21,0,4,18,4,4,12⟩, ⟨7,22,6,10,18,4,12,11,20,14,0,10,6,11,10,7⟩, ⟨14,20,12,9,3,16,11,18,8,6,0,3,11,20,3,9⟩, ⟨12,19,11,2,1,18,22,14,5,18,0,7,4,22,7,21⟩, ⟨14,13,8,14,10,9,16,6,11,6,0,3,11,12,3,9⟩, ⟨7,10,9,10,6,20,18,1,18,5,0,12,22,16,12,13⟩, ⟨17,17,14,13,5,4,5,22,6,22,0,11,0,9,11,10⟩, ⟨9,22,11,2,3,16,22,14,2,21,0,7,8,18,7,21⟩, ⟨16,9,7,7,20,4,3,21,21,13,22,9,9,18,15,21⟩, ⟨1,8,4,20,10,13,21,10,4,15,22,2,6,9,19,5⟩, ⟨4,4,8,5,3,4,7,10,14,12,4,11,13,5,11,7⟩, ⟨0,12,10,19,6,14,10,3,14,14,0,10,8,10,10,7⟩, ⟨6,17,2,0,10,15,12,12,7,4,0,6,0,9,6,18⟩, ⟨5,5,10,12,21,5,3,1,6,15,0,19,22,12,19,11⟩]),
  ([3, 4, 5, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨13,8,4,4,14,18,4,8,18,7,0,12,22,8,12,13⟩, ⟨20,15,14,20,16,2,20,10,20,17,0,14,16,7,14,19⟩, ⟨2,12,8,19,20,8,19,6,1,10,0,10,17,21,10,7⟩, ⟨12,16,7,5,1,13,11,1,13,3,0,16,5,5,16,2⟩, ⟨4,9,10,19,14,21,13,15,22,5,0,14,13,9,14,19⟩, ⟨10,3,6,4,17,19,4,18,17,4,0,0,9,6,0,0⟩, ⟨0,16,19,5,7,16,5,11,3,0,0,0,0,15,0,0⟩, ⟨20,22,7,20,17,2,20,21,9,4,0,0,1,5,0,0⟩, ⟨4,5,16,3,17,22,3,2,15,0,0,0,21,20,0,0⟩, ⟨7,6,6,4,19,17,4,18,14,7,0,0,13,2,0,0⟩, ⟨21,3,8,2,3,13,2,11,14,2,22,15,8,12,21,16⟩, ⟨17,21,21,4,20,5,4,1,0,12,22,12,12,22,6,12⟩, ⟨13,7,19,19,0,11,19,15,6,6,4,8,2,8,8,21⟩, ⟨17,10,18,2,8,17,2,15,4,18,0,12,0,8,12,13⟩, ⟨14,12,22,15,15,11,15,19,5,14,0,11,3,4,11,10⟩, ⟨22,3,18,18,0,8,18,13,19,19,0,21,14,10,21,17⟩]),
  ([1, 2, 6, 7, 8, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨4,4,3,4,21,14,4,0,22,17,0,15,18,4,15,22⟩, ⟨14,6,4,19,14,15,1,22,19,0,0,17,10,7,17,5⟩, ⟨2,1,21,11,11,2,12,22,14,10,0,12,4,14,12,13⟩, ⟨8,4,20,22,18,12,13,22,19,3,0,11,7,9,11,10⟩, ⟨15,13,6,0,1,12,5,15,4,3,0,0,18,2,0,0⟩, ⟨13,8,12,1,18,22,22,14,2,6,0,16,12,14,16,2⟩, ⟨3,14,6,4,4,9,15,16,17,5,0,21,10,4,21,17⟩, ⟨0,17,13,22,8,22,2,20,20,14,0,22,5,2,22,20⟩, ⟨8,15,12,21,18,17,2,16,15,22,0,5,21,13,5,15⟩, ⟨10,19,10,15,1,18,1,13,0,0,0,0,0,0,0,0⟩, ⟨9,16,10,5,16,2,19,18,21,0,22,19,19,0,2,5⟩, ⟨21,12,19,2,21,16,20,9,5,11,22,7,19,11,1,20⟩, ⟨22,8,4,15,3,22,11,15,21,1,4,5,8,6,5,12⟩, ⟨14,5,18,20,7,17,12,12,10,8,0,7,9,0,7,21⟩, ⟨8,13,2,7,10,10,6,5,18,8,0,16,12,6,16,2⟩, ⟨22,8,20,9,7,13,5,1,5,3,0,18,3,13,18,8⟩]),
  ([0, 2, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [⟨22,8,16,19,14,7,11,14,18,14,0,6,14,12,6,18⟩, ⟨21,17,2,17,5,2,21,18,13,4,0,15,5,7,15,22⟩, ⟨2,6,22,17,7,4,11,17,13,8,0,4,13,11,4,12⟩, ⟨16,22,5,19,6,21,19,12,15,10,0,2,15,11,2,6⟩, ⟨8,10,5,7,22,19,11,11,13,5,0,3,19,11,3,9⟩, ⟨22,7,11,21,10,15,10,1,19,8,0,14,0,6,14,19⟩, ⟨0,4,15,11,18,21,18,0,18,10,0,6,0,19,6,18⟩, ⟨4,17,1,15,6,10,6,10,1,21,0,8,0,10,8,1⟩, ⟨18,0,8,21,4,2,4,9,11,1,0,19,0,18,19,11⟩, ⟨7,12,15,21,8,22,8,17,5,13,0,17,0,4,17,5⟩, ⟨2,5,12,7,2,15,22,22,4,19,22,21,1,0,4,11⟩, ⟨20,22,17,5,15,10,3,21,18,15,22,19,9,8,13,10⟩, ⟨6,6,4,2,9,13,6,1,13,1,4,10,21,0,10,4⟩, ⟨7,2,17,4,5,1,18,8,19,10,0,10,10,9,10,7⟩, ⟨21,11,3,2,4,15,22,20,12,6,0,14,9,5,14,19⟩, ⟨5,3,20,11,22,2,4,12,8,3,0,19,1,21,19,11⟩]),
  ([0, 1, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨4,6,22,16,17,22,20,15,1,19,0,12,13,0,12,13⟩, ⟨19,9,8,17,1,5,10,13,17,3,0,4,10,16,4,12⟩, ⟨13,3,14,20,13,11,21,10,21,11,0,17,20,20,17,5⟩, ⟨0,21,19,14,16,2,19,18,20,10,0,20,9,20,20,14⟩, ⟨19,13,8,15,9,0,2,4,2,0,0,2,3,14,2,6⟩, ⟨9,10,9,17,13,7,2,3,5,1,0,2,21,21,2,6⟩, ⟨9,14,9,15,16,14,22,11,14,12,0,1,22,22,1,3⟩, ⟨5,15,5,4,15,11,4,11,5,1,0,2,21,21,2,6⟩, ⟨18,13,18,16,12,14,6,22,9,11,0,22,1,1,22,20⟩, ⟨9,20,9,21,12,19,19,22,1,14,0,5,18,18,5,15⟩, ⟨0,22,14,1,7,17,20,17,17,0,22,13,6,7,19,10⟩, ⟨11,5,6,17,2,14,16,10,18,12,22,21,20,18,15,16⟩, ⟨7,6,9,14,16,2,5,15,16,3,4,21,7,11,21,14⟩, ⟨18,5,20,12,15,5,9,1,8,5,0,9,17,12,9,4⟩, ⟨1,8,1,1,0,18,17,16,19,16,0,8,13,18,8,1⟩, ⟨19,3,21,18,5,9,13,1,4,8,0,12,12,14,12,13⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 22], [⟨9,15,0,15,4,16,15,1,10,2,19,19,11,11,17,3⟩, ⟨9,15,0,15,4,16,15,1,4,11,13,14,16,22,22,2⟩, ⟨21,12,0,12,17,22,12,10,17,13,15,15,1,21,15,13⟩, ⟨10,9,0,9,7,5,9,19,19,9,6,4,2,8,1,0⟩, ⟨0,0,0,0,0,0,0,0,2,5,2,10,9,11,9,22⟩, ⟨2,12,0,22,18,21,22,3,3,22,19,11,16,21,16,6⟩, ⟨17,1,0,19,22,10,19,12,4,9,2,22,5,17,9,3⟩, ⟨19,0,0,13,22,1,13,7,7,18,21,5,8,1,15,16⟩, ⟨14,21,22,22,2,22,5,2,20,12,7,18,22,10,19,11⟩, ⟨21,10,22,22,16,0,16,20,22,20,19,0,12,2,16,5⟩, ⟨16,14,4,20,12,5,20,6,7,16,14,14,20,15,3,2⟩, ⟨7,13,0,9,19,12,9,19,0,12,0,0,17,10,13,15⟩, ⟨3,11,0,15,10,13,15,1,2,1,1,2,17,1,11,2⟩, ⟨17,17,0,20,14,20,20,9,6,22,10,18,18,18,18,8⟩, ⟨13,2,0,20,10,8,20,9,21,13,11,10,21,9,16,10⟩, ⟨21,5,0,4,2,20,4,11,19,8,22,2,21,13,10,13⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20], [⟨7,4,4,3,1,0,3,11,15,15,0,15,3,16,15,22⟩, ⟨12,1,10,19,10,5,19,16,20,12,0,3,21,3,3,9⟩, ⟨6,13,3,8,19,21,8,14,22,7,0,17,19,13,17,5⟩, ⟨0,18,10,19,6,3,19,16,9,18,0,3,0,4,3,9⟩, ⟨8,7,0,0,18,10,0,0,15,16,0,0,14,18,0,0⟩, ⟨5,8,10,21,17,13,21,10,9,2,0,13,0,11,13,16⟩, ⟨18,15,19,13,6,10,13,10,14,21,0,10,0,12,10,7⟩, ⟨0,0,5,11,0,0,11,15,0,0,0,0,0,0,0,0⟩, ⟨1,20,8,22,8,21,5,1,11,5,0,21,0,16,21,17⟩, ⟨22,3,19,8,15,2,2,1,12,18,0,2,0,7,2,6⟩, ⟨8,6,1,7,20,15,7,7,11,13,0,11,3,13,11,10⟩, ⟨22,6,11,3,1,8,3,0,9,14,0,2,9,13,2,6⟩, ⟨5,21,18,2,21,10,2,15,0,17,0,22,4,10,22,20⟩, ⟨10,8,1,12,1,16,12,15,13,15,22,11,11,15,17,4⟩, ⟨1,20,9,4,8,21,4,10,11,5,22,16,0,16,10,1⟩, ⟨8,0,8,5,2,14,5,2,11,7,4,14,13,11,14,16⟩])
]

theorem certsA1_ok : checkCertList rowBC certsA1 = true := rfl

end Gupb24
-- ===== END Gupb24/CertA1.lean =====

-- ===== BEGIN Gupb24/CertA2.lean =====
namespace Gupb24

def certsA2 : List (List Nat × List Vec16) := [
  ([0, 1, 2, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨19,13,1,9,9,17,0,0,4,14,0,21,6,16,21,17⟩, ⟨7,8,11,18,12,9,3,2,10,7,0,6,11,17,6,18⟩, ⟨6,12,10,11,6,21,15,17,15,21,0,22,11,11,22,20⟩, ⟨21,17,8,18,14,18,14,20,15,3,0,5,13,1,5,15⟩, ⟨6,10,17,18,19,12,4,17,4,12,0,8,6,17,8,1⟩, ⟨16,1,13,3,20,20,8,19,11,14,0,20,7,7,20,14⟩, ⟨1,21,11,8,8,9,2,19,17,7,0,10,15,15,10,7⟩, ⟨12,6,9,13,22,1,10,4,11,14,0,20,7,7,20,14⟩, ⟨3,6,16,0,20,19,3,14,6,16,0,13,8,8,13,16⟩, ⟨15,9,19,9,18,17,11,16,16,12,0,4,6,6,4,12⟩, ⟨17,10,4,13,1,19,5,0,2,2,22,14,18,19,20,13⟩, ⟨7,20,7,2,21,0,6,14,8,21,22,14,5,3,8,18⟩, ⟨10,12,14,8,19,1,1,12,12,2,4,9,1,5,9,1⟩, ⟨5,2,6,15,2,17,11,14,10,17,0,15,20,15,15,22⟩, ⟨10,3,16,6,9,15,5,7,7,13,0,18,18,0,18,8⟩, ⟨15,18,22,3,1,18,3,5,17,17,0,5,20,22,5,15⟩]),
  ([0, 1, 2, 6, 8, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [⟨0,18,12,13,0,4,5,9,6,6,0,9,2,17,9,4⟩, ⟨12,5,21,20,16,10,20,9,17,19,0,13,17,14,13,16⟩, ⟨17,0,18,18,15,14,22,15,15,13,0,3,7,10,3,9⟩, ⟨6,0,6,16,20,15,10,20,11,22,0,16,11,8,16,2⟩, ⟨0,22,14,9,19,20,13,5,17,0,0,2,0,17,2,6⟩, ⟨10,2,13,1,17,5,13,15,2,12,0,1,6,15,1,3⟩, ⟨8,15,6,9,21,20,16,6,14,15,0,7,19,13,7,21⟩, ⟨7,1,12,20,10,1,11,18,11,20,0,17,10,2,17,5⟩, ⟨5,8,14,7,2,18,13,5,6,13,0,3,18,22,3,9⟩, ⟨22,1,1,0,5,0,10,11,9,8,0,16,4,10,16,2⟩, ⟨6,22,19,6,15,3,21,2,2,10,22,10,22,20,16,1⟩, ⟨18,2,2,17,20,16,15,8,19,8,22,13,10,21,7,15⟩, ⟨10,0,11,1,22,1,5,4,11,15,4,22,19,20,22,17⟩, ⟨22,14,3,6,2,2,20,2,0,5,0,9,14,15,9,4⟩, ⟨16,7,0,9,5,7,6,22,3,0,0,22,0,3,22,20⟩, ⟨15,11,3,20,20,18,13,8,3,15,0,3,19,2,3,9⟩]),
  ([0, 1, 2, 6, 7, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [⟨6,3,17,2,3,0,16,11,13,4,0,0,1,18,0,0⟩, ⟨17,5,15,21,11,2,20,21,2,2,0,15,20,17,15,22⟩, ⟨11,1,2,17,2,22,9,14,16,15,0,17,8,17,17,5⟩, ⟨8,7,16,4,0,19,11,22,1,6,0,12,3,19,12,13⟩, ⟨17,14,9,20,16,1,2,3,10,2,0,11,1,16,11,10⟩, ⟨12,11,18,17,5,15,11,7,4,19,0,16,21,15,16,2⟩, ⟨17,19,22,7,5,13,10,3,11,12,0,21,6,1,21,17⟩, ⟨21,10,21,20,9,1,9,2,0,0,0,0,0,0,0,0⟩, ⟨3,5,17,6,15,3,6,6,17,6,0,22,3,12,22,20⟩, ⟨21,4,20,5,18,6,17,12,7,16,0,5,8,9,5,15⟩, ⟨12,21,12,7,5,18,11,3,1,8,22,19,21,13,2,5⟩, ⟨11,22,11,15,15,9,8,20,22,18,22,7,15,8,1,20⟩, ⟨8,15,15,22,15,17,17,7,15,8,4,5,4,3,5,12⟩, ⟨22,15,12,20,6,5,7,20,6,5,0,7,14,21,7,21⟩, ⟨11,9,1,13,18,21,3,0,7,17,0,16,20,12,16,2⟩, ⟨10,14,13,15,14,12,20,4,13,9,0,18,16,17,18,8⟩]),
  ([0, 1, 2, 6, 7, 8, 12, 13, 14, 15, 17, 18, 19, 21, 22, 23], [⟨9,18,15,7,6,21,21,8,9,8,22,15,3,12,15,17⟩, ⟨5,5,11,17,19,7,5,20,7,20,11,16,6,0,16,11⟩, ⟨4,0,6,19,14,15,4,19,3,5,4,2,3,7,2,3⟩, ⟨19,0,18,15,21,14,5,16,0,7,19,17,15,11,17,8⟩, ⟨17,0,21,4,19,4,20,16,21,14,16,19,7,11,19,22⟩, ⟨20,22,13,11,17,22,0,13,16,7,8,0,15,11,0,17⟩, ⟨17,2,0,4,14,8,5,4,12,11,12,21,17,6,21,8⟩, ⟨11,15,7,7,0,18,6,21,15,8,15,9,4,19,9,10⟩, ⟨11,1,21,2,5,6,13,15,20,3,20,12,13,10,12,21⟩, ⟨3,8,21,16,16,4,12,18,13,10,13,17,5,18,17,1⟩, ⟨19,1,0,2,3,2,20,19,8,15,8,14,19,4,14,13⟩, ⟨19,22,8,5,16,2,16,21,14,18,18,11,3,0,17,7⟩, ⟨0,2,19,6,8,5,6,10,13,4,1,1,8,8,18,12⟩, ⟨19,14,2,8,0,4,7,10,22,12,8,7,6,9,7,15⟩, ⟨17,7,8,16,21,14,18,4,11,13,5,15,18,5,15,1⟩, ⟨13,11,10,6,11,4,12,21,10,12,13,17,6,21,17,1⟩]),
  ([0, 1, 2, 6, 7, 8, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], [⟨12,0,3,3,7,4,17,13,16,3,0,11,12,18,11,10⟩, ⟨8,0,14,9,9,1,17,10,5,2,0,14,20,20,14,19⟩, ⟨17,16,20,4,19,2,8,13,6,12,0,18,18,21,18,8⟩, ⟨3,22,9,19,14,22,19,1,8,8,0,1,4,9,1,3⟩, ⟨2,8,20,5,2,9,1,6,18,6,0,14,3,13,14,19⟩, ⟨9,9,3,14,10,11,0,18,12,20,0,9,10,3,9,4⟩, ⟨2,21,17,14,16,17,19,22,12,15,0,0,19,11,0,0⟩, ⟨17,8,13,2,6,19,19,9,6,19,0,0,21,17,0,0⟩, ⟨21,3,13,1,18,21,21,7,12,15,0,0,19,11,0,0⟩, ⟨10,19,14,6,22,9,9,1,17,4,0,0,2,6,0,0⟩, ⟨3,13,6,2,8,21,4,12,7,3,0,0,13,16,0,0⟩, ⟨6,6,17,20,11,15,12,4,11,11,22,18,11,9,1,2⟩, ⟨15,2,8,22,20,5,3,9,14,4,22,9,8,4,3,3⟩, ⟨4,14,19,16,14,3,9,10,19,9,4,7,16,10,7,18⟩, ⟨8,1,15,11,16,16,7,15,18,2,0,16,1,1,16,2⟩, ⟨15,9,8,7,17,21,6,1,5,11,0,12,17,15,12,13⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 9, 10, 11, 15, 16, 17, 21, 22, 23], [⟨11,15,0,20,16,4,20,9,8,14,10,1,8,13,22,0⟩, ⟨11,15,0,20,16,4,20,9,18,17,20,7,16,20,7,14⟩, ⟨0,0,0,0,0,0,0,0,19,13,19,3,5,1,5,2⟩, ⟨18,12,0,16,22,17,16,21,15,17,12,17,6,2,8,20⟩, ⟨2,9,0,12,5,7,12,10,18,19,10,8,8,8,21,5⟩, ⟨8,12,0,14,8,8,14,4,22,17,17,13,16,15,17,19⟩, ⟨15,1,0,14,10,22,14,4,1,19,6,15,20,22,16,20⟩, ⟨17,21,22,18,20,4,1,14,22,8,10,16,17,6,3,4⟩, ⟨8,10,22,1,7,9,18,14,3,0,11,3,14,20,12,6⟩, ⟨19,14,4,16,7,10,16,18,19,14,4,16,14,20,9,13⟩, ⟨1,13,0,17,6,2,17,18,0,7,21,1,22,17,17,4⟩, ⟨14,11,0,8,7,16,8,22,6,1,1,1,22,14,14,1⟩, ⟨15,17,0,15,2,9,15,1,21,8,9,9,22,7,14,16⟩, ⟨7,2,0,5,20,21,5,8,16,7,4,9,15,0,9,13⟩, ⟨16,5,0,3,18,4,3,14,13,8,22,15,2,5,17,3⟩, ⟨19,0,0,13,22,1,13,7,10,14,1,20,10,6,17,3⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 20], [⟨7,8,0,21,16,3,21,6,8,4,0,17,1,13,17,5⟩, ⟨21,16,0,18,16,18,18,15,5,14,0,8,3,10,8,1⟩, ⟨16,14,0,0,13,20,0,0,7,9,0,0,5,13,0,0⟩, ⟨1,3,0,10,19,17,10,16,16,6,0,7,3,11,7,21⟩, ⟨8,12,0,18,4,9,18,15,18,18,0,8,9,3,8,1⟩, ⟨10,8,0,20,14,21,20,9,21,19,0,18,21,9,18,8⟩, ⟨6,12,0,18,10,15,18,15,10,8,0,8,4,11,8,1⟩, ⟨21,9,0,22,20,7,22,3,22,11,0,14,17,9,14,19⟩, ⟨13,5,22,5,17,14,11,7,12,10,0,14,5,19,14,19⟩, ⟨3,15,22,6,7,22,0,22,19,17,0,12,20,1,12,13⟩, ⟨20,2,4,5,7,22,5,5,10,5,0,21,14,2,21,17⟩, ⟨18,2,0,18,16,17,18,15,11,16,0,19,8,13,19,11⟩, ⟨13,0,0,14,3,22,14,4,18,18,0,8,9,3,8,1⟩, ⟨0,6,0,5,11,10,5,8,4,21,22,0,16,9,6,17⟩, ⟨21,12,0,10,12,1,10,16,4,3,22,9,19,14,3,3⟩, ⟨9,6,0,18,17,4,18,15,19,10,4,18,5,13,18,5⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 20], [⟨21,3,0,3,0,5,3,14,15,12,0,3,5,21,3,9⟩, ⟨5,13,0,11,22,14,11,13,20,2,0,9,20,12,9,4⟩, ⟨2,13,0,19,13,4,19,12,0,16,0,18,20,4,18,8⟩, ⟨13,1,0,15,7,12,15,1,22,17,0,11,20,4,11,10⟩, ⟨13,22,0,17,10,6,17,18,9,7,0,5,15,7,5,15⟩, ⟨7,12,0,2,0,8,2,17,15,8,0,14,4,16,14,19⟩, ⟨9,11,0,14,20,21,14,4,9,11,0,3,17,19,3,9⟩, ⟨14,12,0,16,3,2,16,21,14,12,0,20,6,4,20,14⟩, ⟨11,16,22,19,4,18,2,11,11,16,0,19,8,13,19,11⟩, ⟨12,7,22,7,19,5,1,19,12,7,0,4,15,10,4,12⟩, ⟨0,0,4,18,0,0,18,12,0,0,0,0,0,0,0,0⟩, ⟨22,5,0,9,19,20,9,19,11,10,0,22,5,18,22,20⟩, ⟨14,0,0,4,18,15,4,11,9,19,0,22,21,20,22,20⟩, ⟨18,14,0,3,7,9,3,14,13,10,22,14,22,8,20,13⟩, ⟨12,11,0,22,22,20,22,3,11,1,22,0,18,15,17,22⟩, ⟨16,6,0,22,8,7,22,3,11,2,4,17,1,4,17,2⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 16, 17, 21, 22, 23], [⟨5,17,16,1,12,18,1,8,15,2,6,6,8,10,21,0⟩, ⟨2,5,3,22,14,11,22,18,15,20,12,13,21,2,21,17⟩, ⟨18,3,9,12,11,19,12,9,10,15,20,20,21,22,7,7⟩, ⟨15,7,16,2,13,14,2,5,22,3,2,2,3,4,12,9⟩, ⟨9,2,8,0,17,11,0,17,10,14,11,9,21,4,18,22⟩, ⟨9,13,16,6,17,21,6,16,7,1,12,20,8,22,1,14⟩, ⟨4,5,9,20,2,6,20,8,13,3,16,8,8,7,13,5⟩, ⟨9,20,1,2,22,3,2,22,0,22,17,14,17,11,8,9⟩, ⟨13,12,10,17,6,2,17,22,13,12,10,17,12,4,11,21⟩, ⟨20,3,6,9,6,7,15,7,15,22,20,8,20,4,22,15⟩, ⟨7,21,13,2,6,1,19,12,12,2,22,3,4,12,0,0⟩, ⟨17,5,14,8,7,16,8,0,15,8,4,5,8,5,1,11⟩, ⟨20,11,18,18,22,8,18,13,3,2,4,12,16,5,20,17⟩, ⟨17,10,17,3,22,14,3,7,22,14,13,12,13,15,6,21⟩, ⟨0,14,2,3,18,4,3,1,11,9,6,9,0,7,2,11⟩, ⟨4,3,12,10,2,2,10,7,21,12,19,19,9,15,16,7⟩]),
  ([0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 17, 21, 22, 23], [⟨2,10,0,17,2,1,17,18,17,22,12,6,3,9,21,14⟩, ⟨12,14,0,10,12,6,10,16,20,2,13,6,2,5,18,9⟩, ⟨12,14,0,10,12,6,10,16,20,20,13,19,4,13,20,2⟩, ⟨19,3,0,12,19,21,12,10,13,14,0,12,4,10,14,5⟩, ⟨6,7,0,5,6,3,5,8,12,6,20,13,10,2,18,15⟩, ⟨21,13,0,0,6,19,0,0,14,12,3,15,14,1,19,0⟩, ⟨16,12,0,18,16,21,18,15,22,3,8,8,4,8,16,9⟩, ⟨14,12,0,13,4,10,13,7,13,2,11,18,5,18,2,16⟩, ⟨0,19,22,1,7,15,7,19,17,5,9,14,19,18,14,22⟩, ⟨13,5,22,20,10,19,14,3,10,21,19,6,11,9,19,17⟩, ⟨18,0,4,20,10,6,20,6,0,4,18,18,12,22,22,2⟩, ⟨0,3,0,18,20,20,18,15,9,1,6,2,21,12,5,7⟩, ⟨8,11,0,20,0,4,20,9,3,7,15,0,8,21,13,8⟩, ⟨21,21,0,7,3,12,7,2,9,16,16,8,16,0,19,19⟩, ⟨14,10,0,15,17,5,15,1,22,21,12,5,12,3,15,16⟩, ⟨19,12,0,4,9,21,4,11,2,3,6,17,13,8,11,22⟩]),
  ([0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 21, 22, 23], [⟨10,7,0,17,14,5,17,18,1,4,6,2,3,0,0,12⟩, ⟨8,1,0,9,2,4,9,19,19,22,0,7,22,16,15,14⟩, ⟨12,13,0,2,3,6,2,17,17,15,0,9,8,16,9,5⟩, ⟨10,7,0,17,14,5,17,18,7,6,12,6,6,19,3,4⟩, ⟨6,18,0,1,13,3,1,20,22,1,2,3,13,19,2,13⟩, ⟨22,16,0,4,12,8,4,11,2,9,3,13,11,3,18,19⟩, ⟨8,8,0,8,10,17,8,22,17,20,15,10,0,2,20,6⟩, ⟨7,11,0,7,4,18,7,2,19,16,18,18,21,14,5,9⟩, ⟨12,10,22,11,19,21,17,12,14,2,22,10,0,8,11,1⟩, ⟨7,5,22,2,21,16,19,11,21,12,0,10,13,6,3,21⟩, ⟨7,5,4,4,10,12,4,8,16,3,6,18,1,19,7,14⟩, ⟨22,22,0,6,5,8,6,5,18,17,16,7,7,21,20,7⟩, ⟨21,16,0,7,2,22,7,2,21,19,10,7,12,7,16,4⟩, ⟨20,10,0,8,17,0,8,22,20,8,4,11,21,17,17,14⟩, ⟨17,9,0,16,14,18,16,21,2,4,20,6,17,4,14,10⟩, ⟨3,8,0,16,10,13,16,21,4,8,3,9,4,21,9,9⟩]),
  ([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 22, 23], [⟨8,14,0,13,9,2,13,7,18,22,3,13,2,1,0,12⟩, ⟨21,8,0,14,15,11,14,4,17,14,15,7,18,14,7,14⟩, ⟨9,10,0,6,13,8,6,5,13,22,22,12,17,9,9,12⟩, ⟨7,18,0,20,5,19,20,9,11,14,18,21,6,3,10,9⟩, ⟨22,4,0,7,19,17,7,2,22,12,21,2,18,18,1,6⟩, ⟨22,9,0,16,10,2,16,21,22,9,12,8,20,4,19,13⟩, ⟨12,3,0,17,16,11,17,18,18,17,11,21,4,11,6,12⟩, ⟨11,22,0,5,8,6,5,8,17,13,0,1,11,1,15,9⟩, ⟨3,0,22,5,6,13,11,7,1,3,0,21,6,22,2,12⟩, ⟨6,22,22,13,1,8,7,1,16,7,21,7,9,13,10,10⟩, ⟨10,19,4,14,13,3,14,1,3,18,4,11,5,15,3,14⟩, ⟨8,1,0,6,19,19,6,5,21,16,22,10,8,18,17,22⟩, ⟨7,2,0,18,18,16,18,15,4,18,7,15,4,3,12,2⟩, ⟨21,6,0,1,21,6,1,20,1,13,9,20,5,18,18,0⟩, ⟨15,7,0,11,13,4,11,13,16,17,13,17,6,10,20,13⟩, ⟨21,18,0,9,20,4,9,19,6,6,4,16,18,1,12,8⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 17, 21, 23], [⟨22,17,0,12,14,1,12,10,13,19,14,6,1,7,21,22⟩, ⟨22,17,0,12,14,1,12,10,7,5,8,1,6,18,3,21⟩, ⟨13,9,0,5,2,10,5,8,1,22,11,0,16,4,9,19⟩, ⟨4,1,0,21,13,19,21,6,7,10,3,10,19,1,8,16⟩, ⟨0,0,0,0,0,0,0,0,2,5,2,10,9,11,9,22⟩, ⟨18,18,0,13,2,22,13,7,12,4,4,18,9,9,5,17⟩, ⟨4,22,0,22,12,2,22,3,1,15,7,12,15,21,5,7⟩, ⟨22,4,0,7,19,17,7,2,13,6,11,2,11,16,0,8⟩, ⟨22,1,22,6,17,11,12,4,13,3,11,10,7,4,2,5⟩, ⟨17,20,22,7,20,17,1,19,14,13,17,4,8,5,13,8⟩, ⟨1,17,4,4,4,17,4,8,0,7,18,6,5,9,9,19⟩, ⟨14,7,0,18,12,11,18,15,14,7,15,16,1,22,1,4⟩, ⟨17,22,0,10,19,11,10,16,7,14,8,11,8,2,10,3⟩, ⟨4,15,0,0,4,12,0,0,3,5,15,8,5,22,14,12⟩, ⟨20,19,0,6,3,7,6,5,12,8,3,3,5,21,4,22⟩, ⟨20,19,0,6,3,7,6,5,17,12,10,3,20,8,15,8⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 18, 19, 20], [⟨10,21,0,9,11,0,9,19,22,3,0,9,12,1,9,4⟩, ⟨20,17,0,6,10,0,6,5,22,14,0,10,3,4,10,7⟩, ⟨6,4,0,9,22,9,9,19,21,16,0,11,20,2,11,10⟩, ⟨15,13,0,14,11,11,14,4,2,16,0,22,8,4,22,20⟩, ⟨22,5,0,4,19,19,4,11,14,19,0,5,21,2,5,15⟩, ⟨5,5,0,7,7,17,7,2,16,8,0,6,4,17,6,18⟩, ⟨22,18,0,6,14,9,6,5,20,21,0,2,22,14,2,6⟩, ⟨3,15,0,3,4,19,3,14,9,6,0,17,3,4,17,5⟩, ⟨18,21,22,2,1,22,8,16,8,13,0,10,18,1,10,7⟩, ⟨4,20,22,0,13,10,17,17,12,8,0,15,4,13,15,22⟩, ⟨16,11,4,11,6,17,11,10,2,9,0,14,16,6,14,19⟩, ⟨0,14,0,4,0,22,4,11,8,2,0,4,1,14,4,12⟩, ⟨10,19,0,22,8,3,22,3,19,17,0,12,20,1,12,13⟩, ⟨7,4,0,5,7,19,5,8,16,2,22,17,18,10,0,22⟩, ⟨21,0,0,0,12,15,0,0,7,21,22,22,5,2,16,19⟩, ⟨0,17,0,19,9,16,19,12,22,7,4,7,15,7,7,18⟩]),
  ([0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20], [⟨10,12,0,12,7,18,12,10,1,9,2,20,4,22,8,3⟩, ⟨1,7,0,2,10,19,2,17,20,8,8,11,2,11,9,12⟩, ⟨8,16,0,9,4,19,9,19,6,17,13,15,18,8,6,8⟩, ⟨0,14,0,22,5,7,22,3,1,13,19,6,17,15,7,17⟩, ⟨4,22,0,7,16,12,7,2,12,19,5,4,5,14,20,19⟩, ⟨15,10,0,19,16,5,19,12,19,11,22,0,11,17,6,17⟩, ⟨9,18,0,3,20,18,3,14,12,20,17,11,20,0,1,20⟩, ⟨20,8,0,1,7,0,1,20,22,22,21,13,22,18,2,4⟩, ⟨8,4,22,3,13,1,9,13,7,10,20,9,10,1,4,9⟩, ⟨16,1,22,15,0,22,9,18,1,21,19,2,21,16,3,5⟩, ⟨7,12,4,8,22,0,8,19,10,10,20,8,10,4,3,6⟩, ⟨22,0,0,22,8,10,22,3,16,3,17,22,0,22,12,7⟩, ⟨11,1,0,14,5,1,14,4,15,22,8,12,13,16,10,15⟩, ⟨11,19,0,1,4,20,1,20,9,10,4,6,6,18,5,19⟩, ⟨12,12,0,1,15,22,1,20,10,7,14,0,19,5,19,20⟩, ⟨3,17,0,2,20,21,2,17,15,9,16,12,19,12,9,13⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20], [⟨13,18,0,14,3,0,14,4,19,18,3,13,13,17,8,19⟩, ⟨13,18,0,12,18,22,12,10,21,3,19,21,10,20,20,13⟩, ⟨16,14,0,0,13,20,0,0,7,9,0,0,5,13,0,0⟩, ⟨17,22,0,22,15,9,22,3,7,5,8,4,12,14,6,20⟩, ⟨0,14,0,12,6,13,12,10,11,7,19,21,16,13,20,13⟩, ⟨2,10,0,14,16,2,14,4,14,8,19,8,5,19,7,20⟩, ⟨0,2,0,2,0,18,2,17,22,17,20,12,15,7,17,10⟩, ⟨17,10,0,19,21,9,19,12,7,17,21,9,9,14,20,2⟩, ⟨15,16,22,18,5,13,1,14,8,7,1,5,9,5,11,16⟩, ⟨10,19,22,17,11,7,11,12,5,18,15,15,11,21,13,14⟩, ⟨14,15,4,12,20,2,12,7,22,14,20,2,2,21,7,3⟩, ⟨13,14,0,4,14,5,4,11,20,15,18,22,3,1,15,15⟩, ⟨0,18,0,16,9,3,16,21,1,20,14,8,18,1,0,15⟩, ⟨17,22,0,17,2,20,17,18,10,12,2,13,17,21,2,18⟩, ⟨13,20,0,9,2,15,9,19,1,13,17,22,19,10,21,9⟩, ⟨21,3,0,4,14,21,4,11,18,15,10,10,6,21,0,10⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19], [⟨10,2,0,4,5,20,4,11,15,6,5,12,2,4,12,15⟩, ⟨20,9,0,16,22,6,16,21,13,8,13,4,0,21,4,8⟩, ⟨6,18,0,3,1,10,3,14,8,15,6,10,8,1,10,14⟩, ⟨15,3,0,15,3,7,15,1,8,20,22,3,10,8,3,4⟩, ⟨22,22,0,0,5,12,0,0,13,3,4,12,13,9,12,10⟩, ⟨5,21,0,10,6,5,10,16,11,20,20,18,10,6,18,16⟩, ⟨22,15,0,4,7,17,4,11,8,13,2,17,18,6,17,15⟩, ⟨3,1,0,9,2,18,9,19,22,7,17,18,15,5,18,1⟩, ⟨18,6,22,15,12,16,21,0,17,19,10,16,21,7,16,6⟩, ⟨4,9,22,8,18,1,2,16,14,17,15,1,20,22,1,9⟩, ⟨16,13,4,20,3,4,20,6,10,22,14,4,11,19,4,13⟩, ⟨0,8,0,0,9,15,0,0,7,9,4,11,16,21,11,7⟩, ⟨0,19,0,5,6,3,5,8,7,20,18,20,10,20,20,12⟩, ⟨10,21,0,8,5,13,8,22,4,7,14,2,15,14,2,7⟩, ⟨7,2,0,19,10,9,19,12,8,12,8,4,0,20,10,5⟩, ⟨21,15,0,10,1,21,10,16,21,15,12,16,2,19,10,20⟩]),
  ([1, 2, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 20, 21, 22], [⟨5,3,15,17,5,1,17,1,3,6,3,2,4,21,7,1⟩, ⟨19,4,12,15,4,21,5,16,20,14,10,15,11,21,16,1⟩, ⟨13,12,3,2,8,9,20,21,8,3,21,6,3,16,3,18⟩, ⟨8,11,22,7,5,14,6,4,7,3,8,9,14,6,11,12⟩, ⟨0,16,12,15,10,13,8,18,1,11,14,5,3,12,22,9⟩, ⟨22,15,18,7,7,17,20,1,8,13,15,6,18,6,1,17⟩, ⟨12,7,0,1,6,1,20,2,18,21,13,17,7,14,0,2⟩, ⟨13,12,20,7,1,9,9,22,11,15,14,2,19,14,1,19⟩, ⟨19,13,1,2,20,20,20,11,19,13,8,7,17,17,22,14⟩, ⟨14,17,6,9,7,2,3,22,2,12,19,3,1,3,20,9⟩, ⟨3,20,19,9,2,11,6,20,11,8,4,22,5,15,4,7⟩, ⟨10,15,7,21,4,19,11,19,3,14,18,12,10,1,17,3⟩, ⟨11,13,0,5,19,1,2,6,6,9,2,3,0,15,18,4⟩, ⟨22,2,3,2,8,18,8,13,20,5,22,0,10,9,2,17⟩, ⟨9,4,6,8,13,15,3,18,12,11,11,7,12,13,7,2⟩, ⟨6,6,2,5,9,18,7,4,12,20,6,8,13,2,0,10⟩]),
  ([1, 2, 4, 5, 6, 7, 10, 11, 13, 14, 16, 17, 18, 19, 21, 23], [⟨19,5,6,15,2,18,2,7,16,19,15,0,5,1,0,6⟩, ⟨11,22,13,6,7,4,20,18,13,22,8,7,5,21,7,15⟩, ⟨18,13,10,2,3,5,11,4,8,3,9,14,3,4,14,18⟩, ⟨19,14,1,13,1,12,7,8,7,0,17,18,8,2,18,1⟩, ⟨22,17,22,4,10,6,10,10,2,19,14,10,8,3,10,8⟩, ⟨11,16,19,16,4,1,17,17,2,4,18,3,5,11,3,7⟩, ⟨14,22,8,20,10,15,6,12,10,22,6,12,15,4,12,20⟩, ⟨17,20,18,3,13,4,11,2,2,17,9,10,5,5,10,6⟩, ⟨9,0,0,12,17,3,12,10,2,19,19,12,5,6,12,16⟩, ⟨11,0,8,5,21,12,3,16,14,18,16,2,19,17,2,17⟩, ⟨20,1,1,12,10,17,6,11,1,0,12,5,7,11,5,6⟩, ⟨5,16,13,20,13,4,11,22,16,4,20,9,2,9,9,12⟩, ⟨12,17,10,8,15,6,17,9,16,8,11,12,11,11,18,21⟩, ⟨17,17,6,7,0,4,17,8,18,1,9,2,18,1,19,9⟩, ⟨3,9,13,3,1,11,17,4,6,0,20,13,22,3,13,1⟩, ⟨9,2,7,0,18,7,4,7,4,0,13,9,11,10,9,0⟩]),
  ([1, 2, 3, 4, 6, 8, 9, 11, 12, 13, 14, 16, 17, 19, 22, 23], [⟨13,21,10,20,18,3,11,0,8,17,18,20,21,19,16,5⟩, ⟨22,5,3,13,22,18,8,2,15,5,8,17,9,20,9,8⟩, ⟨17,1,10,16,0,5,7,12,4,14,5,14,7,18,9,18⟩, ⟨15,0,1,15,3,8,21,7,13,20,16,2,4,8,7,20⟩, ⟨5,2,15,14,15,22,12,2,1,22,0,9,6,8,12,15⟩, ⟨17,10,19,20,5,7,19,8,11,10,8,2,3,20,14,21⟩, ⟨21,10,21,8,4,8,8,15,17,4,2,6,3,9,10,12⟩, ⟨17,16,5,16,16,2,22,1,11,4,3,16,9,11,3,0⟩, ⟨10,11,1,12,10,9,18,16,11,16,20,8,1,7,6,17⟩, ⟨18,2,9,8,8,12,16,7,15,3,4,13,10,2,0,19⟩, ⟨3,11,6,11,4,5,1,3,15,10,2,10,13,0,6,10⟩, ⟨0,11,13,14,11,17,0,13,9,2,1,21,9,20,9,1⟩, ⟨16,14,0,19,18,12,19,12,0,4,21,14,4,14,12,17⟩, ⟨13,17,9,1,22,2,9,5,9,2,6,3,4,15,1,4⟩, ⟨11,12,10,18,11,14,9,6,20,20,4,20,1,3,0,22⟩, ⟨22,22,22,17,3,22,11,12,17,19,9,11,0,9,5,10⟩]),
  ([1, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 17, 20, 21, 22, 23], [⟨11,13,15,8,9,1,6,20,7,13,0,10,13,22,9,17⟩, ⟨11,4,0,6,16,22,6,5,6,18,18,11,13,16,16,0⟩, ⟨12,17,10,1,18,18,15,11,12,10,3,5,22,21,11,0⟩, ⟨2,17,11,21,6,19,18,3,0,14,3,14,13,16,13,5⟩, ⟨13,12,3,10,3,9,5,11,20,5,8,11,21,8,17,1⟩, ⟨4,10,11,0,18,8,20,20,9,19,15,14,3,18,3,9⟩, ⟨18,11,13,2,16,5,0,8,10,9,15,15,9,21,17,20⟩, ⟨21,22,12,13,4,1,15,6,11,14,13,18,1,5,21,12⟩, ⟨22,14,0,2,3,15,2,17,13,0,8,19,13,10,10,14⟩, ⟨6,15,9,8,13,20,16,7,14,7,8,2,7,22,0,8⟩, ⟨11,8,10,3,21,10,17,5,9,21,18,0,9,0,18,21⟩, ⟨9,14,14,4,11,16,19,3,22,18,5,16,1,2,21,4⟩, ⟨20,0,19,4,6,12,3,10,9,1,8,6,22,13,16,21⟩, ⟨19,12,14,18,8,8,10,7,21,10,15,1,17,0,15,19⟩, ⟨17,8,7,7,18,11,3,21,5,11,19,15,6,22,17,11⟩, ⟨13,11,1,7,14,2,13,8,17,17,14,17,3,2,22,4⟩]),
  ([1, 2, 3, 4, 6, 8, 9, 10, 12, 15, 17, 18, 19, 20, 21, 23], [⟨8,8,1,1,20,1,1,2,21,12,0,5,3,4,5,15⟩, ⟨12,17,7,6,17,13,6,17,1,15,0,13,7,18,13,16⟩, ⟨21,13,13,3,16,9,3,10,2,10,0,7,3,18,7,21⟩, ⟨19,18,15,21,18,13,21,12,17,20,0,15,10,8,15,22⟩, ⟨4,9,13,22,9,9,22,22,6,11,0,12,0,12,12,13⟩, ⟨16,14,4,16,2,3,16,18,15,5,0,14,10,2,14,19⟩, ⟨12,11,18,22,9,18,5,5,11,14,0,18,17,8,18,8⟩, ⟨16,3,12,13,8,5,7,20,22,22,0,11,10,12,11,10⟩, ⟨20,1,14,21,17,18,21,7,7,20,0,0,2,11,0,0⟩, ⟨16,22,16,15,9,17,15,12,9,9,0,11,4,21,11,10⟩, ⟨17,2,3,21,1,10,21,21,0,5,0,0,13,8,0,0⟩, ⟨15,8,10,4,12,15,4,15,22,21,22,8,15,20,14,18⟩, ⟨11,18,13,13,12,21,13,3,22,0,22,20,9,21,14,13⟩, ⟨13,0,22,22,6,3,22,21,4,20,4,9,9,21,9,1⟩, ⟨1,15,20,8,18,13,8,7,1,5,0,10,15,0,10,7⟩, ⟨1,16,2,22,19,0,22,13,3,21,0,18,1,11,18,8⟩]),
  ([0, 2, 3, 5, 6, 7, 9, 11, 12, 15, 16, 17, 18, 19, 20, 23], [⟨7,13,3,7,14,3,2,20,10,21,0,9,6,2,9,4⟩, ⟨15,13,7,14,16,21,10,0,4,0,0,4,5,16,4,12⟩, ⟨15,6,0,0,1,7,0,0,14,7,0,20,11,21,20,14⟩, ⟨15,21,18,3,20,6,19,7,8,5,0,19,22,5,19,11⟩, ⟨15,14,3,15,5,21,10,19,22,1,0,6,5,12,6,18⟩, ⟨3,16,7,17,3,15,13,14,21,20,0,3,19,9,3,9⟩, ⟨17,15,19,2,17,7,13,21,7,16,0,15,1,19,15,22⟩, ⟨22,0,6,1,18,21,13,6,20,17,0,15,10,13,15,22⟩, ⟨12,10,7,8,8,2,4,18,10,17,0,6,1,6,6,18⟩, ⟨0,14,5,15,12,7,22,8,18,9,0,16,17,14,16,2⟩, ⟨2,18,8,6,19,15,8,7,5,6,0,22,15,19,22,20⟩, ⟨4,9,14,15,1,8,7,16,18,15,0,8,12,4,8,1⟩, ⟨8,21,5,22,1,6,6,10,16,6,22,5,4,12,11,9⟩, ⟨19,12,0,7,5,11,7,2,8,10,22,16,10,1,10,1⟩, ⟨7,9,13,11,12,19,20,22,17,15,4,3,1,9,3,6⟩, ⟨14,6,3,5,18,5,0,3,16,8,0,22,2,10,22,20⟩]),
  ([0, 2, 3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 18, 21, 22], [⟨9,12,3,21,4,13,16,1,5,21,6,19,18,11,22,16⟩, ⟨19,7,1,1,8,1,7,3,1,4,22,8,18,13,6,5⟩, ⟨20,12,14,10,11,6,2,8,11,20,18,13,1,7,16,12⟩, ⟨1,7,12,4,22,15,7,14,14,7,6,14,17,17,20,22⟩, ⟨2,22,6,20,6,5,10,22,2,17,7,11,6,14,15,4⟩, ⟨2,6,13,17,18,4,3,4,11,0,3,5,3,20,19,13⟩, ⟨7,3,19,7,8,20,18,6,4,18,19,5,15,21,3,4⟩, ⟨17,18,20,16,2,0,20,22,14,14,14,19,17,10,18,5⟩, ⟨3,4,19,5,21,1,4,7,3,9,21,4,2,21,3,18⟩, ⟨16,3,18,11,13,11,4,6,19,10,8,17,12,5,9,12⟩, ⟨14,8,5,15,16,17,22,8,6,21,18,10,0,8,4,9⟩, ⟨5,4,21,19,12,8,7,0,18,19,0,19,17,19,0,16⟩, ⟨13,2,22,11,12,18,5,7,9,17,8,1,9,7,1,20⟩, ⟨20,19,15,7,4,18,5,0,13,21,10,13,9,15,13,0⟩, ⟨1,3,5,0,20,15,7,7,7,6,0,14,8,14,20,15⟩, ⟨14,13,17,21,12,18,8,16,19,4,13,6,5,15,16,15⟩]),
  ([0, 3, 4, 5, 6, 7, 8, 10, 14, 15, 16, 18, 19, 20, 22, 23], [⟨21,1,11,13,11,10,15,2,12,3,0,14,18,2,14,19⟩, ⟨14,2,8,15,4,15,14,2,7,19,0,10,12,1,10,7⟩, ⟨4,0,21,10,19,12,12,15,4,2,0,11,22,4,11,10⟩, ⟨17,12,15,15,4,12,20,18,15,0,0,8,5,4,8,1⟩, ⟨4,0,14,11,18,1,3,1,11,1,0,16,11,16,16,2⟩, ⟨11,5,3,21,11,8,16,10,22,0,0,8,9,15,8,1⟩, ⟨19,4,15,12,19,17,16,11,14,0,0,7,0,1,7,21⟩, ⟨10,4,17,16,9,19,6,18,21,22,0,0,5,14,0,0⟩, ⟨14,20,10,11,2,21,10,1,0,18,0,12,8,14,12,13⟩, ⟨4,0,18,15,0,13,10,11,8,17,0,18,12,11,18,8⟩, ⟨21,22,9,11,2,6,1,13,1,6,0,5,13,18,5,15⟩, ⟨20,19,7,16,8,7,5,18,6,17,22,21,20,9,4,11⟩, ⟨8,9,20,18,14,4,22,18,15,10,22,13,3,22,7,15⟩, ⟨1,5,15,11,17,22,8,17,11,13,4,20,18,18,20,11⟩, ⟨20,17,18,14,22,7,6,12,20,17,0,4,21,14,4,12⟩, ⟨22,21,8,10,19,14,19,16,3,15,0,15,4,13,15,22⟩]),
  ([0, 2, 3, 4, 5, 6, 7, 10, 12, 13, 14, 17, 20, 21, 22, 23], [⟨9,8,22,7,18,20,22,7,3,17,18,10,18,5,11,14⟩, ⟨3,0,3,1,18,11,7,16,7,17,4,0,2,7,14,12⟩, ⟨21,10,13,22,19,9,3,17,12,7,2,8,13,8,19,13⟩, ⟨0,5,1,8,7,4,10,13,21,10,0,22,15,7,2,13⟩, ⟨13,2,19,18,13,1,11,21,13,10,17,3,6,9,17,9⟩, ⟨12,6,18,7,22,17,17,22,3,8,11,19,17,16,15,9⟩, ⟨1,19,19,4,1,14,3,21,19,15,2,17,10,18,12,16⟩, ⟨15,9,0,13,15,3,17,5,9,18,12,11,12,17,19,18⟩, ⟨19,18,19,17,9,9,11,17,2,9,13,20,13,7,15,6⟩, ⟨20,12,15,20,8,12,17,13,10,4,9,20,9,4,20,11⟩, ⟨17,21,0,9,1,8,20,11,5,16,11,22,12,15,4,20⟩, ⟨0,19,18,19,18,18,1,21,9,17,10,16,17,8,7,12⟩, ⟨7,16,2,1,16,15,10,13,11,10,21,3,21,15,0,15⟩, ⟨22,2,17,19,8,18,18,12,20,5,3,14,10,9,3,13⟩, ⟨8,8,10,10,12,1,10,20,16,19,10,21,2,18,3,2⟩, ⟨8,7,0,4,5,17,18,5,1,6,10,9,12,20,22,1⟩]),
  ([0, 1, 3, 5, 6, 7, 8, 9, 11, 13, 16, 18, 19, 20, 21, 22], [⟨1,8,4,10,20,10,11,17,14,9,0,22,7,2,22,20⟩, ⟨20,4,22,16,18,21,10,15,20,9,0,13,19,15,13,16⟩, ⟨1,4,9,19,8,16,4,20,1,6,0,19,8,16,19,11⟩, ⟨17,15,4,16,3,9,17,22,13,11,0,2,3,13,2,6⟩, ⟨21,11,18,12,13,2,5,3,13,18,0,16,19,15,16,2⟩, ⟨18,16,20,12,16,16,17,15,2,5,0,21,11,5,21,17⟩, ⟨20,6,21,1,5,1,12,8,8,3,0,7,4,4,7,21⟩, ⟨12,18,22,4,16,13,10,10,20,17,0,14,14,1,14,19⟩, ⟨9,5,19,22,18,3,20,21,8,10,0,0,5,15,0,0⟩, ⟨20,6,16,9,21,2,13,0,3,0,0,8,13,9,8,1⟩, ⟨9,0,14,4,10,11,19,3,15,21,0,9,5,10,9,4⟩, ⟨17,14,22,0,17,19,17,17,22,10,22,5,21,13,11,9⟩, ⟨8,1,9,10,1,11,18,1,4,17,22,19,2,6,13,10⟩, ⟨15,20,13,20,18,2,6,18,20,17,4,11,15,15,11,7⟩, ⟨7,12,16,7,21,13,11,6,1,15,0,15,3,5,15,22⟩, ⟨8,19,4,0,4,7,1,1,17,15,0,14,5,6,14,19⟩])
]

theorem certsA2_ok : checkCertList rowBC certsA2 = true := rfl

end Gupb24
-- ===== END Gupb24/CertA2.lean =====

-- ===== BEGIN Gupb24/CertA3.lean =====
namespace Gupb24

def certsA3 : List (List Nat × List Vec16) := [
  ([0, 1, 4, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 23], [⟨0,13,0,5,18,7,5,8,1,3,3,19,5,17,19,3⟩, ⟨14,0,0,12,15,8,12,10,6,18,8,12,18,3,12,7⟩, ⟨0,2,0,22,1,17,22,3,11,21,5,19,8,19,19,13⟩, ⟨2,17,0,8,9,6,8,22,0,2,17,5,17,9,5,8⟩, ⟨14,9,0,19,8,4,19,12,15,3,7,7,15,15,7,10⟩, ⟨4,6,22,16,15,12,22,20,9,16,2,0,1,11,0,10⟩, ⟨15,1,22,0,10,17,17,17,5,4,17,9,14,4,9,20⟩, ⟨13,15,4,12,6,20,12,7,6,3,0,6,5,6,6,18⟩, ⟨22,12,0,3,0,16,3,14,8,22,0,10,6,8,10,7⟩, ⟨16,20,0,7,14,5,7,2,3,4,18,11,13,12,11,8⟩, ⟨14,22,0,22,8,12,22,3,19,5,22,14,12,12,14,14⟩, ⟨17,11,0,4,2,21,4,11,8,18,16,13,14,7,13,4⟩, ⟨10,0,0,11,21,21,11,13,4,8,18,8,20,22,8,22⟩, ⟨9,15,0,15,4,16,15,1,12,16,2,15,13,19,21,8⟩, ⟨18,3,0,9,6,21,9,19,0,21,12,2,2,4,19,1⟩, ⟨3,21,0,20,17,11,20,9,0,7,19,22,12,22,22,0⟩]),
  ([0, 1, 2, 5, 7, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22], [⟨11,6,0,17,13,6,17,18,11,13,18,17,20,13,14,6⟩, ⟨16,13,0,6,16,11,6,5,17,4,0,9,3,7,4,8⟩, ⟨6,5,0,4,8,5,4,11,9,9,16,17,1,22,21,21⟩, ⟨19,13,0,7,10,2,7,2,0,17,4,17,9,17,5,1⟩, ⟨10,8,0,13,15,12,13,7,20,20,12,10,14,20,6,20⟩, ⟨3,2,22,13,19,14,19,6,20,21,5,8,2,16,5,14⟩, ⟨11,3,22,21,22,19,15,0,2,3,11,21,1,1,10,16⟩, ⟨16,21,4,21,10,22,21,3,10,14,13,16,19,10,4,18⟩, ⟨9,1,0,18,7,14,18,15,21,16,22,16,17,10,7,8⟩, ⟨11,13,0,7,4,17,7,2,22,15,2,19,12,11,3,17⟩, ⟨16,3,0,14,15,5,14,4,1,14,18,2,11,16,21,17⟩, ⟨1,2,0,9,13,3,9,19,14,12,18,14,10,0,10,7⟩, ⟨2,0,0,2,3,6,2,17,3,20,6,10,4,9,16,14⟩, ⟨7,13,0,6,15,2,6,5,7,20,0,3,1,5,12,17⟩, ⟨2,7,0,16,8,0,16,21,14,11,12,5,9,20,13,0⟩, ⟨20,11,0,0,1,13,0,0,6,1,1,1,12,3,1,18⟩]),
  ([0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 19, 20, 21, 22], [⟨12,14,14,15,6,17,15,2,6,20,0,2,9,13,2,6⟩, ⟨2,22,12,4,7,16,4,2,6,20,0,20,6,6,20,14⟩, ⟨18,15,11,16,5,6,16,7,13,9,0,21,5,19,21,17⟩, ⟨20,10,3,17,19,21,17,10,22,7,0,16,15,20,16,2⟩, ⟨20,4,1,2,2,20,2,22,7,4,0,11,2,19,11,10⟩, ⟨7,3,0,7,20,11,7,2,8,5,0,14,14,0,14,19⟩, ⟨15,18,21,7,13,9,13,19,18,4,0,15,2,7,15,22⟩, ⟨13,17,4,1,15,21,18,16,17,3,0,12,13,3,12,13⟩, ⟨21,10,9,19,2,13,19,11,13,8,0,7,4,14,7,21⟩, ⟨2,15,16,19,14,14,19,0,18,14,0,10,7,14,10,7⟩, ⟨3,9,14,2,19,7,2,18,8,11,0,11,17,18,11,10⟩, ⟨13,22,5,20,16,13,20,11,10,21,22,21,16,15,4,11⟩, ⟨19,8,17,7,15,9,7,18,7,11,22,4,0,18,21,11⟩, ⟨12,11,14,21,22,18,21,7,5,7,4,5,15,13,5,12⟩, ⟨1,15,1,4,9,16,4,16,14,0,0,3,0,14,3,9⟩, ⟨14,3,17,20,17,8,20,2,9,13,0,2,18,2,2,6⟩]),
  ([1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 17, 18, 19, 22], [⟨0,14,12,0,10,19,0,14,2,9,1,1,13,13,1,8⟩, ⟨16,10,7,18,5,15,18,4,12,8,19,18,15,21,18,11⟩, ⟨9,16,16,20,20,10,20,20,12,17,17,18,4,5,18,1⟩, ⟨14,12,21,1,9,4,1,10,13,18,15,17,1,14,17,11⟩, ⟨0,5,12,16,17,0,16,12,8,22,10,21,5,11,21,21⟩, ⟨5,3,2,16,9,21,16,8,13,16,3,11,9,18,11,2⟩, ⟨3,15,2,5,20,12,11,22,1,19,5,3,6,0,3,11⟩, ⟨14,7,6,12,3,8,6,16,22,11,9,6,19,11,6,17⟩, ⟨20,5,19,3,18,21,3,17,4,0,0,15,18,15,15,22⟩, ⟨5,1,6,4,9,9,4,18,18,4,5,21,2,8,21,19⟩, ⟨20,7,11,3,22,6,3,0,22,2,7,22,14,10,22,9⟩, ⟨15,5,5,3,17,17,3,16,12,17,17,19,22,16,19,4⟩, ⟨19,22,8,8,19,3,8,16,16,12,21,17,21,14,17,18⟩, ⟨3,9,15,6,9,14,6,11,3,13,10,5,21,17,11,18⟩, ⟨12,21,16,2,6,0,2,5,6,4,17,7,9,2,1,18⟩, ⟨8,3,6,22,5,8,22,10,18,15,5,13,20,2,13,18⟩]),
  ([0, 1, 4, 5, 6, 7, 10, 11, 12, 15, 17, 18, 19, 20, 21, 23], [⟨14,3,21,1,10,7,13,18,8,12,0,18,2,2,18,8⟩, ⟨22,10,4,14,1,13,13,8,14,13,0,2,0,6,2,6⟩, ⟨22,3,19,17,2,10,18,14,12,21,0,20,22,6,20,14⟩, ⟨21,16,20,3,13,17,21,11,18,6,0,9,6,2,9,4⟩, ⟨2,7,4,3,2,17,2,18,19,13,0,4,1,13,4,12⟩, ⟨1,7,19,20,16,9,21,5,16,0,0,7,11,14,7,21⟩, ⟨8,3,17,10,0,10,11,5,2,9,0,15,20,22,15,22⟩, ⟨11,16,2,6,22,7,18,0,5,8,0,0,19,20,0,0⟩, ⟨13,16,19,17,4,5,18,14,8,20,0,21,22,1,21,17⟩, ⟨0,5,2,19,3,8,7,14,22,3,0,17,9,15,17,5⟩, ⟨7,22,17,12,11,21,2,4,0,1,0,16,9,14,16,2⟩, ⟨19,20,14,17,21,14,2,9,22,3,22,21,10,8,4,11⟩, ⟨12,10,18,16,20,3,0,16,4,14,22,20,10,12,14,13⟩, ⟨15,9,2,1,3,21,12,22,22,8,4,9,14,4,9,1⟩, ⟨18,2,21,14,11,16,3,2,20,19,0,20,20,4,20,14⟩, ⟨17,19,11,9,17,9,12,7,12,12,0,20,11,22,20,14⟩]),
  ([0, 1, 2, 3, 5, 8, 9, 10, 13, 14, 15, 16, 18, 19, 20, 23], [⟨22,6,19,7,2,13,7,5,8,17,0,22,19,6,22,20⟩, ⟨9,21,7,11,18,7,11,2,4,0,0,0,19,13,0,0⟩, ⟨14,15,17,7,18,21,7,18,10,9,0,22,5,16,22,20⟩, ⟨6,15,22,3,4,9,3,9,0,21,0,1,22,17,1,3⟩, ⟨19,18,6,17,22,17,17,2,20,10,0,19,5,4,19,11⟩, ⟨19,7,19,10,2,12,10,19,11,2,0,3,1,17,3,9⟩, ⟨1,14,21,21,20,9,4,0,8,1,0,16,12,11,16,2⟩, ⟨19,11,18,0,1,3,17,20,13,21,0,12,22,7,12,13⟩, ⟨0,13,14,6,4,6,6,6,2,7,0,15,15,0,15,22⟩, ⟨16,22,11,4,21,6,4,20,0,2,0,22,1,6,22,20⟩, ⟨20,21,1,3,22,21,3,19,19,3,0,19,13,5,19,11⟩, ⟨19,3,21,21,3,21,21,19,9,6,0,17,3,4,17,5⟩, ⟨7,3,12,8,8,13,8,13,19,13,22,22,12,0,5,14⟩, ⟨8,0,14,3,20,19,3,15,8,4,22,11,8,21,5,9⟩, ⟨1,14,2,0,8,19,0,10,11,18,4,9,9,6,9,1⟩, ⟨9,13,15,7,7,19,7,8,4,7,0,22,15,2,22,20⟩]),
  ([0, 1, 3, 7, 8, 9, 10, 11, 12, 13, 15, 17, 20, 21, 22, 23], [⟨11,9,0,15,16,18,15,1,8,16,5,15,15,12,22,4⟩, ⟨10,4,0,19,6,18,19,12,12,17,18,17,13,15,11,13⟩, ⟨8,17,0,17,7,13,17,18,16,4,21,20,13,11,16,1⟩, ⟨1,6,0,3,12,18,3,14,10,22,0,22,5,4,20,17⟩, ⟨14,12,0,15,9,11,15,1,20,3,8,5,0,13,20,8⟩, ⟨5,21,22,0,1,13,6,22,22,20,12,5,21,18,15,3⟩, ⟨10,13,22,8,12,7,2,16,8,0,3,6,5,13,9,10⟩, ⟨8,19,4,18,12,8,18,12,15,12,11,4,21,5,10,2⟩, ⟨13,19,0,5,8,17,5,8,21,17,10,9,4,14,6,0⟩, ⟨7,12,0,13,0,9,13,7,15,5,0,13,0,1,17,22⟩, ⟨15,9,0,16,16,3,16,21,22,4,8,10,2,5,6,6⟩, ⟨21,7,0,10,5,2,10,16,12,20,19,10,2,17,9,3⟩, ⟨7,12,0,15,5,10,15,1,8,17,6,22,10,22,4,20⟩, ⟨4,5,0,5,3,0,5,8,16,4,20,3,8,17,19,11⟩, ⟨9,8,0,22,15,10,22,3,3,2,11,7,12,19,16,4⟩, ⟨2,19,0,22,13,19,22,3,13,20,6,12,11,0,17,7⟩]),
  ([0, 2, 3, 4, 6, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21, 22], [⟨21,21,15,8,17,13,6,20,7,14,0,9,16,8,9,4⟩, ⟨11,8,3,5,14,13,0,3,9,12,17,18,8,20,8,18⟩, ⟨1,5,2,6,8,21,18,17,7,12,20,21,18,20,16,22⟩, ⟨17,13,21,15,13,4,3,12,2,18,10,15,8,20,1,13⟩, ⟨9,9,8,5,6,7,7,10,2,8,17,5,14,0,18,2⟩, ⟨17,21,18,7,21,8,0,18,15,14,11,19,15,9,22,8⟩, ⟨2,2,12,12,12,18,4,18,17,6,18,8,20,13,15,17⟩, ⟨13,14,8,21,12,18,22,4,12,6,14,12,16,7,20,5⟩, ⟨17,8,21,18,16,12,6,3,4,11,16,16,17,8,12,6⟩, ⟨13,22,22,1,6,11,18,14,2,22,11,17,3,10,20,2⟩, ⟨15,18,16,1,16,3,5,1,8,6,3,22,4,14,4,15⟩, ⟨11,2,2,1,12,13,13,9,9,14,18,20,7,4,4,7⟩, ⟨20,1,9,19,9,20,4,20,12,19,20,11,2,12,17,20⟩, ⟨3,11,3,0,11,5,18,18,7,7,7,20,6,14,2,6⟩, ⟨6,15,21,21,17,18,9,17,3,5,2,9,21,13,20,16⟩, ⟨19,22,22,16,19,21,10,15,13,14,11,0,5,18,3,20⟩]),
  ([2, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21], [⟨6,2,4,1,16,18,0,1,22,6,6,18,10,12,8,14⟩, ⟨22,3,5,20,21,3,13,14,13,5,14,14,16,9,6,10⟩, ⟨1,14,2,12,14,5,0,12,14,8,0,15,5,16,15,22⟩, ⟨8,22,1,0,2,16,17,1,6,16,3,22,9,0,17,0⟩, ⟨3,13,14,13,20,15,21,21,2,1,16,21,19,9,2,10⟩, ⟨21,12,18,11,3,16,18,8,14,14,13,19,12,12,5,1⟩, ⟨20,0,16,21,2,15,5,17,5,3,8,12,2,16,14,21⟩, ⟨16,16,0,9,11,8,10,12,7,17,14,1,9,0,16,17⟩, ⟨10,17,7,11,3,17,15,20,22,19,9,10,15,18,18,16⟩, ⟨14,13,10,19,15,4,5,22,14,11,11,11,12,12,8,21⟩, ⟨17,7,1,5,19,8,22,9,16,12,15,9,9,7,7,19⟩, ⟨8,0,0,10,0,16,10,16,19,5,16,21,8,11,2,10⟩, ⟨6,8,22,6,12,6,12,4,1,19,20,0,6,18,5,20⟩, ⟨18,5,20,12,17,16,7,7,2,20,11,17,20,18,3,11⟩, ⟨15,17,4,16,20,11,15,2,3,17,19,9,3,11,7,16⟩, ⟨20,15,8,5,5,1,3,16,1,11,15,16,17,6,14,17⟩]),
  ([2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 19, 22, 23], [⟨16,8,19,10,14,21,11,12,19,7,14,5,11,18,5,16⟩, ⟨1,1,12,17,20,13,14,7,1,21,18,7,14,7,7,19⟩, ⟨11,22,14,22,1,8,7,17,4,14,5,11,22,0,11,12⟩, ⟨16,15,13,19,18,8,10,2,13,0,3,15,1,3,15,14⟩, ⟨5,5,3,7,22,9,12,5,12,19,6,18,21,6,18,15⟩, ⟨4,22,16,14,21,17,10,20,2,9,4,0,7,16,0,20⟩, ⟨18,3,0,20,1,15,8,4,2,17,2,0,2,18,0,10⟩, ⟨22,19,12,14,22,15,12,9,19,15,11,11,16,18,11,19⟩, ⟨19,7,17,14,7,8,4,21,15,6,1,7,8,22,7,3⟩, ⟨5,19,11,20,10,18,0,20,19,12,18,22,4,13,22,18⟩, ⟨19,19,21,21,6,9,10,4,9,3,7,0,2,14,0,12⟩, ⟨14,3,7,4,2,19,8,18,20,11,22,21,14,16,21,12⟩, ⟨8,14,6,3,13,5,13,20,1,3,18,17,7,16,0,2⟩, ⟨9,12,3,14,9,3,19,7,13,12,5,21,15,2,15,0⟩, ⟨18,4,8,16,11,14,14,6,14,8,4,19,15,1,19,8⟩, ⟨3,1,20,10,6,17,5,13,0,2,18,17,6,12,17,3⟩]),
  ([1, 3, 4, 5, 7, 8, 10, 12, 13, 14, 17, 18, 19, 21, 22, 23], [⟨18,17,0,17,20,1,11,14,21,1,17,18,3,8,18,1⟩, ⟨16,16,16,8,8,2,5,8,6,3,0,4,11,15,4,12⟩, ⟨6,13,2,8,7,13,4,14,17,10,19,3,8,5,3,12⟩, ⟨14,12,11,6,20,21,4,5,12,0,14,2,14,22,2,7⟩, ⟨4,0,20,2,1,7,8,6,17,15,12,17,18,17,17,19⟩, ⟨1,17,20,6,10,0,16,12,12,12,16,5,7,22,5,3⟩, ⟨0,20,7,10,2,2,2,18,1,7,13,4,7,6,4,8⟩, ⟨17,1,4,18,16,13,5,11,3,22,17,7,13,21,7,14⟩, ⟨15,17,13,17,13,21,6,22,12,10,0,9,17,13,9,4⟩, ⟨5,15,7,5,2,14,0,9,2,8,2,6,18,22,6,5⟩, ⟨21,10,7,15,12,9,14,20,15,19,11,4,6,6,4,21⟩, ⟨7,21,10,0,5,4,19,9,17,6,16,0,17,5,6,10⟩, ⟨10,3,19,22,12,4,17,18,7,19,13,19,15,2,13,11⟩, ⟨6,8,12,16,0,9,0,9,19,0,20,17,16,21,17,13⟩, ⟨16,3,9,5,2,3,14,13,21,7,17,0,19,16,0,16⟩, ⟨21,16,22,10,8,5,6,16,13,5,16,4,15,17,4,0⟩]),
  ([1, 2, 4, 5, 6, 8, 9, 11, 12, 14, 15, 16, 18, 20, 21, 23], [⟨11,1,16,7,16,0,11,6,17,21,10,7,20,7,21,8⟩, ⟨9,22,14,20,15,22,12,1,20,8,6,0,16,16,13,6⟩, ⟨1,10,8,4,12,9,6,13,5,7,8,14,15,9,16,4⟩, ⟨12,18,2,19,4,5,8,1,21,6,21,11,13,4,22,8⟩, ⟨6,3,11,13,17,11,10,4,16,18,11,20,6,17,17,2⟩, ⟨1,12,22,9,16,19,3,13,1,7,8,10,11,0,12,15⟩, ⟨14,19,8,17,21,12,8,2,6,9,14,1,13,11,16,17⟩, ⟨16,9,12,8,21,14,10,21,13,4,15,14,0,5,12,11⟩, ⟨12,17,18,15,20,21,8,17,2,7,13,14,20,16,0,9⟩, ⟨16,22,6,5,0,0,18,21,4,1,10,14,21,20,5,6⟩, ⟨20,15,10,17,13,13,8,9,14,1,18,1,8,14,17,21⟩, ⟨9,0,7,1,9,14,20,16,17,6,8,0,21,6,2,8⟩, ⟨8,16,9,11,16,2,19,21,16,13,6,14,11,1,16,20⟩, ⟨22,3,2,18,10,22,7,4,16,4,20,14,19,8,18,9⟩, ⟨1,21,14,10,2,9,2,8,5,20,15,9,14,18,7,19⟩, ⟨22,17,1,16,19,8,22,4,6,3,19,16,19,8,15,21⟩]),
  ([2, 3, 4, 5, 6, 7, 9, 12, 13, 14, 15, 16, 17, 18, 19, 21], [⟨12,18,10,0,14,9,12,6,22,3,12,7,12,15,7,12⟩, ⟨6,2,2,19,11,13,11,13,18,2,18,16,14,12,16,0⟩, ⟨1,20,9,15,3,13,13,15,3,19,2,11,19,10,11,20⟩, ⟨3,3,9,17,6,2,4,11,20,20,19,13,20,22,13,19⟩, ⟨8,17,3,19,6,18,7,2,13,21,20,12,4,0,12,21⟩, ⟨18,1,8,7,0,4,14,1,11,0,2,2,2,17,2,16⟩, ⟨10,21,22,12,0,15,19,13,1,0,20,12,19,12,12,21⟩, ⟨7,8,21,20,5,10,3,0,8,18,11,19,13,22,19,20⟩, ⟨14,10,16,1,4,22,21,19,12,13,11,11,2,17,11,19⟩, ⟨21,21,3,15,2,15,18,5,22,8,3,1,7,9,1,18⟩, ⟨12,2,5,5,17,12,4,6,12,2,4,9,11,1,9,1⟩, ⟨6,11,9,22,21,7,14,16,18,16,22,16,9,15,16,20⟩, ⟨11,10,12,4,21,3,18,12,7,16,10,15,7,21,15,3⟩, ⟨19,13,18,17,21,15,6,18,17,16,4,11,13,3,17,6⟩, ⟨16,14,13,8,10,11,18,12,2,12,18,8,1,17,2,3⟩, ⟨7,15,1,1,9,8,13,4,19,20,20,12,8,17,12,21⟩]),
  ([1, 4, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 19, 20, 22, 23], [⟨1,18,0,6,3,18,6,5,22,13,16,6,17,8,2,22⟩, ⟨14,5,0,14,21,22,14,4,2,2,17,7,13,0,20,8⟩, ⟨21,0,0,6,17,19,6,5,2,11,20,13,4,11,8,21⟩, ⟨15,16,0,17,18,14,17,18,14,18,21,3,19,16,15,20⟩, ⟨21,22,0,10,9,19,10,16,4,20,5,17,1,2,10,12⟩, ⟨14,4,22,2,2,12,8,16,10,4,22,12,22,21,18,7⟩, ⟨9,12,22,18,12,10,12,9,17,10,7,8,21,20,12,20⟩, ⟨19,22,4,3,4,20,3,11,11,14,19,6,15,10,7,17⟩, ⟨8,7,0,7,16,18,7,2,6,11,7,14,21,12,18,15⟩, ⟨2,5,0,19,12,18,19,12,17,17,14,21,0,20,6,9⟩, ⟨0,10,0,6,15,19,6,5,11,22,19,20,1,19,21,13⟩, ⟨8,18,0,11,4,6,11,13,18,22,2,18,12,20,6,20⟩, ⟨15,13,0,20,10,2,20,9,7,10,3,5,2,12,21,15⟩, ⟨21,11,0,14,10,4,14,4,13,18,8,19,21,0,18,9⟩, ⟨11,16,0,11,15,5,11,13,13,7,9,2,20,19,17,14⟩, ⟨14,22,0,5,1,1,5,8,18,2,9,22,15,14,14,5⟩]),
  ([2, 3, 4, 6, 7, 9, 10, 12, 13, 16, 17, 18, 19, 20, 22, 23], [⟨20,10,9,16,3,2,16,20,12,20,0,9,10,15,9,4⟩, ⟨15,6,11,7,9,8,7,11,16,9,0,12,5,7,12,13⟩, ⟨10,4,5,20,10,11,20,11,10,21,0,8,1,18,8,1⟩, ⟨16,9,7,8,2,6,8,11,2,2,0,14,9,17,14,19⟩, ⟨11,5,17,3,4,7,3,7,6,18,0,4,8,16,4,12⟩, ⟨4,20,19,9,14,20,15,3,15,13,0,5,20,20,5,15⟩, ⟨20,1,9,20,0,14,14,7,9,1,0,7,14,16,7,21⟩, ⟨1,22,18,15,12,13,15,22,5,14,0,22,18,15,22,20⟩, ⟨7,2,18,6,8,8,6,3,19,19,0,10,22,16,10,7⟩, ⟨14,9,20,8,12,15,8,7,10,15,0,11,12,22,11,10⟩, ⟨5,14,13,20,17,10,20,5,3,8,0,5,16,11,5,15⟩, ⟨16,10,1,16,17,1,16,3,1,4,22,17,20,6,0,22⟩, ⟨12,13,8,4,1,5,4,5,2,7,22,22,13,9,16,19⟩, ⟨1,0,5,19,3,4,19,14,18,12,4,9,15,13,9,1⟩, ⟨10,21,8,3,19,12,3,8,17,22,0,5,13,15,5,15⟩, ⟨8,19,0,0,9,21,0,0,0,10,0,21,12,22,21,17⟩]),
  ([1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16, 18, 19, 22], [⟨18,15,13,13,1,12,4,20,11,14,4,6,4,10,6,15⟩, ⟨15,3,19,15,3,18,16,20,6,5,10,13,2,18,13,20⟩, ⟨22,9,19,17,14,18,18,14,0,14,7,10,10,0,10,19⟩, ⟨6,2,10,6,1,18,15,15,5,17,4,12,6,14,12,10⟩, ⟨11,6,17,2,18,0,15,11,5,0,20,12,21,18,12,21⟩, ⟨19,5,18,4,19,11,11,6,3,6,1,9,13,13,9,9⟩, ⟨14,12,3,13,17,1,18,10,4,4,13,18,4,5,18,4⟩, ⟨19,14,9,21,9,2,1,10,16,7,15,5,9,21,5,21⟩, ⟨9,16,7,13,5,7,18,7,8,6,20,16,7,12,16,10⟩, ⟨9,3,21,19,7,3,8,10,14,7,13,10,6,16,10,3⟩, ⟨22,18,8,7,2,1,5,10,15,17,8,15,6,11,15,16⟩, ⟨22,17,16,20,19,18,16,2,0,4,7,17,18,15,17,17⟩, ⟨15,9,9,3,9,10,18,0,10,5,11,18,3,10,18,17⟩, ⟨18,9,2,1,15,12,12,22,19,19,7,2,10,3,8,17⟩, ⟨1,13,16,11,10,16,7,6,1,13,2,14,20,9,8,10⟩, ⟨22,12,12,1,22,0,21,9,3,6,12,9,10,8,9,18⟩]),
  ([0, 2, 3, 5, 6, 8, 9, 10, 11, 13, 14, 17, 19, 21, 22, 23], [⟨20,7,0,7,18,15,7,2,7,5,15,0,8,12,6,5⟩, ⟨1,20,0,0,11,2,0,0,7,21,9,14,6,8,19,21⟩, ⟨1,22,0,8,12,19,8,22,19,1,8,18,15,18,13,22⟩, ⟨21,13,0,14,15,7,14,4,3,4,7,4,9,11,15,3⟩, ⟨8,13,0,19,17,9,19,12,21,22,0,8,6,12,4,17⟩, ⟨15,20,0,6,7,20,6,5,0,13,1,10,21,6,14,19⟩, ⟨21,3,22,7,7,10,13,1,9,13,19,17,19,7,21,15⟩, ⟨0,6,22,13,21,22,7,1,22,21,1,9,0,22,7,17⟩, ⟨7,10,4,11,5,21,11,10,22,9,22,21,21,18,22,8⟩, ⟨13,22,0,21,13,11,21,6,13,5,1,14,1,8,21,19⟩, ⟨21,2,0,16,21,17,16,21,9,2,4,11,12,6,20,17⟩, ⟨17,16,0,8,13,16,8,22,6,16,18,9,10,14,1,11⟩, ⟨20,10,0,5,7,15,5,8,11,6,7,15,12,3,3,16⟩, ⟨1,18,0,18,20,10,18,15,12,14,2,11,19,9,0,18⟩, ⟨10,12,0,12,15,18,12,10,11,9,16,18,22,7,21,7⟩, ⟨12,20,0,5,18,7,5,8,13,11,9,4,7,22,21,12⟩]),
  ([0, 2, 3, 5, 6, 7, 9, 11, 12, 14, 17, 18, 19, 20, 21, 22], [⟨12,15,16,9,11,16,13,0,8,18,0,9,11,8,9,4⟩, ⟨4,15,18,10,0,17,3,9,11,6,0,6,9,10,6,18⟩, ⟨11,14,6,15,5,5,5,14,2,4,0,15,18,1,15,22⟩, ⟨22,10,12,4,20,8,7,14,3,21,0,13,6,10,13,16⟩, ⟨12,3,13,18,17,21,4,1,14,14,0,7,20,21,7,21⟩, ⟨6,9,6,8,7,4,21,12,21,15,0,6,15,6,6,18⟩, ⟨22,16,14,20,10,22,1,6,16,15,0,16,13,17,16,2⟩, ⟨0,0,10,0,11,14,13,10,16,2,0,17,0,7,17,5⟩, ⟨7,2,18,1,8,12,17,13,21,18,0,5,15,4,5,15⟩, ⟨20,1,18,5,6,20,21,1,0,2,0,7,0,14,7,21⟩, ⟨7,8,2,19,20,0,8,1,6,4,0,8,12,7,8,1⟩, ⟨10,15,1,7,18,12,13,8,20,5,22,12,3,17,18,7⟩, ⟨1,1,6,17,18,21,7,8,17,3,22,14,14,21,8,18⟩, ⟨18,5,19,0,7,18,22,22,18,14,4,15,11,15,15,19⟩, ⟨14,7,10,7,3,4,21,16,4,11,0,12,18,6,12,13⟩, ⟨19,17,1,0,15,14,6,6,16,11,0,2,13,12,2,6⟩]),
  ([0, 3, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 17, 20, 22, 23], [⟨7,6,1,17,15,14,7,1,22,18,2,19,6,12,8,13⟩, ⟨12,2,21,1,1,12,15,4,9,13,7,21,18,3,19,4⟩, ⟨12,4,18,4,3,18,22,21,11,19,21,15,10,14,0,4⟩, ⟨8,5,17,14,4,19,13,4,8,13,4,1,11,22,0,4⟩, ⟨8,22,16,3,18,7,2,9,19,17,3,15,0,13,3,3⟩, ⟨10,20,7,21,16,8,2,13,9,10,12,2,6,14,2,2⟩, ⟨6,7,11,16,16,2,2,16,4,10,8,20,3,0,20,19⟩, ⟨4,15,4,1,13,2,9,7,14,0,11,22,10,1,4,20⟩, ⟨20,11,21,5,1,5,14,4,18,14,0,13,19,6,17,22⟩, ⟨1,9,10,0,5,11,8,17,10,7,12,7,14,17,16,19⟩, ⟨4,4,4,16,6,12,19,20,8,21,12,5,1,9,9,17⟩, ⟨7,13,20,5,18,17,4,0,12,17,10,22,5,21,9,1⟩, ⟨19,3,22,18,20,14,11,13,5,1,4,19,21,0,7,7⟩, ⟨2,6,11,18,8,11,22,19,18,5,1,2,18,8,8,13⟩, ⟨11,12,8,7,12,17,0,22,14,19,14,3,10,17,16,20⟩, ⟨16,14,3,6,10,11,2,2,2,12,18,12,1,17,7,11⟩]),
  ([0, 1, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19], [⟨18,10,18,16,21,21,9,14,3,5,3,14,8,10,14,11⟩, ⟨8,18,16,5,11,1,9,12,5,11,14,8,18,10,8,2⟩, ⟨14,19,7,20,13,9,16,5,0,14,1,1,2,13,1,8⟩, ⟨10,16,17,2,22,0,12,4,14,11,16,14,20,7,14,7⟩, ⟨10,20,6,7,1,2,20,15,7,2,20,15,9,3,15,7⟩, ⟨19,3,16,17,12,3,21,22,22,0,18,2,0,21,2,4⟩, ⟨5,5,4,20,9,11,10,15,1,19,6,12,9,2,12,20⟩, ⟨15,3,11,6,12,10,2,21,10,5,0,20,10,9,20,14⟩, ⟨4,4,6,0,3,17,13,13,1,5,9,1,3,6,1,2⟩, ⟨11,19,5,19,18,17,3,19,19,20,20,10,4,13,10,15⟩, ⟨1,8,10,12,10,20,3,1,20,2,2,21,11,2,21,4⟩, ⟨9,14,1,16,20,2,22,4,16,17,10,10,6,13,10,11⟩, ⟨16,16,19,12,10,15,11,9,13,8,1,3,20,0,3,14⟩, ⟨12,9,10,2,3,9,16,8,14,3,19,10,11,5,10,10⟩, ⟨2,7,16,7,4,1,11,6,10,18,4,11,2,3,17,6⟩, ⟨10,13,8,4,9,10,6,13,2,12,12,14,11,10,8,14⟩]),
  ([0, 1, 3, 4, 8, 9, 10, 11, 13, 14, 16, 18, 20, 21, 22, 23], [⟨12,13,0,16,6,7,16,21,16,4,7,10,20,5,6,14⟩, ⟨14,10,0,18,10,1,18,15,13,2,12,8,12,19,11,13⟩, ⟨13,3,0,8,4,0,8,22,6,15,2,22,13,4,11,22⟩, ⟨19,2,0,18,16,7,18,15,11,2,6,5,4,6,18,21⟩, ⟨17,5,0,6,1,8,6,5,20,0,13,13,18,0,22,6⟩, ⟨3,13,22,2,17,5,8,16,9,16,7,16,22,21,12,9⟩, ⟨1,10,22,3,6,9,20,8,9,18,3,3,9,17,21,12⟩, ⟨0,21,4,18,1,12,18,12,16,3,3,6,12,21,1,21⟩, ⟨13,5,0,16,0,18,16,21,0,1,14,1,14,11,16,17⟩, ⟨0,16,0,13,2,10,13,7,17,12,4,22,7,11,0,1⟩, ⟨10,1,0,21,11,6,21,6,14,3,13,15,14,4,1,12⟩, ⟨21,22,0,6,2,15,6,5,13,6,12,8,4,1,0,8⟩, ⟨8,6,0,3,11,16,3,14,5,8,12,21,2,8,0,22⟩, ⟨10,22,0,20,2,17,20,9,18,13,16,2,9,21,6,22⟩, ⟨2,9,0,13,16,16,13,7,3,11,8,20,9,4,22,22⟩, ⟨20,21,0,11,12,21,11,13,18,2,1,16,4,13,22,3⟩]),
  ([0, 1, 3, 4, 6, 7, 8, 10, 12, 13, 15, 16, 18, 19, 21, 22], [⟨6,7,5,3,8,15,6,18,14,0,12,0,16,13,0,14⟩, ⟨10,9,16,7,1,12,15,3,10,9,21,7,2,1,7,11⟩, ⟨8,14,10,21,21,20,20,17,14,20,12,1,12,20,1,17⟩, ⟨4,5,20,9,0,8,13,22,6,6,13,13,8,19,13,12⟩, ⟨17,16,19,16,16,3,4,16,5,6,11,17,20,15,17,14⟩, ⟨15,21,5,0,6,5,12,10,2,17,0,0,3,8,0,0⟩, ⟨8,13,22,5,13,0,9,21,14,20,18,20,4,3,20,12⟩, ⟨9,7,21,10,20,1,3,12,7,9,18,22,2,0,22,18⟩, ⟨7,20,19,14,18,20,10,12,10,17,14,19,1,20,19,12⟩, ⟨18,22,6,11,3,11,21,19,19,7,6,9,14,5,9,11⟩, ⟨5,20,8,22,17,22,11,5,22,21,18,18,13,2,18,6⟩, ⟨3,2,16,16,22,5,8,19,14,4,6,22,2,18,22,4⟩, ⟨15,15,11,0,16,6,21,0,2,6,2,12,1,20,18,22⟩, ⟨21,9,7,0,3,22,1,5,17,14,12,7,8,15,1,16⟩, ⟨17,14,4,21,2,13,9,18,15,5,7,9,5,0,9,16⟩, ⟨18,13,0,2,16,9,21,22,10,14,3,14,1,1,14,11⟩]),
  ([0, 1, 2, 4, 5, 8, 9, 10, 12, 13, 14, 15, 17, 20, 21, 23], [⟨21,16,0,0,17,5,0,0,19,6,10,9,1,13,10,6⟩, ⟨1,9,20,21,17,13,21,14,3,7,12,12,12,10,11,19⟩, ⟨20,17,11,13,20,16,13,16,10,11,13,9,0,18,15,1⟩, ⟨17,11,13,10,8,1,10,12,17,10,2,4,15,19,17,4⟩, ⟨6,4,15,11,12,20,11,19,14,7,0,11,16,15,10,20⟩, ⟨16,18,9,18,7,16,18,14,3,12,9,13,22,10,20,12⟩, ⟨0,8,0,11,1,10,17,17,22,11,8,19,3,11,10,14⟩, ⟨17,15,19,8,3,14,2,1,6,8,13,5,10,16,22,17⟩, ⟨2,7,18,10,15,0,10,14,5,10,7,14,13,17,6,20⟩, ⟨1,4,20,20,0,9,20,17,15,2,13,5,16,11,13,15⟩, ⟨3,17,1,2,5,13,2,22,5,10,3,0,13,18,15,10⟩, ⟨17,20,11,2,20,3,2,3,0,2,19,8,11,14,21,18⟩, ⟨1,21,12,10,20,5,10,7,14,16,4,9,18,22,22,3⟩, ⟨16,5,21,6,3,17,6,18,4,6,0,11,9,5,5,7⟩, ⟨0,17,9,21,11,4,21,5,22,2,20,8,21,14,11,18⟩, ⟨2,5,18,7,4,4,7,0,5,0,20,7,8,1,22,10⟩]),
  ([0, 1, 2, 3, 5, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23], [⟨1,6,0,16,18,21,16,21,11,17,0,21,19,9,21,17⟩, ⟨3,8,0,6,15,15,6,5,1,15,0,5,15,9,5,15⟩, ⟨7,7,0,13,0,20,13,7,18,3,0,7,2,6,7,21⟩, ⟨2,10,0,20,7,0,20,9,14,2,0,2,1,20,2,6⟩, ⟨9,5,0,0,9,4,0,0,16,10,0,5,5,0,5,15⟩, ⟨20,17,22,10,16,13,16,15,21,16,0,8,8,0,8,1⟩, ⟨17,7,22,18,17,16,12,9,6,6,0,18,3,1,18,8⟩, ⟨9,20,4,11,19,6,11,10,16,1,0,21,12,19,21,17⟩, ⟨10,13,0,14,21,6,14,4,13,14,0,4,7,9,4,12⟩, ⟨15,1,0,9,17,16,9,19,12,0,0,19,0,12,19,11⟩, ⟨18,17,0,5,0,6,5,8,4,18,22,13,3,0,19,10⟩, ⟨4,19,0,18,19,19,18,15,3,20,22,20,16,18,14,13⟩, ⟨18,9,0,1,0,4,1,20,20,5,4,1,14,22,1,0⟩, ⟨21,2,0,2,8,9,2,17,6,21,0,22,22,0,22,20⟩, ⟨12,20,0,14,16,21,14,4,6,10,0,16,5,13,16,2⟩, ⟨16,7,0,21,21,8,21,6,10,3,0,22,13,19,22,20⟩]),
  ([0, 1, 2, 3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 21, 23], [⟨6,3,0,1,12,12,1,20,1,2,4,19,4,20,15,3⟩, ⟨3,8,0,16,13,16,16,21,13,10,13,3,18,12,9,1⟩, ⟨12,11,0,12,6,21,12,10,1,18,3,8,9,0,20,8⟩, ⟨5,17,0,11,10,3,11,13,18,6,16,1,18,10,9,1⟩, ⟨1,15,0,1,17,21,1,20,8,21,4,20,6,18,13,8⟩, ⟨19,14,22,2,19,18,8,16,17,15,13,17,14,13,22,13⟩, ⟨0,2,22,10,6,13,4,10,9,11,9,0,0,22,17,3⟩, ⟨2,15,4,7,2,11,7,22,12,18,19,19,19,12,9,13⟩, ⟨16,18,0,2,21,8,2,17,16,7,8,0,3,4,12,9⟩, ⟨8,9,0,6,0,18,6,5,2,19,6,7,14,22,14,8⟩, ⟨21,3,0,7,6,4,7,2,18,10,12,8,19,21,17,9⟩, ⟨8,8,0,12,6,20,12,10,22,20,18,15,7,16,18,18⟩, ⟨4,19,0,11,4,18,11,13,5,17,9,6,1,8,2,12⟩, ⟨9,22,0,18,18,4,18,15,21,6,3,12,1,1,14,22⟩, ⟨19,5,0,7,10,13,7,2,1,6,18,6,17,7,15,10⟩, ⟨21,22,0,0,16,0,0,0,15,7,10,15,4,22,3,11⟩]),
  ([0, 1, 2, 3, 4, 5, 8, 11, 13, 15, 16, 17, 18, 19, 20, 23], [⟨9,18,2,7,1,19,12,13,6,11,0,18,16,9,18,8⟩, ⟨20,7,22,21,13,13,22,1,16,13,0,1,14,18,1,3⟩, ⟨0,13,15,8,21,4,3,13,6,4,0,22,14,20,22,20⟩, ⟨15,14,13,17,15,18,16,19,0,20,0,13,10,14,13,16⟩, ⟨14,17,7,21,14,9,15,5,21,20,0,6,10,12,6,18⟩, ⟨14,20,1,16,19,17,5,18,16,2,0,9,1,22,9,4⟩, ⟨13,1,21,4,20,4,16,9,4,3,0,1,13,13,1,3⟩, ⟨5,16,11,9,5,18,16,7,6,3,0,8,13,15,8,1⟩, ⟨11,14,3,5,3,2,1,13,22,9,0,15,16,3,15,22⟩, ⟨20,8,16,15,13,9,20,15,8,3,0,15,13,17,15,22⟩, ⟨13,12,16,22,7,2,9,21,17,6,0,22,3,12,22,20⟩, ⟨3,8,16,18,12,9,16,5,13,16,0,3,8,15,3,9⟩, ⟨8,14,15,16,1,9,22,7,20,19,22,11,15,19,17,4⟩, ⟨22,15,22,22,17,13,12,3,15,14,22,19,13,12,13,10⟩, ⟨19,20,5,4,15,17,5,4,6,5,4,21,14,8,21,14⟩, ⟨14,19,4,1,1,7,14,3,16,16,0,2,8,18,2,6⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 11, 12, 13, 16, 20, 21, 22, 23], [⟨19,2,8,15,22,8,12,22,0,19,7,6,10,1,16,0⟩, ⟨13,7,13,2,0,11,7,9,7,16,21,7,5,10,6,1⟩, ⟨2,20,21,18,19,15,3,19,1,10,6,11,12,5,16,4⟩, ⟨5,21,15,21,22,17,11,16,21,15,17,22,2,5,16,13⟩, ⟨9,18,11,3,7,2,0,11,12,4,12,13,7,13,8,16⟩, ⟨8,2,8,22,17,12,7,19,11,17,21,0,0,14,20,0⟩, ⟨16,22,10,6,2,19,7,4,10,8,0,8,9,3,3,5⟩, ⟨17,7,6,20,1,18,14,16,1,8,13,22,0,4,3,14⟩, ⟨1,10,22,3,13,13,20,14,21,3,19,12,17,20,8,16⟩, ⟨1,7,9,8,18,0,14,10,8,8,18,18,11,14,11,3⟩, ⟨11,18,4,5,16,13,15,7,22,13,18,7,19,2,6,2⟩, ⟨22,21,0,3,13,9,8,18,12,13,17,3,19,21,2,21⟩, ⟨10,5,2,5,9,11,6,2,13,12,12,1,4,5,3,8⟩, ⟨5,19,6,6,11,22,9,10,0,15,15,22,7,11,11,10⟩, ⟨13,7,13,9,15,5,6,0,16,14,0,3,16,16,17,7⟩, ⟨11,15,5,10,14,18,17,0,20,13,4,20,9,8,6,7⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 9, 15, 17, 18, 19, 20, 21, 22], [⟨11,3,0,10,10,7,16,17,15,20,0,22,9,22,22,20⟩, ⟨12,21,19,0,22,12,7,8,2,13,0,21,14,4,21,17⟩, ⟨14,6,19,21,16,8,8,3,11,22,0,19,0,10,19,11⟩, ⟨11,9,12,11,10,3,4,22,21,12,0,10,6,11,10,7⟩, ⟨2,11,9,6,19,2,7,8,4,10,0,9,5,11,9,4⟩, ⟨8,18,15,7,19,1,14,13,22,5,0,17,14,14,17,5⟩, ⟨16,13,3,2,13,5,12,3,20,7,0,9,15,18,9,4⟩, ⟨11,12,9,8,19,14,2,20,4,11,0,20,17,14,20,14⟩, ⟨15,0,6,17,3,5,11,4,18,7,0,2,15,16,2,6⟩, ⟨19,20,6,17,0,13,12,5,14,16,0,18,8,16,18,8⟩, ⟨1,5,10,2,18,18,14,0,12,0,0,19,0,12,19,11⟩, ⟨20,1,19,14,12,21,6,21,6,22,22,18,5,14,1,2⟩, ⟨6,10,9,8,8,3,5,9,20,12,22,3,12,11,20,8⟩, ⟨19,21,12,16,1,16,15,8,9,13,4,16,18,12,16,22⟩, ⟨0,0,20,21,21,17,13,5,21,3,0,3,13,7,3,9⟩, ⟨16,21,20,12,18,3,0,16,0,22,0,12,11,20,12,13⟩])
]

theorem certsA3_ok : checkCertList rowBC certsA3 = true := rfl

end Gupb24
-- ===== END Gupb24/CertA3.lean =====

-- ===== BEGIN Gupb24/CertB1.lean =====
namespace Gupb24

def certsB1 : List (List Nat × List Vec16) := [
  ([3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨18,16,1,1,15,0,16,17,10,17,13,7,10,9,3,17⟩, ⟨6,6,14,14,13,19,17,8,18,16,13,15,10,13,2,1⟩, ⟨17,22,3,3,4,0,2,5,0,8,12,7,3,20,8,10⟩, ⟨0,0,0,0,0,0,0,0,3,4,3,4,6,14,6,14⟩, ⟨0,0,0,0,0,0,0,0,13,16,13,16,1,3,1,3⟩, ⟨0,0,0,0,0,0,0,0,4,19,4,19,16,3,16,3⟩, ⟨0,0,0,0,0,0,0,0,21,16,21,16,14,3,14,3⟩, ⟨10,1,11,4,20,13,7,11,15,1,1,6,12,10,10,14⟩, ⟨16,9,5,19,21,7,6,17,11,6,14,8,16,20,5,8⟩, ⟨6,2,13,8,19,15,12,10,4,3,2,1,12,6,17,10⟩, ⟨20,4,1,1,11,7,16,17,16,22,15,12,5,4,0,19⟩, ⟨17,6,19,19,15,4,5,1,12,20,3,13,11,17,4,0⟩, ⟨10,5,21,21,16,7,14,12,1,6,1,2,13,17,22,16⟩, ⟨4,12,20,20,0,16,21,18,8,18,14,0,12,7,15,8⟩, ⟨9,18,18,18,3,14,12,7,18,13,7,16,22,4,10,0⟩, ⟨13,18,2,2,7,16,9,11,8,1,12,16,12,22,2,4⟩]),
  ([3, 4, 5, 6, 8, 9, 10, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨18,16,1,1,15,0,16,17,16,5,19,18,6,9,22,17⟩, ⟨6,6,14,14,13,19,17,8,2,18,20,17,12,17,4,5⟩, ⟨17,22,3,3,4,0,2,5,14,5,3,4,6,9,11,22⟩, ⟨0,0,0,0,0,0,0,0,13,8,13,8,17,20,17,20⟩, ⟨0,0,0,0,0,0,0,0,18,5,18,5,3,20,3,20⟩, ⟨0,0,0,0,0,0,0,0,10,13,10,13,9,14,9,14⟩, ⟨0,0,0,0,0,0,0,0,6,10,6,10,3,19,3,19⟩, ⟨10,1,11,4,20,13,7,11,0,1,9,6,21,14,19,18⟩, ⟨16,9,5,19,21,7,6,17,4,3,7,5,4,10,16,21⟩, ⟨6,2,13,8,19,15,12,10,2,4,0,2,14,11,19,15⟩, ⟨20,4,1,1,11,7,16,17,22,17,21,7,2,0,20,15⟩, ⟨17,6,19,19,15,4,5,1,7,11,21,4,16,18,9,1⟩, ⟨10,5,21,21,16,7,14,12,20,7,20,3,7,21,16,20⟩, ⟨4,12,20,20,0,16,21,18,7,11,13,16,7,22,10,0⟩, ⟨9,18,18,18,3,14,12,7,20,19,9,22,21,18,9,14⟩, ⟨13,18,2,2,7,16,9,11,15,13,19,5,22,17,12,22⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 17, 21, 22, 23], [⟨15,4,9,12,5,21,16,5,0,17,16,19,6,3,2,16⟩, ⟨8,7,17,12,10,14,10,22,20,15,0,7,14,4,19,14⟩, ⟨15,16,18,11,22,18,4,15,10,5,4,15,12,0,18,8⟩, ⟨21,3,1,11,14,13,11,22,16,18,16,8,4,0,12,15⟩, ⟨11,11,22,10,13,18,13,0,10,19,19,6,16,1,10,9⟩, ⟨18,2,20,18,17,10,22,17,11,6,0,13,0,1,17,2⟩, ⟨20,21,18,22,6,18,10,9,12,8,22,12,16,6,14,0⟩, ⟨21,10,8,21,16,4,18,16,17,15,8,4,11,16,4,21⟩, ⟨15,2,17,10,17,9,11,21,17,11,20,2,10,14,1,16⟩, ⟨0,20,0,3,11,16,12,7,0,20,0,3,22,9,1,14⟩, ⟨11,19,12,4,14,20,9,3,11,19,12,4,5,17,18,6⟩, ⟨18,14,5,9,14,5,9,18,18,14,5,9,5,10,18,13⟩, ⟨6,5,17,18,16,21,7,2,6,5,17,18,9,19,14,4⟩, ⟨5,7,16,21,15,14,12,10,13,20,12,19,3,12,21,22⟩, ⟨10,9,10,10,7,4,22,9,5,21,2,12,5,18,10,9⟩, ⟨17,14,2,19,19,17,12,8,8,8,16,0,8,6,4,11⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 21, 22, 23], [⟨0,6,1,10,0,10,21,16,8,19,8,17,19,4,12,15⟩, ⟨9,21,16,21,4,15,16,21,21,6,22,16,2,6,8,12⟩, ⟨1,2,9,2,6,7,20,3,19,14,18,6,3,1,4,7⟩, ⟨12,12,10,2,10,20,15,15,7,4,2,22,19,14,20,1⟩, ⟨17,19,16,2,18,0,8,18,16,4,13,21,3,11,0,22⟩, ⟨18,13,20,7,15,5,1,22,11,17,0,2,19,14,21,12⟩, ⟨8,0,7,20,22,4,17,0,0,10,11,10,2,1,5,5⟩, ⟨21,19,8,12,6,2,5,18,17,1,8,18,14,12,1,2⟩, ⟨22,15,10,20,3,17,2,13,1,1,13,12,5,7,6,0⟩, ⟨10,22,13,1,20,3,3,20,10,22,13,1,17,6,6,17⟩, ⟨19,8,4,15,3,17,20,6,19,8,4,15,6,11,17,12⟩, ⟨1,21,22,2,22,2,1,21,1,21,22,2,21,4,2,19⟩, ⟨15,21,8,2,21,9,2,14,15,21,8,2,19,18,4,5⟩, ⟨5,14,16,14,20,15,7,9,13,4,12,12,13,14,11,20⟩, ⟨18,16,2,3,22,20,7,16,13,5,17,5,12,4,3,0⟩, ⟨8,19,11,14,22,7,9,18,22,13,2,18,14,9,21,8⟩]),
  ([1, 2, 4, 5, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨4,13,4,13,15,21,15,21,0,0,0,0,0,0,0,0⟩, ⟨20,17,20,17,6,12,6,12,0,0,0,0,0,0,0,0⟩, ⟨15,2,15,2,5,19,5,19,0,0,0,0,0,0,0,0⟩, ⟨12,17,12,17,22,12,22,12,0,0,0,0,0,0,0,0⟩, ⟨6,8,21,1,10,2,5,17,1,5,18,10,19,9,15,18⟩, ⟨3,5,10,19,6,6,14,10,19,20,21,4,5,18,6,21⟩, ⟨5,17,19,16,11,8,10,15,6,19,7,9,20,6,2,7⟩, ⟨9,5,9,8,20,11,13,9,17,3,12,22,16,21,10,12⟩, ⟨3,1,16,12,17,21,14,17,14,11,6,11,5,12,5,6⟩, ⟨20,12,10,21,12,22,20,17,0,0,0,0,0,0,0,0⟩, ⟨12,0,5,13,12,18,0,7,17,5,17,14,10,9,7,17⟩, ⟨2,7,19,16,11,14,16,19,18,12,12,21,14,20,1,7⟩, ⟨0,17,10,5,11,17,15,13,5,7,5,4,2,2,3,7⟩, ⟨15,10,8,12,21,5,2,6,21,17,1,21,14,5,20,1⟩, ⟨14,10,13,8,21,1,17,11,11,18,16,14,4,6,21,16⟩, ⟨21,7,1,4,19,5,6,17,7,16,19,8,1,9,12,19⟩]),
  ([0, 2, 3, 5, 6, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨21,12,0,0,11,7,0,0,21,12,0,0,22,14,0,0⟩, ⟨18,13,0,0,22,21,0,0,18,13,0,0,21,19,0,0⟩, ⟨1,9,0,0,14,20,0,0,1,9,0,0,5,17,0,0⟩, ⟨16,15,0,0,17,3,0,0,16,15,0,0,11,6,0,0⟩, ⟨14,0,20,20,16,9,21,18,15,19,8,7,5,3,22,8⟩, ⟨3,10,21,21,6,8,14,12,7,6,8,7,11,17,22,8⟩, ⟨6,19,4,4,10,1,18,22,16,19,10,3,12,18,16,10⟩, ⟨8,15,18,11,12,4,4,15,12,10,10,3,22,0,16,10⟩, ⟨22,14,11,2,11,13,10,4,21,21,15,16,11,5,1,15⟩, ⟨11,4,17,12,0,8,7,9,19,17,7,9,19,0,2,7⟩, ⟨20,19,12,12,16,0,8,20,14,15,21,6,12,12,18,21⟩, ⟨12,12,17,17,13,2,19,13,9,10,20,5,16,10,0,15⟩, ⟨17,12,21,21,15,13,14,12,2,2,2,10,3,10,12,4⟩, ⟨2,17,14,14,22,12,17,8,5,19,18,10,8,18,15,18⟩, ⟨22,13,3,3,15,12,2,5,19,11,19,8,20,7,12,19⟩, ⟨4,13,7,7,17,0,20,4,12,3,19,8,7,7,12,19⟩]),
  ([0, 2, 3, 4, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨14,11,14,11,18,16,18,16,0,0,0,0,0,0,0,0⟩, ⟨0,20,0,20,0,4,0,4,0,0,0,0,0,0,0,0⟩, ⟨0,4,0,4,0,3,0,3,0,0,0,0,0,0,0,0⟩, ⟨14,1,14,1,7,14,7,14,0,0,0,0,0,0,0,0⟩, ⟨10,20,2,13,2,5,20,20,1,5,18,10,19,9,15,18⟩, ⟨5,17,12,8,2,12,10,16,19,20,21,4,5,18,6,21⟩, ⟨14,12,5,11,16,8,15,15,6,19,7,9,20,6,2,7⟩, ⟨20,15,20,18,21,2,14,0,17,3,12,22,16,21,10,12⟩, ⟨15,12,5,0,16,17,13,13,14,11,6,11,5,12,5,6⟩, ⟨7,14,20,0,15,20,0,15,0,0,0,0,0,0,0,0⟩, ⟨19,5,12,18,21,17,9,6,17,5,17,14,10,9,7,17⟩, ⟨9,17,3,3,20,11,2,16,18,12,12,21,14,20,1,7⟩, ⟨5,22,15,10,1,19,5,15,5,7,5,4,2,2,3,7⟩, ⟨9,19,2,21,10,15,14,16,21,17,1,21,14,5,20,1⟩, ⟨16,12,15,10,17,11,13,21,11,18,16,14,4,6,21,16⟩, ⟨10,5,13,2,18,20,5,9,7,16,19,8,1,9,12,19⟩]),
  ([0, 1, 4, 5, 6, 7, 8, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨22,5,0,0,2,19,0,0,22,5,0,0,4,15,0,0⟩, ⟨0,9,0,0,0,16,0,0,0,9,0,0,0,9,0,0⟩, ⟨13,6,0,0,21,9,0,0,13,6,0,0,19,18,0,0⟩, ⟨0,12,0,0,0,18,0,0,0,12,0,0,0,13,0,0⟩, ⟨6,20,20,20,19,10,21,18,7,16,8,7,11,5,22,8⟩, ⟨16,17,21,21,4,6,14,12,20,13,8,7,7,13,22,8⟩, ⟨3,2,4,4,14,15,18,22,13,2,10,3,20,0,16,10⟩, ⟨21,18,18,11,10,0,4,15,2,13,10,3,18,15,16,10⟩, ⟨18,12,11,2,1,19,10,4,17,19,15,16,14,17,1,15⟩, ⟨20,4,17,12,11,21,7,9,5,17,7,9,18,3,2,7⟩, ⟨3,20,12,12,8,13,8,20,20,16,21,6,19,15,18,21⟩, ⟨15,5,17,17,9,22,19,13,12,3,20,5,8,4,0,15⟩, ⟨9,6,21,21,18,1,14,12,17,19,2,10,9,9,12,4⟩, ⟨22,6,14,14,3,6,17,8,2,8,18,10,16,6,15,18⟩, ⟨2,3,3,3,11,19,2,5,22,1,19,8,12,21,12,19⟩, ⟨19,4,7,7,20,21,20,4,4,17,19,8,13,3,12,19⟩]),
  ([0, 1, 2, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨15,8,18,18,6,22,12,7,3,12,19,8,7,15,12,19⟩, ⟨4,17,15,15,12,9,10,2,8,10,8,7,20,15,22,8⟩, ⟨15,11,12,12,21,15,8,20,0,8,0,0,22,8,0,0⟩, ⟨2,1,0,0,0,15,0,0,21,22,0,0,0,4,0,0⟩, ⟨4,12,0,0,9,4,0,0,19,11,0,0,7,21,0,0⟩, ⟨6,15,0,0,11,19,0,0,17,8,0,0,6,2,0,0⟩, ⟨19,9,0,0,14,3,0,0,4,14,0,0,16,10,0,0⟩, ⟨19,0,17,10,20,11,11,21,5,1,20,6,19,5,9,20⟩, ⟨5,5,18,9,2,5,7,8,11,11,15,16,3,16,1,15⟩, ⟨7,16,20,15,10,12,9,14,20,11,1,21,19,13,20,1⟩, ⟨22,4,10,10,22,12,22,9,7,2,14,18,2,11,4,14⟩, ⟨1,4,16,16,12,18,3,19,16,13,4,15,4,20,11,4⟩, ⟨9,0,22,22,1,4,7,6,6,15,1,21,9,6,20,1⟩, ⟨6,18,0,0,21,17,0,0,12,0,6,13,17,8,17,6⟩, ⟨17,22,16,16,4,1,3,19,15,10,10,2,6,2,7,5⟩, ⟨6,20,11,11,6,20,15,3,9,18,8,21,18,21,17,10⟩]),
  ([0, 1, 2, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨2,17,18,18,11,8,12,7,16,3,19,8,16,22,12,19⟩, ⟨13,14,15,15,13,10,10,2,22,13,8,7,8,3,22,8⟩, ⟨15,0,12,12,8,9,8,20,0,19,0,0,17,11,0,0⟩, ⟨9,5,0,0,15,19,0,0,14,18,0,0,4,2,0,0⟩, ⟨10,13,0,0,16,7,0,0,13,10,0,0,15,8,0,0⟩, ⟨14,16,0,0,6,4,0,0,9,7,0,0,20,21,0,0⟩, ⟨20,3,0,0,3,20,0,0,3,20,0,0,10,13,0,0⟩, ⟨19,21,17,10,3,12,11,21,5,3,20,6,16,16,9,20⟩, ⟨17,9,18,9,10,10,7,8,22,7,15,16,22,2,1,15⟩, ⟨4,22,20,15,10,13,9,14,0,5,1,21,19,1,20,1⟩, ⟨4,7,10,10,6,0,22,9,2,22,14,18,10,17,4,14⟩, ⟨6,8,16,16,16,17,3,19,11,9,4,15,2,9,11,4⟩, ⟨9,16,22,22,22,19,7,6,6,22,1,21,10,10,20,1⟩, ⟨17,6,0,0,14,16,0,0,1,12,6,13,9,20,17,6⟩, ⟨12,21,16,16,14,12,3,19,20,11,10,2,1,8,7,5⟩, ⟨8,22,11,11,11,1,15,3,7,16,8,21,4,19,17,10⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20], [⟨11,0,7,21,15,3,15,5,8,21,21,4,20,12,6,21⟩, ⟨18,19,2,11,8,1,14,10,2,16,0,0,1,11,0,0⟩, ⟨14,11,11,18,3,12,1,15,7,14,5,13,21,15,8,5⟩, ⟨13,0,13,9,4,4,9,17,13,3,6,11,16,18,5,6⟩, ⟨11,15,4,5,3,3,16,4,15,11,19,8,5,7,12,19⟩, ⟨4,6,12,13,18,16,6,2,19,17,21,4,14,15,6,21⟩, ⟨0,6,12,21,20,19,13,19,13,7,4,15,22,12,11,4⟩, ⟨6,21,10,22,19,22,21,0,4,12,0,0,16,2,0,0⟩, ⟨14,22,15,21,8,8,21,9,16,8,14,18,15,12,4,14⟩, ⟨0,0,21,9,0,0,16,18,0,0,0,0,0,0,0,0⟩, ⟨0,0,22,15,0,0,22,15,0,0,0,0,0,0,0,0⟩, ⟨0,0,19,5,0,0,10,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,13,7,0,0,13,7,0,0,0,0,0,0,0,0⟩, ⟨4,0,11,5,12,1,4,19,3,7,10,5,13,4,5,10⟩, ⟨12,3,3,22,0,1,10,8,4,13,21,3,4,18,20,16⟩, ⟨14,0,13,14,19,15,22,19,22,13,15,7,11,14,19,17⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20], [⟨11,0,11,20,15,3,9,1,8,21,21,4,20,12,6,21⟩, ⟨18,19,2,9,8,1,12,12,2,16,0,0,1,11,0,0⟩, ⟨14,11,18,8,3,12,11,22,7,14,5,13,21,15,8,5⟩, ⟨13,0,2,6,4,4,14,5,13,3,6,11,16,18,5,6⟩, ⟨11,15,18,16,3,3,21,10,15,11,19,8,5,7,12,19⟩, ⟨4,6,17,2,18,16,6,1,19,17,21,4,14,15,6,21⟩, ⟨0,6,4,2,20,19,4,2,13,7,4,15,22,12,11,4⟩, ⟨6,21,8,17,19,22,7,19,4,12,0,0,16,2,0,0⟩, ⟨14,22,20,14,8,8,2,4,16,8,14,18,15,12,4,14⟩, ⟨0,0,16,3,0,0,22,13,0,0,0,0,0,0,0,0⟩, ⟨0,0,20,6,0,0,4,15,0,0,0,0,0,0,0,0⟩, ⟨0,0,18,21,0,0,10,14,0,0,0,0,0,0,0,0⟩, ⟨0,0,7,9,0,0,11,1,0,0,0,0,0,0,0,0⟩, ⟨4,0,17,21,12,1,1,7,3,7,10,5,13,4,5,10⟩, ⟨12,3,4,10,0,1,14,13,4,13,21,3,4,18,20,16⟩, ⟨14,0,12,19,19,15,11,21,22,13,15,7,11,14,19,17⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 15, 16, 17, 19, 20, 22, 23], [⟨6,22,19,19,10,5,9,17,16,2,18,17,6,8,11,18⟩, ⟨22,10,15,1,22,13,19,3,2,6,8,5,18,1,10,8⟩, ⟨11,3,0,4,7,0,17,6,6,18,11,3,18,2,2,11⟩, ⟨5,19,1,19,21,3,13,9,16,2,1,19,12,12,8,1⟩, ⟨18,22,14,14,20,0,9,21,21,17,4,22,17,7,7,4⟩, ⟨13,9,16,5,9,16,2,19,2,6,18,16,5,0,5,18⟩, ⟨4,12,4,14,15,15,15,4,18,10,4,6,21,5,3,4⟩, ⟨21,1,3,8,17,17,4,17,17,14,4,19,1,11,12,4⟩, ⟨18,12,13,14,21,19,9,0,14,20,2,9,9,16,3,2⟩, ⟨15,16,14,15,5,18,6,2,12,11,8,11,10,10,0,8⟩, ⟨6,15,22,7,10,1,3,8,11,2,21,1,5,17,11,21⟩, ⟨3,4,18,1,4,22,0,2,11,10,4,18,13,21,6,4⟩, ⟨2,2,21,21,8,17,15,6,21,21,2,2,19,3,4,20⟩, ⟨8,9,15,14,5,20,18,3,15,14,8,9,9,13,14,10⟩, ⟨8,16,15,7,14,16,9,7,15,7,8,16,16,15,7,8⟩, ⟨2,11,21,12,7,4,16,19,21,12,2,11,8,21,15,2⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 15, 16, 17, 18, 20, 21, 22], [⟨14,5,11,13,9,12,10,10,8,19,3,0,18,16,22,10⟩, ⟨0,5,14,6,19,11,22,5,1,11,9,0,8,2,20,7⟩, ⟨2,20,9,10,9,15,15,14,15,1,2,20,17,6,3,7⟩, ⟨15,12,14,3,22,18,12,17,6,9,11,12,0,16,20,20⟩, ⟨21,1,11,12,4,18,2,3,18,15,7,1,2,21,22,13⟩, ⟨2,13,4,1,17,12,17,0,13,2,7,20,1,2,9,16⟩, ⟨12,13,19,13,12,19,18,0,10,9,12,7,11,3,13,6⟩, ⟨17,14,7,18,17,7,4,4,21,1,0,9,1,16,12,22⟩, ⟨2,7,6,19,12,0,18,19,7,2,9,4,2,14,10,4⟩, ⟨14,13,15,18,14,6,20,14,13,14,7,8,17,16,16,2⟩, ⟨2,10,3,12,12,17,1,15,15,7,17,19,4,9,12,6⟩, ⟨22,21,22,7,1,19,3,5,15,16,0,12,3,11,16,14⟩, ⟨20,1,3,22,8,16,15,7,3,22,20,1,19,15,4,8⟩, ⟨16,22,7,1,16,22,7,1,7,1,16,22,15,12,8,11⟩, ⟨21,3,2,20,17,9,6,14,2,20,21,3,3,7,20,16⟩, ⟨2,12,21,11,0,3,0,20,21,11,2,12,0,10,0,13⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 18, 20, 21, 23], [⟨4,9,11,11,1,1,15,3,5,2,0,9,13,0,12,22⟩, ⟨7,3,4,4,6,7,18,22,7,3,20,9,12,14,13,12⟩, ⟨14,13,6,6,2,3,4,10,19,1,8,21,13,19,10,9⟩, ⟨3,22,10,10,21,11,22,9,2,6,13,21,8,1,16,18⟩, ⟨18,1,20,20,19,0,21,18,8,2,6,7,20,20,15,9⟩, ⟨12,17,8,8,16,7,13,21,19,14,0,17,17,0,15,16⟩, ⟨7,12,8,8,3,6,13,21,0,18,20,14,6,13,12,14⟩, ⟨9,19,21,21,18,19,14,12,3,16,6,15,17,13,18,3⟩, ⟨7,0,18,18,7,15,12,7,14,21,15,7,19,6,12,16⟩, ⟨16,15,6,22,6,17,19,18,10,11,17,7,15,0,19,15⟩, ⟨13,16,15,6,8,6,5,3,8,5,2,19,7,22,17,2⟩, ⟨22,21,6,1,21,3,15,6,16,17,9,15,22,18,17,13⟩, ⟨0,0,0,0,0,0,0,0,0,0,22,11,0,0,9,11⟩, ⟨0,0,0,0,0,0,0,0,0,0,15,14,0,0,13,6⟩, ⟨0,0,0,0,0,0,0,0,0,0,21,20,0,0,12,9⟩, ⟨0,0,0,0,0,0,0,0,0,0,10,9,0,0,1,17⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 18, 19, 22, 23], [⟨4,9,11,11,1,1,15,3,5,2,6,22,13,0,6,1⟩, ⟨7,3,4,4,6,7,18,22,7,3,0,13,12,14,20,15⟩, ⟨14,13,6,6,2,3,4,10,19,1,7,14,13,19,15,11⟩, ⟨3,22,10,10,21,11,22,9,2,6,17,6,8,1,7,3⟩, ⟨18,1,20,20,19,0,21,18,8,2,9,7,20,20,15,6⟩, ⟨12,17,8,8,16,7,13,21,19,14,19,16,17,0,19,7⟩, ⟨7,12,8,8,3,6,13,21,0,18,6,9,6,13,9,9⟩, ⟨9,19,21,21,18,19,14,12,3,16,17,18,17,13,6,8⟩, ⟨7,0,18,18,7,15,12,7,14,21,15,15,19,6,3,5⟩, ⟨16,15,6,22,6,17,19,18,10,11,19,21,15,0,9,11⟩, ⟨13,16,15,6,8,6,5,3,8,5,14,15,7,22,10,7⟩, ⟨22,21,6,1,21,3,15,6,16,17,15,22,22,18,12,6⟩, ⟨0,0,0,0,0,0,0,0,0,0,11,11,0,0,9,22⟩, ⟨0,0,0,0,0,0,0,0,0,0,15,12,0,0,21,3⟩, ⟨0,0,0,0,0,0,0,0,0,0,14,3,0,0,11,2⟩, ⟨0,0,0,0,0,0,0,0,0,0,17,9,0,0,1,10⟩]),
  ([4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨21,4,11,11,14,19,15,3,12,14,21,20,19,11,9,21⟩, ⟨14,4,22,22,13,0,7,6,9,18,9,11,11,13,21,17⟩, ⟨3,18,4,4,14,0,18,22,22,14,11,20,5,0,0,9⟩, ⟨21,11,5,5,6,0,11,16,15,21,7,17,0,6,11,0⟩, ⟨4,1,13,13,11,0,1,14,7,13,0,21,2,9,3,21⟩, ⟨0,0,0,0,0,0,0,0,8,8,8,8,11,11,11,11⟩, ⟨13,9,2,2,7,0,9,11,0,19,6,22,22,8,8,1⟩, ⟨22,4,4,20,7,13,10,7,15,0,3,6,4,18,5,12⟩, ⟨16,9,5,19,21,7,6,17,20,10,0,12,22,15,11,3⟩, ⟨11,9,12,7,4,15,19,16,1,7,19,15,22,11,11,7⟩, ⟨12,2,21,21,12,7,14,12,8,14,21,11,5,21,21,12⟩, ⟨18,12,5,5,12,4,11,16,16,7,11,2,13,18,12,4⟩, ⟨12,17,16,16,10,7,3,19,21,16,6,16,2,20,0,2⟩, ⟨4,12,20,20,0,16,21,18,6,12,12,17,3,3,6,4⟩, ⟨14,2,17,17,11,14,19,13,0,18,9,8,22,2,17,13⟩, ⟨16,13,6,6,21,16,4,10,18,2,11,0,9,21,17,12⟩]),
  ([3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 17, 21, 22, 23], [⟨7,14,14,8,16,1,21,17,20,15,12,11,14,22,2,16⟩, ⟨8,14,11,18,6,7,18,4,11,16,1,11,22,8,7,12⟩, ⟨18,8,5,4,8,1,4,6,19,4,0,10,12,10,9,14⟩, ⟨18,10,17,7,5,3,18,5,6,3,20,21,17,16,19,12⟩, ⟨17,0,22,18,1,10,2,12,16,8,5,22,11,12,11,0⟩, ⟨19,3,2,5,0,2,7,18,1,14,1,3,9,17,5,20⟩, ⟨16,0,18,21,5,4,10,14,19,2,10,3,20,2,20,11⟩, ⟨19,4,8,18,10,3,14,6,14,16,19,11,11,16,21,15⟩, ⟨6,10,3,18,11,21,10,3,14,0,7,7,18,3,4,9⟩, ⟨6,9,11,3,15,16,17,14,16,8,16,18,2,12,14,3⟩, ⟨6,21,1,11,7,9,17,2,2,3,22,5,16,3,19,14⟩, ⟨2,1,21,22,2,1,21,22,2,1,21,22,4,2,19,21⟩, ⟨5,18,10,21,5,13,7,4,3,9,9,18,11,7,18,13⟩, ⟨19,12,11,21,9,14,16,11,12,15,11,8,10,19,13,4⟩, ⟨12,16,18,6,17,7,20,2,21,22,17,6,18,19,1,6⟩, ⟨6,3,22,12,0,5,6,21,5,10,17,5,12,12,22,17⟩]),
  ([3, 4, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨8,22,6,6,14,0,4,10,5,20,5,16,18,6,4,5⟩, ⟨22,1,6,6,10,19,4,10,2,3,11,20,7,9,1,16⟩, ⟨17,22,3,3,4,0,2,5,15,16,4,15,17,14,22,4⟩, ⟨4,16,21,21,5,0,14,12,20,20,12,13,3,0,15,22⟩, ⟨0,0,0,0,0,0,0,0,3,3,3,3,7,7,7,7⟩, ⟨15,14,4,4,13,0,18,22,4,22,20,13,20,22,19,1⟩, ⟨20,11,13,13,2,0,1,14,3,15,9,3,1,11,15,6⟩, ⟨9,20,0,16,13,13,15,8,2,0,13,1,18,17,13,4⟩, ⟨16,9,5,19,21,7,6,17,2,15,5,17,3,19,15,7⟩, ⟨19,8,18,13,18,15,0,3,15,13,10,17,15,15,13,10⟩, ⟨13,22,16,16,8,7,3,19,2,7,15,15,10,13,7,1⟩, ⟨15,21,20,20,1,4,21,18,5,22,0,7,7,5,17,0⟩, ⟨6,12,0,0,11,7,0,0,21,22,6,2,3,7,0,7⟩, ⟨4,12,20,20,0,16,21,18,10,16,16,21,20,20,0,21⟩, ⟨22,1,0,0,2,14,0,0,21,8,7,17,16,7,20,17⟩, ⟨7,17,5,5,11,16,11,16,12,5,5,19,8,22,3,17⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 21, 22], [⟨20,9,18,18,4,12,12,7,2,20,22,11,17,14,18,3⟩, ⟨16,8,3,3,7,11,2,5,3,7,7,4,9,2,19,7⟩, ⟨14,17,0,0,18,8,0,0,18,12,18,0,11,8,7,6⟩, ⟨12,5,13,13,18,8,1,14,8,13,6,7,0,11,7,20⟩, ⟨22,12,17,17,18,2,19,13,0,6,16,7,2,11,6,8⟩, ⟨17,0,1,1,17,20,16,17,11,20,5,16,11,19,20,0⟩, ⟨11,22,22,22,19,12,7,6,9,13,9,17,16,5,6,5⟩, ⟨16,0,5,5,16,8,11,16,17,16,10,19,20,14,19,11⟩, ⟨16,14,1,1,19,9,16,17,13,12,22,8,5,1,5,18⟩, ⟨5,21,22,15,16,7,22,14,14,4,8,11,16,19,18,10⟩, ⟨6,9,22,13,11,2,2,7,0,5,16,8,2,16,6,3⟩, ⟨13,18,10,5,13,18,10,5,13,18,10,5,3,13,20,10⟩, ⟨22,6,22,22,20,18,7,6,6,3,6,1,2,22,4,21⟩, ⟨1,16,21,21,11,0,14,12,16,3,13,22,3,16,0,17⟩, ⟨19,12,6,6,15,12,4,10,13,8,11,0,10,13,2,4⟩, ⟨2,11,2,2,6,10,9,11,7,22,4,20,21,10,19,16⟩]),
  ([3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23], [⟨9,12,2,2,15,10,9,11,15,11,16,7,6,22,21,22⟩, ⟨4,0,4,4,13,11,18,22,14,7,6,15,4,21,6,20⟩, ⟨10,1,14,14,4,18,17,8,9,11,22,7,5,2,22,19⟩, ⟨15,22,6,6,0,14,4,10,10,14,21,4,5,0,22,21⟩, ⟨20,14,8,8,0,11,13,21,7,14,14,16,15,15,7,20⟩, ⟨9,4,22,22,0,13,7,6,18,6,20,0,4,10,5,18⟩, ⟨8,1,17,17,0,9,19,13,20,9,9,19,17,17,0,19⟩, ⟨5,15,2,2,0,20,9,11,8,4,4,16,6,6,4,13⟩, ⟨18,2,5,21,20,22,3,1,8,14,6,6,13,1,17,7⟩, ⟨11,17,3,17,21,10,20,6,1,18,8,8,1,17,15,21⟩, ⟨11,17,15,10,19,12,21,21,14,14,8,1,4,9,7,20⟩, ⟨14,9,17,17,11,6,19,13,4,18,17,12,10,5,12,7⟩, ⟨18,9,1,1,15,8,16,17,14,13,18,13,14,13,2,2⟩, ⟨13,14,13,13,16,19,1,14,7,8,0,2,22,5,16,22⟩, ⟨7,12,8,8,3,6,13,21,14,4,0,16,16,12,14,19⟩, ⟨12,15,20,20,7,12,21,18,6,8,20,16,9,3,4,2⟩]),
  ([3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 23], [⟨12,4,12,12,13,6,8,20,21,16,16,4,3,14,4,17⟩, ⟨20,11,19,19,10,5,5,1,0,3,6,22,11,9,15,1⟩, ⟨20,5,9,9,5,20,6,15,6,20,22,20,18,6,19,10⟩, ⟨10,20,20,20,11,13,21,18,0,21,21,9,10,21,12,14⟩, ⟨21,19,19,19,7,2,5,1,9,8,14,15,14,20,9,3⟩, ⟨6,12,12,12,2,17,8,20,12,1,20,3,7,18,22,0⟩, ⟨13,3,3,3,12,10,2,5,7,2,9,14,12,19,10,3⟩, ⟨11,22,22,22,19,12,7,6,20,14,4,10,0,13,16,3⟩, ⟨0,4,14,7,9,0,9,16,18,7,6,1,8,3,4,14⟩, ⟨5,10,6,20,2,18,22,11,12,8,8,14,7,10,3,8⟩, ⟨17,1,12,7,15,4,19,16,3,1,8,18,21,16,19,10⟩, ⟨16,19,16,16,2,11,3,19,8,6,17,10,8,15,16,19⟩, ⟨10,15,5,5,5,11,11,16,21,15,18,21,22,19,9,0⟩, ⟨12,9,2,2,9,5,9,11,5,14,0,3,0,0,14,16⟩, ⟨9,22,7,7,17,11,20,4,18,15,0,14,14,22,18,8⟩, ⟨20,9,16,16,17,9,3,19,22,6,20,8,1,20,20,4⟩]),
  ([1, 2, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20], [⟨15,19,4,4,6,19,18,22,4,4,11,1,6,14,13,11⟩, ⟨14,11,7,7,3,12,20,4,7,14,5,13,21,15,8,5⟩, ⟨3,0,15,15,5,18,10,2,12,9,12,22,2,5,10,12⟩, ⟨0,15,11,11,11,0,15,3,7,13,21,4,8,18,6,21⟩, ⟨13,6,13,13,1,8,1,14,13,7,11,1,22,6,13,11⟩, ⟨2,6,1,1,6,7,16,17,4,15,12,22,11,10,10,12⟩, ⟨9,21,19,19,21,4,5,1,2,1,12,22,11,22,10,12⟩, ⟨6,22,12,12,18,10,8,20,6,22,5,13,13,20,8,5⟩, ⟨0,0,14,7,0,0,9,16,0,0,0,0,0,0,0,0⟩, ⟨19,0,0,14,5,1,18,1,18,7,7,9,22,4,2,7⟩, ⟨1,0,12,7,16,17,19,16,7,4,4,15,6,22,11,4⟩, ⟨6,0,16,16,4,10,3,19,19,1,1,21,13,17,20,1⟩, ⟨6,0,12,12,4,10,8,20,19,1,1,21,13,17,20,1⟩, ⟨8,0,6,6,7,0,4,10,8,0,3,19,14,0,3,3⟩, ⟨6,3,13,13,19,14,1,14,8,12,20,5,14,1,0,15⟩, ⟨21,0,10,10,16,19,22,9,2,18,20,20,7,7,4,22⟩]),
  ([1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨0,10,7,7,12,4,20,4,6,10,6,11,10,13,5,6⟩, ⟨5,3,12,12,4,6,8,20,12,3,7,9,7,14,2,7⟩, ⟨22,16,8,8,19,2,13,21,19,16,20,6,22,13,9,20⟩, ⟨3,8,9,9,17,16,6,15,14,8,11,1,16,22,13,11⟩, ⟨7,0,0,0,9,0,0,0,7,0,0,0,18,0,0,0⟩, ⟨21,10,15,15,10,3,10,2,21,6,7,9,3,17,2,7⟩, ⟨6,14,18,18,9,4,12,7,14,10,12,22,0,20,10,12⟩, ⟨11,12,17,10,2,11,11,21,1,7,19,8,4,10,12,19⟩, ⟨14,21,3,17,15,20,20,6,16,5,18,10,12,10,15,18⟩, ⟨6,12,20,15,8,19,9,14,10,2,3,17,6,11,14,3⟩, ⟨9,5,2,2,15,18,9,11,1,1,19,10,7,8,1,19⟩, ⟨18,12,10,10,14,0,22,9,9,10,14,17,9,1,18,9⟩, ⟨1,11,6,6,5,21,4,10,6,1,22,16,13,12,21,1⟩, ⟨19,20,7,7,20,6,20,4,16,22,12,22,18,1,10,12⟩, ⟨5,2,9,9,12,1,6,15,17,0,11,1,2,9,13,11⟩, ⟨11,1,5,5,3,22,11,16,14,14,14,18,6,20,4,14⟩]),
  ([0, 2, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨9,10,18,18,4,15,12,7,9,10,19,8,8,7,12,19⟩, ⟨11,22,22,22,14,3,7,6,12,15,13,20,16,4,7,13⟩, ⟨7,7,0,0,17,17,0,0,16,16,0,0,3,3,0,0⟩, ⟨8,21,11,11,11,12,15,3,10,8,12,22,22,6,10,12⟩, ⟨0,15,16,16,17,6,3,19,22,0,7,9,20,4,2,7⟩, ⟨22,5,15,15,4,19,10,2,13,22,8,7,1,10,22,8⟩, ⟨15,4,22,22,14,19,7,6,21,8,1,21,2,3,20,1⟩, ⟨12,2,0,16,2,13,15,8,3,19,14,18,20,21,4,14⟩, ⟨20,5,20,11,12,8,16,19,16,10,13,20,3,1,7,13⟩, ⟨22,9,10,5,13,10,10,5,20,0,11,1,4,1,13,11⟩, ⟨8,18,3,3,19,10,2,5,20,3,21,4,9,19,6,21⟩, ⟨2,17,6,6,18,15,4,10,7,5,14,18,22,20,4,14⟩, ⟨19,7,20,20,7,11,21,18,22,9,3,17,1,16,14,3⟩, ⟨9,3,22,22,8,22,7,6,22,4,7,11,21,18,14,7⟩, ⟨15,6,17,17,2,1,19,13,4,14,9,4,21,1,10,4⟩, ⟨17,11,15,15,12,0,10,2,15,2,4,6,2,4,6,6⟩]),
  ([0, 1, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨20,4,22,22,13,4,7,6,3,7,19,8,22,10,12,19⟩, ⟨8,0,9,9,13,13,6,15,8,6,8,7,9,11,22,8⟩, ⟨17,12,12,12,21,7,8,20,21,7,0,0,22,12,0,0⟩, ⟨1,19,16,16,14,1,3,19,19,14,0,0,21,1,0,0⟩, ⟨15,17,21,21,19,5,14,12,17,22,0,0,10,16,0,0⟩, ⟨20,7,16,16,5,20,3,19,0,3,0,0,14,3,0,0⟩, ⟨8,4,5,5,17,15,11,16,4,2,0,0,6,21,0,0⟩, ⟨10,21,19,12,12,2,20,9,5,10,20,6,15,14,9,20⟩, ⟨8,21,2,16,20,8,4,12,11,8,15,16,12,13,1,15⟩, ⟨9,19,17,12,22,14,7,9,20,9,1,21,2,11,20,1⟩, ⟨12,12,2,2,8,2,9,11,7,12,14,18,18,21,4,14⟩, ⟨7,13,7,7,2,1,20,4,16,7,4,15,22,14,11,4⟩, ⟨12,16,6,6,19,7,4,10,6,12,1,21,18,3,20,1⟩, ⟨13,17,1,1,17,1,16,17,12,16,6,13,15,1,17,6⟩, ⟨13,16,22,22,3,20,7,6,15,14,10,2,17,6,7,5⟩, ⟨1,1,7,7,22,15,20,4,9,0,8,21,3,3,17,10⟩]),
  ([0, 1, 3, 4, 5, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨4,10,13,5,14,17,21,9,8,6,4,15,13,10,11,4⟩, ⟨16,20,20,5,11,3,9,2,1,18,12,22,16,7,10,12⟩, ⟨21,1,9,0,13,10,19,13,20,15,10,3,21,2,16,10⟩, ⟨14,0,14,0,7,0,7,0,0,0,0,0,0,0,0,0⟩, ⟨14,9,6,16,1,13,5,15,21,10,22,2,14,9,3,22⟩, ⟨6,18,20,9,5,6,12,4,18,12,15,16,15,13,1,15⟩, ⟨21,20,8,11,5,6,6,14,5,1,18,10,4,22,15,18⟩, ⟨9,21,12,7,12,22,15,2,12,5,21,4,5,9,6,21⟩, ⟨4,19,20,13,7,5,14,6,9,13,15,16,17,0,1,15⟩, ⟨11,7,2,18,12,8,8,20,6,16,3,17,4,19,14,3⟩, ⟨20,2,19,4,3,8,11,7,7,9,12,1,11,8,22,12⟩, ⟨19,16,4,7,1,5,22,18,10,6,8,6,1,10,13,3⟩, ⟨5,4,15,15,1,20,5,16,5,7,5,4,2,2,3,7⟩, ⟨13,19,7,0,7,9,22,4,4,10,4,15,18,1,11,4⟩, ⟨16,14,15,12,17,16,13,3,11,18,16,14,4,6,21,16⟩, ⟨17,16,16,5,7,14,19,4,6,21,7,9,8,2,2,7⟩])
]

theorem certsB1_ok : checkCertList rowCA certsB1 = true := rfl

end Gupb24
-- ===== END Gupb24/CertB1.lean =====

-- ===== BEGIN Gupb24/CertB2.lean =====
namespace Gupb24

def certsB2 : List (List Nat × List Vec16) := [
  ([0, 1, 2, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨22,0,18,18,6,17,12,7,19,20,19,8,7,6,12,19⟩, ⟨19,2,15,15,0,15,10,2,16,2,8,7,3,12,22,8⟩, ⟨0,7,12,12,6,8,8,20,15,12,0,0,18,0,0,0⟩, ⟨2,6,0,0,18,8,0,0,21,17,0,0,14,19,0,0⟩, ⟨14,18,0,0,8,4,0,0,9,5,0,0,19,21,0,0⟩, ⟨9,3,0,0,13,19,0,0,14,20,0,0,5,2,0,0⟩, ⟨22,22,0,0,14,14,0,0,1,1,0,0,16,16,0,0⟩, ⟨10,16,17,10,11,16,11,21,14,8,20,6,12,14,9,20⟩, ⟨15,13,18,9,22,16,7,8,1,3,15,16,16,22,1,15⟩, ⟨13,4,20,15,2,9,9,14,14,0,1,21,0,3,20,1⟩, ⟨13,12,10,10,21,19,22,9,16,17,14,18,14,19,4,14⟩, ⟨8,4,16,16,4,11,3,19,9,13,4,15,8,12,11,4⟩, ⟨12,10,22,22,4,10,7,6,3,5,1,21,19,3,20,1⟩, ⟨6,5,0,0,11,3,0,0,12,13,6,13,22,15,17,6⟩, ⟨12,21,16,16,14,12,3,19,20,11,10,2,1,8,7,5⟩, ⟨6,3,11,11,0,7,15,3,9,12,8,21,21,16,17,10⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19], [⟨10,0,12,4,12,20,12,16,13,2,15,15,11,11,3,5⟩, ⟨1,19,13,9,3,14,3,12,18,15,13,3,9,17,18,4⟩, ⟨14,11,22,3,3,12,5,8,7,14,5,13,21,15,8,5⟩, ⟨10,0,5,4,18,9,0,4,5,15,11,21,12,15,19,4⟩, ⟨10,15,5,6,0,20,22,5,20,15,13,19,19,6,9,3⟩, ⟨9,6,0,5,10,0,9,14,17,20,5,18,13,20,21,9⟩, ⟨19,6,14,11,8,18,7,18,10,0,3,13,9,8,22,9⟩, ⟨0,21,9,2,1,9,21,0,11,13,10,20,8,19,5,19⟩, ⟨7,22,4,17,10,12,0,17,5,13,18,3,21,5,6,17⟩, ⟨8,0,22,18,1,2,11,21,6,14,2,4,3,8,1,13⟩, ⟨21,0,21,19,17,11,12,21,10,8,11,22,5,21,17,14⟩, ⟨11,0,0,7,10,20,8,15,14,2,20,17,7,11,10,15⟩, ⟨11,0,3,18,10,20,6,1,14,2,20,17,7,11,10,15⟩, ⟨0,0,20,10,0,0,3,13,0,0,0,0,0,0,0,0⟩, ⟨19,0,20,20,11,22,21,18,20,16,8,1,10,19,4,20⟩, ⟨1,3,20,6,13,4,5,11,13,11,1,9,20,7,10,1⟩]),
  ([0, 1, 2, 6, 7, 8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [⟨12,7,18,18,3,12,12,7,22,6,9,17,1,4,22,9⟩, ⟨16,11,15,15,6,2,10,2,10,7,5,12,15,16,2,5⟩, ⟨19,19,12,12,14,6,8,20,7,11,19,22,11,13,4,19⟩, ⟨16,21,0,0,14,8,0,0,9,4,16,4,5,17,7,16⟩, ⟨6,17,0,0,10,10,0,0,6,18,4,1,21,6,19,4⟩, ⟨7,16,0,0,22,12,0,0,18,9,16,4,1,15,7,16⟩, ⟨0,7,0,0,8,3,0,0,19,12,14,15,18,14,9,14⟩, ⟨21,2,0,0,16,2,0,0,22,18,22,17,20,2,1,22⟩, ⟨3,14,17,10,2,1,11,21,0,12,13,10,17,8,16,13⟩, ⟨16,10,18,9,20,5,7,8,3,9,16,22,12,13,0,16⟩, ⟨20,6,20,15,11,1,9,14,5,19,8,17,18,9,13,8⟩, ⟨20,14,10,10,7,11,22,9,7,13,21,14,9,2,20,21⟩, ⟨7,7,16,16,6,22,3,19,7,7,3,9,12,21,12,3⟩, ⟨22,3,22,22,7,15,7,6,0,19,11,12,2,5,10,11⟩, ⟨12,21,16,16,14,12,3,19,20,11,10,2,1,8,7,5⟩, ⟨7,0,11,11,21,19,15,3,11,18,9,4,17,7,16,11⟩]),
  ([0, 1, 2, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [⟨19,1,15,15,11,6,10,2,16,13,20,22,3,6,15,8⟩, ⟨21,16,8,8,16,10,13,21,0,20,18,9,3,17,6,13⟩, ⟨3,9,21,21,6,17,14,12,7,5,20,4,11,12,14,10⟩, ⟨14,3,14,14,15,13,17,8,14,2,3,19,11,0,9,13⟩, ⟨20,7,11,11,6,9,15,3,2,15,4,10,14,8,12,2⟩, ⟨4,7,13,13,20,4,1,14,22,19,11,16,8,18,10,17⟩, ⟨16,18,11,11,20,5,15,3,6,4,4,10,7,10,12,2⟩, ⟨1,6,2,2,3,6,9,11,3,21,7,6,11,16,21,15⟩, ⟨21,8,4,20,11,3,10,7,0,13,9,13,17,12,22,3⟩, ⟨12,10,7,21,5,0,15,5,5,7,11,6,19,6,12,13⟩, ⟨4,4,5,0,12,1,22,12,16,16,6,22,22,14,12,15⟩, ⟨14,18,16,16,12,21,3,19,4,0,12,13,10,6,21,13⟩, ⟨15,14,17,17,18,8,19,13,4,5,19,18,13,0,10,0⟩, ⟨16,5,11,11,4,22,15,3,0,11,20,11,2,19,8,22⟩, ⟨7,22,5,5,5,13,11,16,21,6,12,5,16,0,12,9⟩, ⟨2,4,14,14,1,13,17,8,19,17,7,7,22,7,14,21⟩]),
  ([0, 1, 2, 3, 5, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨19,9,16,1,12,19,4,6,2,14,10,3,22,2,16,10⟩, ⟨15,17,6,16,5,9,4,16,6,19,7,9,20,6,2,7⟩, ⟨19,0,19,0,21,0,21,0,0,0,0,0,0,0,0,0⟩, ⟨17,10,21,13,16,15,19,17,5,12,2,19,9,5,17,2⟩, ⟨12,15,7,17,11,1,13,10,11,8,9,5,6,11,19,9⟩, ⟨8,13,8,12,16,16,17,12,11,6,22,2,14,19,3,22⟩, ⟨18,11,12,21,10,1,14,10,20,4,3,17,16,19,14,3⟩, ⟨3,13,2,21,2,15,0,1,10,0,0,0,8,14,0,0⟩, ⟨12,11,1,4,4,21,6,5,7,8,17,12,20,5,18,17⟩, ⟨21,12,3,15,7,21,9,12,13,22,19,8,5,13,12,19⟩, ⟨5,9,19,9,16,17,14,5,3,22,16,16,17,18,10,16⟩, ⟨22,17,19,11,12,3,2,21,16,21,2,18,15,18,8,20⟩, ⟨6,4,16,15,13,20,17,16,5,7,5,4,2,2,3,7⟩, ⟨6,1,14,20,5,22,3,19,11,16,20,6,19,18,9,20⟩, ⟨21,14,20,12,8,16,4,3,11,18,16,14,4,6,21,16⟩, ⟨15,19,4,17,0,8,11,13,1,20,12,22,4,3,10,12⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 8, 13, 14, 18, 19, 20, 21, 22, 23], [⟨22,0,0,0,2,0,0,0,22,0,0,0,4,0,0,0⟩, ⟨9,2,11,8,1,12,5,13,14,13,1,21,11,14,20,1⟩, ⟨22,9,9,17,5,0,2,19,1,18,5,13,9,19,8,5⟩, ⟨7,20,6,19,11,21,9,5,16,3,11,1,6,1,13,11⟩, ⟨18,1,1,7,19,0,13,20,8,2,21,4,20,20,6,21⟩, ⟨16,19,22,11,15,17,1,12,20,17,4,15,13,13,11,4⟩, ⟨22,1,13,11,20,17,2,13,14,12,1,21,22,13,20,1⟩, ⟨11,21,1,6,20,2,2,8,5,18,16,14,17,6,21,16⟩, ⟨11,17,5,6,13,1,1,22,1,18,4,15,8,22,11,4⟩, ⟨14,2,2,22,18,6,19,8,11,0,14,18,3,18,4,14⟩, ⟨0,0,16,17,0,0,14,8,0,0,13,22,0,0,19,13⟩, ⟨6,20,6,9,8,15,14,0,21,7,19,7,20,0,3,14⟩, ⟨16,15,4,17,6,17,0,17,10,11,13,11,15,0,2,15⟩, ⟨13,5,3,6,2,21,12,18,11,19,17,12,5,0,18,17⟩, ⟨13,5,19,0,2,21,3,3,11,19,10,3,5,0,16,10⟩, ⟨0,0,17,8,0,0,12,20,0,0,22,2,0,0,3,22⟩]),
  ([0, 1, 2, 3, 4, 5, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23], [⟨8,17,20,5,3,9,10,0,5,21,20,4,13,15,13,0⟩, ⟨5,18,18,5,1,2,22,21,15,17,14,12,16,22,16,0⟩, ⟨20,16,14,14,4,11,20,18,20,5,20,16,8,8,12,5⟩, ⟨20,12,5,13,4,15,15,22,13,21,16,15,12,17,19,3⟩, ⟨15,10,17,3,21,4,8,17,1,6,1,10,5,5,19,6⟩, ⟨10,6,1,7,2,3,22,18,13,17,15,15,22,10,3,5⟩, ⟨7,19,7,15,7,16,11,0,15,3,13,10,2,16,4,5⟩, ⟨4,18,18,19,14,10,11,2,9,18,11,16,2,5,6,0⟩, ⟨4,6,3,11,4,17,5,14,20,18,20,6,4,2,9,20⟩, ⟨21,17,8,14,8,19,3,1,16,20,13,8,11,11,8,8⟩, ⟨3,0,3,8,5,4,6,16,10,13,4,8,18,8,2,3⟩, ⟨2,7,0,11,13,12,6,10,15,10,2,17,15,0,14,8⟩, ⟨17,6,3,13,17,21,12,15,15,3,17,14,11,15,3,19⟩, ⟨21,11,10,15,17,0,13,19,1,11,21,5,20,1,4,8⟩, ⟨14,17,9,6,12,8,11,15,9,6,14,17,17,19,6,4⟩, ⟨20,7,17,4,20,6,21,10,7,20,20,8,14,16,5,17⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 16, 17, 18, 19, 20, 21, 23], [⟨14,11,16,6,13,11,19,20,19,1,1,21,13,17,20,1⟩, ⟨0,0,6,8,8,8,3,12,11,3,3,17,16,5,14,3⟩, ⟨22,2,12,5,9,22,15,7,18,19,22,2,17,14,3,22⟩, ⟨4,7,3,17,9,22,0,1,10,7,18,10,22,21,15,18⟩, ⟨22,7,10,6,4,8,2,13,17,9,8,7,2,3,22,8⟩, ⟨22,5,0,15,16,2,9,2,19,13,16,14,8,4,21,16⟩, ⟨9,2,1,19,9,21,17,20,22,6,22,2,9,16,3,22⟩, ⟨22,1,16,19,19,14,20,13,10,8,4,15,10,7,11,4⟩, ⟨20,5,19,1,0,7,14,8,2,17,10,3,17,9,16,10⟩, ⟨10,14,12,0,21,21,4,14,3,22,9,5,10,11,19,9⟩, ⟨11,17,8,16,4,19,4,6,17,11,22,2,5,20,3,22⟩, ⟨7,19,4,11,3,15,21,14,8,19,21,6,8,12,18,21⟩, ⟨2,6,16,18,19,4,14,10,10,6,4,14,5,9,2,22⟩, ⟨11,15,12,8,16,3,7,20,12,8,11,15,15,10,8,13⟩, ⟨3,3,18,2,20,10,7,14,11,11,13,20,5,4,7,13⟩, ⟨15,3,16,0,11,14,19,5,21,10,21,4,15,3,6,21⟩]),
  ([0, 2, 3, 4, 5, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23], [⟨14,11,14,11,18,16,18,16,0,0,0,0,0,0,0,0⟩, ⟨20,13,22,20,6,19,2,6,11,7,8,7,22,16,22,8⟩, ⟨12,9,4,4,22,12,15,18,2,18,14,18,4,5,4,14⟩, ⟨15,11,22,1,5,9,14,21,4,13,5,13,8,10,8,5⟩, ⟨20,16,22,0,6,15,2,2,11,7,8,7,22,16,22,8⟩, ⟨7,13,1,13,8,20,22,22,12,12,3,17,18,2,14,3⟩, ⟨10,21,6,8,15,10,22,5,16,16,0,0,22,22,0,0⟩, ⟨9,8,11,11,3,10,3,3,9,0,5,13,3,2,8,5⟩, ⟨6,13,0,18,3,3,8,17,7,5,11,1,19,19,13,11⟩, ⟨19,19,1,0,14,6,15,7,2,18,14,18,4,5,4,14⟩, ⟨6,13,0,18,1,13,10,7,11,20,21,6,21,17,18,21⟩, ⟨11,14,19,3,16,1,16,7,3,15,22,1,7,17,17,17⟩, ⟨0,18,21,10,11,21,16,3,8,11,3,8,8,21,9,5⟩, ⟨14,0,19,21,0,13,3,5,18,13,3,17,8,9,14,3⟩, ⟨14,15,22,10,21,21,22,7,3,15,6,11,11,9,5,6⟩, ⟨2,17,18,2,11,14,18,22,21,4,2,19,6,21,17,2⟩]),
  ([0, 1, 2, 4, 5, 9, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23], [⟨18,20,9,12,20,6,18,13,0,0,0,0,0,0,0,0⟩, ⟨12,4,8,3,6,16,0,14,0,0,0,0,0,0,0,0⟩, ⟨14,18,17,13,7,10,0,0,0,0,0,0,0,0,0,0⟩, ⟨17,17,16,11,20,12,7,0,0,0,0,0,0,0,0,0⟩, ⟨13,13,1,10,18,20,0,14,0,0,0,0,0,0,0,0⟩, ⟨21,17,17,11,19,7,20,1,1,5,18,10,19,9,15,18⟩, ⟨22,21,8,1,22,20,10,2,19,20,21,4,5,18,6,21⟩, ⟨10,20,10,4,14,2,15,2,6,19,7,9,20,6,2,7⟩, ⟨10,1,21,1,16,19,14,11,17,3,12,22,16,21,10,12⟩, ⟨2,5,4,19,21,13,13,15,14,11,6,11,5,12,5,6⟩, ⟨21,10,21,19,22,21,9,2,17,5,17,14,10,9,7,17⟩, ⟨11,17,12,22,21,17,2,14,18,12,12,21,14,20,1,7⟩, ⟨13,11,5,6,5,6,5,16,5,7,5,4,2,2,3,7⟩, ⟨4,8,14,20,19,9,14,7,21,17,1,21,14,5,20,1⟩, ⟨10,3,11,13,14,15,13,3,11,18,16,14,4,6,21,16⟩, ⟨20,11,12,11,0,20,5,15,7,16,19,8,1,9,12,19⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 12, 13, 14, 19, 20, 21, 22, 23], [⟨13,8,18,18,18,12,12,7,5,12,5,15,1,20,20,5⟩, ⟨8,8,15,15,13,21,10,2,7,22,15,12,3,6,0,15⟩, ⟨18,10,4,4,7,13,18,22,19,8,8,20,0,10,8,8⟩, ⟨5,9,9,9,12,16,6,15,2,21,22,2,13,8,3,22⟩, ⟨18,1,20,20,19,0,21,18,8,2,12,10,20,20,7,12⟩, ⟨6,10,11,11,20,15,15,3,19,15,12,13,2,2,2,12⟩, ⟨4,17,12,12,6,18,8,20,3,13,14,3,16,7,6,14⟩, ⟨9,10,17,17,21,20,19,13,14,13,16,7,1,13,2,16⟩, ⟨8,21,10,3,19,20,14,17,10,20,17,9,18,18,0,17⟩, ⟨12,11,4,18,1,15,13,0,8,9,14,8,16,7,13,14⟩, ⟨18,1,8,3,16,16,1,17,16,10,19,21,12,4,21,19⟩, ⟨3,15,10,10,21,19,22,9,0,11,20,15,19,22,14,15⟩, ⟨8,17,19,19,10,20,5,1,0,14,12,22,20,5,13,14⟩, ⟨18,21,14,14,11,22,17,8,0,20,11,22,22,17,1,11⟩, ⟨18,21,14,14,11,22,17,8,0,20,14,14,22,17,3,14⟩, ⟨0,0,0,0,0,0,0,0,0,0,1,16,0,0,13,1⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 18, 19, 20, 21, 22], [⟨11,11,12,12,15,3,8,20,15,17,16,14,16,5,21,16⟩, ⟨18,16,22,22,5,20,7,6,3,20,21,4,20,12,6,21⟩, ⟨12,19,9,9,21,9,6,15,3,0,1,21,22,11,20,1⟩, ⟨2,2,0,0,19,14,0,0,17,17,8,7,1,20,22,8⟩, ⟨18,1,20,20,19,0,21,18,8,2,5,13,20,20,8,5⟩, ⟨15,8,15,15,22,21,10,2,20,4,20,6,15,12,9,20⟩, ⟨22,13,20,20,10,7,21,18,5,14,3,17,19,4,14,3⟩, ⟨6,3,8,8,5,18,13,21,6,9,19,8,12,2,12,19⟩, ⟨20,3,0,16,14,5,15,8,19,13,8,7,20,16,22,8⟩, ⟨2,3,20,11,9,16,16,19,12,11,19,8,22,1,12,19⟩, ⟨1,15,3,21,2,20,13,1,9,18,22,2,13,3,3,22⟩, ⟨0,0,0,0,0,0,0,0,0,0,18,12,0,0,4,18⟩, ⟨10,16,8,8,20,16,13,21,11,5,1,20,1,17,11,19⟩, ⟨19,12,6,6,15,12,4,10,14,21,13,11,18,7,2,15⟩, ⟨14,4,2,2,5,4,9,11,20,7,18,10,6,10,15,18⟩, ⟨14,4,2,2,5,4,9,11,20,7,16,14,6,10,21,16⟩]),
  ([1, 2, 3, 4, 5, 6, 7, 8, 12, 14, 18, 19, 20, 21, 22, 23], [⟨18,14,1,19,5,10,3,15,20,0,16,14,9,16,21,16⟩, ⟨3,0,5,3,15,13,15,6,13,22,11,1,2,6,13,11⟩, ⟨13,14,11,2,11,22,10,4,12,21,15,16,11,0,1,15⟩, ⟨13,0,21,8,8,4,17,16,9,5,14,18,18,16,4,14⟩, ⟨7,0,0,0,9,0,0,0,7,0,0,0,18,0,0,0⟩, ⟨18,17,16,13,15,2,9,4,11,0,13,20,7,5,7,13⟩, ⟨18,9,14,3,12,8,16,22,8,11,11,1,7,22,13,11⟩, ⟨16,1,10,3,4,13,13,20,15,9,14,18,17,18,4,14⟩, ⟨15,18,8,5,3,20,20,3,22,15,11,1,14,3,13,11⟩, ⟨17,17,1,7,5,15,5,22,16,1,4,15,22,9,11,4⟩, ⟨3,19,4,21,2,16,7,15,4,12,8,9,15,7,11,8⟩, ⟨0,8,16,21,21,17,16,21,18,20,4,14,10,21,2,22⟩, ⟨15,9,9,0,20,18,1,16,22,6,17,3,2,22,13,19⟩, ⟨1,16,13,18,4,0,14,16,2,9,2,19,19,21,17,2⟩, ⟨4,12,17,16,6,16,21,8,6,21,13,20,11,5,7,13⟩, ⟨19,13,10,18,5,17,6,3,10,7,21,4,3,6,6,21⟩]),
  ([1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 18, 19, 20, 21, 22, 23], [⟨9,5,14,18,1,21,22,2,21,13,22,2,19,18,3,22⟩, ⟨4,1,1,21,18,22,18,10,18,18,18,10,6,16,15,18⟩, ⟨6,7,16,14,13,5,12,22,0,3,12,22,6,22,10,12⟩, ⟨8,18,18,10,16,5,2,19,7,2,2,19,21,12,17,2⟩, ⟨7,0,0,0,9,0,0,0,7,0,0,0,18,0,0,0⟩, ⟨8,7,10,17,8,4,2,10,7,17,12,22,13,20,10,12⟩, ⟨12,3,15,10,17,0,21,21,1,12,15,16,6,8,1,15⟩, ⟨8,16,19,20,3,10,12,11,21,18,4,15,8,7,11,4⟩, ⟨13,16,16,15,20,2,14,18,12,0,20,6,6,6,9,20⟩, ⟨7,7,18,11,21,17,21,5,12,18,3,17,5,1,14,3⟩, ⟨6,22,15,6,11,20,16,4,19,0,6,13,4,14,17,6⟩, ⟨9,17,3,22,2,6,20,11,17,7,21,3,0,19,20,16⟩, ⟨8,2,14,12,22,1,3,11,10,11,14,9,20,21,22,16⟩, ⟨10,2,0,19,8,12,18,6,1,19,19,8,9,19,12,19⟩, ⟨16,1,15,2,19,9,11,10,20,19,5,13,13,10,8,5⟩, ⟨15,9,3,15,16,4,17,10,13,0,16,14,10,12,21,16⟩]),
  ([1, 2, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 20, 21, 22, 23], [⟨19,0,22,16,10,4,10,3,6,22,2,19,15,11,17,2⟩, ⟨18,7,6,20,2,13,17,3,4,13,1,11,11,8,22,20⟩, ⟨8,20,15,21,21,17,19,15,21,21,5,22,1,8,20,4⟩, ⟨4,18,16,20,15,22,8,0,13,4,12,20,22,13,15,2⟩, ⟨4,2,18,4,10,20,6,16,6,12,20,14,20,22,12,14⟩, ⟨22,3,18,21,8,6,7,19,8,10,10,18,20,7,13,16⟩, ⟨7,0,0,6,14,6,9,13,1,19,9,0,8,1,20,7⟩, ⟨16,14,12,19,18,10,7,17,4,6,11,8,19,21,7,0⟩, ⟨14,6,16,12,9,21,2,3,2,21,2,15,1,20,4,5⟩, ⟨4,18,9,8,18,7,1,8,1,16,3,11,3,20,6,19⟩, ⟨2,22,21,20,9,8,14,13,4,8,9,14,17,12,8,8⟩, ⟨14,19,13,4,4,8,6,8,0,2,8,18,15,21,0,7⟩, ⟨20,13,22,11,1,10,6,20,18,4,9,5,3,1,3,10⟩, ⟨17,8,13,2,16,15,21,11,14,6,1,3,22,13,19,3⟩, ⟨16,12,10,9,21,3,22,10,8,22,21,3,0,22,20,16⟩, ⟨14,1,3,1,21,2,7,15,2,16,14,3,2,5,7,8⟩]),
  ([1, 2, 4, 5, 7, 8, 9, 10, 12, 14, 16, 17, 18, 19, 21, 22], [⟨17,4,20,18,16,2,2,8,6,19,22,8,14,11,14,13⟩, ⟨14,5,14,12,15,20,21,21,15,11,12,2,22,20,4,19⟩, ⟨2,20,5,5,22,21,11,16,10,15,4,7,15,12,4,16⟩, ⟨9,4,13,5,8,13,17,20,19,10,21,16,22,14,5,3⟩, ⟨14,11,0,7,9,19,9,12,15,2,5,15,22,12,4,2⟩, ⟨6,9,10,21,14,9,0,18,0,19,11,21,9,2,19,4⟩, ⟨11,20,6,10,16,15,19,7,8,16,14,6,9,14,5,9⟩, ⟨8,0,20,22,19,4,17,5,3,17,12,5,4,4,21,3⟩, ⟨0,1,15,8,14,0,2,10,8,16,15,14,14,6,5,18⟩, ⟨12,21,3,6,19,1,20,18,13,12,7,19,13,1,5,15⟩, ⟨1,20,4,15,17,19,19,8,1,6,6,6,12,22,15,2⟩, ⟨20,13,21,14,5,4,5,0,15,1,20,2,6,7,17,3⟩, ⟨22,8,14,12,22,16,21,21,22,11,7,1,6,19,11,22⟩, ⟨21,2,17,0,9,21,7,20,22,15,18,22,21,7,3,5⟩, ⟨6,4,3,4,5,18,0,10,5,2,12,1,21,8,6,9⟩, ⟨18,17,2,11,15,19,14,10,12,18,19,4,8,13,20,2⟩]),
  ([1, 2, 4, 5, 6, 8, 9, 10, 13, 14, 15, 17, 19, 20, 21, 23], [⟨15,7,4,7,3,15,5,12,16,5,16,10,22,4,20,16⟩, ⟨16,17,8,17,1,21,20,14,3,6,13,18,10,1,18,13⟩, ⟨9,17,19,22,22,17,15,14,4,18,14,20,1,14,16,14⟩, ⟨4,21,13,3,6,22,6,9,20,8,16,14,11,6,21,16⟩, ⟨14,8,10,20,4,18,17,14,20,13,9,2,11,16,1,9⟩, ⟨19,4,3,6,13,15,12,18,14,10,14,15,7,13,9,14⟩, ⟨19,18,21,7,14,3,21,5,16,17,3,0,19,21,4,3⟩, ⟨4,19,3,18,3,17,6,1,22,15,20,12,4,15,22,20⟩, ⟨16,15,6,11,10,0,15,18,1,0,1,2,11,8,21,1⟩, ⟨15,19,2,16,13,8,22,5,11,10,5,19,14,13,21,5⟩, ⟨2,18,7,4,18,21,10,14,7,12,1,8,5,17,11,1⟩, ⟨16,4,21,6,8,11,10,16,7,22,15,8,10,3,22,15⟩, ⟨14,18,8,18,17,20,8,3,11,7,21,11,15,11,22,16⟩, ⟨9,4,1,12,4,16,22,11,9,13,13,5,17,21,12,15⟩, ⟨1,18,6,17,22,13,10,4,17,9,7,5,1,1,1,7⟩, ⟨2,13,3,17,18,1,18,12,9,10,9,18,21,11,5,9⟩]),
  ([1, 2, 3, 7, 8, 9, 10, 12, 13, 14, 15, 16, 18, 21, 22, 23], [⟨21,3,14,14,15,0,17,8,12,8,13,21,14,1,19,2⟩, ⟨15,3,3,3,10,10,2,5,15,10,11,12,8,5,16,3⟩, ⟨13,8,20,20,13,15,21,18,21,12,14,9,21,7,18,22⟩, ⟨17,2,21,21,15,11,14,12,1,20,8,11,8,7,15,12⟩, ⟨20,0,22,22,13,3,7,6,20,4,6,22,8,6,17,19⟩, ⟨16,7,15,15,0,7,10,2,18,12,12,13,19,12,1,20⟩, ⟨8,5,21,21,21,7,14,12,7,8,13,5,5,18,16,21⟩, ⟨12,16,7,0,12,5,12,12,9,9,10,6,16,7,11,4⟩, ⟨1,0,4,18,10,22,13,0,16,9,10,19,6,3,8,19⟩, ⟨14,6,14,9,6,22,5,4,1,5,22,19,7,1,22,9⟩, ⟨8,19,8,8,12,12,13,21,5,11,15,14,21,10,7,15⟩, ⟨6,4,7,7,16,12,20,4,18,14,7,14,16,22,11,17⟩, ⟨0,7,13,13,5,13,1,14,5,15,1,11,11,6,21,14⟩, ⟨8,16,7,7,5,19,20,4,10,17,5,18,3,15,12,11⟩, ⟨2,7,11,11,16,19,15,3,14,16,4,6,21,2,15,4⟩, ⟨16,4,21,21,18,16,14,12,13,13,16,5,17,21,13,11⟩]),
  ([2, 3, 5, 6, 9, 10, 11, 12, 13, 14, 16, 18, 19, 20, 22, 23], [⟨22,12,17,17,18,2,19,13,20,3,5,13,16,6,8,5⟩, ⟨6,12,19,19,20,5,5,1,1,19,8,7,17,7,22,8⟩, ⟨14,10,10,10,4,18,22,9,10,9,9,5,2,15,19,9⟩, ⟨4,12,12,12,1,17,8,20,6,7,12,22,22,18,10,12⟩, ⟨5,16,21,21,13,0,14,12,5,14,18,10,21,8,15,18⟩, ⟨6,17,2,2,14,2,9,11,20,15,22,2,9,5,3,22⟩, ⟨19,17,20,20,1,17,21,18,5,18,10,3,7,14,16,10⟩, ⟨12,5,14,7,16,14,9,16,15,2,2,19,3,11,17,2⟩, ⟨0,5,8,22,0,11,8,22,8,2,3,17,3,0,14,3⟩, ⟨2,17,1,19,22,8,4,13,1,4,18,10,6,6,15,18⟩, ⟨21,4,0,0,3,10,0,0,18,10,5,13,15,18,8,5⟩, ⟨7,7,7,7,1,8,20,4,1,4,9,7,20,0,8,9⟩, ⟨18,0,16,16,7,21,3,19,7,11,0,22,1,9,14,18⟩, ⟨0,13,3,3,4,12,2,5,13,0,14,9,3,6,22,16⟩, ⟨14,6,8,8,12,14,13,21,16,1,8,7,13,9,22,8⟩, ⟨6,21,2,2,18,12,9,11,14,20,0,0,7,8,0,0⟩]),
  ([1, 3, 5, 6, 7, 9, 10, 11, 12, 13, 15, 18, 19, 20, 22, 23], [⟨18,22,13,12,21,12,17,4,10,6,11,1,9,1,13,11⟩, ⟨16,16,11,10,13,12,8,16,18,12,19,8,18,12,12,19⟩, ⟨22,15,5,11,15,12,7,7,18,0,4,15,0,2,11,4⟩, ⟨7,15,15,18,13,16,8,9,7,17,3,17,14,6,14,3⟩, ⟨2,6,1,15,12,22,22,19,10,18,3,17,4,11,14,3⟩, ⟨8,1,21,1,16,9,12,19,0,0,16,14,0,6,21,16⟩, ⟨10,21,16,17,18,20,10,6,4,0,8,7,21,15,22,8⟩, ⟨18,3,21,13,20,16,4,1,11,13,7,9,11,22,2,7⟩, ⟨16,2,8,18,0,12,9,15,15,1,18,10,13,14,15,18⟩, ⟨20,20,5,10,19,10,12,19,9,13,1,21,8,8,20,1⟩, ⟨2,18,14,4,14,9,16,0,21,22,13,20,10,13,7,13⟩, ⟨11,19,22,7,14,2,17,17,0,7,17,14,13,19,7,17⟩, ⟨9,1,10,19,2,20,16,7,4,11,7,8,1,1,16,2⟩, ⟨15,0,0,19,20,7,18,6,19,7,3,8,2,1,9,5⟩, ⟨8,3,4,1,13,18,20,15,17,21,0,0,20,13,0,0⟩, ⟨9,21,5,9,21,19,16,10,7,15,12,22,11,12,10,12⟩]),
  ([1, 2, 3, 4, 6, 8, 11, 12, 13, 15, 16, 17, 19, 20, 21, 22], [⟨19,8,22,14,13,14,20,18,6,19,17,15,10,1,13,17⟩, ⟨22,3,8,14,0,19,9,12,15,7,14,7,16,15,7,14⟩, ⟨15,8,12,7,19,19,19,16,18,19,10,2,11,21,10,10⟩, ⟨15,6,5,18,20,6,10,8,14,14,8,3,7,0,21,8⟩, ⟨17,17,20,1,15,10,3,12,22,3,4,7,19,21,9,4⟩, ⟨16,0,13,15,19,15,15,11,21,1,10,7,10,3,17,10⟩, ⟨13,19,17,7,14,14,18,5,2,19,12,10,14,1,7,12⟩, ⟨8,6,16,5,8,6,13,10,21,16,15,14,7,21,12,15⟩, ⟨3,18,7,0,20,20,6,2,12,12,18,15,12,6,22,18⟩, ⟨0,16,12,17,2,1,20,1,20,9,17,9,12,9,0,17⟩, ⟨8,0,20,17,13,20,0,11,2,4,10,10,14,9,12,10⟩, ⟨20,10,9,5,10,5,1,21,1,18,3,19,8,4,3,3⟩, ⟨21,6,1,7,13,13,12,8,22,15,6,22,7,7,22,1⟩, ⟨2,1,1,8,21,16,19,18,7,10,21,18,3,4,1,0⟩, ⟨7,10,17,15,16,12,5,16,7,5,21,10,4,2,19,21⟩, ⟨0,0,21,13,0,20,4,1,22,8,17,17,13,5,2,17⟩]),
  ([1, 3, 4, 6, 7, 9, 10, 11, 12, 14, 16, 17, 19, 20, 21, 23], [⟨13,0,20,13,14,15,12,6,18,5,6,3,9,11,3,6⟩, ⟨21,10,16,22,4,17,14,3,22,0,15,20,5,16,2,15⟩, ⟨0,22,2,9,2,20,18,0,8,17,10,12,8,20,1,10⟩, ⟨7,19,6,13,7,12,13,22,14,21,11,18,1,0,0,11⟩, ⟨18,14,1,15,20,20,11,18,5,1,19,7,6,21,6,19⟩, ⟨19,6,3,6,6,10,19,20,13,7,5,0,0,5,22,5⟩, ⟨22,13,21,5,6,21,0,1,20,16,7,19,0,18,16,7⟩, ⟨17,6,4,14,6,1,21,3,19,21,22,1,16,7,20,22⟩, ⟨12,6,16,9,18,22,18,4,1,12,0,19,13,17,22,0⟩, ⟨4,15,11,5,11,10,5,17,2,9,9,10,14,17,3,9⟩, ⟨1,14,5,14,18,9,16,15,21,4,0,3,4,12,18,0⟩, ⟨18,17,5,14,7,5,16,15,18,3,19,17,10,12,20,19⟩, ⟨11,22,14,18,10,3,9,5,22,10,8,0,15,1,0,3⟩, ⟨4,11,5,7,21,19,7,3,14,9,10,22,17,5,18,12⟩, ⟨6,6,16,1,15,16,10,13,15,19,5,3,16,13,17,5⟩, ⟨19,12,18,17,4,13,14,2,10,20,15,19,5,19,19,15⟩]),
  ([1, 3, 4, 7, 8, 9, 10, 11, 13, 14, 15, 18, 19, 20, 21, 22], [⟨11,0,4,11,13,2,3,14,22,20,12,22,7,14,10,12⟩, ⟨2,9,4,3,4,6,7,10,8,9,6,11,2,2,5,6⟩, ⟨10,16,1,20,7,6,18,15,1,7,16,14,22,20,21,16⟩, ⟨22,21,3,11,21,2,21,9,0,11,8,7,5,13,22,8⟩, ⟨3,16,22,12,7,0,12,1,12,1,2,19,13,6,17,2⟩, ⟨21,11,19,6,12,2,0,6,15,6,0,0,9,5,0,0⟩, ⟨11,1,5,18,21,2,16,11,13,9,4,15,0,12,11,4⟩, ⟨18,11,11,0,2,7,9,9,19,12,12,22,21,8,10,12⟩, ⟨7,18,20,10,10,17,5,7,14,7,1,21,22,1,20,1⟩, ⟨1,18,16,16,12,10,0,6,0,0,0,0,0,0,0,0⟩, ⟨5,9,8,22,14,15,6,5,5,13,18,10,8,5,15,18⟩, ⟨17,7,21,17,0,4,16,10,17,5,17,14,10,9,7,17⟩, ⟨12,10,8,10,17,5,12,22,21,21,22,1,16,1,17,17⟩, ⟨4,17,8,14,12,19,10,1,13,22,7,0,13,9,20,9⟩, ⟨21,18,6,20,18,9,20,17,1,3,11,1,16,9,13,11⟩, ⟨7,2,14,16,11,13,16,9,10,8,2,19,12,18,17,2⟩]),
  ([2, 3, 4, 5, 7, 8, 9, 12, 14, 15, 16, 17, 18, 19, 20, 23], [⟨4,14,10,20,16,3,2,13,3,8,5,13,17,3,8,5⟩, ⟨18,8,15,20,3,6,0,4,16,16,4,15,14,19,11,4⟩, ⟨0,8,15,13,3,3,14,15,19,22,0,0,9,21,0,0⟩, ⟨4,8,8,14,21,4,1,5,7,14,21,4,9,0,6,21⟩, ⟨10,20,1,10,3,13,21,16,2,18,3,17,7,0,14,3⟩, ⟨12,6,2,5,15,13,3,3,2,19,16,14,0,19,21,16⟩, ⟨17,11,0,4,20,6,15,20,15,6,16,14,21,14,21,16⟩, ⟨6,5,3,7,10,8,18,22,3,6,20,6,18,9,9,20⟩, ⟨19,13,16,3,15,19,7,21,15,6,6,11,0,6,5,6⟩, ⟨10,15,8,9,22,11,11,3,22,4,17,12,18,19,18,17⟩, ⟨9,7,7,22,1,5,13,10,1,7,16,14,10,8,21,16⟩, ⟨3,22,4,18,19,8,13,0,1,7,13,20,0,0,7,13⟩, ⟨0,5,14,6,8,2,10,14,19,8,21,6,5,13,18,21⟩, ⟨7,12,10,3,22,6,13,20,14,13,13,19,9,19,21,8⟩, ⟨18,13,16,17,0,5,1,1,19,7,5,4,6,19,3,7⟩, ⟨4,4,4,22,2,22,5,20,6,22,20,6,4,1,9,20⟩]),
  ([2, 3, 4, 5, 6, 7, 9, 11, 12, 13, 15, 16, 17, 18, 19, 21], [⟨5,16,16,12,6,22,21,2,19,8,18,20,11,13,18,3⟩, ⟨21,16,3,0,17,5,4,21,9,16,10,0,16,0,22,3⟩, ⟨18,20,2,0,12,13,18,14,2,1,22,15,11,11,0,14⟩, ⟨16,6,20,2,10,21,10,22,21,0,17,4,11,18,11,6⟩, ⟨16,7,8,2,4,4,17,7,4,2,7,3,22,19,14,16⟩, ⟨21,2,4,16,9,18,10,4,11,18,10,8,5,17,6,14⟩, ⟨2,18,4,13,22,0,12,20,1,10,15,14,9,14,5,18⟩, ⟨18,15,13,11,20,2,10,17,22,21,6,22,5,1,6,1⟩, ⟨11,6,7,18,10,6,0,8,0,9,22,16,6,15,21,1⟩, ⟨2,16,20,21,8,8,17,4,16,17,7,10,11,10,0,17⟩, ⟨12,5,17,3,21,9,13,11,21,20,18,22,22,2,14,0⟩, ⟨3,7,15,17,9,15,1,22,12,4,7,2,6,10,16,6⟩, ⟨7,9,1,17,17,3,13,16,21,8,20,16,12,20,12,5⟩, ⟨2,10,11,15,0,8,20,20,18,14,10,19,12,20,0,12⟩, ⟨18,6,7,12,10,14,9,8,20,13,18,15,2,21,17,4⟩, ⟨16,8,17,13,12,22,14,19,5,8,1,19,19,8,1,4⟩]),
  ([3, 4, 5, 6, 7, 8, 10, 11, 13, 15, 16, 17, 18, 19, 20, 23], [⟨4,10,2,5,11,9,0,3,1,8,11,1,12,1,13,11⟩, ⟨19,0,20,7,0,18,15,11,19,0,6,11,0,13,5,6⟩, ⟨20,20,8,8,15,22,21,2,20,20,1,21,7,21,20,1⟩, ⟨11,16,18,15,3,0,8,20,9,10,18,10,15,14,15,18⟩, ⟨6,20,13,13,11,13,20,12,8,7,15,16,22,8,1,15⟩, ⟨1,11,8,1,0,1,5,6,10,18,4,15,4,20,11,4⟩, ⟨15,16,10,2,9,2,10,20,20,4,4,15,4,17,11,4⟩, ⟨16,4,8,5,1,6,20,5,19,6,1,21,12,6,20,1⟩, ⟨1,15,11,1,12,8,10,9,2,8,3,17,12,14,14,3⟩, ⟨2,3,12,8,5,8,13,8,21,8,1,21,12,1,20,1⟩, ⟨19,7,10,1,6,9,5,11,20,0,2,19,0,16,17,2⟩, ⟨6,18,11,20,7,4,5,22,5,2,12,22,3,10,10,12⟩, ⟨13,18,16,13,2,6,9,14,19,22,17,14,1,0,7,17⟩, ⟨4,11,5,1,21,19,7,11,16,19,10,2,13,14,7,5⟩, ⟨20,21,21,3,0,6,10,8,20,21,8,21,0,12,17,10⟩, ⟨12,20,11,3,7,14,16,9,9,18,15,16,4,11,1,15⟩]),
  ([0, 2, 4, 5, 7, 8, 9, 10, 11, 12, 13, 15, 18, 20, 21, 23], [⟨15,15,17,8,3,9,2,15,21,17,5,7,13,7,0,21⟩, ⟨21,5,2,2,14,4,9,11,19,15,16,12,3,14,3,6⟩, ⟨19,14,0,18,21,19,11,19,22,0,11,11,17,17,11,15⟩, ⟨17,15,10,14,11,15,4,3,21,4,10,14,4,2,0,19⟩, ⟨3,12,10,1,15,11,5,11,9,12,15,19,7,10,5,7⟩, ⟨16,10,10,18,8,2,9,20,2,14,22,17,12,12,0,5⟩, ⟨9,2,7,11,12,9,2,21,16,18,20,18,6,6,2,11⟩, ⟨13,2,4,1,15,5,20,15,10,17,7,7,4,19,7,20⟩, ⟨9,7,2,13,7,18,17,6,14,21,1,0,8,13,15,11⟩, ⟨13,17,7,14,11,5,18,14,21,10,0,20,3,4,19,8⟩, ⟨8,6,17,5,3,0,16,7,5,4,18,19,19,6,4,17⟩, ⟨19,21,20,12,3,10,11,7,9,7,2,12,17,13,0,13⟩, ⟨0,6,10,22,12,19,14,14,15,14,19,5,15,9,2,17⟩, ⟨22,12,9,2,4,22,3,14,11,18,2,17,12,21,6,16⟩, ⟨19,16,5,11,14,13,7,7,2,15,21,8,4,5,19,18⟩, ⟨9,9,14,0,12,10,11,6,21,18,18,18,13,7,18,12⟩]),
  ([0, 2, 4, 6, 8, 9, 10, 11, 12, 13, 17, 18, 19, 21, 22, 23], [⟨1,20,22,18,21,7,2,12,20,10,13,1,6,2,22,7⟩, ⟨19,3,0,6,12,10,19,14,19,17,0,20,15,8,6,16⟩, ⟨21,3,14,8,2,0,21,17,22,8,4,16,4,14,9,14⟩, ⟨3,18,10,17,18,7,2,10,14,10,17,8,1,21,3,0⟩, ⟨20,20,2,20,5,10,20,7,20,10,16,2,19,3,22,11⟩, ⟨12,9,8,21,17,3,12,13,21,14,11,13,17,2,12,16⟩, ⟨18,17,16,15,5,1,19,9,7,19,8,12,21,16,12,12⟩, ⟨16,6,22,11,17,7,22,11,22,3,21,12,1,8,13,9⟩, ⟨15,4,1,5,21,5,16,20,4,22,2,3,0,7,3,3⟩, ⟨2,22,21,6,10,0,13,22,19,1,10,1,6,20,20,13⟩, ⟨8,20,18,11,8,18,9,6,5,17,5,17,5,10,0,22⟩, ⟨8,20,3,1,13,12,11,8,1,18,5,7,13,16,13,17⟩, ⟨18,19,15,2,15,4,11,10,4,9,16,13,21,7,12,11⟩, ⟨18,2,22,3,0,17,12,0,13,2,20,9,2,5,3,4⟩, ⟨3,8,18,14,20,21,7,13,13,12,21,7,17,21,0,5⟩, ⟨21,10,13,21,13,5,11,2,4,8,3,2,17,13,21,14⟩])
]

theorem certsB2_ok : checkCertList rowCA certsB2 = true := rfl

end Gupb24
-- ===== END Gupb24/CertB2.lean =====

-- ===== BEGIN Gupb24/CertB3.lean =====
namespace Gupb24

def certsB3 : List (List Nat × List Vec16) := [
  ([0, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17, 18, 19, 20, 21, 22], [⟨6,8,2,20,19,10,11,10,12,12,21,4,12,8,6,21⟩, ⟨5,21,4,15,2,14,4,7,16,13,3,17,10,6,14,3⟩, ⟨2,5,22,21,1,6,20,14,4,14,6,11,1,8,5,6⟩, ⟨19,22,8,15,6,7,9,3,14,14,21,4,11,11,6,21⟩, ⟨14,8,20,3,22,8,2,0,18,4,15,16,20,17,1,15⟩, ⟨12,14,7,12,5,6,3,4,9,13,20,6,20,8,9,20⟩, ⟨19,5,15,22,11,7,13,9,20,21,12,22,10,12,10,12⟩, ⟨2,4,1,8,22,9,18,5,5,6,1,21,8,12,20,1⟩, ⟨17,15,12,12,11,20,0,21,4,14,2,19,17,20,17,2⟩, ⟨14,8,18,12,8,22,20,12,16,17,16,14,15,17,21,16⟩, ⟨22,17,15,17,1,14,17,2,3,12,4,15,0,20,11,4⟩, ⟨18,3,21,16,18,8,19,2,20,12,1,0,12,12,9,1⟩, ⟨0,5,2,11,4,14,15,7,21,19,7,8,9,9,16,2⟩, ⟨19,2,19,13,20,2,19,11,4,15,8,21,13,11,17,10⟩, ⟨20,19,20,14,15,8,20,4,3,0,4,15,4,4,11,4⟩, ⟨17,19,9,14,8,12,9,1,17,19,15,16,16,1,1,15⟩]),
  ([0, 3, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 20, 22, 23], [⟨21,11,3,5,7,2,21,15,22,3,21,19,7,14,3,4⟩, ⟨22,5,19,17,15,4,9,14,0,2,11,17,21,4,19,22⟩, ⟨6,3,1,21,11,12,22,2,20,9,5,7,1,13,0,21⟩, ⟨17,5,6,0,12,21,16,3,11,12,19,21,1,12,14,15⟩, ⟨7,17,20,10,11,19,18,14,21,21,11,5,13,7,3,8⟩, ⟨5,14,17,22,15,6,9,15,3,10,0,15,6,2,20,6⟩, ⟨1,10,22,1,8,0,3,16,0,13,17,11,2,4,9,12⟩, ⟨4,2,21,0,16,6,10,22,4,5,18,3,17,22,21,6⟩, ⟨11,18,20,15,5,12,9,13,22,4,16,1,0,5,19,20⟩, ⟨1,10,1,5,7,14,9,12,1,18,6,15,20,1,18,3⟩, ⟨19,10,20,12,16,8,14,1,10,8,7,13,5,9,15,4⟩, ⟨14,22,18,20,4,19,8,17,20,5,0,17,18,2,15,16⟩, ⟨18,10,11,7,20,2,0,6,6,12,21,20,19,0,6,22⟩, ⟨6,16,9,17,16,16,13,9,1,12,5,13,11,4,15,6⟩, ⟨0,10,15,14,8,17,12,20,15,16,13,1,17,6,20,10⟩, ⟨16,11,20,16,16,12,6,21,10,12,16,12,10,22,3,6⟩]),
  ([0, 2, 3, 6, 7, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23], [⟨2,18,13,1,0,5,7,8,13,7,4,8,15,18,15,4⟩, ⟨17,14,16,6,2,13,8,14,3,7,1,16,4,0,13,1⟩, ⟨22,10,22,1,14,18,6,7,7,6,15,22,6,6,14,15⟩, ⟨2,5,10,12,4,21,21,10,13,1,21,8,19,20,7,21⟩, ⟨13,3,4,22,5,20,9,8,16,21,12,1,22,8,22,12⟩, ⟨15,2,3,11,2,12,21,9,8,4,3,9,22,2,12,3⟩, ⟨1,17,7,20,6,13,2,22,9,6,4,12,11,20,16,4⟩, ⟨20,20,3,10,15,15,12,14,17,3,15,14,19,2,12,15⟩, ⟨1,4,16,10,10,9,3,3,17,15,4,14,11,21,5,4⟩, ⟨5,5,14,19,22,15,3,22,14,9,1,6,11,9,22,1⟩, ⟨0,1,4,20,14,11,10,7,9,3,8,15,1,21,1,8⟩, ⟨6,22,2,20,21,16,0,20,15,2,8,5,12,21,7,3⟩, ⟨15,22,16,12,19,22,5,17,18,4,22,12,16,8,20,1⟩, ⟨8,3,4,10,11,19,15,2,11,14,18,6,5,11,14,18⟩, ⟨1,13,15,12,16,16,0,12,15,9,22,20,19,7,19,22⟩, ⟨1,5,17,14,21,13,9,0,19,3,5,3,6,15,17,5⟩]),
  ([0, 2, 3, 4, 6, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23], [⟨11,16,0,0,1,17,0,0,0,0,2,8,2,17,10,16⟩, ⟨20,13,20,20,14,7,21,18,4,0,5,7,22,6,0,21⟩, ⟨16,13,8,8,8,6,13,21,11,16,17,11,20,11,9,12⟩, ⟨11,5,7,7,14,3,20,4,16,21,19,13,17,20,11,21⟩, ⟨19,19,7,7,20,15,20,4,16,3,18,10,16,13,15,18⟩, ⟨19,10,6,6,15,7,4,10,12,12,22,11,6,11,15,21⟩, ⟨18,20,1,1,15,1,16,17,7,5,15,3,16,9,22,19⟩, ⟨15,13,20,13,9,16,13,3,11,17,5,10,2,2,4,13⟩, ⟨20,17,17,8,4,14,14,14,10,5,22,13,17,6,10,8⟩, ⟨6,4,18,13,21,5,0,3,11,8,14,12,11,16,19,7⟩, ⟨21,16,14,14,5,21,17,8,15,17,7,10,18,7,11,12⟩, ⟨9,1,22,22,0,17,7,6,18,20,6,21,1,14,3,10⟩, ⟨1,8,19,19,1,9,5,1,10,16,5,19,8,21,10,2⟩, ⟨0,19,6,6,7,18,4,10,16,17,18,17,12,17,16,8⟩, ⟨12,12,5,5,1,15,11,16,7,1,19,13,10,0,11,21⟩, ⟨6,8,17,17,4,15,19,13,5,13,17,3,18,14,6,18⟩]),
  ([0, 2, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 16, 20, 21, 22], [⟨6,10,6,6,18,7,4,10,0,2,2,14,21,13,3,21⟩, ⟨5,14,22,22,8,15,7,6,10,14,2,13,17,20,12,0⟩, ⟨15,5,3,3,8,1,2,5,2,6,3,11,6,9,8,7⟩, ⟨18,14,13,13,7,19,1,14,2,16,5,17,13,3,2,1⟩, ⟨18,13,18,18,8,13,12,7,9,10,2,9,20,11,20,15⟩, ⟨3,9,15,15,0,12,10,2,15,12,16,6,16,3,11,18⟩, ⟨12,9,2,2,9,5,9,11,6,5,19,12,0,1,14,13⟩, ⟨13,19,5,5,22,21,11,16,7,17,6,21,17,10,15,7⟩, ⟨17,19,12,12,3,0,8,20,15,6,0,15,18,20,5,4⟩, ⟨16,10,14,7,0,15,9,16,17,18,15,8,14,18,2,20⟩, ⟨3,20,21,12,12,21,9,13,6,20,2,21,2,18,2,3⟩, ⟨4,11,2,20,14,13,20,7,20,0,3,0,22,2,1,21⟩, ⟨5,14,22,22,8,15,7,6,20,0,2,15,8,18,3,11⟩, ⟨17,6,19,19,15,4,5,1,5,15,7,12,21,13,8,7⟩, ⟨21,7,6,6,11,11,4,10,19,21,11,12,16,19,22,8⟩, ⟨21,5,0,0,4,1,0,0,9,10,1,1,17,7,11,2⟩]),
  ([0, 2, 3, 5, 6, 8, 9, 11, 12, 14, 15, 17, 19, 21, 22, 23], [⟨4,20,5,22,12,4,0,9,14,4,0,8,4,14,4,9⟩, ⟨12,13,15,9,2,14,22,18,6,17,22,22,15,20,2,18⟩, ⟨14,3,22,1,12,3,3,16,18,1,13,13,2,2,14,15⟩, ⟨18,7,2,8,22,8,20,18,6,13,1,11,18,5,1,13⟩, ⟨18,17,5,4,8,7,13,11,8,6,7,19,14,1,14,21⟩, ⟨3,20,8,7,6,17,15,16,9,19,11,11,0,4,9,22⟩, ⟨11,20,5,18,15,14,8,12,6,2,15,21,14,21,22,9⟩, ⟨6,8,5,17,9,21,10,7,9,10,1,0,5,13,9,1⟩, ⟨8,21,18,7,6,6,12,18,6,11,4,17,12,7,11,19⟩, ⟨11,13,2,8,18,2,21,16,4,0,3,20,12,12,19,2⟩, ⟨4,4,2,17,22,1,2,17,16,14,5,19,17,19,19,19⟩, ⟨11,9,14,0,11,4,22,7,0,4,22,17,3,5,13,7⟩, ⟨14,13,18,12,17,5,1,0,2,18,11,1,7,13,13,8⟩, ⟨14,16,2,17,16,8,2,17,8,9,8,1,9,1,8,15⟩, ⟨0,0,4,15,21,18,19,8,12,22,12,21,4,0,18,6⟩, ⟨10,6,16,17,12,22,1,1,17,12,2,22,18,19,12,2⟩]),
  ([0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 14, 15, 16, 18, 19, 21], [⟨5,6,19,3,7,21,14,13,13,4,7,19,18,6,5,15⟩, ⟨4,2,14,22,9,12,1,2,16,10,11,10,12,0,18,9⟩, ⟨11,19,6,3,2,0,10,18,3,12,18,22,14,1,14,0⟩, ⟨8,17,0,10,5,6,3,4,16,16,6,15,15,8,20,0⟩, ⟨15,9,13,19,1,3,12,21,17,13,4,5,19,3,8,19⟩, ⟨17,11,6,12,8,6,15,17,16,18,10,8,10,20,6,14⟩, ⟨8,6,12,13,0,11,6,2,18,9,9,3,18,19,0,12⟩, ⟨13,13,11,19,22,14,22,20,17,20,17,3,8,13,13,19⟩, ⟨19,3,14,18,17,13,9,5,18,5,15,5,18,6,0,20⟩, ⟨12,19,5,19,5,12,7,14,2,6,4,16,1,10,9,14⟩, ⟨15,3,16,0,17,13,13,6,8,6,15,11,3,17,11,11⟩, ⟨12,11,20,1,15,15,13,15,1,8,11,21,13,22,19,4⟩, ⟨13,12,17,5,12,9,20,22,20,8,14,7,8,18,3,19⟩, ⟨0,10,19,0,11,4,20,21,16,9,11,21,10,9,12,7⟩, ⟨22,7,18,8,3,0,9,3,3,20,4,3,22,16,1,4⟩, ⟨2,16,13,4,20,12,19,15,19,16,20,6,1,3,9,20⟩]),
  ([0, 2, 3, 4, 5, 6, 7, 9, 12, 13, 15, 16, 17, 20, 22, 23], [⟨5,22,8,3,19,11,1,17,13,4,21,18,12,17,22,15⟩, ⟨13,4,12,14,20,5,22,17,2,12,19,1,11,9,1,17⟩, ⟨19,12,0,5,19,13,12,4,21,14,2,9,12,0,11,0⟩, ⟨8,3,13,3,5,9,0,6,10,22,9,16,2,6,8,11⟩, ⟨3,9,17,16,17,2,12,3,7,9,5,7,17,15,7,2⟩, ⟨22,18,13,21,11,15,11,2,10,5,10,4,14,6,9,19⟩, ⟨11,4,17,18,10,9,3,0,1,0,22,3,21,15,5,0⟩, ⟨16,4,16,8,12,22,16,8,21,0,9,14,9,0,8,8⟩, ⟨21,13,2,10,9,15,14,8,0,14,1,21,18,14,17,19⟩, ⟨5,3,6,4,22,17,2,12,19,11,14,16,18,4,13,3⟩, ⟨20,19,4,13,9,14,12,20,10,19,15,10,3,12,4,11⟩, ⟨10,6,2,10,3,18,19,22,0,18,5,14,1,15,19,21⟩, ⟨1,14,20,14,2,20,2,4,16,16,10,2,9,21,13,15⟩, ⟨20,14,8,8,0,11,13,21,15,22,22,1,3,3,18,8⟩, ⟨7,18,0,22,16,18,16,13,13,2,6,19,20,17,2,13⟩, ⟨19,0,11,17,21,14,11,17,22,6,16,10,17,5,4,20⟩]),
  ([0, 3, 4, 5, 6, 7, 9, 10, 12, 13, 14, 17, 18, 19, 21, 23], [⟨16,16,7,7,3,19,20,4,1,2,16,11,14,16,4,9⟩, ⟨10,16,10,10,7,19,22,9,12,21,20,19,2,5,6,12⟩, ⟨19,2,19,19,12,17,5,1,13,14,16,20,2,1,9,7⟩, ⟨13,18,7,7,9,1,20,4,15,5,4,11,14,11,19,10⟩, ⟨19,18,1,1,13,19,16,17,6,1,10,10,17,11,2,11⟩, ⟨18,22,17,17,3,4,19,13,21,3,18,4,14,1,4,4⟩, ⟨16,14,1,1,19,9,16,17,12,14,4,18,9,7,5,11⟩, ⟨16,6,0,0,14,15,0,0,16,15,14,0,1,9,17,18⟩, ⟨1,11,8,1,0,1,5,6,16,19,15,7,10,15,19,17⟩, ⟨16,11,11,2,5,17,10,4,7,3,0,16,9,3,14,22⟩, ⟨2,5,15,10,14,5,21,21,19,10,5,19,4,1,19,19⟩, ⟨17,15,0,0,12,3,0,0,22,7,21,0,21,2,14,4⟩, ⟨6,13,15,15,17,22,10,2,13,8,7,14,2,4,8,14⟩, ⟨7,21,12,12,0,5,8,20,5,19,15,7,3,13,8,22⟩, ⟨8,15,13,13,3,10,1,14,17,18,9,15,22,9,22,17⟩, ⟨12,12,11,11,8,20,15,3,14,6,11,11,14,2,16,19⟩]),
  ([0, 1, 4, 7, 8, 9, 12, 13, 15, 16, 17, 19, 20, 21, 22, 23], [⟨7,11,12,5,3,21,5,19,1,3,1,13,6,10,18,1⟩, ⟨5,21,13,21,22,22,11,2,19,5,10,18,18,21,14,10⟩, ⟨14,20,22,17,3,11,18,2,21,8,22,9,13,1,22,22⟩, ⟨16,21,16,4,17,13,11,14,20,12,0,13,12,18,9,0⟩, ⟨16,7,15,2,19,16,11,10,4,16,17,3,7,15,10,17⟩, ⟨14,10,13,22,20,19,18,12,10,15,20,1,19,0,2,20⟩, ⟨11,4,21,20,3,18,2,11,4,5,18,22,8,5,18,18⟩, ⟨17,4,14,15,17,0,13,17,4,6,10,2,14,13,10,10⟩, ⟨11,19,7,22,0,8,10,16,16,4,4,5,1,19,20,4⟩, ⟨20,5,8,18,22,20,14,6,10,5,11,4,8,3,8,11⟩, ⟨16,8,10,5,7,22,10,5,20,2,21,18,17,2,21,21⟩, ⟨17,15,3,1,18,6,11,8,5,0,8,19,8,5,22,3⟩, ⟨19,18,15,12,12,9,12,18,13,19,3,0,2,16,7,5⟩, ⟨18,17,22,10,20,6,15,1,21,21,10,4,17,5,22,10⟩, ⟨11,4,9,7,14,20,15,18,11,3,11,3,10,6,2,11⟩, ⟨19,16,20,12,3,17,11,7,18,17,3,19,2,16,3,3⟩]),
  ([0, 1, 3, 5, 6, 8, 10, 13, 14, 15, 16, 17, 18, 19, 22, 23], [⟨16,1,2,2,3,8,9,11,17,18,13,21,18,0,5,0⟩, ⟨22,13,9,16,19,8,14,7,16,14,13,12,0,4,0,2⟩, ⟨1,7,11,2,0,10,8,10,15,12,5,17,4,22,0,22⟩, ⟨3,14,15,3,4,12,16,19,8,3,13,0,18,0,1,20⟩, ⟨17,19,6,2,15,10,6,8,5,14,14,11,21,8,18,13⟩, ⟨11,13,14,12,8,21,18,7,19,10,13,4,15,1,16,14⟩, ⟨5,22,19,19,2,21,5,1,22,11,7,4,0,14,12,3⟩, ⟨1,14,19,19,13,7,7,18,2,16,16,9,0,1,8,12⟩, ⟨1,0,22,22,18,16,4,16,7,10,1,0,16,5,16,21⟩, ⟨9,19,15,5,21,17,15,20,11,16,0,6,6,14,11,14⟩, ⟨13,8,7,13,14,11,17,7,13,14,8,21,11,7,17,10⟩, ⟨9,4,10,12,16,7,21,10,4,17,4,13,1,10,15,7⟩, ⟨18,10,15,17,0,7,9,3,11,11,5,6,13,10,15,7⟩, ⟨9,7,2,4,20,4,8,12,13,17,10,12,7,20,10,13⟩, ⟨8,4,10,2,12,10,3,5,10,0,11,9,10,14,20,22⟩, ⟨1,4,12,15,19,3,18,10,20,5,17,5,13,1,9,16⟩]),
  ([0, 1, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23], [⟨19,8,9,9,22,9,6,15,18,19,1,1,21,3,14,8⟩, ⟨7,20,13,13,8,11,1,14,13,5,20,4,1,16,13,0⟩, ⟨14,13,3,3,20,6,2,5,7,9,0,0,1,21,0,0⟩, ⟨11,5,17,17,22,3,19,13,2,21,7,4,21,7,12,3⟩, ⟨11,18,22,22,6,6,7,6,22,20,3,5,11,5,15,21⟩, ⟨18,7,13,6,11,2,16,22,16,20,1,5,3,18,6,2⟩, ⟨6,11,9,0,20,10,1,16,4,22,21,3,4,8,8,11⟩, ⟨18,15,22,17,14,4,18,2,3,4,11,7,4,2,1,2⟩, ⟨4,20,11,11,11,13,15,3,0,0,7,14,7,8,15,11⟩, ⟨15,18,9,9,6,17,6,15,2,17,14,1,7,14,15,5⟩, ⟨21,17,14,14,4,11,17,8,15,22,20,22,7,13,0,19⟩, ⟨10,4,14,14,21,1,17,8,16,7,5,19,19,0,12,22⟩, ⟨22,14,10,10,13,18,22,9,19,18,19,17,21,5,6,22⟩, ⟨5,17,14,14,7,21,17,8,12,0,6,10,18,7,7,19⟩, ⟨17,15,12,12,17,4,8,20,1,12,10,9,19,17,4,1⟩, ⟨1,11,13,13,17,16,1,14,6,6,19,1,22,21,3,18⟩]),
  ([0, 1, 3, 4, 6, 8, 9, 10, 11, 12, 13, 16, 20, 21, 22, 23], [⟨18,18,2,13,12,14,17,6,8,19,20,21,6,2,8,14⟩, ⟨21,16,9,19,2,7,7,0,6,6,13,8,0,21,21,3⟩, ⟨6,16,22,16,2,5,11,15,7,2,20,7,8,14,17,8⟩, ⟨17,8,13,11,0,19,10,17,1,13,8,13,16,4,0,11⟩, ⟨14,11,4,6,1,12,9,19,11,12,20,6,0,17,4,4⟩, ⟨3,19,17,9,20,22,9,2,1,10,2,14,14,6,22,22⟩, ⟨6,11,9,18,16,2,0,13,15,4,8,20,3,7,10,19⟩, ⟨11,9,22,4,7,11,19,10,15,18,14,10,3,2,14,11⟩, ⟨16,17,14,8,11,11,21,17,19,19,6,13,9,16,19,17⟩, ⟨7,9,3,18,16,7,10,3,2,21,12,22,0,1,7,7⟩, ⟨14,17,14,14,7,13,6,7,19,4,19,1,22,7,20,18⟩, ⟨0,5,18,12,17,15,16,16,9,4,17,20,11,18,2,10⟩, ⟨13,8,0,4,15,13,5,17,15,22,0,6,11,21,8,4⟩, ⟨5,15,7,14,22,10,0,5,6,8,11,13,9,18,11,18⟩, ⟨5,12,22,11,16,12,22,11,21,1,2,22,10,4,13,19⟩, ⟨4,6,14,8,12,18,21,17,1,14,6,19,1,17,14,10⟩]),
  ([0, 1, 3, 4, 6, 8, 9, 10, 14, 15, 17, 18, 20, 21, 22, 23], [⟨13,10,8,20,5,1,22,5,17,19,10,17,22,5,4,11⟩, ⟨9,20,21,9,13,6,19,9,12,2,8,10,16,10,3,0⟩, ⟨20,2,5,22,2,19,17,4,11,0,18,14,1,0,5,15⟩, ⟨20,16,17,17,18,4,1,21,14,7,21,22,11,21,7,19⟩, ⟨4,14,22,5,2,14,15,22,12,2,19,19,3,0,19,5⟩, ⟨10,4,1,17,8,17,16,1,19,0,14,14,9,22,14,17⟩, ⟨3,12,12,0,1,19,15,11,21,2,20,22,17,11,15,8⟩, ⟨15,20,0,10,20,4,19,2,18,22,15,15,4,2,15,10⟩, ⟨10,16,5,14,5,21,11,8,1,13,3,7,6,18,16,22⟩, ⟨1,7,17,4,5,17,5,22,20,20,15,6,20,22,3,11⟩, ⟨17,18,11,22,20,19,16,12,3,18,14,9,18,12,15,15⟩, ⟨19,21,3,2,15,18,10,5,13,19,10,9,12,20,18,7⟩, ⟨6,9,14,17,1,1,5,18,0,1,13,16,1,1,1,17⟩, ⟨14,8,7,1,7,1,20,10,10,11,22,14,14,15,19,13⟩, ⟨17,4,17,14,2,15,22,7,17,19,7,0,19,4,13,8⟩, ⟨6,13,7,10,18,14,2,9,12,14,8,14,7,12,16,20⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 9, 10, 13, 15, 17, 19, 20, 21, 22], [⟨15,14,14,17,16,15,18,5,11,6,19,20,4,7,15,19⟩, ⟨7,9,3,12,0,0,3,18,12,8,15,9,22,18,5,15⟩, ⟨15,4,1,9,18,17,19,13,22,6,3,20,6,16,9,3⟩, ⟨11,16,22,6,14,12,13,20,19,10,15,7,12,14,16,15⟩, ⟨19,10,7,0,0,22,17,3,19,3,20,10,21,22,10,20⟩, ⟨3,4,1,9,4,12,11,9,16,16,17,7,20,20,11,17⟩, ⟨22,11,19,13,7,7,3,7,3,20,8,11,20,0,0,8⟩, ⟨5,19,6,11,4,13,20,16,7,7,20,5,1,2,3,20⟩, ⟨15,7,22,4,3,8,15,8,3,2,11,22,3,10,1,11⟩, ⟨10,16,7,22,20,3,15,0,18,19,2,15,20,21,16,2⟩, ⟨21,22,15,3,15,3,5,2,3,12,0,16,10,22,4,0⟩, ⟨10,15,19,16,3,14,8,6,10,12,4,18,15,12,6,4⟩, ⟨17,19,5,18,7,0,18,12,5,17,8,11,2,10,20,3⟩, ⟨10,21,19,10,8,21,3,22,2,15,7,0,22,11,20,9⟩, ⟨19,7,15,0,20,1,4,5,6,17,1,19,2,10,8,1⟩, ⟨13,21,12,20,3,15,16,7,9,12,3,15,4,17,2,3⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 11, 13, 14, 15, 16, 19, 20, 23], [⟨18,22,17,17,3,4,19,13,1,3,16,1,3,19,12,16⟩, ⟨15,13,15,4,5,0,4,8,14,20,12,4,22,2,17,12⟩, ⟨5,17,6,20,4,4,20,17,15,16,3,1,3,11,10,3⟩, ⟨10,14,9,20,20,7,12,9,1,8,3,2,10,9,16,3⟩, ⟨16,2,7,4,13,1,10,14,18,11,8,8,2,21,5,8⟩, ⟨1,12,18,21,9,5,22,20,18,11,11,1,6,9,13,11⟩, ⟨10,2,14,7,12,18,9,16,14,21,4,2,0,14,2,4⟩, ⟨9,7,11,12,3,21,3,15,9,8,0,15,3,9,21,0⟩, ⟨21,0,11,12,2,15,3,15,6,13,5,10,0,14,13,5⟩, ⟨2,5,15,10,9,21,3,5,0,19,11,10,19,0,21,11⟩, ⟨20,12,2,2,19,14,6,21,1,7,5,6,13,20,12,5⟩, ⟨11,1,14,17,15,1,4,21,0,9,21,3,1,1,0,21⟩, ⟨6,15,15,13,16,0,11,1,17,7,5,5,15,1,6,5⟩, ⟨13,17,22,22,15,11,7,6,16,19,15,4,17,16,18,10⟩, ⟨18,22,22,16,2,0,10,3,5,21,10,5,22,3,8,12⟩, ⟨15,15,0,5,7,13,9,14,13,6,6,8,15,7,10,6⟩]),
  ([0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 22], [⟨20,5,2,16,0,9,2,18,7,4,2,22,18,21,21,17⟩, ⟨18,6,1,18,12,18,19,14,0,17,20,5,10,3,0,15⟩, ⟨5,2,8,11,21,13,0,11,18,3,16,16,1,0,16,3⟩, ⟨18,13,10,21,8,1,5,3,2,10,14,3,1,11,7,8⟩, ⟨16,17,21,11,22,6,19,7,5,5,15,17,0,21,10,20⟩, ⟨6,8,5,8,3,16,21,6,21,19,16,1,11,11,19,20⟩, ⟨8,1,11,1,11,0,20,21,20,10,16,2,13,12,5,2⟩, ⟨11,21,13,9,18,21,3,12,10,5,19,21,2,21,14,15⟩, ⟨22,14,14,5,10,10,10,15,10,6,6,10,3,21,19,1⟩, ⟨4,14,9,11,15,12,5,16,13,20,20,7,14,6,18,2⟩, ⟨20,1,17,6,3,1,15,13,9,9,4,3,0,1,18,13⟩, ⟨16,15,6,22,9,7,16,5,20,10,4,21,16,6,19,11⟩, ⟨8,22,22,11,8,4,1,12,14,3,8,12,13,19,21,10⟩, ⟨13,9,2,22,17,0,22,21,15,18,22,2,10,19,20,12⟩, ⟨2,13,16,16,7,9,3,19,1,20,3,12,3,20,22,2⟩, ⟨8,19,15,21,16,15,7,5,10,5,2,22,8,3,21,17⟩]),
  ([0, 1, 2, 5, 8, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22, 23], [⟨22,13,1,1,1,1,16,17,8,19,17,3,1,2,6,18⟩, ⟨12,9,21,5,11,17,17,13,21,16,6,6,20,13,6,4⟩, ⟨12,22,1,21,22,21,18,10,10,4,19,8,6,21,12,19⟩, ⟨13,4,14,15,22,11,1,18,13,22,3,13,7,3,1,6⟩, ⟨17,18,9,7,16,19,15,18,5,4,20,16,9,3,7,1⟩, ⟨0,2,11,12,4,12,22,13,20,18,4,4,3,20,4,18⟩, ⟨13,11,4,8,17,3,18,2,9,11,9,16,20,11,3,18⟩, ⟨16,1,12,18,16,1,16,10,4,19,17,0,20,14,2,3⟩, ⟨11,12,7,2,8,21,8,0,22,21,15,16,10,14,1,15⟩, ⟨4,7,21,7,17,22,8,10,5,2,10,22,11,3,3,13⟩, ⟨21,9,20,17,12,8,0,11,19,8,17,10,4,2,0,7⟩, ⟨10,7,1,8,22,3,19,18,19,22,21,20,2,4,6,22⟩, ⟨4,9,14,11,6,18,19,1,0,18,7,2,21,10,15,19⟩, ⟨22,1,0,11,0,5,8,18,2,0,0,3,6,8,4,15⟩, ⟨5,21,16,13,8,10,5,12,10,17,10,20,17,3,8,3⟩, ⟨4,16,9,14,6,8,18,19,4,15,20,20,22,11,20,21⟩]),
  ([0, 1, 2, 5, 6, 7, 9, 10, 13, 14, 17, 18, 20, 21, 22, 23], [⟨15,13,11,2,20,16,8,10,16,20,12,9,9,5,8,16⟩, ⟨10,9,7,16,17,6,4,20,22,15,1,6,11,8,0,18⟩, ⟨0,17,20,1,18,20,19,20,18,5,8,16,7,14,11,7⟩, ⟨8,4,5,11,7,6,8,19,2,6,2,8,22,10,10,16⟩, ⟨16,2,19,3,12,13,13,16,10,1,18,9,12,2,6,13⟩, ⟨16,16,16,17,13,19,14,8,6,6,3,12,22,3,15,1⟩, ⟨17,20,2,8,10,13,6,14,17,14,8,15,15,17,2,2⟩, ⟨21,3,11,3,16,19,19,22,9,4,8,12,11,18,21,10⟩, ⟨15,17,17,15,11,21,22,6,7,5,2,7,0,2,1,11⟩, ⟨17,7,0,20,18,21,10,20,20,7,20,7,6,10,18,2⟩, ⟨0,19,20,21,21,7,9,7,13,17,22,22,10,18,22,7⟩, ⟨5,6,15,14,22,19,22,13,22,21,12,1,13,21,22,12⟩, ⟨11,16,13,10,6,5,14,1,4,22,6,16,18,17,11,9⟩, ⟨21,17,21,15,6,11,17,9,0,4,9,21,8,8,2,20⟩, ⟨6,13,19,14,6,17,19,10,4,20,21,7,11,16,10,13⟩, ⟨6,11,12,6,8,0,11,17,0,18,20,15,9,17,21,19⟩]),
  ([0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 19, 22, 23], [⟨3,0,16,15,14,1,5,14,2,7,6,11,17,4,10,17⟩, ⟨11,19,21,7,10,5,19,11,14,21,1,7,7,4,12,21⟩, ⟨21,11,10,11,1,8,20,14,18,9,5,14,15,22,8,1⟩, ⟨21,0,2,3,17,11,7,16,10,8,0,3,5,21,0,11⟩, ⟨16,0,15,4,13,22,9,16,21,14,22,8,20,21,13,20⟩, ⟨15,15,1,13,15,4,15,8,18,18,20,10,18,11,1,14⟩, ⟨12,6,2,4,19,18,5,21,2,8,10,19,17,0,12,20⟩, ⟨13,6,9,4,13,5,16,13,17,1,3,22,1,2,22,19⟩, ⟨18,21,18,1,9,2,0,14,13,10,19,19,9,14,21,4⟩, ⟨12,22,1,13,2,19,15,8,3,16,12,5,20,10,3,14⟩, ⟨16,0,3,19,2,4,17,13,12,5,9,2,6,16,16,19⟩, ⟨10,0,16,2,7,14,9,16,19,6,16,21,21,10,8,10⟩, ⟨5,0,17,17,15,7,19,13,21,3,9,7,22,5,16,22⟩, ⟨13,3,9,8,3,7,8,10,22,9,0,6,13,19,21,10⟩, ⟨14,0,0,20,19,15,6,8,22,13,2,18,11,14,1,3⟩, ⟨3,0,0,1,9,18,21,5,8,11,13,19,4,3,18,9⟩]),
  ([0, 1, 2, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 19, 22, 23], [⟨22,0,11,11,1,13,15,3,17,18,22,18,9,10,22,9⟩, ⟨12,19,0,21,22,9,1,22,8,16,19,16,17,7,8,15⟩, ⟨16,11,7,15,10,11,16,8,2,11,2,21,11,7,14,15⟩, ⟨21,0,7,7,17,11,20,4,10,8,1,11,5,21,12,5⟩, ⟨19,0,13,14,12,9,12,3,2,21,1,3,5,9,8,19⟩, ⟨0,15,6,19,5,11,9,5,15,0,7,15,7,14,4,15⟩, ⟨15,6,19,22,7,10,15,14,20,6,11,12,11,6,16,15⟩, ⟨3,6,19,22,1,10,15,14,19,16,5,16,5,19,20,1⟩, ⟨2,21,6,12,13,12,1,13,8,12,4,18,19,7,1,16⟩, ⟨20,22,9,8,15,3,18,3,0,21,10,6,9,13,0,18⟩, ⟨13,0,12,19,2,7,18,6,3,16,11,4,3,15,4,16⟩, ⟨7,0,16,21,12,21,9,20,12,19,19,22,16,5,11,16⟩, ⟨13,0,4,3,16,9,7,10,4,17,14,12,2,13,7,17⟩, ⟨4,3,10,10,21,12,22,9,16,17,7,6,6,20,17,3⟩, ⟨5,0,18,22,12,0,10,9,6,11,1,22,14,12,1,15⟩, ⟨14,0,0,1,20,2,11,12,4,18,19,5,6,4,17,19⟩]),
  ([0, 1, 2, 3, 4, 7, 8, 11, 14, 16, 17, 18, 19, 21, 22, 23], [⟨12,14,21,20,5,1,21,15,11,11,22,6,3,9,18,16⟩, ⟨21,18,7,18,6,12,7,9,4,22,21,1,9,12,12,14⟩, ⟨21,17,22,19,13,16,16,5,14,22,21,14,8,22,9,6⟩, ⟨3,22,4,5,6,22,3,20,19,0,19,0,14,13,5,8⟩, ⟨14,2,5,2,14,12,18,21,14,3,8,21,0,12,17,10⟩, ⟨22,16,3,12,1,7,18,17,12,18,14,2,8,20,13,15⟩, ⟨2,1,0,12,1,18,18,3,12,13,4,11,3,0,19,10⟩, ⟨17,10,13,10,0,11,9,16,21,5,1,1,21,14,14,8⟩, ⟨9,21,17,0,17,22,0,19,3,14,0,19,6,0,8,6⟩, ⟨20,22,4,20,9,12,12,1,16,14,0,12,16,4,22,5⟩, ⟨15,8,17,1,21,15,7,19,11,18,2,14,19,1,4,21⟩, ⟨20,2,16,20,12,9,8,0,22,17,22,13,16,11,20,20⟩, ⟨22,19,20,10,12,4,19,11,0,3,8,8,11,22,9,0⟩, ⟨13,0,22,7,21,13,1,16,6,19,7,12,0,9,19,14⟩, ⟨1,11,0,21,22,6,22,5,11,1,2,17,15,8,21,5⟩, ⟨2,8,2,17,9,0,6,5,4,21,21,4,20,17,6,21⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 12, 15, 16, 19, 20, 21], [⟨11,20,0,6,5,5,19,14,13,6,4,17,9,6,0,4⟩, ⟨11,15,7,10,12,0,21,5,13,1,2,22,0,19,12,2⟩, ⟨4,10,5,11,8,14,20,4,5,3,5,1,4,3,5,5⟩, ⟨10,7,4,18,15,17,3,20,15,18,11,9,16,1,15,11⟩, ⟨19,12,6,8,5,14,15,13,0,7,12,12,8,20,19,12⟩, ⟨6,20,12,9,19,10,14,5,7,16,6,21,11,5,19,6⟩, ⟨13,3,11,17,15,0,6,4,2,12,2,5,2,8,2,2⟩, ⟨1,10,13,11,7,3,11,15,12,3,17,4,17,20,16,17⟩, ⟨0,12,9,18,17,15,11,14,3,14,15,12,21,1,0,15⟩, ⟨20,18,5,7,5,16,14,12,8,10,18,19,16,10,0,18⟩, ⟨3,21,18,22,10,4,17,0,19,1,0,22,12,22,17,0⟩, ⟨14,2,20,4,18,6,6,9,11,0,8,5,3,18,10,8⟩, ⟨10,9,17,4,14,8,1,13,4,5,7,8,8,5,19,7⟩, ⟨14,4,17,12,17,20,13,20,0,10,1,5,18,22,13,19⟩, ⟨5,13,20,18,20,6,22,14,7,22,1,18,16,8,5,3⟩, ⟨14,0,4,12,19,15,14,15,22,13,12,6,11,14,6,12⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 17, 20, 21, 23], [⟨1,12,20,0,12,20,15,10,3,17,12,4,12,7,8,20⟩, ⟨19,18,2,5,1,20,3,3,22,15,18,21,4,15,4,20⟩, ⟨5,9,10,21,16,11,0,18,7,7,10,7,18,13,3,2⟩, ⟨4,13,22,12,13,12,4,2,3,17,6,2,1,10,16,7⟩, ⟨9,16,2,16,21,22,4,12,21,14,20,13,20,5,9,19⟩, ⟨18,11,0,17,21,8,12,16,22,6,11,19,11,2,15,3⟩, ⟨18,7,14,16,15,5,13,18,12,0,6,2,0,2,3,16⟩, ⟨18,15,21,14,9,15,5,0,22,2,18,4,17,10,13,21⟩, ⟨2,13,14,22,13,5,1,2,15,4,20,16,15,15,18,4⟩, ⟨16,3,21,18,20,1,21,17,2,15,2,13,6,16,13,17⟩, ⟨8,11,20,19,12,18,1,11,20,17,13,2,1,9,16,1⟩, ⟨21,8,15,11,2,8,18,5,16,6,16,6,14,5,4,14⟩, ⟨18,22,21,20,21,6,16,7,4,0,14,10,18,21,20,21⟩, ⟨16,6,12,3,10,13,3,21,21,8,4,21,10,14,22,13⟩, ⟨4,14,10,15,6,4,12,11,3,16,20,17,16,14,22,16⟩, ⟨10,19,3,0,12,0,8,13,19,10,20,22,7,17,18,13⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 9, 11, 12, 13, 15, 16, 18, 19, 22], [⟨21,20,1,17,12,19,13,16,9,12,4,16,7,16,9,14⟩, ⟨19,1,4,22,17,5,6,18,3,13,18,18,20,7,22,6⟩, ⟨19,9,8,4,7,17,8,4,14,5,7,9,22,12,2,7⟩, ⟨8,8,13,4,20,0,7,16,9,9,7,0,0,6,20,9⟩, ⟨2,9,15,7,13,3,0,14,4,20,7,22,18,4,22,22⟩, ⟨9,7,11,18,11,1,18,4,15,17,13,1,12,10,22,7⟩, ⟨19,22,18,12,2,0,16,16,13,10,18,9,7,14,17,8⟩, ⟨8,14,9,1,16,22,19,4,14,8,8,3,9,13,7,14⟩, ⟨13,16,6,17,19,20,12,5,2,22,4,0,0,21,18,15⟩, ⟨17,13,18,3,5,13,17,4,21,2,0,7,7,13,9,1⟩, ⟨11,4,7,20,2,19,8,18,15,22,3,11,17,22,3,12⟩, ⟨16,7,12,15,7,5,6,4,6,15,7,10,2,10,0,17⟩, ⟨20,13,15,3,4,20,18,20,8,15,21,14,5,8,9,6⟩, ⟨22,12,2,20,1,4,20,7,15,2,0,9,3,7,21,1⟩, ⟨10,3,20,14,7,4,2,4,10,17,18,0,13,1,1,15⟩, ⟨5,19,4,16,18,3,10,4,20,6,15,10,3,8,13,1⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 16, 18, 20, 21], [⟨1,9,0,0,21,11,0,0,22,16,0,20,18,4,19,8⟩, ⟨2,3,1,1,1,16,16,17,20,11,11,20,5,13,0,14⟩, ⟨18,13,13,13,6,5,1,14,4,13,17,6,14,6,10,10⟩, ⟨1,22,18,18,19,10,12,7,21,0,16,18,19,19,11,13⟩, ⟨16,1,5,5,17,22,11,16,4,19,10,21,8,15,17,8⟩, ⟨17,17,11,11,21,21,15,3,6,6,9,6,1,1,5,14⟩, ⟨3,12,1,1,22,4,16,17,15,6,3,8,5,3,2,4⟩, ⟨0,19,11,11,9,3,15,3,8,12,3,20,9,2,18,18⟩, ⟨0,15,1,17,13,9,8,2,1,9,9,14,11,6,8,8⟩, ⟨18,16,18,9,13,20,7,8,18,20,0,5,14,0,22,2⟩, ⟨3,21,13,8,2,5,12,10,1,6,12,13,0,5,21,13⟩, ⟨2,0,15,15,2,1,10,2,4,6,16,4,12,5,0,12⟩, ⟨12,0,21,21,12,6,14,12,1,13,9,17,3,7,12,0⟩, ⟨5,0,3,3,5,14,2,5,10,15,6,12,7,1,8,1⟩, ⟨1,0,19,19,1,12,5,1,2,3,11,19,6,14,21,10⟩, ⟨4,0,7,7,4,2,20,4,8,12,3,6,1,10,7,17⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 15, 16, 17, 18, 22, 23], [⟨6,14,16,0,16,2,9,10,2,19,18,17,11,12,20,2⟩, ⟨17,9,10,4,10,17,5,4,16,16,9,19,9,13,5,13⟩, ⟨3,13,10,12,15,6,5,22,5,22,17,6,6,8,19,8⟩, ⟨10,10,6,3,2,15,12,15,10,10,1,2,4,7,2,10⟩, ⟨4,7,16,13,20,4,10,0,22,19,4,22,8,18,2,9⟩, ⟨2,3,7,15,16,10,12,12,8,7,19,17,6,8,22,21⟩, ⟨11,3,22,18,8,13,18,5,18,3,4,4,9,22,10,9⟩, ⟨14,2,17,1,7,22,0,20,14,3,9,7,15,7,11,12⟩, ⟨2,15,13,5,19,21,20,6,14,1,1,14,6,8,21,8⟩, ⟨5,11,2,6,21,15,11,16,18,12,20,7,1,4,8,17⟩, ⟨8,10,22,7,19,3,13,5,20,18,13,2,9,5,13,16⟩, ⟨16,18,21,16,16,15,2,1,5,3,9,10,3,6,12,20⟩, ⟨11,3,15,1,20,18,20,15,9,17,6,0,18,17,0,17⟩, ⟨5,21,19,11,16,16,5,18,9,16,10,15,7,1,17,16⟩, ⟨8,6,2,15,21,21,5,20,19,21,18,11,2,20,1,0⟩, ⟨21,1,22,18,5,18,1,18,16,13,13,22,1,0,7,4⟩]),
  ([5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 20, 21, 23], [⟨18,8,12,14,16,18,7,21,15,6,1,7,22,19,9,0⟩, ⟨7,4,3,6,12,2,12,18,8,0,1,3,20,12,19,3⟩, ⟨17,1,9,6,22,0,19,2,17,2,21,3,22,9,20,16⟩, ⟨0,5,5,2,11,8,1,3,1,22,18,15,7,4,14,20⟩, ⟨13,17,9,7,9,8,7,14,15,3,21,10,17,12,14,5⟩, ⟨13,5,9,10,0,4,17,4,15,14,7,4,22,4,3,5⟩, ⟨9,10,18,14,11,7,14,5,7,1,4,11,0,18,21,7⟩, ⟨15,21,20,16,6,1,2,10,22,18,3,21,20,11,4,0⟩, ⟨17,16,15,11,14,6,9,10,21,11,13,8,3,4,14,22⟩, ⟨12,4,14,13,11,9,6,19,20,17,18,11,18,2,1,0⟩, ⟨8,17,13,13,16,14,1,14,11,19,15,5,19,22,17,6⟩, ⟨20,1,8,21,17,14,18,16,14,20,18,6,14,17,2,21⟩, ⟨1,20,10,11,3,21,10,21,17,0,0,21,21,10,22,3⟩, ⟨11,18,5,18,1,2,16,11,18,15,16,4,10,13,7,13⟩, ⟨22,12,10,0,8,17,4,4,3,7,5,11,14,3,13,18⟩, ⟨10,18,4,17,17,9,0,17,11,11,14,5,22,16,2,18⟩])
]

theorem certsB3_ok : checkCertList rowCA certsB3 = true := rfl

end Gupb24
-- ===== END Gupb24/CertB3.lean =====

-- ===== BEGIN Gupb24/CertC1.lean =====
namespace Gupb24

def certsC1 : List (List Nat × List Vec16) := [
  ([3, 4, 5, 7, 8, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨14,19,3,18,9,9,16,17,6,19,3,18,10,17,17,2⟩, ⟨11,19,20,9,17,1,5,19,17,6,1,6,10,10,21,16⟩, ⟨11,3,15,2,5,0,17,18,10,7,17,10,0,2,12,19⟩, ⟨20,3,20,6,4,1,4,2,0,0,0,0,0,0,0,0⟩, ⟨4,16,4,9,12,2,12,4,0,0,0,0,0,0,0,0⟩, ⟨4,0,4,0,2,15,2,7,0,0,0,0,0,0,0,0⟩, ⟨4,16,4,9,14,10,14,20,0,0,0,0,0,0,0,0⟩, ⟨20,7,18,20,22,2,18,21,4,0,1,6,2,22,21,16⟩, ⟨20,13,21,19,1,21,21,12,7,16,8,2,10,10,7,13⟩, ⟨12,15,3,3,14,16,9,8,15,15,12,3,4,19,22,8⟩, ⟨16,2,10,9,15,1,4,9,17,9,15,0,19,3,8,9⟩, ⟨6,8,12,10,9,22,13,0,13,12,12,18,1,5,5,19⟩, ⟨6,9,2,3,5,22,15,22,18,5,0,18,22,7,9,6⟩, ⟨19,11,22,20,3,3,19,21,12,9,17,10,6,22,12,19⟩, ⟨5,20,15,3,17,14,10,18,14,15,2,12,6,4,19,9⟩, ⟨4,9,19,7,21,15,2,4,20,14,11,20,0,4,1,15⟩]),
  ([3, 4, 5, 6, 7, 9, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨15,5,4,13,18,4,2,7,6,19,3,18,10,17,17,2⟩, ⟨9,10,18,14,19,8,7,10,17,6,1,6,10,10,21,16⟩, ⟨15,4,19,4,22,7,11,9,10,7,17,10,0,2,12,19⟩, ⟨10,8,10,16,10,8,10,16,0,0,0,0,0,0,0,0⟩, ⟨15,16,15,9,1,22,1,21,0,0,0,0,0,0,0,0⟩, ⟨12,7,12,14,19,12,19,1,0,0,0,0,0,0,0,0⟩, ⟨6,20,6,17,6,20,6,17,0,0,0,0,0,0,0,0⟩, ⟨3,11,1,5,16,4,12,2,4,0,1,6,2,22,21,16⟩, ⟨11,8,12,9,2,10,22,13,7,16,8,2,10,10,7,13⟩, ⟨9,11,0,18,10,8,5,15,15,15,12,3,4,19,22,8⟩, ⟨10,11,4,4,9,10,21,4,17,9,15,0,19,3,8,9⟩, ⟨8,19,14,9,14,22,18,0,13,12,12,18,1,5,5,19⟩, ⟨5,13,1,11,7,15,17,8,18,5,0,18,22,7,9,6⟩, ⟨11,20,14,15,19,16,12,1,12,9,17,10,6,22,12,19⟩, ⟨6,10,16,6,17,0,10,13,14,15,2,12,6,4,19,9⟩, ⟨7,5,22,22,20,18,1,10,20,14,11,20,0,4,1,15⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 19, 20, 21, 22], [⟨10,1,22,8,11,21,17,1,16,0,8,12,13,17,13,8⟩, ⟨10,13,10,6,6,20,0,13,13,10,3,3,17,3,8,21⟩, ⟨7,10,0,8,7,6,2,20,21,7,21,6,10,19,1,5⟩, ⟨19,11,9,15,2,17,22,15,13,15,2,0,1,5,21,15⟩, ⟨5,14,16,10,0,6,18,16,2,19,14,10,10,6,15,8⟩, ⟨0,10,3,3,14,1,9,4,16,3,22,6,22,10,0,1⟩, ⟨7,10,16,18,8,9,15,7,12,13,2,12,0,7,19,9⟩, ⟨7,19,17,17,12,1,9,11,1,9,5,10,17,18,1,21⟩, ⟨10,7,1,12,11,8,13,19,13,20,22,19,19,16,17,6⟩, ⟨0,2,2,6,9,14,10,16,16,11,18,15,4,20,14,1⟩, ⟨3,12,20,17,21,18,2,14,1,20,3,6,11,2,19,8⟩, ⟨1,0,15,10,8,3,6,10,8,3,20,21,18,19,11,13⟩, ⟨5,20,18,13,21,10,2,18,18,3,5,10,2,13,21,5⟩, ⟨20,20,3,13,21,21,2,1,3,3,20,10,2,2,21,22⟩, ⟨16,7,7,8,16,18,7,14,7,16,16,15,7,5,16,9⟩, ⟨20,14,3,16,21,17,2,3,3,9,20,7,2,6,21,20⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 20, 21, 23], [⟨7,6,2,17,14,15,14,4,19,18,5,3,10,0,16,5⟩, ⟨18,12,2,18,15,13,14,5,5,11,11,14,8,10,17,6⟩, ⟨0,18,7,4,22,15,10,4,5,22,14,10,18,10,16,21⟩, ⟨4,2,1,8,18,10,6,7,5,1,10,7,8,12,14,0⟩, ⟨15,1,6,5,5,3,13,6,15,9,1,15,5,9,20,18⟩, ⟨19,10,7,3,20,16,3,8,20,3,18,6,16,18,6,20⟩, ⟨15,15,8,4,6,2,17,22,4,8,10,3,2,14,17,17⟩, ⟨4,12,20,9,14,18,7,14,4,16,2,18,15,1,3,18⟩, ⟨6,3,5,14,9,0,15,0,17,1,18,17,21,1,15,2⟩, ⟨22,5,3,16,5,12,14,17,17,8,17,5,8,22,10,0⟩, ⟨6,20,17,13,21,1,2,11,21,12,6,10,11,19,19,11⟩, ⟨10,8,6,6,22,21,15,1,22,18,6,2,4,1,2,22⟩, ⟨9,10,14,18,18,18,5,14,14,13,9,5,5,5,18,9⟩, ⟨8,5,15,9,9,20,14,13,15,18,8,14,14,3,9,10⟩, ⟨12,2,11,22,12,10,11,18,11,21,12,1,11,13,12,5⟩, ⟨2,7,21,8,11,4,12,21,21,16,2,15,12,19,11,2⟩]),
  ([1, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨0,0,16,3,0,0,1,8,0,0,0,0,0,0,0,0⟩, ⟨0,0,5,11,0,0,10,22,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,8,0,0,7,20,0,0,0,0,0,0,0,0⟩, ⟨0,0,6,4,0,0,20,21,0,0,0,0,0,0,0,0⟩, ⟨12,12,12,16,20,11,1,16,8,19,22,17,19,10,2,7⟩, ⟨14,18,13,6,22,21,18,12,22,4,10,14,1,0,3,22⟩, ⟨7,13,10,19,14,18,1,16,19,15,15,21,17,21,16,10⟩, ⟨19,10,6,1,12,4,3,2,17,2,2,12,0,15,19,9⟩, ⟨15,5,20,20,5,6,15,10,15,5,16,4,5,6,14,3⟩, ⟨7,1,12,14,17,20,5,11,14,6,19,22,13,16,8,5⟩, ⟨9,3,6,7,9,5,14,17,13,12,21,11,6,13,4,14⟩, ⟨4,15,4,9,15,1,16,3,21,1,6,13,1,9,11,4⟩, ⟨20,18,9,0,17,12,19,5,3,5,4,1,6,11,15,18⟩, ⟨12,14,9,10,9,0,22,7,17,11,19,1,16,7,0,4⟩, ⟨16,15,0,4,14,22,15,10,17,19,18,8,20,5,16,0⟩, ⟨13,22,20,7,17,5,18,12,18,19,5,2,1,12,22,17⟩]),
  ([1, 2, 3, 4, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨15,8,8,19,7,10,16,18,15,8,8,19,7,10,16,18⟩, ⟨11,12,12,17,0,0,0,0,11,12,12,17,0,0,0,0⟩, ⟨8,15,15,4,7,17,16,3,8,15,15,4,7,17,16,3⟩, ⟨10,16,13,15,0,0,0,0,10,16,13,15,0,0,0,0⟩, ⟨19,8,8,13,7,14,19,5,4,17,6,8,9,16,21,19⟩, ⟨20,19,15,22,10,11,3,2,1,12,4,8,11,12,4,19⟩, ⟨15,17,15,2,18,13,20,21,14,13,10,17,12,7,14,13⟩, ⟨7,18,20,5,16,9,22,7,2,21,11,11,9,2,15,20⟩, ⟨10,5,13,9,11,7,12,8,20,22,14,20,2,21,3,22⟩, ⟨5,7,1,6,3,20,8,13,12,12,15,16,22,16,4,21⟩, ⟨0,16,6,13,9,5,2,9,14,19,20,19,20,4,13,7⟩, ⟨13,20,5,7,16,8,17,19,6,2,7,17,19,10,20,14⟩, ⟨9,16,14,15,3,4,20,21,21,4,11,14,5,16,22,14⟩, ⟨21,3,10,15,21,11,9,6,11,9,17,21,7,20,8,15⟩, ⟨16,8,2,13,19,12,14,17,15,4,14,1,13,6,5,4⟩, ⟨12,14,14,15,20,4,20,21,13,18,11,3,3,10,0,0⟩]),
  ([0, 2, 3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨17,16,6,15,21,7,2,8,17,16,6,15,21,7,2,8⟩, ⟨5,17,18,3,10,11,13,6,5,17,18,3,10,11,13,6⟩, ⟨12,4,11,21,8,2,15,22,12,4,11,21,8,2,15,22⟩, ⟨8,18,15,14,19,14,4,16,8,18,15,14,19,14,4,16⟩, ⟨22,17,5,20,2,20,1,2,7,3,3,15,4,22,3,16⟩, ⟨9,16,3,12,20,22,16,8,13,9,15,21,21,0,17,2⟩, ⟨10,22,20,11,8,2,7,15,9,18,15,3,2,19,1,7⟩, ⟨17,17,10,17,22,11,16,6,12,20,1,0,15,4,9,19⟩, ⟨11,19,12,2,5,5,18,9,21,13,13,13,19,19,9,0⟩, ⟨16,7,13,6,13,8,21,19,0,12,4,16,9,4,17,4⟩, ⟨22,9,7,5,22,17,12,3,13,12,21,11,10,16,0,1⟩, ⟨9,8,9,13,15,0,18,0,2,13,11,0,18,2,21,18⟩, ⟨3,1,20,11,16,16,7,15,15,12,17,10,18,5,9,8⟩, ⟨5,9,3,12,2,20,5,13,18,15,10,18,11,6,4,22⟩, ⟨20,4,21,15,4,7,6,8,19,0,10,3,21,1,20,18⟩, ⟨22,12,4,16,2,21,15,1,0,16,1,4,8,4,18,3⟩]),
  ([0, 1, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨0,0,17,13,0,0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,21,15,0,0,9,21,0,0,0,0,0,0,0,0⟩, ⟨0,0,7,5,0,0,21,14,0,0,0,0,0,0,0,0⟩, ⟨0,0,5,20,0,0,0,0,0,0,0,0,0,0,0,0⟩, ⟨12,12,8,9,20,11,17,19,8,19,22,17,19,10,2,7⟩, ⟨14,18,20,11,22,21,16,3,22,4,10,14,1,0,3,22⟩, ⟨7,13,14,10,14,18,17,19,19,15,15,21,17,21,16,10⟩, ⟨19,10,22,19,12,4,5,11,17,2,2,12,0,15,19,9⟩, ⟨15,5,6,1,5,6,14,17,15,5,16,4,5,6,14,3⟩, ⟨7,1,13,6,17,20,9,6,14,6,19,22,13,16,8,5⟩, ⟨9,3,18,3,9,5,16,3,13,12,21,11,6,13,4,14⟩, ⟨4,15,4,16,15,1,2,9,21,1,6,13,1,9,11,4⟩, ⟨20,18,11,21,17,12,22,7,3,5,4,1,6,11,15,18⟩, ⟨12,14,21,15,9,0,6,4,17,11,19,1,16,7,0,4⟩, ⟨16,15,16,18,14,22,2,9,17,19,18,8,20,5,16,0⟩, ⟨13,22,16,18,17,5,21,14,18,19,5,2,1,12,22,17⟩]),
  ([0, 1, 2, 7, 8, 9, 10, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨18,2,4,7,5,4,20,21,11,20,11,20,9,8,1,15⟩, ⟨21,8,11,21,5,6,3,17,11,14,17,10,14,15,12,19⟩, ⟨19,21,21,15,10,4,0,0,14,1,15,21,3,20,16,10⟩, ⟨9,2,0,0,7,16,0,0,9,2,0,0,7,16,0,0⟩, ⟨9,13,0,0,9,13,0,0,9,13,0,0,9,13,0,0⟩, ⟨19,9,0,0,3,10,0,0,19,9,0,0,3,10,0,0⟩, ⟨10,9,0,0,10,9,0,0,10,9,0,0,10,9,0,0⟩, ⟨10,17,13,6,16,0,18,12,14,3,4,1,13,8,15,18⟩, ⟨8,10,14,10,13,16,7,20,15,2,22,17,8,10,2,7⟩, ⟨8,6,0,0,15,7,0,0,3,18,4,1,7,9,15,18⟩, ⟨5,18,7,5,4,9,15,10,4,14,3,20,21,3,9,1⟩, ⟨20,10,13,6,12,14,18,12,11,20,21,3,4,6,10,2⟩, ⟨20,1,6,1,4,16,3,2,1,17,14,10,5,17,4,0⟩, ⟨4,11,5,20,15,10,14,17,3,7,1,6,9,4,21,16⟩, ⟨21,0,12,2,14,4,6,4,11,6,17,10,0,13,12,19⟩, ⟨12,6,17,22,21,13,20,21,2,12,10,14,7,22,3,22⟩]),
  ([0, 1, 2, 6, 8, 9, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨5,1,4,7,17,12,20,21,21,19,11,20,21,16,1,15⟩, ⟨21,7,11,21,19,22,3,17,11,13,17,10,5,8,12,19⟩, ⟨4,4,21,15,21,12,0,0,22,7,15,21,14,5,16,10⟩, ⟨8,9,0,0,15,6,0,0,8,9,0,0,15,6,0,0⟩, ⟨10,22,0,0,7,20,0,0,10,22,0,0,7,20,0,0⟩, ⟨10,20,0,0,21,16,0,0,10,20,0,0,21,16,0,0⟩, ⟨21,14,0,0,16,3,0,0,21,14,0,0,16,3,0,0⟩, ⟨8,12,13,6,22,8,18,12,12,21,4,1,19,16,15,18⟩, ⟨3,16,14,10,22,16,7,20,10,8,22,17,17,10,2,7⟩, ⟨12,6,0,0,5,13,0,0,7,18,4,1,20,15,15,18⟩, ⟨6,12,7,5,5,3,15,10,5,8,3,20,22,20,9,1⟩, ⟨21,17,13,6,15,7,18,12,12,4,21,3,7,22,10,2⟩, ⟨15,1,6,1,5,20,3,2,19,17,14,10,6,21,4,0⟩, ⟨1,1,5,20,13,16,14,17,0,20,1,6,7,10,21,16⟩, ⟨7,8,12,2,6,16,6,4,20,14,17,10,15,2,12,19⟩, ⟨8,1,17,22,9,18,20,21,21,7,10,14,18,4,3,22⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 19, 20, 22, 23], [⟨22,14,20,2,3,1,5,11,10,12,7,10,0,21,22,13⟩, ⟨8,18,15,14,18,17,5,3,8,18,15,6,18,17,7,6⟩, ⟨14,4,2,8,12,5,2,9,6,18,7,8,10,3,7,14⟩, ⟨11,22,15,14,9,14,19,5,1,5,21,22,18,0,6,20⟩, ⟨16,11,11,21,12,0,17,19,15,7,7,2,6,17,8,17⟩, ⟨15,6,2,8,17,0,1,16,4,8,4,17,20,3,20,10⟩, ⟨11,3,5,20,0,12,14,17,18,8,10,8,19,8,4,2⟩, ⟨14,5,1,4,4,7,12,8,4,11,7,16,13,16,21,10⟩, ⟨13,16,6,1,5,19,3,2,14,20,10,2,11,2,5,5⟩, ⟨6,16,3,12,15,21,13,1,17,7,22,19,8,2,17,6⟩, ⟨20,18,7,5,0,3,15,10,9,7,12,21,2,4,19,22⟩, ⟨1,16,14,10,9,6,7,20,13,4,17,17,11,18,7,4⟩, ⟨0,0,0,0,0,0,0,0,0,0,21,12,0,0,20,9⟩, ⟨0,0,0,0,0,0,0,0,0,0,15,13,0,0,14,6⟩, ⟨0,0,0,0,0,0,0,0,0,0,22,9,0,0,11,11⟩, ⟨0,0,0,0,0,0,0,0,0,0,10,1,0,0,9,17⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23], [⟨22,14,20,2,3,1,5,11,10,12,0,9,0,21,16,3⟩, ⟨8,18,15,14,18,17,5,3,8,18,1,2,18,17,19,7⟩, ⟨14,4,2,8,12,5,2,9,6,18,0,16,10,3,8,13⟩, ⟨11,22,15,14,9,14,19,5,1,5,10,19,18,0,17,16⟩, ⟨16,11,11,21,12,0,17,19,15,7,21,12,6,17,16,22⟩, ⟨15,6,2,8,17,0,1,16,4,8,18,5,20,3,16,16⟩, ⟨11,3,5,20,0,12,14,17,18,8,22,1,19,8,17,17⟩, ⟨14,5,1,4,4,7,12,8,4,11,12,0,13,16,9,7⟩, ⟨13,16,6,1,5,19,3,2,14,20,16,16,11,2,20,7⟩, ⟨6,16,3,12,15,21,13,1,17,7,15,3,8,2,7,4⟩, ⟨20,18,7,5,0,3,15,10,9,7,12,9,2,4,2,10⟩, ⟨1,16,14,10,9,6,7,20,13,4,6,9,11,18,9,18⟩, ⟨0,0,0,0,0,0,0,0,0,0,11,20,0,0,15,21⟩, ⟨0,0,0,0,0,0,0,0,0,0,7,15,0,0,17,17⟩, ⟨0,0,0,0,0,0,0,0,0,0,12,12,0,0,15,11⟩, ⟨0,0,0,0,0,0,0,0,0,0,20,12,0,0,21,8⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 13, 14, 15, 16, 18, 19, 20], [⟨18,18,0,14,17,13,18,12,3,12,6,13,13,0,11,4⟩, ⟨9,22,15,14,8,16,5,3,19,18,5,7,9,9,13,11⟩, ⟨8,9,12,2,20,7,7,20,13,21,4,1,10,6,15,18⟩, ⟨19,10,6,1,12,4,3,2,17,2,2,12,0,15,19,9⟩, ⟨2,5,21,15,6,0,22,7,20,10,20,5,9,18,6,21⟩, ⟨12,14,20,11,3,6,10,22,10,1,22,17,12,12,2,7⟩, ⟨3,6,10,17,22,12,5,11,7,14,0,0,6,5,0,0⟩, ⟨10,5,19,7,11,2,21,14,16,6,12,3,1,15,22,8⟩, ⟨20,6,8,9,1,17,4,18,14,17,8,2,2,16,7,13⟩, ⟨8,5,0,0,5,21,0,0,15,18,0,0,18,2,0,0⟩, ⟨16,5,0,0,8,14,0,0,7,18,0,0,15,9,0,0⟩, ⟨2,5,0,0,16,2,0,0,21,18,0,0,7,21,0,0⟩, ⟨8,2,0,0,4,1,0,0,15,21,0,0,19,22,0,0⟩, ⟨20,19,11,21,15,20,17,19,14,0,10,16,4,12,18,21⟩, ⟨21,19,16,18,5,18,8,13,10,22,3,10,13,22,0,13⟩, ⟨11,22,11,21,17,6,17,19,18,3,7,14,8,1,18,3⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20], [⟨12,7,0,14,7,16,18,12,9,0,6,13,0,20,11,4⟩, ⟨12,0,15,14,0,19,5,3,16,17,5,7,17,6,13,11⟩, ⟨17,11,12,2,11,17,7,20,4,19,4,1,19,19,15,18⟩, ⟨15,22,6,1,22,2,3,2,21,13,2,12,13,17,19,9⟩, ⟨21,4,21,15,4,11,22,7,1,11,20,5,11,7,6,21⟩, ⟨16,0,20,11,0,10,10,22,6,15,22,17,15,8,2,7⟩, ⟨18,13,10,17,21,2,5,11,15,7,0,0,7,15,0,0⟩, ⟨6,17,19,7,21,0,21,14,20,17,12,3,14,17,22,8⟩, ⟨20,20,8,9,21,3,4,18,14,3,8,2,5,7,7,13⟩, ⟨4,11,0,0,13,2,0,0,19,12,0,0,10,21,0,0⟩, ⟨16,20,0,0,13,22,0,0,7,3,0,0,10,1,0,0⟩, ⟨2,1,0,0,7,6,0,0,21,22,0,0,16,17,0,0⟩, ⟨7,3,0,0,2,14,0,0,16,20,0,0,21,9,0,0⟩, ⟨13,19,11,21,14,3,17,19,21,0,10,16,5,6,18,21⟩, ⟨0,18,16,18,17,14,8,13,8,0,3,10,1,3,0,13⟩, ⟨12,14,11,21,9,0,17,19,17,11,7,14,16,7,18,3⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 14, 16, 17, 21, 22, 23], [⟨19,6,7,19,7,2,10,22,9,2,19,11,7,21,10,15⟩, ⟨21,6,3,12,22,2,22,22,22,9,17,18,11,9,11,0⟩, ⟨3,5,16,18,22,11,9,6,21,15,9,15,19,20,6,3⟩, ⟨21,12,20,11,0,2,10,22,9,13,17,13,2,19,12,1⟩, ⟨15,16,20,11,12,2,10,22,1,3,13,8,15,13,13,14⟩, ⟨5,12,0,0,13,0,0,0,13,7,15,13,7,16,17,2⟩, ⟨0,0,6,1,19,20,3,2,22,4,19,9,11,6,18,6⟩, ⟨3,12,11,21,15,0,17,19,18,20,1,14,3,4,5,6⟩, ⟨17,1,21,15,0,18,22,7,1,21,13,9,21,22,20,7⟩, ⟨0,0,0,0,0,0,0,0,2,9,2,18,6,11,6,22⟩, ⟨0,0,0,0,0,0,0,0,12,21,12,19,4,7,4,14⟩, ⟨0,0,0,0,0,0,0,0,5,4,5,8,1,8,1,16⟩, ⟨0,0,0,0,0,0,0,0,14,13,14,3,4,7,4,14⟩, ⟨20,14,11,21,13,8,17,19,0,10,2,7,12,19,6,15⟩, ⟨19,7,11,21,15,8,17,19,7,16,7,12,15,17,14,18⟩, ⟨13,22,0,0,20,0,0,0,9,18,21,18,16,10,16,4⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 15, 17, 21, 22, 23], [⟨19,6,7,19,7,2,10,22,12,22,22,5,2,11,5,18⟩, ⟨21,6,3,12,22,2,22,22,14,2,9,4,19,15,19,12⟩, ⟨3,5,16,18,22,11,9,6,2,9,13,3,6,8,16,2⟩, ⟨21,12,20,11,0,2,10,22,14,17,22,21,3,4,13,17⟩, ⟨15,16,20,11,12,2,10,22,5,1,17,4,7,6,5,0⟩, ⟨5,12,0,0,13,0,0,0,11,5,13,9,13,10,0,13⟩, ⟨0,0,6,1,19,20,3,2,20,7,17,15,6,12,13,18⟩, ⟨3,12,11,21,15,0,17,19,1,13,7,0,9,0,11,21⟩, ⟨17,1,21,15,0,18,22,7,6,11,18,12,16,1,15,11⟩, ⟨0,0,0,0,0,0,0,0,8,12,8,1,4,6,4,12⟩, ⟨0,0,0,0,0,0,0,0,8,13,8,3,20,15,20,7⟩, ⟨0,0,0,0,0,0,0,0,8,0,8,0,12,14,12,5⟩, ⟨0,0,0,0,0,0,0,0,1,12,1,1,12,6,12,12⟩, ⟨20,14,11,21,13,8,17,19,19,15,21,17,18,1,12,2⟩, ⟨19,7,11,21,15,8,17,19,3,1,3,5,19,20,18,1⟩, ⟨13,22,0,0,20,0,0,0,15,13,4,8,13,20,13,1⟩]),
  ([4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨17,10,5,3,16,4,9,21,18,13,13,9,4,9,20,1⟩, ⟨15,5,8,9,2,7,21,8,16,3,20,5,10,19,6,21⟩, ⟨17,21,8,11,9,16,21,4,7,3,15,21,4,16,16,10⟩, ⟨7,20,7,17,16,3,16,6,0,0,0,0,0,0,0,0⟩, ⟨6,8,0,3,16,20,1,6,20,2,10,14,18,3,3,22⟩, ⟨15,3,8,10,3,22,20,12,8,10,4,1,21,15,15,18⟩, ⟨18,3,1,19,8,14,0,16,3,21,13,9,5,20,20,1⟩, ⟨2,11,17,15,2,16,6,15,1,2,11,20,20,2,1,15⟩, ⟨19,12,1,18,11,6,18,20,9,7,9,8,21,8,5,6⟩, ⟨8,3,12,11,18,20,11,13,10,3,21,11,11,1,4,14⟩, ⟨15,17,19,7,5,19,19,2,22,21,6,15,12,21,3,3⟩, ⟨13,4,7,22,16,8,13,19,7,16,9,0,14,11,11,17⟩, ⟨1,1,13,14,7,17,11,3,3,15,4,19,20,22,1,1⟩, ⟨2,16,18,16,19,9,10,7,7,20,3,18,13,4,17,2⟩, ⟨17,21,18,20,20,6,2,20,21,18,17,10,10,20,12,19⟩, ⟨2,4,21,21,16,9,7,7,22,5,12,3,11,2,22,8⟩]),
  ([3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23], [⟨13,16,10,22,1,22,5,7,16,9,9,8,1,8,5,6⟩, ⟨9,9,5,4,17,11,9,7,0,17,11,20,9,11,1,15⟩, ⟨19,1,2,21,6,7,21,10,19,4,16,4,22,22,14,3⟩, ⟨20,21,1,1,9,3,19,11,5,18,3,18,7,7,17,2⟩, ⟨1,12,21,3,6,16,10,11,2,21,15,21,12,12,16,10⟩, ⟨2,4,21,3,17,17,7,6,18,5,20,5,16,16,6,21⟩, ⟨12,8,12,16,11,15,11,7,0,0,0,0,0,0,0,0⟩, ⟨7,18,9,1,4,5,10,9,9,18,4,1,9,6,15,18⟩, ⟨1,18,7,18,9,18,7,18,19,4,6,13,13,13,11,4⟩, ⟨15,1,5,14,15,0,19,15,8,22,17,10,8,0,12,19⟩, ⟨0,6,18,1,16,6,19,3,1,2,10,16,15,22,18,21⟩, ⟨9,1,0,6,11,3,12,18,0,2,18,8,15,19,16,0⟩, ⟨1,4,17,18,19,17,10,14,20,3,15,16,11,19,2,16⟩, ⟨2,17,4,2,0,9,2,3,5,16,22,17,10,3,2,7⟩, ⟨11,11,4,4,2,10,10,6,10,19,18,16,5,3,10,12⟩, ⟨10,12,7,2,11,19,16,1,9,2,9,8,3,7,5,6⟩]),
  ([3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 18, 19, 20, 22, 23], [⟨10,11,18,12,11,4,2,21,0,0,0,0,0,0,0,0⟩, ⟨21,19,6,16,17,19,21,2,7,21,5,7,0,6,13,11⟩, ⟨21,7,17,6,4,10,0,7,5,17,1,6,20,5,21,16⟩, ⟨12,14,20,14,7,6,12,16,16,3,20,5,10,19,6,21⟩, ⟨4,15,0,4,18,4,3,14,16,7,5,7,4,4,13,11⟩, ⟨19,12,3,2,20,1,5,11,19,2,12,3,2,18,22,8⟩, ⟨5,14,8,4,10,21,10,1,5,7,4,1,12,8,15,18⟩, ⟨21,7,4,15,22,8,20,19,12,8,15,21,19,20,16,10⟩, ⟨13,7,14,22,22,17,16,3,11,1,12,3,9,11,22,8⟩, ⟨9,1,16,18,4,16,15,15,3,3,13,9,0,21,20,1⟩, ⟨1,16,4,21,8,8,5,19,10,3,21,11,11,1,4,14⟩, ⟨8,7,9,10,8,18,4,14,14,8,19,1,7,0,0,4⟩, ⟨22,7,4,7,15,16,2,15,13,20,5,22,12,21,19,22⟩, ⟨18,22,5,12,19,13,4,5,5,1,18,11,4,10,19,18⟩, ⟨7,10,9,5,8,10,6,18,11,19,16,4,21,11,14,3⟩, ⟨3,12,14,19,3,21,9,1,19,3,14,15,12,20,18,17⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 18, 19, 21, 22, 23], [⟨17,12,19,5,3,0,17,0,18,15,5,11,1,14,15,20⟩, ⟨10,6,3,8,9,17,11,3,3,6,9,8,3,2,5,6⟩, ⟨1,11,13,9,0,5,18,9,14,17,9,21,5,1,0,18⟩, ⟨10,15,8,1,20,10,1,7,11,15,18,1,10,3,14,7⟩, ⟨4,2,6,12,15,5,2,5,7,17,6,19,4,4,14,6⟩, ⟨21,7,4,1,12,8,13,12,10,11,11,9,6,9,7,19⟩, ⟨8,12,16,9,17,9,4,7,19,6,12,20,9,1,19,6⟩, ⟨12,12,0,13,15,20,7,13,15,7,17,3,5,2,20,9⟩, ⟨15,21,5,2,5,13,1,5,11,7,16,20,3,3,22,16⟩, ⟨2,9,19,0,19,11,8,6,9,10,7,2,0,21,12,22⟩, ⟨3,13,1,19,9,20,6,13,2,4,6,1,8,5,5,0⟩, ⟨10,16,19,13,3,18,8,14,15,0,18,4,13,15,18,14⟩, ⟨3,15,17,5,10,3,19,10,19,0,22,21,5,15,14,22⟩, ⟨17,8,6,19,9,11,14,6,6,15,17,4,14,12,9,17⟩, ⟨0,1,7,1,20,22,12,12,10,10,17,15,14,5,3,13⟩, ⟨6,12,0,15,8,0,3,0,19,4,14,2,8,10,0,5⟩]),
  ([3, 4, 5, 6, 7, 8, 9, 11, 12, 14, 18, 19, 20, 21, 22, 23], [⟨21,1,21,20,17,22,14,12,14,11,22,17,5,12,2,7⟩, ⟨3,14,1,7,20,13,18,5,9,14,5,7,15,15,13,11⟩, ⟨8,1,3,15,4,9,20,7,16,1,14,15,2,4,18,17⟩, ⟨0,7,20,12,4,1,13,0,2,21,22,17,16,16,2,7⟩, ⟨16,0,14,14,20,2,3,18,9,14,7,19,3,3,9,20⟩, ⟨20,2,3,8,12,14,17,9,19,4,2,12,14,14,19,9⟩, ⟨9,9,15,22,8,3,13,10,19,4,2,12,14,14,19,9⟩, ⟨1,8,11,15,3,5,19,9,1,22,11,20,8,8,1,15⟩, ⟨21,22,6,3,13,12,2,17,5,22,12,3,10,7,22,8⟩, ⟨14,0,18,20,13,0,15,0,14,16,1,6,19,11,21,16⟩, ⟨16,7,21,11,8,5,10,9,2,1,11,22,14,21,16,14⟩, ⟨0,9,22,15,0,21,2,1,10,15,2,4,0,4,2,20⟩, ⟨0,1,6,9,4,0,7,0,19,4,11,15,7,15,10,21⟩, ⟨17,16,8,22,18,11,1,6,20,1,13,9,1,17,20,1⟩, ⟨7,17,15,11,13,3,12,10,0,6,9,8,9,7,5,6⟩, ⟨12,17,17,1,0,10,11,18,19,15,0,0,15,19,0,0⟩]),
  ([3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23], [⟨18,1,4,19,6,22,19,12,11,1,7,19,19,8,9,20⟩, ⟨13,10,9,21,4,19,18,5,8,20,3,18,3,17,17,2⟩, ⟨6,14,8,18,3,1,19,7,21,18,12,3,6,19,22,8⟩, ⟨21,10,3,12,9,10,22,18,7,7,1,6,8,15,21,16⟩, ⟨0,11,3,8,15,12,9,9,18,18,19,22,14,9,8,5⟩, ⟨15,13,21,21,6,20,17,10,13,13,15,21,5,18,16,10⟩, ⟨5,7,10,6,7,1,20,0,7,7,1,6,8,15,21,16⟩, ⟨22,4,20,2,12,11,16,9,11,11,18,16,6,17,10,12⟩, ⟨14,11,5,7,15,17,2,17,8,4,18,16,0,1,10,12⟩, ⟨2,2,5,3,3,20,19,0,19,5,13,9,4,16,20,1⟩, ⟨16,2,10,9,15,1,4,9,17,9,15,0,19,3,8,9⟩, ⟨19,7,21,19,5,1,17,1,12,11,2,4,13,16,2,20⟩, ⟨19,8,11,12,1,1,19,0,17,4,13,4,11,18,6,7⟩, ⟨8,3,2,0,17,19,5,6,4,1,6,13,10,18,11,4⟩, ⟨16,5,12,0,3,21,1,10,22,0,13,9,2,8,20,1⟩, ⟨2,18,7,18,11,20,12,18,6,0,9,8,7,20,5,6⟩]),
  ([1, 2, 6, 7, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨18,18,15,5,12,18,0,15,1,19,5,7,2,8,13,11⟩, ⟨2,2,9,17,9,2,9,6,18,20,5,7,13,6,13,11⟩, ⟨15,20,22,4,1,8,18,12,11,4,3,18,0,7,17,2⟩, ⟨5,19,6,22,18,13,7,20,6,0,5,7,1,19,13,11⟩, ⟨8,11,0,0,15,12,0,0,8,11,0,0,15,12,0,0⟩, ⟨21,19,21,8,16,18,13,1,13,10,6,13,14,16,11,4⟩, ⟨22,5,10,6,1,10,4,18,16,4,16,4,11,20,14,3⟩, ⟨21,5,7,7,12,8,11,15,1,10,22,17,3,10,2,7⟩, ⟨22,2,17,21,0,21,22,7,18,19,13,9,21,18,20,1⟩, ⟨2,15,6,22,1,19,7,20,21,8,9,8,22,4,5,6⟩, ⟨20,17,21,18,8,15,16,3,6,7,7,21,16,0,1,19⟩, ⟨5,17,21,20,17,2,12,8,5,17,20,20,17,2,12,9⟩, ⟨16,7,10,8,10,1,0,0,13,18,2,7,15,6,5,15⟩, ⟨13,18,6,16,15,6,19,5,16,7,21,11,10,1,4,14⟩, ⟨20,15,5,7,7,4,17,19,5,1,15,21,9,6,16,10⟩, ⟨3,1,8,12,1,15,21,14,3,1,14,15,1,15,18,17⟩]),
  ([0, 2, 6, 7, 8, 9, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22], [⟨6,1,13,20,13,13,18,5,17,22,2,12,10,10,19,9⟩, ⟨5,1,11,21,9,6,5,20,20,15,13,9,7,4,20,1⟩, ⟨3,4,0,0,14,20,14,2,16,10,3,18,0,6,17,2⟩, ⟨21,5,6,1,6,2,0,18,20,1,14,15,0,19,18,17⟩, ⟨8,19,9,13,7,11,11,22,20,21,2,12,10,14,19,9⟩, ⟨5,1,11,21,21,5,16,9,12,6,5,7,17,1,13,11⟩, ⟨19,22,19,7,21,9,18,7,9,5,0,0,7,18,0,0⟩, ⟨7,14,12,2,3,12,5,17,8,18,11,20,9,18,1,15⟩, ⟨9,17,0,0,16,13,12,5,20,8,14,15,9,17,18,17⟩, ⟨3,20,1,4,2,10,13,18,15,9,5,7,4,11,13,11⟩, ⟨7,18,8,9,11,13,5,5,19,6,21,11,13,2,4,14⟩, ⟨11,19,12,2,19,9,4,7,11,19,3,20,19,9,9,1⟩, ⟨0,0,0,0,0,0,0,0,0,0,12,18,0,0,5,19⟩, ⟨4,9,19,7,9,20,14,13,4,9,10,9,9,20,12,5⟩, ⟨19,14,4,16,14,3,9,10,19,14,8,2,14,3,7,13⟩, ⟨20,22,3,12,22,8,1,19,20,22,13,9,22,8,20,1⟩]),
  ([0, 2, 3, 4, 5, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨16,10,22,10,9,5,1,0,4,8,8,2,6,2,7,13⟩, ⟨12,19,7,5,1,21,12,9,3,6,6,13,16,13,11,4⟩, ⟨1,15,14,10,2,19,19,2,6,12,12,3,9,3,22,8⟩, ⟨19,9,20,11,15,16,22,4,22,21,21,11,10,11,4,14⟩, ⟨0,0,0,0,0,0,11,18,0,0,0,0,0,0,0,0⟩, ⟨11,20,16,18,18,15,9,0,2,7,10,14,10,7,3,22⟩, ⟨15,10,4,16,1,17,14,14,5,16,22,17,10,3,2,7⟩, ⟨18,18,15,14,10,8,7,0,11,13,13,9,14,12,20,1⟩, ⟨20,11,3,12,15,9,14,11,22,19,7,19,4,21,9,20⟩, ⟨11,15,21,15,2,4,22,7,15,8,21,11,3,5,4,14⟩, ⟨11,10,22,19,13,20,11,15,2,13,22,17,1,19,2,7⟩, ⟨19,10,21,15,22,10,0,17,19,20,2,12,21,8,19,9⟩, ⟨12,13,15,14,1,21,21,2,1,1,0,0,3,10,0,0⟩, ⟨7,8,14,10,22,20,5,0,10,20,5,9,17,15,5,10⟩, ⟨13,16,19,7,8,11,15,0,22,6,5,22,16,19,19,22⟩, ⟨21,4,2,8,10,19,21,9,20,0,9,3,4,13,14,12⟩]),
  ([0, 1, 6, 7, 8, 10, 11, 15, 16, 17, 18, 19, 20, 21, 22, 23], [⟨5,10,20,2,22,4,20,21,15,4,6,13,13,18,11,4⟩, ⟨4,10,18,3,22,12,3,17,0,17,22,17,21,11,2,7⟩, ⟨9,19,4,16,8,1,0,0,19,13,16,4,22,15,14,3⟩, ⟨22,19,22,19,18,15,0,0,8,9,19,22,3,0,8,5⟩, ⟨6,14,0,0,17,9,0,0,6,14,0,0,17,9,0,0⟩, ⟨14,21,8,9,2,0,0,0,11,9,9,8,7,5,5,6⟩, ⟨21,3,6,1,15,0,0,0,13,17,1,6,13,21,21,16⟩, ⟨7,12,14,10,9,22,18,12,2,8,8,2,21,22,7,13⟩, ⟨16,18,2,8,3,6,7,20,16,5,20,5,2,4,6,21⟩, ⟨5,13,22,19,15,0,0,0,9,15,0,0,15,10,0,0⟩, ⟨0,3,20,11,14,3,15,10,20,14,9,10,19,8,20,5⟩, ⟨6,15,4,16,8,22,18,12,9,4,8,17,3,17,13,1⟩, ⟨18,21,13,6,4,19,3,2,5,15,19,17,18,10,17,11⟩, ⟨3,20,1,4,1,12,14,17,15,22,8,2,4,15,7,13⟩, ⟨18,17,17,22,16,15,6,4,9,4,14,15,8,7,18,17⟩, ⟨22,9,7,5,14,4,20,21,10,7,16,4,11,1,14,3⟩]),
  ([0, 1, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨15,19,22,10,4,9,15,10,12,7,13,9,9,14,20,3⟩, ⟨7,7,15,14,10,11,10,14,22,21,14,19,8,9,8,3⟩, ⟨0,0,0,0,7,17,16,3,0,0,0,0,7,17,16,3⟩, ⟨15,2,7,5,3,1,17,19,7,16,6,10,1,22,15,8⟩, ⟨20,20,10,17,2,16,19,5,7,14,17,5,16,7,10,13⟩, ⟨13,14,14,10,7,14,19,5,21,0,12,5,9,16,21,19⟩, ⟨20,9,2,8,19,21,18,12,1,2,12,17,20,22,19,8⟩, ⟨12,5,9,13,11,15,9,6,5,0,17,3,15,19,13,22⟩, ⟨11,15,3,12,15,16,4,18,18,20,18,22,11,12,0,2⟩, ⟨20,5,13,6,14,16,9,6,13,0,8,19,18,20,13,12⟩, ⟨3,9,0,0,18,8,7,20,16,8,11,21,0,1,12,8⟩, ⟨21,12,20,11,16,8,17,19,14,17,22,21,19,10,20,14⟩, ⟨3,2,5,20,2,19,22,7,10,16,10,2,20,1,17,19⟩, ⟨5,4,9,13,3,5,22,7,20,18,22,12,1,3,10,13⟩, ⟨12,19,17,22,9,1,11,15,7,22,17,1,2,17,1,8⟩, ⟨0,17,2,8,0,5,14,17,16,12,21,1,4,9,15,8⟩])
]

theorem certsC1_ok : checkCertList rowAB certsC1 = true := rfl

end Gupb24
-- ===== END Gupb24/CertC1.lean =====

-- ===== BEGIN Gupb24/CertC2.lean =====
namespace Gupb24

def certsC2 : List (List Nat × List Vec16) := [
  ([0, 1, 2, 6, 7, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23], [⟨9,12,3,3,15,10,8,13,7,1,16,4,21,1,14,3⟩, ⟨9,6,12,2,20,8,15,2,17,18,12,3,4,7,22,8⟩, ⟨6,15,18,3,8,9,10,22,16,0,7,19,7,9,9,20⟩, ⟨0,0,17,22,22,22,20,21,7,10,7,19,11,13,9,20⟩, ⟨3,1,13,6,7,21,18,12,7,10,4,1,4,6,15,18⟩, ⟨8,11,0,0,15,12,0,0,8,11,0,0,15,12,0,0⟩, ⟨14,2,11,21,12,0,17,19,5,22,14,15,13,5,18,17⟩, ⟨11,21,14,10,21,8,7,20,10,13,22,17,16,6,2,7⟩, ⟨21,16,9,13,6,2,16,3,7,1,1,6,11,0,21,16⟩, ⟨0,20,13,6,13,4,18,12,22,18,8,2,2,14,7,13⟩, ⟨0,21,22,19,13,3,11,15,16,15,20,7,0,8,21,20⟩, ⟨10,16,15,14,10,5,19,5,14,15,11,12,21,0,7,3⟩, ⟨7,18,7,5,18,14,15,10,6,17,9,3,17,5,14,12⟩, ⟨5,15,11,21,17,15,17,19,20,1,17,10,22,18,12,19⟩, ⟨7,13,16,18,16,10,8,13,0,20,20,5,17,2,6,21⟩, ⟨6,5,9,13,6,3,16,3,13,9,4,1,8,0,15,18⟩]),
  ([0, 1, 2, 6, 7, 8, 9, 10, 11, 15, 17, 18, 20, 21, 22, 23], [⟨14,16,8,0,3,9,22,7,11,0,17,14,13,1,9,2⟩, ⟨4,19,9,13,18,21,2,1,20,12,10,22,13,7,20,11⟩, ⟨21,8,1,4,12,21,13,1,8,17,3,22,13,9,14,8⟩, ⟨7,0,9,13,9,18,16,3,13,22,9,11,13,13,20,22⟩, ⟨7,19,9,13,12,9,16,3,19,5,18,8,12,6,16,0⟩, ⟨0,4,14,10,17,15,7,20,3,20,16,19,7,0,20,14⟩, ⟨8,21,12,2,0,15,6,4,4,15,17,13,21,12,4,12⟩, ⟨5,13,22,19,4,16,11,15,8,9,16,11,19,5,3,2⟩, ⟨10,11,13,6,5,22,18,12,0,4,8,15,13,6,3,21⟩, ⟨19,7,11,21,15,8,17,19,1,15,17,14,7,0,9,2⟩, ⟨4,21,7,5,9,3,15,10,4,20,0,3,9,14,15,16⟩, ⟨17,13,14,10,0,6,7,20,18,14,6,12,4,8,11,10⟩, ⟨2,11,3,12,0,21,13,1,17,3,19,19,14,5,4,14⟩, ⟨21,12,20,11,0,2,10,22,6,20,3,21,9,18,9,18⟩, ⟨10,9,15,14,0,13,19,5,16,15,18,22,1,2,17,21⟩, ⟨0,0,0,0,0,0,0,0,0,0,2,3,0,0,20,7⟩]),
  ([0, 1, 2, 6, 7, 8, 10, 11, 15, 16, 18, 19, 20, 21, 22, 23], [⟨16,11,4,7,9,4,20,21,21,14,6,13,0,17,11,4⟩, ⟨16,9,11,21,12,12,3,17,17,7,22,17,11,12,2,7⟩, ⟨10,3,21,15,7,0,0,0,18,7,0,0,7,20,0,0⟩, ⟨6,2,0,0,22,1,0,0,9,4,16,4,13,9,14,3⟩, ⟨17,6,0,0,3,15,0,0,22,17,19,22,11,13,8,5⟩, ⟨6,14,0,0,17,9,0,0,6,14,0,0,17,9,0,0⟩, ⟨8,10,0,0,7,0,0,0,14,14,9,8,12,16,5,6⟩, ⟨5,12,0,0,13,0,0,0,21,15,1,6,11,12,21,16⟩, ⟨12,2,13,6,1,22,18,12,11,0,8,2,13,9,7,13⟩, ⟨2,0,14,10,7,6,7,20,0,9,20,5,6,22,6,21⟩, ⟨19,11,7,5,2,3,15,10,22,2,9,10,7,0,20,5⟩, ⟨7,13,13,6,11,22,18,12,20,7,8,17,6,19,13,1⟩, ⟨7,20,6,1,17,19,3,2,22,5,19,17,8,11,17,11⟩, ⟨6,14,5,20,10,12,14,17,2,8,8,2,13,21,7,13⟩, ⟨20,13,12,2,22,15,6,4,8,10,14,15,14,11,18,17⟩, ⟨18,17,17,22,2,4,20,21,12,18,16,4,22,16,14,3⟩]),
  ([0, 1, 2, 4, 5, 6, 7, 12, 13, 14, 15, 16, 17, 21, 22, 23], [⟨4,6,14,1,7,15,2,9,8,22,11,10,8,16,3,18⟩, ⟨16,3,9,13,22,17,2,1,19,15,1,14,17,12,20,2⟩, ⟨0,0,0,0,22,14,1,16,0,0,0,0,22,14,1,16⟩, ⟨1,21,1,4,12,3,12,8,4,10,16,5,7,21,7,9⟩, ⟨3,2,6,1,13,1,3,2,5,10,16,17,2,13,15,18⟩, ⟨13,14,14,10,19,7,7,20,21,0,12,5,21,9,9,11⟩, ⟨16,21,20,11,15,15,10,22,10,20,5,9,2,2,20,5⟩, ⟨20,4,19,7,0,17,21,14,10,10,8,19,9,3,7,10⟩, ⟨0,2,18,3,0,21,9,6,14,12,16,0,15,13,1,6⟩, ⟨7,21,14,10,0,22,7,20,2,1,14,16,16,15,0,1⟩, ⟨7,20,5,20,0,0,14,17,7,13,18,6,19,7,10,18⟩, ⟨21,12,20,11,0,2,10,22,14,17,22,21,3,4,13,17⟩, ⟨0,11,7,5,0,12,15,10,11,18,22,19,19,18,11,18⟩, ⟨20,5,22,19,13,17,11,15,15,8,8,19,6,10,17,18⟩, ⟨5,17,14,10,15,4,7,20,17,19,22,10,18,7,7,19⟩, ⟨9,13,19,7,20,14,21,14,13,6,8,19,21,15,19,17⟩]),
  ([0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], [⟨8,8,2,22,21,15,19,5,13,5,7,19,5,22,9,20⟩, ⟨0,0,0,0,0,0,9,21,0,0,0,0,0,0,0,0⟩, ⟨6,6,15,14,10,17,20,21,4,21,11,20,21,5,1,15⟩, ⟨12,12,7,5,20,11,15,10,8,19,22,17,19,10,2,7⟩, ⟨21,21,2,8,12,2,1,16,14,16,4,1,16,6,15,18⟩, ⟨3,7,20,11,19,9,10,22,7,0,9,8,20,10,5,6⟩, ⟨15,21,3,12,12,10,13,1,9,20,22,17,22,20,2,7⟩, ⟨7,21,22,19,15,16,11,15,9,6,3,18,4,5,17,2⟩, ⟨6,19,14,10,13,15,7,20,9,8,11,20,8,10,1,15⟩, ⟨9,3,16,18,5,18,8,13,0,13,15,21,20,10,16,10⟩, ⟨10,4,8,9,3,4,4,18,6,4,19,22,21,10,8,5⟩, ⟨0,11,8,9,16,5,4,18,3,10,14,15,10,21,18,17⟩, ⟨16,14,2,8,18,16,1,16,8,14,12,3,15,0,22,8⟩, ⟨21,0,3,12,1,14,13,1,0,8,1,8,13,3,13,15⟩, ⟨3,2,17,22,0,12,20,21,16,8,21,3,9,21,10,2⟩, ⟨17,3,15,14,16,1,19,5,13,10,20,0,15,0,15,4⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 11, 12, 13, 15, 16, 17, 18, 19, 20], [⟨14,1,6,15,6,11,21,14,14,1,11,20,6,11,1,15⟩, ⟨2,9,12,2,9,12,15,2,11,22,14,15,17,20,18,17⟩, ⟨8,1,3,12,22,22,14,17,14,2,8,2,12,12,7,13⟩, ⟨9,5,10,17,1,2,5,11,1,19,13,9,22,0,20,1⟩, ⟨12,12,2,8,5,4,1,16,7,15,8,2,21,20,7,13⟩, ⟨18,12,16,18,12,16,8,13,7,14,11,20,15,19,1,15⟩, ⟨18,17,18,3,6,7,9,6,9,4,22,17,21,22,2,7⟩, ⟨2,9,8,9,15,7,4,18,9,14,8,2,11,3,7,13⟩, ⟨10,5,19,7,11,2,21,14,16,6,12,3,1,15,22,8⟩, ⟨22,20,8,9,0,18,4,18,18,4,22,17,22,17,2,7⟩, ⟨17,14,0,0,12,18,0,0,6,9,0,0,11,5,0,0⟩, ⟨5,16,8,9,2,9,4,18,12,8,22,17,20,3,2,7⟩, ⟨8,18,16,18,3,11,8,13,3,7,21,11,18,13,4,14⟩, ⟨18,0,18,3,15,20,9,6,5,17,12,5,6,11,14,7⟩, ⟨13,16,14,10,4,22,7,20,8,19,9,0,20,15,11,17⟩, ⟨15,0,10,17,9,15,5,11,9,22,10,9,19,2,12,5⟩]),
  ([0, 1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19], [⟨20,13,20,2,21,8,5,11,14,6,2,5,21,1,4,22⟩, ⟨0,16,5,20,11,22,0,15,10,18,7,11,0,5,5,2⟩, ⟨15,7,5,20,2,13,15,10,21,5,10,13,10,6,14,14⟩, ⟨7,4,4,16,0,18,2,9,7,16,7,22,20,6,22,21⟩, ⟨18,0,19,7,11,19,21,14,5,0,2,15,12,4,9,10⟩, ⟨0,6,22,19,7,14,11,15,21,1,17,7,0,22,22,18⟩, ⟨5,13,6,1,22,20,3,2,7,0,10,20,22,7,6,1⟩, ⟨21,22,17,22,22,16,20,21,6,20,17,13,21,6,2,20⟩, ⟨4,12,8,9,11,1,4,18,7,11,8,2,15,9,7,13⟩, ⟨12,6,2,8,12,9,1,16,10,9,18,13,3,9,20,11⟩, ⟨4,20,19,7,3,0,21,14,21,19,10,20,13,10,6,1⟩, ⟨12,18,0,0,22,10,0,0,11,5,0,0,1,13,0,0⟩, ⟨17,15,19,7,14,16,21,14,8,1,10,20,2,17,6,1⟩, ⟨10,6,15,14,2,22,19,5,17,3,20,17,7,21,12,2⟩, ⟨0,11,19,7,2,11,21,14,7,22,13,22,8,1,6,19⟩, ⟨18,11,17,22,8,2,20,21,1,3,12,5,6,1,10,7⟩]),
  ([1, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20], [⟨6,7,9,8,16,0,12,0,20,17,21,12,8,15,0,2⟩, ⟨4,20,8,22,3,0,2,9,21,19,14,8,13,10,0,9⟩, ⟨10,4,19,16,19,0,3,2,18,13,12,20,21,2,0,11⟩, ⟨12,14,9,18,9,0,6,4,17,11,19,1,16,7,0,4⟩, ⟨8,17,12,3,6,0,4,18,19,15,5,16,3,20,0,18⟩, ⟨1,3,21,3,6,11,0,0,2,7,18,18,12,17,2,11⟩, ⟨1,22,9,22,18,21,21,14,17,17,22,11,22,2,3,10⟩, ⟨19,4,19,6,0,18,0,0,13,3,11,22,10,5,16,14⟩, ⟨9,6,10,8,16,4,0,0,22,12,13,15,2,13,19,21⟩, ⟨20,7,18,5,3,6,5,11,1,0,22,14,4,7,14,20⟩, ⟨10,16,20,5,2,20,22,7,1,3,18,5,17,12,8,6⟩, ⟨22,22,10,14,13,5,11,15,18,22,9,14,8,11,4,3⟩, ⟨5,20,22,6,10,1,14,17,9,0,21,15,10,0,11,12⟩, ⟨5,12,15,22,0,12,3,2,22,20,9,17,9,8,15,13⟩, ⟨12,18,20,16,11,22,0,0,19,0,4,0,7,18,16,14⟩, ⟨21,16,3,6,0,5,2,9,14,11,10,18,4,9,22,12⟩]),
  ([0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20], [⟨6,20,0,14,11,14,18,12,15,10,1,3,19,22,6,0⟩, ⟨18,14,16,18,10,19,17,11,22,7,3,9,11,20,18,0⟩, ⟨5,9,5,20,13,4,15,10,1,16,20,14,12,3,5,0⟩, ⟨16,15,0,0,14,22,0,0,17,19,18,8,20,5,16,0⟩, ⟨1,11,6,1,21,10,3,2,14,17,4,12,7,19,1,0⟩, ⟨16,10,12,2,12,5,6,4,18,18,15,19,1,17,6,7⟩, ⟨7,10,13,6,13,20,18,12,16,0,5,22,21,5,19,22⟩, ⟨3,15,10,17,22,1,5,11,9,16,22,19,12,14,12,10⟩, ⟨3,18,6,1,21,5,3,2,0,6,7,4,3,10,3,9⟩, ⟨6,21,20,11,0,8,10,22,4,13,3,11,11,19,5,3⟩, ⟨6,13,12,2,19,10,6,4,0,12,15,10,6,20,7,5⟩, ⟨20,9,6,1,10,0,3,2,6,15,19,5,14,15,15,14⟩, ⟨4,15,4,16,15,1,2,9,21,1,6,13,1,9,11,4⟩, ⟨18,19,9,13,21,15,16,3,21,17,19,0,15,19,13,18⟩, ⟨0,20,9,13,10,18,16,3,10,14,17,18,1,9,11,4⟩, ⟨17,20,20,11,9,22,10,22,5,18,21,4,6,19,3,17⟩]),
  ([0, 1, 2, 3, 4, 5, 7, 8, 12, 14, 15, 16, 17, 21, 22, 23], [⟨19,6,21,6,13,18,17,19,20,10,0,14,19,1,0,7⟩, ⟨21,6,0,0,1,15,9,21,21,6,6,0,1,15,9,15⟩, ⟨3,5,5,20,14,5,15,10,19,0,1,10,18,9,19,15⟩, ⟨21,12,12,2,13,6,6,4,18,0,7,1,18,11,11,16⟩, ⟨15,16,7,5,13,20,15,10,17,1,1,21,2,9,4,19⟩, ⟨5,12,8,9,0,19,4,18,3,4,1,16,11,7,15,22⟩, ⟨3,12,5,20,19,3,14,17,1,4,10,4,7,14,2,9⟩, ⟨17,1,20,11,16,7,10,22,16,20,17,3,10,1,4,12⟩, ⟨0,0,12,2,15,17,6,4,12,2,6,6,18,20,9,5⟩, ⟨0,0,18,3,11,14,9,6,15,14,6,8,9,12,7,6⟩, ⟨0,0,18,3,11,14,9,6,4,9,18,21,8,22,6,3⟩, ⟨0,0,8,9,10,19,4,18,19,17,15,20,8,16,2,1⟩, ⟨0,0,0,0,0,0,0,0,3,21,3,19,17,4,17,8⟩, ⟨20,14,11,21,13,8,17,19,9,16,11,19,16,11,10,22⟩, ⟨19,7,21,15,16,3,22,7,18,3,13,3,10,20,13,14⟩, ⟨13,22,16,18,17,15,8,13,1,20,5,17,14,12,2,15⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 8, 12, 13, 14, 15, 16, 21, 22, 23], [⟨3,11,2,22,19,2,19,5,18,12,19,1,21,10,21,19⟩, ⟨8,0,9,13,3,2,2,1,10,11,2,12,7,17,6,17⟩, ⟨9,6,15,14,6,11,20,21,7,2,7,6,14,3,5,11⟩, ⟨17,19,13,6,3,2,18,12,3,14,3,19,13,15,5,11⟩, ⟨20,13,0,0,14,2,0,0,16,12,15,21,19,16,5,9⟩, ⟨9,5,7,5,10,0,15,10,1,9,11,13,4,11,9,20⟩, ⟨20,11,18,3,4,20,9,6,6,22,20,2,2,3,7,2⟩, ⟨5,22,0,0,9,18,0,0,20,14,8,7,12,17,3,5⟩, ⟨6,1,22,19,7,0,11,15,8,14,20,22,21,17,2,7⟩, ⟨0,0,0,0,0,0,0,0,12,15,12,7,22,16,22,9⟩, ⟨9,13,10,17,22,0,5,11,7,18,2,4,6,1,12,19⟩, ⟨9,13,10,17,22,0,5,11,13,17,8,2,17,3,0,0⟩, ⟨4,16,7,5,20,0,15,10,11,3,19,2,13,12,8,6⟩, ⟨20,14,11,21,13,8,17,19,1,6,3,22,9,8,3,16⟩, ⟨1,4,14,10,17,8,7,20,1,17,11,9,13,21,0,15⟩, ⟨21,8,14,10,14,0,7,20,17,9,22,15,6,16,19,3⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 22, 23], [⟨11,2,1,18,20,5,2,9,19,11,0,4,22,7,12,11⟩, ⟨4,0,5,20,22,8,6,19,10,1,10,21,12,21,2,9⟩, ⟨0,0,0,0,7,17,16,3,0,0,0,0,7,17,16,3⟩, ⟨12,18,20,11,15,21,13,1,18,19,2,12,5,11,9,14⟩, ⟨18,0,11,21,10,14,1,16,22,16,22,14,11,15,6,17⟩, ⟨13,14,14,10,7,14,19,5,21,0,12,5,9,16,21,19⟩, ⟨10,8,18,3,6,10,21,14,17,13,21,1,2,6,20,3⟩, ⟨19,22,14,10,0,20,9,6,20,3,3,10,6,3,17,10⟩, ⟨17,9,18,3,14,20,8,13,2,18,16,15,16,22,0,12⟩, ⟨7,21,5,20,8,12,14,17,2,1,5,17,1,5,15,10⟩, ⟨9,10,7,5,12,5,2,9,15,11,1,11,2,18,14,11⟩, ⟨17,11,16,18,8,22,18,12,3,17,22,4,12,14,17,3⟩, ⟨21,12,20,11,16,8,17,19,14,17,22,21,19,10,20,14⟩, ⟨4,12,16,18,21,20,8,13,14,15,19,9,11,20,19,17⟩, ⟨22,4,12,2,15,11,9,6,1,12,15,2,4,0,21,11⟩, ⟨20,10,15,14,12,2,10,22,4,15,17,3,8,21,9,14⟩]),
  ([0, 1, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 23], [⟨6,22,15,5,3,14,1,16,1,2,6,14,19,7,2,20⟩, ⟨6,15,4,16,15,9,11,7,8,0,3,17,4,21,6,10⟩, ⟨0,0,0,0,7,17,16,3,0,0,0,0,7,17,16,3⟩, ⟨14,10,19,7,8,22,18,12,16,18,18,8,20,11,13,15⟩, ⟨4,10,18,3,13,7,12,8,13,0,2,19,21,15,1,10⟩, ⟨13,14,14,10,7,14,19,5,21,0,12,5,9,16,21,19⟩, ⟨11,4,6,1,14,22,12,8,16,1,6,22,21,6,22,15⟩, ⟨12,4,6,1,13,5,3,2,4,18,16,1,11,3,3,18⟩, ⟨6,7,12,2,18,3,15,10,13,12,20,14,14,22,1,18⟩, ⟨2,18,19,7,14,21,13,1,7,15,11,4,21,5,5,19⟩, ⟨1,19,11,21,17,1,5,11,0,15,6,4,11,18,21,7⟩, ⟨0,10,13,6,10,2,10,22,20,14,1,15,11,14,6,6⟩, ⟨21,12,20,11,16,8,17,19,14,17,22,21,19,10,20,14⟩, ⟨11,7,1,4,8,12,14,17,7,0,6,18,6,20,10,9⟩, ⟨11,2,6,1,19,17,16,3,12,6,19,1,2,0,22,17⟩, ⟨22,2,14,10,5,3,15,10,2,14,10,22,0,21,13,15⟩]),
  ([0, 1, 2, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22], [⟨15,4,4,7,11,4,20,21,6,14,8,0,3,19,16,3⟩, ⟨7,13,13,6,2,3,4,10,6,9,16,18,19,20,1,8⟩, ⟨0,0,0,0,22,14,1,16,0,0,0,0,22,14,1,16⟩, ⟨15,8,5,20,15,12,14,17,14,4,8,9,9,6,11,15⟩, ⟨20,1,1,4,15,7,12,8,4,6,3,12,11,3,10,22⟩, ⟨13,14,14,10,19,7,7,20,21,0,12,5,21,9,9,11⟩, ⟨0,3,22,19,5,8,11,15,15,17,1,11,3,6,22,8⟩, ⟨20,11,9,13,1,3,16,3,11,21,5,9,16,18,9,2⟩, ⟨12,18,20,11,18,2,10,22,1,20,6,20,21,5,8,0⟩, ⟨11,0,8,9,4,10,4,18,12,4,13,13,10,16,14,14⟩, ⟨20,4,21,15,11,9,22,7,8,2,0,0,8,6,7,0⟩, ⟨3,4,17,22,9,4,20,21,14,18,17,18,2,8,22,13⟩, ⟨21,12,20,11,0,2,10,22,14,17,22,21,3,4,13,17⟩, ⟨3,0,21,15,22,9,22,7,0,20,17,10,3,0,2,16⟩, ⟨5,14,21,15,18,9,22,7,1,21,10,18,17,8,16,5⟩, ⟨12,22,16,18,5,20,8,13,22,16,18,12,19,11,9,22⟩]),
  ([1, 2, 3, 5, 6, 7, 8, 9, 13, 14, 15, 17, 18, 19, 20, 21], [⟨17,8,9,18,2,19,15,2,12,12,4,1,11,21,15,18⟩, ⟨3,2,2,5,5,20,8,13,9,1,21,11,9,15,4,14⟩, ⟨22,17,4,2,10,6,7,20,18,18,6,13,5,20,11,4⟩, ⟨8,20,17,20,18,14,1,16,10,6,18,16,0,12,10,12⟩, ⟨22,14,14,7,18,22,13,1,15,9,6,13,22,3,11,4⟩, ⟨19,19,3,11,1,18,15,10,20,2,14,15,16,19,18,17⟩, ⟨1,22,21,6,14,17,17,19,1,6,2,12,11,11,19,9⟩, ⟨9,17,11,4,1,1,5,11,21,2,14,15,8,12,18,17⟩, ⟨20,14,1,9,2,5,2,9,15,16,11,20,2,12,1,15⟩, ⟨2,22,0,19,11,20,8,13,4,0,21,11,3,15,4,14⟩, ⟨15,0,12,14,10,1,5,11,11,0,21,11,5,7,4,14⟩, ⟨18,10,11,16,7,10,4,18,6,0,5,7,7,1,13,11⟩, ⟨19,12,13,14,3,5,2,9,11,4,5,9,17,12,5,10⟩, ⟨7,1,0,1,11,18,21,14,16,3,13,1,4,19,3,12⟩, ⟨3,20,9,9,21,14,1,16,21,12,14,10,22,0,4,0⟩, ⟨2,4,0,5,6,21,13,1,19,11,18,16,6,11,10,12⟩]),
  ([0, 2, 3, 4, 5, 6, 8, 10, 11, 12, 16, 17, 18, 20, 22, 23], [⟨8,4,3,3,9,6,6,16,12,1,20,9,9,3,3,4⟩, ⟨16,8,5,20,8,11,16,20,6,11,12,7,12,0,19,14⟩, ⟨13,7,14,10,0,13,8,7,9,6,4,21,1,20,0,2⟩, ⟨16,6,7,5,4,11,16,20,22,11,14,18,16,20,10,10⟩, ⟨11,2,14,10,6,22,0,19,22,10,22,16,12,9,20,17⟩, ⟨18,1,13,6,1,15,19,22,13,11,10,5,21,1,4,20⟩, ⟨16,16,11,21,19,15,17,19,4,16,11,6,4,10,0,17⟩, ⟨9,8,21,15,1,10,0,17,22,7,19,21,6,3,3,15⟩, ⟨4,22,1,4,19,6,5,7,16,0,17,8,5,10,2,16⟩, ⟨1,2,22,19,10,12,17,6,22,18,11,20,15,22,1,15⟩, ⟨18,4,12,2,15,18,6,4,3,7,11,6,20,11,0,17⟩, ⟨3,20,13,6,22,10,7,17,21,14,10,0,7,7,2,1⟩, ⟨12,10,7,5,0,16,22,11,15,5,22,11,5,5,0,17⟩, ⟨10,3,10,17,21,7,0,7,7,4,5,11,17,22,21,19⟩, ⟨12,17,20,11,1,13,20,7,11,16,14,1,0,4,17,19⟩, ⟨1,13,3,12,6,1,3,16,0,19,0,15,9,8,6,11⟩]),
  ([0, 1, 3, 4, 6, 7, 9, 10, 12, 13, 15, 16, 18, 20, 21, 22], [⟨4,14,7,19,6,4,2,9,7,18,8,17,7,14,13,1⟩, ⟨19,7,16,18,17,16,22,22,5,18,20,17,15,22,20,16⟩, ⟨11,14,12,2,9,13,20,21,0,16,14,22,12,16,7,16⟩, ⟨10,20,17,22,17,20,10,22,14,4,21,5,19,12,20,5⟩, ⟨0,14,13,6,6,11,9,6,14,5,22,0,18,7,9,16⟩, ⟨3,3,13,6,2,17,16,3,19,5,1,20,18,5,22,14⟩, ⟨4,9,8,9,8,5,18,12,22,3,11,18,2,12,14,12⟩, ⟨7,19,3,12,4,19,13,1,6,12,8,18,6,10,18,14⟩, ⟨5,9,21,15,1,18,22,7,22,22,0,20,12,19,8,7⟩, ⟨4,14,3,12,5,3,8,13,13,21,10,17,6,5,18,15⟩, ⟨10,6,3,12,0,7,15,10,22,15,13,4,0,8,18,5⟩, ⟨10,16,12,2,17,10,17,19,8,9,22,5,5,10,11,12⟩, ⟨5,5,2,8,8,15,7,20,3,21,18,6,1,4,11,16⟩, ⟨19,13,11,21,11,3,0,0,1,19,2,0,17,19,16,16⟩, ⟨21,8,11,21,5,21,11,15,9,2,15,4,5,14,0,19⟩, ⟨6,10,9,13,3,21,13,1,4,6,9,9,11,13,10,19⟩]),
  ([0, 2, 4, 8, 9, 10, 11, 12, 13, 14, 16, 17, 20, 21, 22, 23], [⟨2,18,11,12,1,5,4,20,0,21,11,18,15,5,18,18⟩, ⟨13,3,21,15,3,11,10,8,17,7,13,0,7,1,14,0⟩, ⟨8,14,17,22,0,2,1,15,3,5,10,4,19,7,20,4⟩, ⟨1,10,12,2,11,18,11,8,11,17,15,16,16,19,16,17⟩, ⟨4,20,9,13,14,21,15,16,20,20,3,13,11,20,12,13⟩, ⟨18,0,20,11,2,15,5,18,6,18,14,1,17,15,20,12⟩, ⟨10,11,10,17,9,12,1,17,6,6,14,7,11,0,3,8⟩, ⟨19,22,16,18,2,8,21,5,20,14,14,2,11,3,7,21⟩, ⟨0,3,2,8,7,22,7,7,9,0,13,2,19,0,19,7⟩, ⟨6,17,15,14,22,10,11,17,18,14,18,8,9,18,21,19⟩, ⟨3,12,7,5,10,1,0,21,19,3,4,10,5,17,18,3⟩, ⟨2,21,4,16,16,18,8,0,9,21,21,16,3,14,18,5⟩, ⟨0,17,3,12,19,12,17,18,4,15,4,8,13,8,11,13⟩, ⟨7,4,5,20,2,20,15,4,16,19,22,21,21,3,1,16⟩, ⟨5,20,0,0,15,15,8,11,8,15,2,9,20,4,10,2⟩, ⟨5,12,8,9,4,10,22,14,7,15,21,18,0,4,15,0⟩]),
  ([0, 1, 2, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 19, 22, 23], [⟨2,18,15,5,19,16,14,17,12,2,19,3,1,8,0,13⟩, ⟨19,14,0,0,7,11,9,21,15,5,16,13,12,21,12,18⟩, ⟨17,13,2,8,7,3,2,9,16,21,19,7,4,1,9,2⟩, ⟨3,6,18,3,12,0,9,6,6,20,20,3,14,22,18,4⟩, ⟨3,4,12,2,15,2,6,4,0,20,11,7,9,13,1,14⟩, ⟨8,18,6,1,6,12,3,2,19,14,16,22,3,8,10,10⟩, ⟨15,3,10,17,14,1,5,11,13,0,7,10,20,14,17,1⟩, ⟨13,14,20,11,15,4,10,22,14,5,13,11,5,18,7,11⟩, ⟨13,19,5,20,15,20,14,17,2,13,19,4,20,10,20,8⟩, ⟨12,3,11,21,8,4,17,19,11,20,2,0,15,19,9,0⟩, ⟨1,1,4,16,15,20,2,9,10,18,12,16,4,12,11,1⟩, ⟨6,1,11,21,9,3,17,19,0,1,2,9,16,4,4,17⟩, ⟨14,18,19,7,12,4,21,14,4,11,17,5,17,17,0,16⟩, ⟨5,14,0,0,9,8,0,0,7,13,2,21,18,6,9,19⟩, ⟨10,14,15,14,13,10,19,5,3,21,1,3,22,9,13,4⟩, ⟨10,6,13,6,15,2,18,12,20,4,16,16,18,10,21,14⟩]),
  ([0, 1, 3, 4, 6, 7, 9, 10, 11, 12, 14, 15, 16, 19, 21, 23], [⟨0,16,19,21,13,14,16,3,10,18,2,16,21,13,0,9⟩, ⟨7,14,9,13,16,7,20,13,6,21,21,7,19,12,8,1⟩, ⟨8,19,17,22,7,11,13,1,20,21,10,19,10,14,5,1⟩, ⟨21,17,17,22,16,18,16,3,0,13,16,8,14,18,21,1⟩, ⟨11,2,20,11,13,5,0,0,15,22,2,19,11,10,20,13⟩, ⟨21,4,8,9,18,7,15,10,13,15,6,8,1,2,21,17⟩, ⟨14,13,17,22,9,4,6,4,20,15,8,5,4,18,14,18⟩, ⟨8,9,18,3,13,2,2,9,18,2,20,4,22,15,5,21⟩, ⟨16,5,6,1,9,5,13,1,10,0,19,16,22,11,16,11⟩, ⟨0,0,2,8,13,10,22,7,19,14,7,21,1,16,16,9⟩, ⟨1,12,7,5,13,1,21,14,18,2,7,12,1,2,12,21⟩, ⟨20,14,10,17,13,4,11,15,11,4,5,16,5,13,0,18⟩, ⟨13,4,19,7,20,6,16,3,22,0,14,15,7,8,15,19⟩, ⟨19,2,22,19,5,9,7,20,21,19,22,18,16,7,9,8⟩, ⟨0,7,4,16,17,2,17,19,2,9,5,13,22,8,17,20⟩, ⟨1,4,10,17,5,7,6,4,17,2,19,10,1,14,6,6⟩]),
  ([1, 2, 4, 5, 6, 7, 8, 11, 12, 14, 16, 17, 18, 19, 20, 21], [⟨13,22,9,20,14,9,11,7,3,4,8,2,6,19,7,13⟩, ⟨15,15,3,21,14,13,19,5,6,6,6,13,5,1,11,4⟩, ⟨18,18,14,11,0,1,5,11,7,21,17,10,20,3,12,19⟩, ⟨10,3,13,10,13,2,10,22,3,0,5,7,5,4,13,11⟩, ⟨2,5,1,11,7,19,21,14,11,1,3,18,2,21,17,2⟩, ⟨16,5,6,18,1,18,15,10,15,4,17,10,0,9,12,19⟩, ⟨12,1,10,5,2,1,6,4,7,15,14,15,21,6,18,17⟩, ⟨22,11,17,16,5,11,9,6,14,20,12,3,10,14,22,8⟩, ⟨16,10,10,17,12,1,5,11,4,9,7,19,3,20,9,20⟩, ⟨22,4,11,10,10,17,16,3,14,5,7,19,17,5,9,20⟩, ⟨9,10,3,14,13,11,9,6,6,12,7,19,16,10,9,20⟩, ⟨3,4,1,12,19,13,19,5,10,4,5,7,6,9,13,11⟩, ⟨12,15,8,5,17,7,12,8,13,6,3,20,9,3,9,1⟩, ⟨16,17,9,10,20,9,22,7,17,0,3,10,14,13,0,13⟩, ⟨3,10,21,10,12,11,9,6,21,14,12,21,22,3,8,14⟩, ⟨15,13,2,7,9,19,3,2,5,7,14,15,21,17,18,17⟩]),
  ([1, 4, 5, 6, 8, 9, 10, 11, 13, 15, 16, 17, 19, 21, 22, 23], [⟨12,7,11,5,17,19,10,14,2,13,22,17,3,5,19,11⟩, ⟨11,7,20,14,13,12,8,13,5,6,7,12,0,22,18,17⟩, ⟨14,14,4,15,17,14,17,19,11,2,5,14,22,19,22,2⟩, ⟨22,20,16,9,6,11,16,3,13,7,18,6,21,3,8,22⟩, ⟨2,10,3,4,13,0,14,17,22,21,19,3,18,5,19,8⟩, ⟨9,0,11,14,2,16,2,9,11,8,5,7,14,5,14,18⟩, ⟨17,13,2,5,20,3,0,0,22,10,20,22,4,10,7,1⟩, ⟨4,10,3,5,12,15,1,16,15,8,17,1,9,12,21,7⟩, ⟨19,19,17,17,5,19,2,9,10,6,18,14,20,11,17,6⟩, ⟨22,18,1,8,11,6,20,21,16,10,22,15,17,0,3,5⟩, ⟨11,16,11,1,9,21,7,20,12,7,11,6,14,2,12,6⟩, ⟨0,14,20,7,4,11,0,0,15,14,1,7,1,18,20,2⟩, ⟨13,0,10,15,6,22,20,21,7,22,9,13,16,9,7,13⟩, ⟨10,4,6,14,19,0,10,22,18,13,8,3,21,2,2,17⟩, ⟨10,21,22,11,16,13,10,22,15,18,19,1,0,20,14,10⟩, ⟨7,10,6,20,10,12,22,7,7,10,1,0,10,12,19,21⟩]),
  ([2, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16, 17, 18, 20, 22, 23], [⟨20,12,21,8,4,2,4,9,16,19,7,18,3,1,4,7⟩, ⟨2,22,9,0,14,7,7,0,16,9,6,22,6,22,10,6⟩, ⟨11,4,18,13,2,3,5,7,6,7,15,12,18,19,17,8⟩, ⟨16,18,4,22,11,13,1,19,10,17,8,8,21,0,14,22⟩, ⟨6,21,6,12,17,20,13,16,8,6,2,15,6,9,11,2⟩, ⟨3,6,16,0,1,4,3,18,22,13,17,5,0,3,10,0⟩, ⟨1,8,22,10,12,3,5,17,22,0,15,0,0,14,3,13⟩, ⟨18,20,14,4,13,6,11,17,2,2,22,20,9,2,17,0⟩, ⟨20,3,16,9,2,5,10,3,6,16,6,11,10,13,1,1⟩, ⟨14,12,4,1,0,7,11,3,21,10,0,7,15,10,12,22⟩, ⟨0,21,13,15,13,7,9,21,21,0,8,4,0,16,17,16⟩, ⟨16,3,20,16,7,1,2,20,10,11,0,8,16,20,17,12⟩, ⟨4,2,4,15,2,0,20,17,22,5,14,9,18,16,16,4⟩, ⟨9,16,12,4,13,6,19,18,17,2,0,15,15,8,17,13⟩, ⟨7,11,22,2,12,3,13,9,18,9,2,22,9,0,0,1⟩, ⟨0,5,4,5,4,13,22,19,13,11,13,22,13,22,16,9⟩]),
  ([1, 2, 3, 5, 7, 8, 9, 12, 14, 16, 17, 18, 19, 20, 22, 23], [⟨15,18,15,9,20,13,15,2,16,8,14,15,18,10,18,17⟩, ⟨15,19,3,1,0,15,13,1,20,21,6,13,0,17,11,4⟩, ⟨10,6,21,18,19,7,16,3,14,22,10,14,20,8,3,22⟩, ⟨8,20,20,14,6,16,4,18,5,1,2,12,7,5,19,9⟩, ⟨14,10,18,15,15,4,8,13,20,14,17,10,10,14,12,19⟩, ⟨1,1,4,20,3,15,17,19,12,9,5,7,9,2,13,11⟩, ⟨17,19,13,8,0,2,14,17,2,20,5,7,4,12,13,11⟩, ⟨22,17,6,11,22,8,6,4,21,6,2,12,12,9,19,9⟩, ⟨5,12,17,8,22,7,2,9,13,12,18,16,9,18,10,12⟩, ⟨21,1,14,21,4,17,8,13,6,19,22,17,11,18,2,7⟩, ⟨8,12,11,16,21,22,4,18,17,0,11,20,2,4,1,15⟩, ⟨20,18,6,4,10,1,20,21,0,4,0,2,0,22,15,22⟩, ⟨16,22,6,13,5,18,2,9,10,6,9,0,13,20,11,17⟩, ⟨2,21,10,6,5,13,4,18,5,22,8,20,20,19,16,19⟩, ⟨13,22,7,8,17,17,9,6,0,15,22,17,14,9,2,7⟩, ⟨22,11,15,21,11,5,5,11,18,14,4,1,11,8,15,18⟩]),
  ([1, 2, 3, 5, 6, 10, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], [⟨9,12,8,7,20,11,17,11,7,14,21,11,7,20,4,14⟩, ⟨6,10,12,9,14,21,16,3,15,2,18,16,8,1,10,12⟩, ⟨8,16,14,21,10,4,8,13,3,0,2,12,21,10,19,9⟩, ⟨22,5,2,4,5,8,9,6,19,22,14,15,14,21,18,17⟩, ⟨6,0,17,14,22,16,13,1,18,20,9,8,14,20,5,6⟩, ⟨16,22,21,7,13,18,15,10,7,20,12,3,20,17,22,8⟩, ⟨13,10,17,2,18,1,14,17,13,22,12,3,3,17,22,8⟩, ⟨10,4,17,8,0,12,2,9,16,20,22,17,0,22,2,7⟩, ⟨22,11,21,13,1,21,3,2,5,13,22,17,0,21,2,7⟩, ⟨17,22,15,18,12,10,11,15,12,4,20,5,7,18,6,21⟩, ⟨8,4,6,3,18,12,22,7,20,3,19,1,19,11,0,4⟩, ⟨20,18,7,19,6,13,10,22,22,9,13,1,22,10,3,12⟩, ⟨0,11,22,1,9,7,1,16,17,19,19,17,2,6,17,11⟩, ⟨15,11,3,9,22,8,19,5,10,16,6,13,1,19,11,4⟩, ⟨6,21,7,9,9,17,7,20,9,15,18,16,15,11,10,12⟩, ⟨21,17,19,8,4,22,19,5,13,5,17,10,0,16,12,19⟩]),
  ([1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 19, 21, 22], [⟨21,14,2,16,6,1,17,11,10,4,10,13,12,16,6,4⟩, ⟨1,15,22,4,4,13,19,5,11,12,10,12,0,1,1,22⟩, ⟨5,13,6,9,14,2,10,22,10,15,2,6,14,4,17,14⟩, ⟨17,2,15,19,19,11,9,6,1,4,12,4,10,10,19,3⟩, ⟨8,16,4,14,4,16,6,4,6,4,2,8,16,8,0,19⟩, ⟨14,9,21,4,15,10,21,14,5,5,3,9,22,16,15,5⟩, ⟨14,8,10,20,5,18,22,7,2,5,9,3,8,16,13,5⟩, ⟨3,5,9,5,13,11,9,6,11,1,19,20,1,3,20,11⟩, ⟨7,14,6,4,0,4,20,21,8,1,5,19,16,4,18,8⟩, ⟨19,3,3,18,1,14,1,16,2,8,11,7,13,0,11,15⟩, ⟨20,12,7,8,6,11,9,6,0,10,22,12,16,20,11,13⟩, ⟨20,0,12,20,12,17,16,3,14,19,14,20,7,15,3,15⟩, ⟨15,0,6,16,8,13,19,5,7,15,3,17,7,5,1,12⟩, ⟨15,8,10,3,9,2,10,22,22,12,22,19,11,22,4,12⟩, ⟨19,7,8,22,14,14,1,16,14,4,4,19,20,13,11,2⟩, ⟨9,6,21,10,0,11,9,6,19,11,6,13,17,14,3,17⟩]),
  ([1, 3, 5, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 21, 22, 23], [⟨14,8,15,1,13,20,16,18,22,3,11,14,14,8,17,6⟩, ⟨4,19,22,12,7,3,12,8,15,11,18,19,20,17,2,5⟩, ⟨8,21,15,20,21,13,18,12,19,0,12,1,15,14,12,5⟩, ⟨14,22,9,3,20,20,11,15,2,12,12,6,0,9,14,1⟩, ⟨7,1,6,5,14,22,1,16,10,17,6,14,6,21,16,17⟩, ⟨14,18,2,11,16,21,4,18,19,7,15,12,6,20,17,8⟩, ⟨1,12,1,2,10,9,5,11,19,7,13,15,9,17,4,10⟩, ⟨19,21,7,20,2,9,4,18,13,22,7,22,22,21,1,13⟩, ⟨20,19,16,20,8,16,7,20,8,11,0,4,21,7,20,6⟩, ⟨1,18,8,15,19,3,16,3,13,20,5,19,7,20,4,6⟩, ⟨14,0,7,0,22,10,0,0,15,13,17,3,22,13,0,20⟩, ⟨7,18,5,22,22,22,21,14,15,11,19,8,13,8,12,3⟩, ⟨18,0,10,5,4,13,13,1,10,3,2,11,16,0,2,21⟩, ⟨1,17,11,12,7,0,9,6,17,16,15,4,8,8,0,19⟩, ⟨3,14,0,14,3,14,18,12,6,11,12,4,15,17,4,21⟩, ⟨9,1,15,0,16,7,17,19,14,6,3,13,17,22,15,6⟩]),
  ([2, 3, 4, 7, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 21, 23], [⟨3,16,2,9,7,20,8,11,15,13,6,4,22,1,18,1⟩, ⟨2,14,7,22,18,15,20,17,17,19,8,3,10,1,19,21⟩, ⟨20,8,19,17,13,16,3,13,18,22,11,15,8,18,10,21⟩, ⟨22,17,17,13,16,13,16,20,9,6,5,4,19,5,0,10⟩, ⟨5,11,19,18,3,3,3,1,11,4,6,18,3,13,2,21⟩, ⟨13,20,20,4,12,22,6,20,17,10,1,4,11,19,20,0⟩, ⟨1,7,9,12,8,8,4,10,10,7,13,8,15,14,8,16⟩, ⟨0,9,22,16,15,6,6,1,18,22,16,21,7,20,11,1⟩, ⟨3,3,20,16,0,22,22,13,3,13,17,6,22,20,10,10⟩, ⟨11,17,19,13,20,9,1,18,20,15,15,7,18,20,9,13⟩, ⟨4,14,6,2,10,2,5,10,5,22,1,15,4,22,14,19⟩, ⟨22,0,10,3,12,19,15,3,16,19,8,14,13,22,13,17⟩, ⟨6,21,12,3,8,18,16,0,20,15,2,15,20,4,0,16⟩, ⟨7,14,7,21,22,0,11,8,7,19,21,16,10,22,5,14⟩, ⟨9,19,13,2,20,11,14,20,14,2,20,16,10,7,0,17⟩, ⟨21,15,19,17,13,10,1,16,13,16,11,4,10,6,16,2⟩])
]

theorem certsC2_ok : checkCertList rowAB certsC2 = true := rfl

end Gupb24
-- ===== END Gupb24/CertC2.lean =====

-- ===== BEGIN Gupb24/CertC3.lean =====
namespace Gupb24

def certsC3 : List (List Nat × List Vec16) := [
  ([1, 2, 3, 4, 6, 8, 9, 10, 12, 13, 15, 17, 18, 19, 22, 23], [⟨10,5,3,14,10,17,18,4,13,13,6,5,10,22,7,9⟩, ⟨9,7,21,0,7,13,7,20,16,14,21,15,12,4,6,0⟩, ⟨22,12,5,12,18,20,7,20,9,9,12,13,11,15,4,19⟩, ⟨8,6,13,2,8,15,3,2,21,18,15,15,21,9,13,8⟩, ⟨14,9,18,21,9,17,19,5,3,2,4,12,6,8,9,14⟩, ⟨4,20,21,0,4,3,6,4,10,11,0,13,18,18,18,12⟩, ⟨22,8,6,17,22,3,17,19,22,7,2,12,6,17,19,9⟩, ⟨7,22,17,15,3,20,11,15,6,19,9,22,13,0,12,3⟩, ⟨19,14,3,0,20,20,14,17,19,18,12,18,15,10,18,13⟩, ⟨20,2,20,15,22,8,2,9,2,0,2,12,22,1,19,9⟩, ⟨20,8,11,16,6,5,4,18,15,6,11,11,4,0,8,12⟩, ⟨1,12,18,4,15,21,7,20,8,11,2,11,0,6,7,1⟩, ⟨6,21,15,1,11,22,22,7,10,16,6,15,21,18,3,3⟩, ⟨5,12,14,1,1,21,2,9,21,2,5,7,17,3,0,17⟩, ⟨17,9,21,10,4,16,9,6,15,8,2,18,12,21,22,11⟩, ⟨22,14,6,15,9,5,21,14,17,2,21,9,15,1,3,21⟩]),
  ([1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 15, 17, 18, 20, 21], [⟨8,4,9,0,7,17,5,3,16,14,6,7,2,5,4,18⟩, ⟨18,11,18,17,15,1,5,11,17,8,2,11,2,4,14,19⟩, ⟨9,9,6,2,15,14,1,16,10,4,19,5,15,8,15,14⟩, ⟨20,11,4,21,6,3,15,10,11,13,4,12,8,15,1,0⟩, ⟨18,19,11,3,15,7,7,20,6,6,9,6,20,20,18,3⟩, ⟨8,5,12,11,9,8,11,15,12,4,16,20,14,17,2,4⟩, ⟨3,10,14,6,3,12,15,10,0,10,20,1,16,10,9,15⟩, ⟨22,8,2,11,3,22,18,12,8,16,3,5,0,8,21,17⟩, ⟨0,7,10,20,4,9,22,7,6,6,10,0,8,4,2,1⟩, ⟨22,16,11,4,21,1,5,11,1,21,14,10,8,9,16,21⟩, ⟨21,2,19,1,2,2,10,22,16,0,8,4,7,19,17,16⟩, ⟨8,1,8,21,11,19,3,2,19,7,16,16,14,20,5,21⟩, ⟨20,21,13,13,22,10,4,18,12,19,20,14,10,22,5,0⟩, ⟨17,20,17,17,17,6,7,20,18,0,20,9,7,3,8,0⟩, ⟨5,1,6,15,3,18,21,14,10,18,15,4,8,21,11,21⟩, ⟨11,19,2,13,6,12,14,17,9,12,12,22,10,9,2,2⟩]),
  ([2, 3, 4, 5, 6, 9, 11, 12, 14, 15, 16, 17, 18, 21, 22, 23], [⟨1,6,6,20,10,2,20,19,9,15,5,15,12,4,22,9⟩, ⟨8,19,0,19,21,10,12,7,16,5,13,14,0,12,14,6⟩, ⟨22,15,2,12,5,22,1,14,15,10,15,2,9,3,5,2⟩, ⟨0,12,19,2,0,4,1,12,11,10,18,21,20,1,21,18⟩, ⟨18,16,18,14,3,1,15,3,22,9,14,0,4,2,16,13⟩, ⟨21,18,7,16,7,22,5,8,12,5,12,13,22,14,20,1⟩, ⟨13,10,22,14,20,11,1,21,19,11,15,16,10,1,14,14⟩, ⟨4,14,21,2,14,12,16,11,14,8,11,13,5,3,7,13⟩, ⟨14,11,13,9,7,17,8,14,7,6,15,22,11,21,12,13⟩, ⟨10,5,15,8,18,3,4,19,0,4,12,6,0,19,9,21⟩, ⟨13,12,9,10,14,18,8,5,1,20,9,3,10,13,4,6⟩, ⟨20,3,2,6,4,3,4,1,2,9,20,18,10,19,10,20⟩, ⟨11,16,19,2,11,2,8,13,13,1,7,18,0,14,20,5⟩, ⟨20,17,2,14,7,20,12,8,3,18,21,10,20,10,15,6⟩, ⟨0,19,11,6,5,12,10,14,19,3,21,16,4,11,6,10⟩, ⟨11,21,4,10,0,5,18,11,21,15,17,1,14,19,6,22⟩]),
  ([2, 4, 5, 6, 7, 8, 9, 11, 12, 13, 15, 16, 19, 20, 21, 23], [⟨9,6,19,3,1,21,12,1,17,1,16,17,2,9,8,8⟩, ⟨17,4,10,12,10,19,5,2,20,22,16,10,12,20,13,0⟩, ⟨21,3,20,4,3,9,7,7,17,4,22,5,18,2,4,13⟩, ⟨8,8,9,1,16,2,7,11,5,18,16,13,16,6,1,10⟩, ⟨18,9,22,10,14,2,12,18,3,3,4,2,10,12,11,6⟩, ⟨8,15,0,18,3,11,10,22,18,0,20,8,18,16,17,8⟩, ⟨20,16,7,6,21,10,17,18,18,7,8,17,4,20,16,17⟩, ⟨19,3,21,12,0,22,12,12,20,21,8,14,7,19,5,7⟩, ⟨17,1,6,11,4,8,19,19,8,1,8,1,15,13,11,2⟩, ⟨21,2,4,6,11,13,8,5,22,7,6,13,22,20,11,4⟩, ⟨13,5,3,19,5,16,9,15,22,13,14,5,19,10,12,22⟩, ⟨0,19,16,12,11,22,3,12,0,0,9,12,3,14,12,4⟩, ⟨16,10,1,20,13,7,22,8,6,1,11,3,16,1,20,19⟩, ⟨6,17,10,13,15,2,22,22,0,15,4,18,20,11,5,13⟩, ⟨9,12,2,21,8,3,16,10,5,11,7,14,13,17,6,11⟩, ⟨0,22,0,12,2,6,21,20,19,11,11,18,3,10,9,16⟩]),
  ([0, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 22], [⟨18,6,0,14,19,2,14,22,11,1,11,11,0,6,8,12⟩, ⟨5,22,13,6,10,8,0,19,2,10,5,12,15,13,4,5⟩, ⟨3,6,15,14,1,9,9,7,21,9,15,20,17,2,4,2⟩, ⟨22,2,20,11,21,22,21,1,7,11,10,8,0,1,0,20⟩, ⟨11,14,19,7,21,5,2,5,22,12,20,3,18,2,5,5⟩, ⟨1,3,22,19,3,13,3,21,14,9,16,5,12,22,3,11⟩, ⟨7,2,1,4,22,16,8,15,7,2,5,14,22,16,5,21⟩, ⟨10,20,4,16,22,0,19,0,14,13,17,2,0,1,8,1⟩, ⟨12,15,0,0,10,3,12,10,19,20,5,22,6,22,9,16⟩, ⟨19,22,19,7,12,8,4,19,5,12,2,13,20,16,8,17⟩, ⟨4,2,3,12,12,8,20,19,6,3,11,16,20,4,22,6⟩, ⟨18,3,8,9,7,1,10,11,6,11,0,16,3,19,8,13⟩, ⟨0,15,8,9,13,20,17,13,18,4,20,5,5,22,6,21⟩, ⟨10,12,12,2,2,11,0,6,5,15,16,7,18,4,18,10⟩, ⟨4,15,13,6,0,21,12,1,17,21,2,16,9,7,8,1⟩, ⟨16,15,5,20,13,4,14,21,14,7,17,11,1,15,1,4⟩]),
  ([0, 2, 3, 5, 7, 9, 10, 11, 13, 14, 16, 17, 19, 20, 21, 23], [⟨10,3,18,17,7,6,21,4,6,10,13,4,6,5,17,15⟩, ⟨18,4,4,16,0,5,12,0,6,4,3,11,8,0,22,17⟩, ⟨18,2,15,14,15,10,21,2,8,22,3,12,9,5,18,5⟩, ⟨4,14,10,17,21,11,7,8,9,21,3,20,14,8,9,1⟩, ⟨7,16,2,8,17,3,20,22,5,11,20,0,10,11,3,12⟩, ⟨2,19,5,20,20,16,12,20,16,19,16,19,3,18,0,7⟩, ⟨16,8,2,8,19,20,14,8,7,2,9,22,15,5,18,22⟩, ⟨7,8,4,16,15,17,20,5,15,11,21,5,7,2,5,17⟩, ⟨14,9,20,11,16,11,18,10,21,18,22,19,11,3,17,6⟩, ⟨12,6,6,1,5,2,7,19,13,10,22,11,11,8,3,10⟩, ⟨2,11,19,7,7,13,8,22,11,1,10,20,5,6,2,19⟩, ⟨8,17,11,21,21,21,13,2,16,14,10,18,10,7,10,20⟩, ⟨4,4,8,9,22,8,2,21,8,0,7,0,5,6,13,2⟩, ⟨12,3,13,6,15,20,7,17,0,1,4,6,12,17,7,19⟩, ⟨13,7,14,10,8,13,20,12,21,12,16,7,11,19,2,13⟩, ⟨12,7,7,5,16,18,18,17,9,0,6,12,14,18,15,16⟩]),
  ([0, 3, 6, 7, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23], [⟨6,15,14,1,7,21,4,22,21,6,16,4,5,19,14,3⟩, ⟨18,15,15,14,8,19,9,1,14,22,16,4,7,18,14,3⟩, ⟨10,14,12,2,0,2,4,10,4,13,18,16,10,12,10,12⟩, ⟨17,16,9,13,21,3,1,5,12,19,14,15,14,19,18,17⟩, ⟨14,9,16,18,14,1,9,10,8,8,0,0,1,11,0,0⟩, ⟨21,4,19,7,18,1,14,3,16,7,14,15,11,17,18,17⟩, ⟨1,22,3,12,2,21,19,17,8,4,5,7,21,17,13,11⟩, ⟨8,17,7,5,6,18,7,6,20,19,10,14,9,21,3,22⟩, ⟨6,0,1,4,4,8,22,3,11,13,4,1,7,22,15,18⟩, ⟨2,4,2,8,7,22,13,10,18,9,5,7,10,1,13,11⟩, ⟨12,22,7,5,15,10,13,10,5,3,19,22,18,0,8,5⟩, ⟨21,8,14,10,6,15,5,13,10,10,8,4,9,18,22,12⟩, ⟨14,13,22,19,3,1,19,1,8,12,22,9,13,11,8,18⟩, ⟨19,13,11,21,9,0,2,13,9,19,0,18,18,9,9,6⟩, ⟨21,1,8,9,11,11,0,6,12,11,21,11,3,3,4,14⟩, ⟨20,0,16,18,17,12,0,9,19,19,0,0,11,6,0,0⟩]),
  ([0, 2, 3, 4, 6, 7, 8, 9, 10, 12, 16, 17, 18, 19, 20, 21], [⟨13,17,0,14,10,21,10,1,2,21,4,1,1,22,15,18⟩, ⟨13,7,15,14,16,4,20,21,14,9,22,17,11,12,2,7⟩, ⟨12,13,2,8,21,2,20,22,7,22,21,11,1,12,4,14⟩, ⟨10,17,7,5,20,3,15,10,20,0,17,10,8,5,12,19⟩, ⟨20,14,17,22,9,5,20,21,12,9,17,10,6,22,12,19⟩, ⟨9,15,4,16,17,19,17,21,1,2,17,10,16,21,12,19⟩, ⟨2,6,3,12,22,5,20,2,20,20,8,2,18,10,7,13⟩, ⟨3,10,11,21,2,5,16,9,6,17,5,7,4,5,13,11⟩, ⟨10,2,22,19,10,14,18,16,2,14,8,2,20,14,7,13⟩, ⟨22,19,20,11,16,17,15,3,20,0,21,11,1,16,4,14⟩, ⟨0,14,9,13,16,5,12,9,12,21,6,13,2,11,11,4⟩, ⟨3,1,20,11,3,9,20,7,15,4,13,9,7,6,20,1⟩, ⟨4,22,6,1,18,11,8,6,9,12,7,21,21,2,1,19⟩, ⟨11,6,2,8,9,21,11,1,15,16,11,12,0,5,7,3⟩, ⟨13,3,19,7,7,18,21,14,2,17,22,12,7,9,11,13⟩, ⟨11,12,19,7,17,0,15,0,11,5,9,8,13,7,5,6⟩]),
  ([0, 3, 4, 5, 8, 9, 10, 14, 15, 16, 18, 19, 20, 21, 22, 23], [⟨17,2,9,4,1,14,1,13,1,4,9,8,5,7,5,6⟩, ⟨6,17,15,14,14,1,21,4,15,9,15,21,9,11,16,10⟩, ⟨9,16,17,22,19,17,2,19,6,11,2,12,13,6,19,9⟩, ⟨13,11,13,6,22,8,19,8,3,11,1,6,1,11,21,16⟩, ⟨14,17,0,0,21,11,13,20,15,5,19,22,16,1,8,5⟩, ⟨14,1,12,2,10,12,10,3,6,1,8,2,7,19,7,13⟩, ⟨22,1,15,14,11,13,3,17,17,13,14,15,3,15,18,17⟩, ⟨3,10,18,3,19,8,15,16,1,9,4,1,19,3,15,18⟩, ⟨8,22,20,11,19,13,18,12,21,11,2,12,20,19,19,9⟩, ⟨19,20,12,2,3,2,13,8,3,6,11,20,14,13,1,15⟩, ⟨7,20,9,13,4,4,22,19,19,18,5,9,10,3,5,10⟩, ⟨15,0,12,2,2,4,16,16,22,19,8,17,22,14,13,1⟩, ⟨10,8,6,1,11,17,21,12,18,5,0,18,22,7,9,6⟩, ⟨5,21,21,15,13,9,15,15,12,22,21,11,12,1,4,14⟩, ⟨22,18,3,12,22,20,14,11,20,12,7,19,20,10,9,20⟩, ⟨17,3,2,8,5,10,8,22,6,0,20,5,6,8,6,21⟩]),
  ([0, 2, 3, 4, 5, 6, 7, 10, 11, 12, 15, 17, 19, 21, 22, 23], [⟨13,17,2,22,12,17,20,15,12,16,10,20,8,15,16,2⟩, ⟨6,0,8,9,14,16,8,18,10,14,12,14,6,22,0,7⟩, ⟨22,7,3,12,11,20,6,0,0,17,13,9,21,11,16,19⟩, ⟨4,14,1,4,12,12,12,8,12,7,0,13,11,8,11,9⟩, ⟨4,7,20,11,20,8,16,13,4,4,2,5,18,4,14,0⟩, ⟨22,15,20,11,13,22,18,10,19,7,10,18,13,17,18,7⟩, ⟨15,1,20,11,22,15,16,13,5,8,4,2,1,10,18,9⟩, ⟨14,18,7,5,14,14,4,15,5,15,11,22,5,4,18,5⟩, ⟨15,12,11,21,13,7,15,22,0,20,18,14,22,0,1,9⟩, ⟨15,17,21,15,4,17,9,15,5,12,11,5,21,19,3,19⟩, ⟨12,17,19,7,21,2,16,10,4,10,8,16,21,19,16,1⟩, ⟨16,3,9,13,22,17,2,1,4,1,9,9,12,11,15,0⟩, ⟨7,11,19,7,8,11,18,7,3,6,15,20,22,17,9,19⟩, ⟨4,15,10,17,16,22,1,17,8,17,0,15,0,12,21,19⟩, ⟨10,21,10,17,4,14,12,12,6,3,17,0,17,18,22,21⟩, ⟨3,0,3,12,12,21,16,8,2,0,8,15,1,5,2,2⟩]),
  ([0, 2, 3, 5, 6, 7, 8, 10, 11, 13, 14, 15, 16, 18, 20, 21], [⟨15,7,1,18,20,13,17,5,20,1,19,7,12,17,2,17⟩, ⟨8,2,8,9,9,1,5,11,14,0,9,20,7,11,19,1⟩, ⟨6,10,9,13,10,10,6,18,12,18,3,4,12,7,16,4⟩, ⟨4,17,11,21,1,2,15,22,4,22,11,21,3,7,6,5⟩, ⟨15,4,15,14,6,22,14,1,22,16,3,2,14,2,6,1⟩, ⟨16,20,2,8,7,8,17,15,5,8,13,1,9,20,3,12⟩, ⟨17,12,10,17,2,6,19,13,5,13,7,16,14,6,17,4⟩, ⟨1,1,6,1,12,1,20,11,13,0,14,8,0,1,6,18⟩, ⟨7,6,20,11,21,0,17,0,6,4,21,14,2,19,19,7⟩, ⟨18,10,1,4,14,22,17,12,11,9,14,7,15,7,1,5⟩, ⟨19,19,22,19,9,9,1,7,19,2,20,0,16,15,4,2⟩, ⟨18,12,22,19,6,1,6,11,1,7,4,5,20,22,12,1⟩, ⟨17,16,11,21,16,17,20,3,12,16,0,19,12,18,3,17⟩, ⟨2,19,18,3,18,17,11,3,1,6,2,7,13,2,22,9⟩, ⟨22,7,9,13,19,2,11,22,9,7,14,10,17,22,4,0⟩, ⟨9,9,8,9,20,20,15,13,9,7,9,16,10,18,22,18⟩]),
  ([0, 2, 4, 5, 6, 8, 9, 10, 11, 13, 14, 17, 19, 20, 22, 23], [⟨7,18,6,15,11,10,7,12,5,9,2,21,16,4,6,16⟩, ⟨6,1,11,21,19,12,13,8,15,6,11,9,11,1,22,9⟩, ⟨9,22,6,1,2,9,22,8,20,3,18,0,0,21,5,20⟩, ⟨13,10,12,2,9,4,10,21,21,9,20,4,10,5,10,10⟩, ⟨6,22,17,22,21,15,19,11,9,6,14,14,7,14,22,6⟩, ⟨4,19,6,1,22,14,1,5,22,5,14,20,2,1,21,3⟩, ⟨19,13,13,6,7,6,8,4,3,11,13,14,2,2,0,10⟩, ⟨17,6,19,7,11,17,18,7,18,8,8,8,4,22,6,10⟩, ⟨16,1,22,19,9,9,5,1,16,6,8,9,1,14,2,21⟩, ⟨2,2,15,14,4,8,6,13,0,14,14,13,12,2,3,18⟩, ⟨5,7,22,19,7,20,12,2,0,10,15,21,10,5,16,10⟩, ⟨11,1,8,9,10,9,5,5,3,19,19,9,10,15,14,0⟩, ⟨1,9,18,3,5,11,5,12,13,11,11,1,15,13,5,20⟩, ⟨16,20,16,18,13,14,12,7,10,4,16,11,11,1,21,3⟩, ⟨6,18,7,5,5,13,11,16,6,9,1,8,22,1,13,15⟩, ⟨7,11,20,11,22,13,5,18,2,15,12,18,4,9,8,12⟩]),
  ([0, 1, 4, 5, 7, 9, 10, 11, 13, 14, 15, 17, 18, 20, 21, 23], [⟨16,16,9,4,20,5,8,13,1,5,19,7,1,11,2,17⟩, ⟨2,15,7,5,18,11,18,4,17,22,22,22,19,15,4,3⟩, ⟨12,4,6,1,21,3,13,1,7,10,6,15,16,0,21,7⟩, ⟨7,8,8,9,10,22,0,0,3,3,10,3,1,5,17,17⟩, ⟨6,9,3,12,3,16,9,6,17,14,4,8,20,7,4,17⟩, ⟨12,5,15,14,21,21,2,9,14,5,0,14,20,7,1,21⟩, ⟨4,6,21,15,4,13,3,2,8,8,20,17,11,3,20,16⟩, ⟨0,14,14,10,19,13,21,14,12,17,3,17,15,2,12,12⟩, ⟨19,12,16,18,4,10,19,5,22,17,13,9,2,11,20,1⟩, ⟨13,8,13,6,11,18,10,22,8,22,13,19,19,18,1,16⟩, ⟨16,13,3,12,6,20,21,14,13,12,0,13,19,10,19,8⟩, ⟨11,21,10,17,10,14,0,0,18,4,13,6,15,16,5,8⟩, ⟨22,12,0,0,18,4,9,6,7,13,2,9,7,3,9,12⟩, ⟨21,7,7,5,20,10,4,18,5,17,14,9,4,5,22,10⟩, ⟨15,20,12,2,19,18,5,11,3,9,2,15,10,3,11,2⟩, ⟨1,6,20,11,1,6,17,19,18,8,3,12,13,20,10,16⟩]),
  ([0, 1, 3, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 22], [⟨16,18,20,2,11,11,9,6,11,7,7,8,3,13,0,15⟩, ⟨7,9,17,22,22,2,22,22,2,13,0,3,20,19,15,16⟩, ⟨21,4,5,20,22,22,18,12,9,8,2,4,3,2,2,20⟩, ⟨2,14,0,0,2,8,17,19,4,13,9,15,15,11,17,5⟩, ⟨1,0,13,6,5,15,1,16,10,3,6,2,9,13,2,22⟩, ⟨8,21,14,10,12,2,4,18,14,2,15,20,17,18,11,20⟩, ⟨7,14,7,5,4,13,20,21,2,15,8,19,10,4,0,4⟩, ⟨17,2,2,8,7,14,1,16,2,12,20,5,14,17,6,21⟩, ⟨8,13,20,11,21,3,15,10,6,13,6,9,3,22,14,21⟩, ⟨4,6,22,19,7,2,10,22,11,0,19,15,17,10,19,6⟩, ⟨6,5,14,10,13,17,16,3,4,16,4,8,4,1,4,17⟩, ⟨9,17,0,0,17,16,11,15,3,8,10,10,18,9,6,16⟩, ⟨9,22,18,3,0,3,15,10,8,8,1,14,8,21,15,5⟩, ⟨6,19,0,0,3,20,8,13,1,12,0,19,15,3,8,13⟩, ⟨8,10,0,0,12,22,18,12,0,19,14,14,8,15,1,6⟩, ⟨11,4,4,16,17,9,22,7,7,4,20,17,4,1,20,16⟩]),
  ([0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 19, 21, 22, 23], [⟨15,21,15,5,13,2,14,17,0,7,6,0,15,4,16,15⟩, ⟨22,0,18,3,19,16,13,16,3,16,18,12,20,17,14,22⟩, ⟨2,3,20,11,21,19,17,19,7,0,10,5,5,3,1,2⟩, ⟨9,12,20,11,19,14,2,9,2,7,16,1,0,18,6,14⟩, ⟨11,17,16,18,7,20,10,22,2,4,3,15,22,12,2,10⟩, ⟨8,4,11,21,14,17,3,2,10,12,8,14,3,6,15,8⟩, ⟨15,12,18,3,11,11,10,22,6,22,6,0,3,3,2,9⟩, ⟨7,1,5,20,17,20,19,5,14,6,17,7,13,16,15,15⟩, ⟨1,14,8,9,11,15,7,20,4,3,2,10,6,10,2,19⟩, ⟨10,3,20,11,13,12,15,10,10,19,21,20,9,19,11,0⟩, ⟨20,4,6,1,16,18,21,14,2,11,5,15,22,0,4,7⟩, ⟨17,8,17,22,0,5,18,12,7,0,19,6,8,0,3,13⟩, ⟨10,21,22,19,16,13,3,2,15,18,9,13,0,20,10,11⟩, ⟨14,19,19,7,8,7,5,11,2,17,8,20,5,4,15,12⟩, ⟨17,3,22,19,12,9,12,8,8,13,12,12,4,1,1,5⟩, ⟨9,3,11,21,3,22,9,6,9,3,15,1,3,22,6,11⟩]),
  ([0, 1, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 18, 19, 20, 22], [⟨18,20,9,4,13,5,2,9,17,16,21,11,18,7,4,14⟩, ⟨5,5,7,5,20,21,2,1,12,19,14,15,14,19,18,17⟩, ⟨6,12,7,5,5,3,15,10,11,15,8,2,4,3,7,13⟩, ⟨15,11,2,8,14,18,21,14,8,1,9,8,0,20,5,6⟩, ⟨18,17,0,0,15,16,6,4,13,14,2,12,3,17,19,9⟩, ⟨6,4,17,22,17,19,20,21,20,17,17,10,7,10,12,19⟩, ⟨17,10,12,2,13,19,4,18,6,21,7,19,7,21,9,20⟩, ⟨20,21,4,16,19,5,2,9,13,15,4,1,13,19,15,18⟩, ⟨9,19,21,15,14,22,18,12,6,20,14,15,4,9,18,17⟩, ⟨18,11,0,0,7,19,3,2,21,5,4,1,9,8,15,18⟩, ⟨22,0,16,18,19,4,20,21,11,1,15,21,7,5,16,10⟩, ⟨9,21,19,7,2,16,11,15,7,12,10,14,2,11,3,22⟩, ⟨7,9,17,22,22,9,22,7,22,17,21,13,18,13,19,13⟩, ⟨16,17,3,12,17,12,14,17,16,7,19,14,22,19,14,16⟩, ⟨7,5,21,15,13,0,0,0,2,21,18,11,18,3,19,18⟩, ⟨9,19,21,15,2,6,7,20,7,9,4,1,18,5,15,18⟩]),
  ([0, 1, 3, 4, 6, 8, 9, 11, 12, 13, 16, 18, 19, 21, 22, 23], [⟨21,1,12,16,11,21,9,6,13,21,18,10,9,7,7,10⟩, ⟨5,19,12,2,3,19,4,10,12,18,12,0,8,14,9,7⟩, ⟨5,1,15,14,21,5,13,1,2,7,5,3,19,2,11,2⟩, ⟨1,10,0,0,22,15,20,21,15,14,13,8,10,12,8,16⟩, ⟨18,12,19,7,18,22,17,19,14,13,8,9,0,9,22,0⟩, ⟨15,5,5,20,18,21,8,13,17,4,11,18,10,16,0,22⟩, ⟨0,8,0,0,7,10,3,2,0,17,21,18,0,20,19,1⟩, ⟨6,20,18,3,16,16,0,0,15,6,7,21,3,1,10,13⟩, ⟨6,12,12,2,22,3,0,0,13,11,10,0,18,11,19,2⟩, ⟨10,0,16,18,1,1,6,4,4,0,6,18,20,19,2,21⟩, ⟨5,8,19,7,22,16,12,8,10,17,15,2,5,17,18,19⟩, ⟨0,1,7,5,2,22,17,19,17,5,19,13,14,14,6,8⟩, ⟨13,0,22,19,1,18,21,14,9,22,11,17,1,6,21,20⟩, ⟨0,8,0,0,12,9,21,14,9,12,21,2,12,21,11,11⟩, ⟨0,20,17,22,1,21,17,19,14,6,6,13,21,18,11,4⟩, ⟨4,7,9,13,3,7,2,9,13,9,21,20,1,8,20,17⟩]),
  ([0, 1, 4, 5, 6, 8, 9, 10, 12, 13, 15, 16, 18, 19, 20, 23], [⟨11,17,22,10,17,14,8,13,3,7,11,20,10,11,1,15⟩, ⟨14,15,11,21,3,4,18,4,12,1,16,4,7,9,14,3⟩, ⟨15,9,2,8,2,21,19,5,12,6,14,15,6,12,18,17⟩, ⟨4,17,1,4,1,10,11,15,12,6,6,13,18,15,11,4⟩, ⟨18,8,15,14,14,13,19,5,5,21,13,9,8,0,20,1⟩, ⟨9,3,14,10,15,8,3,2,11,20,6,13,3,6,11,4⟩, ⟨19,19,15,14,21,5,0,0,14,17,0,0,12,16,0,0⟩, ⟨19,12,9,13,21,9,13,1,21,12,7,19,16,13,9,20⟩, ⟨0,13,12,2,0,13,13,1,21,15,9,8,15,11,5,6⟩, ⟨9,20,3,12,9,10,9,6,1,22,4,1,16,19,15,18⟩, ⟨19,9,17,22,15,17,15,10,22,15,22,17,11,20,2,7⟩, ⟨3,8,2,8,19,9,9,6,8,13,11,20,15,12,1,15⟩, ⟨7,21,7,5,15,0,17,19,9,17,19,1,13,0,0,4⟩, ⟨6,11,18,3,19,2,3,2,5,6,1,21,8,18,4,4⟩, ⟨9,6,13,6,9,21,7,20,1,0,1,1,22,22,7,22⟩, ⟨16,20,11,21,7,19,16,3,8,8,15,21,13,14,16,10⟩]),
  ([0, 1, 2, 5, 7, 10, 11, 13, 14, 16, 17, 18, 19, 21, 22, 23], [⟨21,10,0,14,22,20,18,12,20,19,21,9,7,1,3,21⟩, ⟨16,15,4,16,8,0,11,7,11,21,1,5,6,13,9,8⟩, ⟨14,5,11,21,19,5,18,12,17,16,12,20,20,1,19,6⟩, ⟨6,17,17,22,6,3,20,21,19,14,8,16,0,21,14,10⟩, ⟨2,7,17,22,9,5,20,21,18,9,20,3,17,2,5,5⟩, ⟨3,10,22,19,11,11,11,15,14,14,6,4,18,2,18,1⟩, ⟨22,16,0,0,0,3,0,0,22,16,0,0,0,3,0,0⟩, ⟨22,5,4,16,13,1,2,9,9,10,8,3,7,4,19,21⟩, ⟨21,10,18,3,20,19,9,6,14,11,12,5,11,17,0,1⟩, ⟨2,12,20,11,1,18,10,22,6,16,8,19,18,16,4,11⟩, ⟨11,4,16,18,20,1,8,13,19,14,20,15,0,20,11,9⟩, ⟨13,22,19,7,4,7,21,14,16,5,15,19,12,8,6,0⟩, ⟨10,18,20,11,8,14,10,22,16,0,2,21,20,0,22,18⟩, ⟨16,8,16,18,2,5,8,13,2,2,22,0,9,9,5,9⟩, ⟨13,12,3,12,8,15,13,1,18,6,11,19,10,2,12,7⟩, ⟨18,21,21,15,13,20,22,7,10,11,9,21,17,19,0,18⟩]),
  ([0, 1, 2, 5, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23], [⟨22,2,4,7,19,22,20,21,11,2,5,7,12,0,13,11⟩, ⟨1,2,11,21,1,5,3,17,13,15,4,1,13,19,15,18⟩, ⟨18,3,21,15,4,9,0,0,12,13,2,12,0,7,19,9⟩, ⟨4,21,0,0,8,7,0,0,2,12,20,5,14,17,6,21⟩, ⟨18,16,0,0,22,8,0,0,2,13,22,17,1,19,2,7⟩, ⟨3,0,0,0,18,2,0,0,15,8,18,16,5,11,10,12⟩, ⟨18,8,0,0,16,18,0,0,13,20,4,1,8,20,15,18⟩, ⟨4,11,0,0,4,3,0,0,16,19,18,16,14,12,10,12⟩, ⟨13,18,13,6,18,3,18,12,12,16,8,2,7,13,7,13⟩, ⟨14,2,14,10,7,6,7,20,16,6,3,18,17,2,17,2⟩, ⟨16,19,7,5,22,8,15,10,12,13,10,16,2,17,18,21⟩, ⟨18,19,13,6,7,21,18,12,3,2,12,18,17,20,5,19⟩, ⟨3,5,6,1,10,20,3,2,6,5,1,1,14,3,7,22⟩, ⟨22,21,5,20,2,14,14,17,8,16,16,4,12,4,14,3⟩, ⟨5,0,12,2,9,12,6,4,15,4,1,6,4,13,21,16⟩, ⟨12,15,17,22,18,6,20,21,22,19,17,10,13,7,12,19⟩]),
  ([0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 20, 21, 22], [⟨20,19,1,18,20,6,7,20,1,11,13,19,10,7,3,19⟩, ⟨19,8,10,17,20,5,14,9,4,15,7,9,3,18,19,3⟩, ⟨3,21,0,0,16,14,1,16,7,13,16,6,18,13,4,22⟩, ⟨4,2,3,12,19,21,13,1,3,8,8,19,14,14,13,12⟩, ⟨7,19,13,6,22,0,18,12,5,8,13,3,5,14,5,3⟩, ⟨6,21,0,0,2,15,0,0,6,6,0,11,2,22,5,22⟩, ⟨18,11,18,3,17,20,9,6,22,10,6,2,4,19,18,0⟩, ⟨3,17,4,16,7,5,2,9,1,1,4,22,19,5,22,6⟩, ⟨19,16,2,8,3,14,1,16,0,8,1,18,22,14,17,7⟩, ⟨5,7,5,20,12,12,14,17,20,13,11,2,11,22,20,2⟩, ⟨3,15,6,1,2,19,3,2,17,7,2,1,20,12,5,8⟩, ⟨13,6,16,18,3,20,8,13,19,20,15,14,0,2,14,3⟩, ⟨22,15,1,4,11,7,12,8,4,9,6,17,13,8,12,16⟩, ⟨10,22,2,8,21,14,1,16,15,17,21,22,18,19,20,15⟩, ⟨18,6,5,20,9,12,14,17,0,0,4,15,20,9,2,18⟩, ⟨11,6,2,8,19,14,1,16,22,5,18,20,15,13,22,6⟩]),
  ([0, 1, 2, 3, 4, 7, 9, 11, 12, 13, 14, 15, 18, 19, 21, 22], [⟨4,7,20,2,19,12,5,11,15,0,15,15,8,8,13,8⟩, ⟨8,4,14,10,12,2,16,18,1,14,15,1,19,0,6,11⟩, ⟨3,1,5,20,9,20,15,10,17,4,21,17,15,3,7,16⟩, ⟨9,4,7,5,5,11,15,10,3,22,3,15,14,12,4,1⟩, ⟨22,11,12,2,1,13,6,4,8,5,14,20,11,14,9,11⟩, ⟨22,4,14,10,0,4,7,20,20,16,13,20,16,14,14,20⟩, ⟨11,3,3,12,10,0,13,1,19,20,16,19,3,12,10,8⟩, ⟨17,0,14,10,13,8,7,20,5,15,20,5,0,1,6,21⟩, ⟨9,5,18,3,1,13,9,6,9,0,6,11,20,17,10,11⟩, ⟨8,6,4,16,7,13,2,9,8,16,9,3,9,9,14,12⟩, ⟨10,19,3,12,12,0,13,1,8,18,8,19,12,18,4,11⟩, ⟨9,19,16,18,16,19,8,13,0,8,8,0,18,17,6,20⟩, ⟨5,17,19,7,20,12,21,14,19,10,18,2,2,6,17,21⟩, ⟨17,21,0,0,16,11,0,0,2,3,15,7,9,17,19,19⟩, ⟨15,18,11,21,20,17,17,19,21,15,9,19,22,20,22,2⟩, ⟨19,15,12,2,9,12,6,4,10,1,7,8,13,7,15,1⟩]),
  ([0, 1, 2, 3, 4, 6, 7, 10, 12, 14, 17, 19, 20, 21, 22, 23], [⟨17,15,7,19,11,2,10,22,15,5,15,22,13,18,12,21⟩, ⟨13,2,7,5,16,12,1,8,20,7,6,15,18,17,3,3⟩, ⟨2,21,16,18,1,11,9,6,12,17,18,10,3,0,11,15⟩, ⟨20,16,12,2,0,5,6,4,2,19,12,8,19,9,2,17⟩, ⟨5,6,14,10,19,10,7,20,7,21,3,17,10,12,21,14⟩, ⟨19,6,21,15,2,0,22,7,17,17,1,14,15,5,12,12⟩, ⟨14,9,19,7,18,20,21,14,18,8,3,5,20,13,0,20⟩, ⟨1,18,15,14,19,3,19,5,16,16,5,10,1,10,1,21⟩, ⟨19,9,17,22,18,8,20,21,8,19,22,19,15,20,17,6⟩, ⟨14,0,19,7,17,13,21,14,16,22,9,5,13,21,17,19⟩, ⟨19,12,19,7,7,13,21,14,21,0,16,6,15,16,6,2⟩, ⟨3,1,2,8,6,5,1,16,4,14,0,11,4,2,22,13⟩, ⟨15,7,19,7,15,13,21,14,18,9,16,11,15,16,21,3⟩, ⟨11,14,7,5,7,21,15,10,1,22,19,15,15,10,13,20⟩, ⟨15,5,13,6,12,13,18,12,0,17,7,3,1,8,4,5⟩, ⟨2,16,9,13,4,11,16,3,4,20,2,1,8,2,17,3⟩]),
  ([0, 1, 2, 3, 4, 6, 8, 9, 10, 11, 13, 14, 15, 17, 20, 22], [⟨13,21,2,22,16,12,19,5,19,5,6,14,10,10,15,4⟩, ⟨13,3,21,15,7,5,8,5,10,20,8,12,16,18,2,3⟩, ⟨7,6,7,5,3,0,16,3,20,3,10,14,6,20,3,22⟩, ⟨1,21,8,9,17,14,4,18,0,10,5,15,14,14,18,5⟩, ⟨20,14,12,2,6,11,6,4,6,10,12,22,18,4,18,3⟩, ⟨16,13,2,8,12,13,1,16,19,14,15,11,15,1,17,14⟩, ⟨17,10,8,9,16,12,4,18,10,22,15,14,16,8,12,0⟩, ⟨0,14,17,22,2,18,20,21,4,4,9,21,1,15,10,16⟩, ⟨20,12,8,9,20,7,4,18,1,5,5,12,21,8,20,3⟩, ⟨12,3,11,21,22,12,17,19,20,4,18,14,11,11,14,7⟩, ⟨19,6,5,20,4,17,14,17,10,19,15,1,21,13,19,8⟩, ⟨19,7,21,15,14,15,22,7,5,1,16,2,17,13,19,11⟩, ⟨22,19,1,4,16,14,12,8,3,20,22,19,0,19,1,5⟩, ⟨8,2,1,4,13,12,12,8,13,5,3,14,17,1,11,17⟩, ⟨7,2,13,6,3,20,18,12,12,12,16,21,11,6,14,13⟩, ⟨19,10,0,0,21,9,0,0,13,16,10,22,5,13,11,9⟩]),
  ([0, 1, 2, 3, 4, 5, 8, 12, 13, 15, 17, 18, 20, 21, 22, 23], [⟨18,2,11,12,2,2,12,8,4,10,12,5,22,11,9,11⟩, ⟨19,21,11,21,12,2,3,17,21,1,12,4,13,15,4,21⟩, ⟨18,19,9,13,8,19,17,19,15,17,18,9,12,22,21,13⟩, ⟨21,12,12,2,13,6,6,4,18,0,7,1,18,11,11,16⟩, ⟨18,5,15,14,7,10,19,5,14,3,17,10,0,20,12,19⟩, ⟨1,19,17,22,0,11,20,21,13,8,18,0,2,12,22,11⟩, ⟨16,20,4,16,9,17,2,9,20,9,6,17,15,5,8,10⟩, ⟨13,6,21,15,1,21,22,7,18,4,19,11,1,14,22,0⟩, ⟨10,17,16,18,5,18,8,13,14,22,6,5,14,12,17,15⟩, ⟨11,21,18,3,6,15,9,6,19,5,10,17,15,0,18,15⟩, ⟨11,21,1,4,2,12,12,8,9,1,20,10,21,4,8,17⟩, ⟨1,4,22,19,3,10,11,15,18,4,7,19,6,6,14,16⟩, ⟨22,19,20,11,15,15,10,22,7,22,20,17,13,9,8,18⟩, ⟨7,8,8,9,0,1,4,18,0,21,15,6,16,6,10,22⟩, ⟨15,14,15,14,3,14,19,5,0,8,21,21,18,19,8,6⟩, ⟨12,18,2,8,1,1,1,16,8,14,19,3,8,16,5,11⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 9, 10, 12, 14, 16, 17, 20, 21, 23], [⟨9,6,11,12,21,20,12,8,4,15,17,17,1,7,11,10⟩, ⟨11,1,14,10,22,8,16,18,7,21,1,9,12,17,4,7⟩, ⟨9,13,18,3,5,11,10,22,15,2,13,1,21,13,18,0⟩, ⟨11,0,1,4,6,19,12,8,16,1,13,20,12,22,17,11⟩, ⟨16,17,13,6,13,10,18,12,10,17,0,0,17,19,6,9⟩, ⟨7,6,16,18,22,21,8,13,19,11,4,12,7,21,4,16⟩, ⟨1,20,10,17,17,7,5,11,10,9,21,16,8,16,6,10⟩, ⟨20,0,22,19,15,8,11,15,7,1,22,2,10,15,9,4⟩, ⟨2,10,4,16,4,17,2,9,22,21,3,4,9,22,16,4⟩, ⟨12,15,20,11,22,0,10,22,13,3,7,11,9,22,15,8⟩, ⟨0,9,4,16,1,7,2,9,21,10,9,9,4,9,4,10⟩, ⟨5,12,0,0,10,21,0,0,7,16,14,19,13,22,17,3⟩, ⟨17,20,16,18,17,18,8,13,19,17,19,17,10,13,22,10⟩, ⟨18,19,19,7,8,6,21,14,15,19,13,7,10,22,0,3⟩, ⟨20,19,13,6,10,1,18,12,10,22,20,9,14,13,20,18⟩, ⟨17,14,22,19,11,20,11,15,3,0,17,14,20,9,9,2⟩]),
  ([0, 1, 2, 3, 4, 5, 6, 7, 9, 14, 15, 17, 18, 19, 22, 23], [⟨4,10,11,12,11,6,12,8,2,8,16,15,3,2,8,22⟩, ⟨15,17,15,14,18,15,5,3,9,16,19,5,5,2,11,7⟩, ⟨6,9,21,15,11,17,0,0,4,17,0,6,2,11,3,2⟩, ⟨15,1,15,14,14,3,19,5,14,11,12,1,2,8,21,15⟩, ⟨13,20,3,12,9,10,13,1,7,5,8,17,2,9,3,18⟩, ⟨13,3,18,3,13,22,9,6,20,13,6,0,20,17,16,15⟩, ⟨12,15,20,11,3,10,10,22,21,7,6,13,20,13,11,4⟩, ⟨21,4,10,17,17,6,5,11,3,2,6,5,17,22,7,9⟩, ⟨2,22,12,2,11,2,6,4,2,11,7,5,19,18,2,0⟩, ⟨22,5,21,15,18,14,22,7,9,20,9,19,0,10,22,2⟩, ⟨8,16,7,5,13,21,15,10,15,18,18,3,0,14,15,0⟩, ⟨10,12,1,4,16,13,12,8,10,19,1,0,6,4,18,14⟩, ⟨0,3,18,3,8,10,9,6,1,2,18,15,3,17,12,10⟩, ⟨18,2,13,6,21,1,18,12,2,7,2,1,17,20,12,19⟩, ⟨12,5,5,20,4,21,14,17,4,16,9,13,0,15,19,0⟩, ⟨14,8,17,22,1,2,20,21,18,1,2,18,2,3,22,11⟩]),
  ([5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23], [⟨13,7,19,5,19,7,9,8,5,22,1,15,10,14,8,0⟩, ⟨2,1,1,13,7,11,21,18,22,7,11,13,1,17,6,7⟩, ⟨14,19,18,0,11,1,8,7,16,14,18,10,22,11,11,15⟩, ⟨8,21,12,11,1,13,11,21,19,11,16,12,8,7,5,22⟩, ⟨8,9,15,7,13,3,10,10,10,6,3,15,10,8,6,15⟩, ⟨7,0,18,7,7,13,12,5,14,17,15,6,11,2,7,6⟩, ⟨12,9,12,22,8,10,13,18,5,16,16,14,20,7,20,21⟩, ⟨10,0,16,22,19,20,21,13,10,22,15,5,3,11,11,18⟩, ⟨1,9,1,14,17,5,2,9,22,14,21,17,6,18,3,11⟩, ⟨10,0,12,8,22,14,3,16,1,19,20,21,20,18,11,13⟩, ⟨0,19,14,5,18,2,0,22,6,6,2,1,7,5,17,3⟩, ⟨2,6,3,3,21,1,15,11,12,14,6,2,22,0,9,21⟩, ⟨7,20,7,16,8,12,10,17,10,1,9,9,13,4,21,1⟩, ⟨15,10,12,9,0,14,15,16,17,16,9,5,3,8,6,11⟩, ⟨11,2,18,20,17,6,17,20,6,19,2,6,4,10,20,12⟩, ⟨6,11,15,22,11,13,16,5,20,13,9,8,13,2,5,6⟩])
]

theorem certsC3_ok : checkCertList rowAB certsC3 = true := rfl

end Gupb24
-- ===== END Gupb24/CertC3.lean =====

-- ===== BEGIN Gupb24/TriplesA.lean =====
namespace Gupb24

def tripleKsA : List Nat := [255, 16, 17, 18, 255, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 16, 17, 18, 255, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 22, 22, 16, 16, 16, 22, 22, 22, 45, 57, 22, 45, 47, 16, 47, 47, 45, 57, 45, 57, 22, 17, 17, 17, 22, 22, 22, 4, 4, 4, 5, 5, 5, 4, 4, 4, 5, 5, 5, 18, 18, 18, 22, 22, 22, 62, 48, 22, 46, 48, 63, 46, 62, 46, 46, 48, 18, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 22, 22, 45, 63, 19, 45, 64, 44, 44, 44, 45, 63, 45, 44, 22, 20, 65, 22, 46, 47, 65, 47, 47, 46, 46, 65, 66, 21, 48, 22, 64, 48, 44, 44, 44, 57, 57, 48, 44, 4, 4, 45, 0, 67, 4, 4, 4, 38, 45, 62, 4, 1, 48, 63, 4, 4, 4, 38, 48, 57, 68, 48, 69, 4, 4, 4, 38, 48, 69, 5, 5, 46, 47, 46, 5, 5, 5, 5, 47, 47, 64, 5, 5, 5, 44, 44, 63, 5, 5, 5, 4, 4, 38, 2, 44, 4, 3, 62, 44, 38, 45, 57, 5, 5, 5, 16, 17, 18, 255, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 23, 23, 16, 16, 16, 23, 23, 23, 6, 6, 6, 7, 7, 7, 6, 6, 6, 7, 7, 7, 23, 17, 17, 17, 23, 23, 23, 70, 49, 49, 70, 23, 50, 70, 50, 17, 49, 49, 50, 18, 18, 18, 23, 23, 23, 62, 63, 61, 68, 23, 61, 61, 62, 63, 63, 62, 18, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 23, 23, 51, 51, 19, 52, 23, 51, 52, 52, 63, 51, 62, 62, 23, 20, 49, 49, 71, 23, 50, 61, 50, 50, 49, 49, 50, 21, 51, 68, 52, 23, 51, 52, 52, 66, 51, 66, 66, 6, 6, 70, 0, 51, 6, 6, 6, 51, 62, 62, 6, 1, 36, 51, 6, 6, 6, 49, 49, 71, 68, 36, 61, 6, 6, 6, 49, 49, 61, 7, 7, 52, 52, 70, 7, 7, 7, 7, 36, 36, 36, 7, 7, 7, 61, 50, 50, 7, 7, 7, 6, 6, 72, 2, 61, 6, 3, 62, 50, 63, 66, 50, 7, 7, 7, 24, 24, 16, 16, 16, 24, 24, 24, 67, 24, 54, 47, 47, 16, 47, 47, 54, 54, 54, 73, 24, 17, 17, 17, 24, 24, 24, 53, 24, 53, 53, 60, 53, 60, 60, 17, 73, 73, 53, 18, 18, 18, 24, 24, 24, 74, 24, 54, 74, 60, 74, 60, 60, 54, 54, 54, 18, 255, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 24, 24, 51, 24, 19, 64, 58, 51, 72, 72, 64, 51, 58, 75, 24, 20, 24, 53, 47, 47, 53, 47, 47, 73, 73, 73, 53, 21, 24, 75, 26, 26, 26, 72, 72, 64, 26, 26, 26, 25, 25, 53, 0, 51, 25, 25, 25, 51, 39, 25, 25, 1, 58, 51, 25, 25, 25, 51, 39, 25, 53, 58, 53, 25, 25, 25, 54, 39, 25, 26, 26, 47, 47, 64, 26, 26, 26, 26, 47, 47, 64, 26, 26, 26, 67, 74, 75, 26, 26, 26, 25, 25, 67, 2, 25, 25, 3, 39, 25, 54, 39, 25, 26, 26, 26, 255, 27, 28, 29, 255, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 27, 28, 29, 255, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 16, 16, 27, 27, 27, 56, 27, 54, 55, 76, 16, 55, 55, 54, 54, 54, 55, 16, 28, 28, 28, 56, 57, 56, 56, 28, 16, 76, 65, 57, 57, 65, 56, 29, 29, 29, 45, 58, 58, 45, 58, 16, 55, 55, 45, 67, 45, 55, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 6, 6, 45, 8, 37, 6, 6, 6, 67, 45, 56, 6, 9, 58, 37, 6, 6, 6, 57, 58, 31, 56, 58, 37, 6, 6, 6, 54, 54, 56, 7, 7, 47, 47, 45, 7, 7, 7, 7, 47, 47, 30, 7, 7, 7, 37, 37, 37, 7, 7, 7, 6, 6, 67, 10, 55, 6, 11, 65, 55, 54, 45, 57, 7, 7, 7, 27, 28, 29, 255, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 17, 17, 27, 27, 27, 59, 27, 60, 55, 60, 59, 55, 55, 17, 59, 59, 55, 17, 28, 28, 28, 59, 77, 77, 70, 28, 50, 70, 50, 17, 59, 59, 50, 29, 29, 29, 77, 49, 49, 55, 71, 29, 55, 55, 17, 49, 49, 55, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 4, 4, 53, 8, 53, 4, 4, 4, 59, 59, 53, 4, 9, 71, 77, 4, 4, 4, 49, 49, 31, 53, 60, 53, 4, 4, 4, 49, 49, 53, 5, 5, 41, 55, 70, 5, 5, 5, 5, 41, 60, 30, 5, 5, 5, 41, 50, 50, 5, 5, 5, 4, 4, 41, 10, 41, 4, 11, 78, 50, 73, 73, 50, 5, 5, 5, 18, 18, 27, 27, 27, 74, 27, 54, 74, 60, 74, 60, 60, 54, 54, 54, 18, 18, 28, 28, 28, 74, 48, 61, 46, 28, 61, 46, 74, 46, 46, 48, 18, 29, 29, 29, 32, 32, 32, 68, 78, 29, 32, 32, 32, 68, 78, 18, 255, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 32, 32, 33, 8, 33, 32, 32, 32, 33, 33, 33, 32, 9, 48, 63, 32, 32, 32, 63, 48, 31, 68, 48, 61, 32, 32, 32, 54, 48, 61, 33, 33, 46, 42, 46, 33, 33, 33, 33, 60, 42, 30, 33, 33, 33, 61, 42, 63, 33, 33, 33, 32, 32, 46, 10, 61, 32, 11, 42, 42, 46, 54, 75, 33, 33, 33, 255, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 27, 27, 79, 27, 19, 64, 64, 44, 44, 44, 64, 72, 79, 44, 27, 12, 12, 12, 13, 13, 13, 12, 12, 12, 13, 13, 13, 21, 27, 56, 56, 64, 44, 44, 44, 64, 59, 59, 44, 12, 12, 56, 0, 59, 12, 12, 12, 59, 59, 56, 12, 1, 40, 40, 12, 12, 12, 40, 40, 40, 56, 60, 77, 12, 12, 12, 54, 54, 56, 13, 13, 55, 55, 43, 13, 13, 13, 13, 60, 60, 43, 13, 13, 13, 44, 44, 43, 13, 13, 13, 12, 12, 72, 2, 44, 12, 3, 76, 55, 43, 43, 43, 13, 13, 13, 19, 20, 21, 0, 1, 19, 1, 0, 16, 2, 3, 17, 3, 2, 18, 28, 28, 14, 14, 14, 15, 15, 15, 14, 14, 14, 15, 15, 15, 28, 20, 65, 61, 46, 28, 50, 46, 50, 46, 46, 65, 50, 21, 48, 48, 56, 28, 59, 76, 76, 57, 57, 48, 56, 14, 14, 56, 0, 59, 14, 14, 14, 59, 59, 56, 14, 1, 48, 65, 14, 14, 14, 57, 48, 57, 56, 48, 61, 14, 14, 14, 79, 48, 56, 15, 15, 46, 74, 46, 15, 15, 15, 15, 70, 76, 70, 15, 15, 15, 61, 50, 50, 15, 15, 15, 14, 14, 46, 2, 61, 14, 3, 65, 50, 46, 78, 50, 15, 15, 15, 29, 29, 45, 58, 19, 45, 52, 29, 52, 52, 45, 69, 45, 69, 29, 20, 49, 49, 71, 71, 29, 80, 80, 66, 49, 49, 66, 21, 81, 68, 52, 52, 29, 52, 52, 66, 68, 66, 66, 32, 32, 45, 0, 67, 32, 32, 32, 67, 45, 81, 32, 1, 58, 77, 32, 32, 32, 49, 49, 71, 34, 34, 34, 32, 32, 32, 34, 34, 34, 34, 34, 52, 52, 45, 34, 34, 34, 34, 52, 52, 78, 34, 34, 34, 67, 80, 69, 34, 34, 34, 32, 32, 67, 2, 55, 32, 3, 78, 55, 69, 45, 66, 34, 34, 34, 255, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 14, 14, 45, 8, 51, 14, 14, 14, 51, 45, 62, 14, 9, 58, 51, 14, 14, 14, 51, 58, 31, 80, 58, 69, 14, 14, 14, 69, 58, 69, 15, 15, 52, 52, 45, 15, 15, 15, 15, 52, 52, 30, 15, 15, 15, 44, 44, 63, 15, 15, 15, 14, 14, 72, 10, 44, 14, 11, 62, 44, 63, 45, 69, 15, 15, 15, 8, 9, 22, 9, 8, 29, 10, 11, 30, 11, 10, 31, 12, 12, 53, 8, 53, 12, 12, 12, 79, 79, 53, 12, 9, 71, 65, 12, 12, 12, 49, 49, 31, 53, 81, 53, 12, 12, 12, 49, 49, 53, 13, 13, 46, 47, 46, 13, 13, 13, 13, 47, 47, 30, 13, 13, 13, 61, 50, 50, 13, 13, 13, 12, 12, 46, 10, 61, 12, 11, 65, 50, 46, 66, 50, 13, 13, 13, 35, 35, 35, 8, 51, 35, 35, 35, 51, 59, 56, 35, 9, 48, 51, 35, 35, 35, 51, 48, 31, 35, 48, 75, 35, 35, 35, 68, 48, 56, 26, 26, 35, 35, 35, 26, 26, 26, 26, 52, 52, 30, 26, 26, 26, 44, 44, 75, 26, 26, 26, 35, 35, 72, 10, 44, 35, 11, 76, 44, 57, 66, 57, 26, 26, 26, 255, 35, 36, 37, 255, 255, 255, 38, 39, 25, 35, 36, 37, 255, 255, 255, 38, 39, 25, 33, 33, 35, 35, 35, 33, 33, 33, 33, 36, 36, 36, 33, 33, 33, 37, 37, 37, 33, 33, 33, 255, 255, 38, 39, 25, 255, 38, 39, 25, 38, 39, 25, 33, 33, 33, 35, 36, 37, 255, 255, 255, 38, 39, 25, 40, 40, 35, 35, 35, 40, 40, 40, 40, 36, 36, 36, 40, 40, 40, 37, 37, 37, 40, 40, 40, 255, 255, 38, 39, 25, 255, 38, 39, 25, 38, 39, 25, 40, 40, 40, 34, 34, 35, 35, 35, 34, 34, 34, 34, 36, 36, 36, 34, 34, 34, 37, 37, 37, 34, 34, 34, 255, 255, 38, 39, 25, 255, 38, 39, 25, 38, 39, 25, 34, 34, 34, 255, 41, 42, 43, 255, 255, 255, 41, 42, 43, 255, 255, 255, 35, 35, 41, 41, 41, 35, 42, 42, 42, 43, 43, 43, 255, 255, 255, 41, 42, 43, 255, 255, 255, 36, 36, 41, 41, 41, 36, 42, 42, 42, 43, 43, 43, 255, 255, 255, 37, 37, 41, 41, 41, 37, 42, 42, 42, 43, 43, 43, 255, 255, 255, 255, 38, 39, 25, 38, 39, 25, 41, 41, 41, 38, 39, 25, 42, 42, 42, 43, 43, 43, 255]

theorem triplesA_ok :
    (checkLoop1 vecAZ vecAQ subsetsA numCertsA 0 22 tripleKsA).1 = true := rfl

end Gupb24
-- ===== END Gupb24/TriplesA.lean =====

-- ===== BEGIN Gupb24/TriplesB.lean =====
namespace Gupb24

def tripleKsB : List Nat := [255, 16, 17, 18, 0, 1, 16, 0, 18, 1, 2, 3, 17, 2, 19, 3, 255, 255, 255, 20, 21, 19, 16, 17, 18, 0, 1, 16, 0, 18, 1, 2, 3, 17, 2, 19, 3, 255, 255, 255, 20, 21, 19, 22, 22, 4, 4, 4, 41, 41, 42, 4, 4, 4, 42, 43, 22, 16, 16, 16, 22, 22, 22, 22, 44, 45, 45, 41, 41, 44, 41, 41, 17, 45, 46, 22, 17, 17, 17, 22, 22, 22, 44, 47, 48, 47, 18, 44, 49, 48, 47, 48, 49, 22, 18, 18, 18, 22, 22, 22, 4, 4, 0, 50, 42, 4, 4, 4, 42, 49, 44, 0, 0, 0, 20, 21, 42, 4, 47, 47, 1, 4, 4, 4, 45, 43, 45, 1, 1, 1, 45, 43, 47, 23, 23, 23, 4, 4, 4, 23, 23, 23, 16, 16, 16, 45, 48, 51, 23, 23, 41, 39, 40, 23, 23, 23, 0, 0, 0, 52, 52, 47, 23, 41, 39, 40, 23, 23, 23, 18, 18, 18, 50, 50, 47, 43, 39, 40, 23, 23, 23, 1, 1, 1, 50, 43, 42, 4, 4, 2, 43, 49, 2, 2, 2, 52, 43, 49, 4, 39, 39, 3, 3, 3, 3, 50, 48, 42, 40, 40, 40, 17, 17, 17, 46, 51, 47, 23, 23, 2, 2, 2, 45, 48, 42, 23, 19, 19, 19, 46, 43, 19, 3, 3, 3, 22, 22, 22, 255, 255, 20, 21, 19, 255, 20, 21, 19, 20, 21, 19, 22, 22, 22, 16, 17, 18, 0, 1, 16, 0, 18, 1, 2, 3, 17, 2, 19, 3, 255, 255, 255, 20, 21, 19, 24, 24, 53, 54, 16, 55, 55, 24, 55, 55, 53, 54, 53, 53, 16, 16, 16, 24, 24, 24, 24, 56, 45, 45, 5, 5, 5, 57, 56, 17, 5, 5, 5, 17, 17, 17, 24, 24, 24, 6, 6, 6, 58, 18, 24, 6, 6, 6, 54, 54, 57, 18, 18, 18, 24, 24, 24, 6, 6, 0, 50, 50, 6, 6, 6, 56, 35, 53, 0, 0, 0, 20, 21, 59, 6, 58, 60, 1, 6, 6, 6, 45, 35, 45, 1, 1, 1, 45, 61, 61, 58, 51, 57, 6, 6, 6, 45, 35, 45, 16, 16, 16, 45, 51, 51, 5, 5, 52, 55, 52, 5, 5, 5, 0, 0, 0, 52, 52, 55, 5, 55, 50, 51, 5, 5, 5, 18, 18, 18, 50, 50, 51, 57, 50, 62, 5, 5, 5, 1, 1, 1, 24, 24, 24, 6, 6, 2, 35, 57, 2, 2, 2, 52, 52, 55, 6, 56, 35, 3, 3, 3, 3, 50, 50, 55, 54, 35, 53, 17, 17, 17, 52, 51, 51, 5, 5, 2, 2, 2, 45, 63, 59, 5, 19, 19, 19, 58, 53, 19, 3, 3, 3, 45, 53, 59, 255, 255, 20, 21, 19, 255, 20, 21, 19, 20, 21, 19, 24, 24, 24, 25, 25, 64, 25, 16, 7, 7, 7, 55, 55, 64, 7, 7, 7, 16, 16, 16, 25, 25, 25, 25, 56, 25, 46, 65, 66, 65, 65, 56, 17, 56, 46, 46, 17, 17, 17, 25, 25, 25, 49, 25, 48, 66, 18, 64, 49, 48, 64, 48, 49, 49, 18, 18, 18, 25, 25, 25, 26, 26, 0, 26, 64, 26, 26, 26, 56, 49, 49, 0, 0, 0, 20, 21, 49, 26, 65, 26, 1, 26, 26, 26, 67, 68, 67, 1, 1, 1, 25, 25, 25, 66, 26, 63, 26, 26, 26, 48, 46, 46, 16, 16, 16, 46, 48, 69, 7, 7, 52, 55, 52, 7, 7, 7, 0, 0, 0, 52, 52, 55, 7, 26, 26, 26, 7, 7, 7, 18, 18, 18, 70, 70, 55, 65, 68, 64, 7, 7, 7, 1, 1, 1, 65, 63, 69, 26, 26, 2, 49, 49, 2, 2, 2, 52, 52, 49, 26, 48, 68, 3, 3, 3, 3, 56, 48, 55, 67, 46, 46, 17, 17, 17, 46, 52, 69, 7, 7, 2, 2, 2, 56, 48, 71, 7, 19, 19, 19, 46, 63, 19, 3, 3, 3, 46, 70, 49, 255, 255, 20, 21, 19, 255, 20, 21, 19, 20, 21, 19, 25, 25, 25, 255, 27, 8, 9, 9, 8, 24, 28, 10, 11, 11, 10, 22, 29, 30, 28, 255, 255, 255, 27, 8, 9, 9, 8, 24, 28, 10, 11, 11, 10, 22, 29, 30, 28, 255, 255, 255, 4, 4, 27, 64, 42, 4, 4, 4, 42, 53, 36, 64, 53, 42, 27, 27, 27, 4, 72, 8, 43, 4, 4, 4, 54, 43, 36, 43, 30, 54, 8, 8, 8, 9, 66, 73, 4, 4, 4, 73, 73, 36, 16, 16, 16, 9, 9, 9, 7, 7, 41, 41, 72, 7, 7, 7, 29, 41, 66, 9, 9, 9, 7, 41, 41, 64, 7, 7, 7, 64, 41, 66, 8, 8, 8, 43, 42, 64, 7, 7, 7, 43, 73, 42, 24, 24, 24, 4, 4, 71, 43, 36, 43, 41, 28, 28, 28, 28, 4, 42, 10, 36, 74, 41, 42, 10, 10, 10, 11, 53, 36, 64, 53, 54, 11, 11, 11, 7, 7, 74, 71, 42, 11, 11, 11, 7, 43, 53, 54, 10, 10, 10, 74, 53, 74, 22, 22, 22, 16, 16, 29, 29, 29, 16, 30, 30, 30, 28, 28, 28, 255, 255, 255, 27, 8, 9, 9, 8, 24, 28, 10, 11, 11, 10, 22, 29, 30, 28, 255, 255, 255, 31, 31, 27, 72, 31, 31, 31, 31, 56, 75, 44, 75, 44, 44, 27, 27, 27, 31, 65, 8, 31, 31, 31, 31, 45, 60, 45, 60, 30, 60, 8, 8, 8, 9, 66, 31, 31, 31, 31, 45, 46, 45, 57, 73, 66, 9, 9, 9, 5, 5, 41, 41, 72, 5, 5, 5, 29, 41, 65, 9, 9, 9, 5, 41, 41, 72, 5, 5, 5, 60, 41, 60, 8, 8, 8, 31, 31, 31, 5, 5, 5, 57, 44, 44, 24, 24, 24, 31, 31, 73, 73, 57, 57, 41, 28, 28, 28, 28, 31, 56, 10, 74, 60, 41, 60, 10, 10, 10, 11, 46, 46, 17, 17, 17, 11, 11, 11, 5, 5, 74, 56, 74, 11, 11, 11, 5, 60, 73, 60, 10, 10, 10, 57, 44, 44, 22, 22, 22, 17, 17, 29, 29, 29, 17, 30, 30, 30, 28, 28, 28, 255, 255, 255, 6, 6, 27, 64, 44, 6, 6, 6, 76, 49, 44, 64, 44, 44, 27, 27, 27, 6, 47, 8, 68, 6, 6, 6, 54, 54, 67, 47, 30, 54, 8, 8, 8, 9, 66, 57, 6, 6, 6, 48, 58, 57, 48, 58, 66, 9, 9, 9, 32, 32, 32, 76, 47, 32, 32, 32, 29, 58, 66, 9, 9, 9, 32, 32, 76, 47, 32, 32, 32, 18, 18, 18, 8, 8, 8, 32, 68, 64, 32, 32, 32, 57, 44, 44, 24, 24, 24, 6, 6, 32, 32, 32, 57, 68, 28, 28, 28, 28, 6, 48, 10, 77, 48, 68, 76, 10, 10, 10, 11, 54, 67, 47, 67, 54, 11, 11, 11, 32, 32, 48, 67, 54, 11, 11, 11, 32, 78, 58, 54, 10, 10, 10, 57, 44, 44, 22, 22, 22, 18, 18, 29, 29, 29, 18, 30, 30, 30, 28, 28, 28, 255, 255, 255, 255, 33, 26, 31, 255, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 33, 26, 31, 255, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 37, 37, 33, 33, 33, 37, 37, 37, 0, 0, 0, 27, 27, 27, 37, 26, 26, 26, 37, 37, 37, 37, 72, 76, 50, 50, 79, 31, 31, 31, 37, 37, 37, 37, 44, 42, 50, 50, 42, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 34, 35, 36, 12, 13, 33, 12, 34, 13, 37, 37, 37, 56, 42, 56, 34, 42, 37, 37, 53, 75, 75, 53, 49, 37, 44, 44, 75, 53, 49, 0, 0, 12, 21, 59, 0, 20, 21, 13, 20, 21, 42, 27, 27, 27, 33, 26, 31, 255, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 38, 38, 33, 33, 33, 38, 38, 38, 47, 58, 33, 58, 61, 38, 38, 26, 26, 26, 38, 38, 38, 47, 72, 60, 8, 8, 8, 31, 31, 31, 38, 38, 38, 1, 1, 1, 65, 43, 38, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 34, 35, 36, 12, 13, 33, 12, 34, 13, 38, 38, 67, 67, 54, 45, 34, 38, 38, 43, 58, 54, 58, 43, 38, 67, 67, 61, 45, 61, 38, 1, 1, 12, 43, 47, 1, 30, 30, 13, 65, 61, 61, 8, 8, 8, 23, 23, 33, 33, 33, 23, 23, 23, 78, 58, 33, 9, 9, 9, 23, 26, 26, 26, 23, 23, 23, 62, 62, 51, 62, 51, 51, 31, 31, 31, 23, 23, 23, 57, 62, 63, 62, 63, 69, 255, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 34, 35, 36, 12, 13, 33, 12, 34, 13, 23, 23, 48, 59, 63, 45, 34, 59, 23, 69, 58, 63, 46, 63, 69, 57, 59, 79, 45, 80, 59, 16, 16, 12, 48, 59, 16, 58, 78, 13, 79, 51, 51, 9, 9, 9, 255, 32, 39, 40, 255, 255, 255, 37, 14, 15, 15, 14, 38, 32, 39, 40, 255, 255, 255, 37, 14, 15, 15, 14, 38, 33, 33, 32, 32, 32, 70, 41, 33, 52, 52, 55, 33, 39, 39, 39, 78, 41, 33, 81, 61, 55, 40, 40, 40, 47, 72, 33, 52, 52, 47, 255, 255, 37, 14, 15, 15, 14, 38, 255, 37, 14, 15, 15, 14, 38, 37, 14, 15, 15, 14, 38, 0, 0, 29, 29, 29, 0, 58, 14, 80, 15, 61, 61, 9, 9, 9, 32, 39, 40, 255, 255, 255, 37, 14, 15, 15, 14, 38, 26, 26, 32, 32, 32, 70, 41, 76, 70, 70, 55, 26, 39, 39, 39, 60, 41, 60, 50, 50, 55, 40, 40, 40, 47, 62, 51, 62, 51, 47, 255, 255, 37, 14, 15, 15, 14, 38, 255, 37, 14, 15, 15, 14, 38, 37, 14, 15, 15, 14, 38, 18, 18, 62, 70, 47, 18, 62, 14, 80, 15, 51, 51, 8, 8, 8, 31, 31, 32, 32, 32, 43, 68, 65, 65, 43, 69, 31, 39, 39, 39, 77, 68, 42, 50, 50, 42, 40, 40, 40, 62, 62, 81, 62, 77, 69, 255, 255, 37, 14, 15, 15, 14, 38, 255, 37, 14, 15, 15, 14, 38, 37, 14, 15, 15, 14, 38, 1, 1, 62, 43, 69, 1, 62, 14, 80, 15, 63, 42, 24, 24, 24, 255, 34, 35, 36, 12, 13, 33, 12, 34, 13, 34, 35, 36, 12, 13, 33, 12, 34, 13, 32, 32, 2, 2, 2, 71, 34, 71, 32, 43, 68, 75, 75, 43, 49, 57, 71, 75, 70, 70, 49, 2, 2, 12, 43, 69, 2, 71, 82, 13, 28, 28, 28, 28, 28, 28, 34, 35, 36, 12, 13, 33, 12, 34, 13, 39, 39, 48, 56, 42, 56, 34, 42, 39, 60, 68, 60, 10, 10, 10, 3, 3, 3, 74, 61, 61, 3, 3, 12, 48, 77, 3, 56, 78, 13, 74, 61, 42, 10, 10, 10, 40, 40, 67, 67, 54, 11, 11, 11, 40, 69, 53, 54, 46, 53, 69, 67, 53, 79, 46, 53, 77, 17, 17, 12, 77, 47, 17, 62, 53, 13, 79, 51, 51, 11, 11, 11, 255, 37, 14, 15, 15, 14, 38, 37, 14, 15, 15, 14, 38, 2, 2, 74, 48, 59, 2, 56, 14, 59, 15, 63, 42, 11, 11, 11, 37, 14, 15, 15, 14, 38, 19, 19, 75, 43, 19, 19, 58, 14, 19, 15, 63, 19, 10, 10, 10, 3, 3, 70, 70, 59, 3, 71, 14, 59, 15, 61, 61, 22, 22, 22, 255, 20, 21, 19, 20, 21, 19, 29, 29, 29, 20, 21, 19, 30, 30, 30, 28, 28, 28, 255]

theorem triplesB_ok :
    (checkLoop1 vecBZ vecBQ subsetsB numCertsB 0 22 tripleKsB).1 = true := rfl

end Gupb24
-- ===== END Gupb24/TriplesB.lean =====

-- ===== BEGIN Gupb24/TriplesC.lean =====
namespace Gupb24

def tripleKsC : List Nat := [255, 16, 17, 18, 0, 17, 1, 0, 1, 16, 19, 20, 21, 255, 255, 255, 2, 3, 19, 18, 3, 2, 16, 17, 18, 0, 17, 1, 0, 1, 16, 19, 20, 21, 255, 255, 255, 2, 3, 19, 18, 3, 2, 22, 22, 4, 4, 4, 47, 47, 16, 22, 22, 22, 16, 16, 16, 48, 49, 48, 4, 4, 4, 22, 50, 17, 22, 51, 41, 41, 22, 22, 22, 17, 17, 17, 52, 53, 52, 50, 41, 41, 54, 55, 22, 5, 5, 5, 22, 22, 22, 18, 18, 18, 5, 5, 5, 18, 54, 56, 4, 4, 0, 50, 50, 53, 50, 21, 0, 0, 0, 34, 53, 54, 4, 4, 4, 4, 51, 57, 51, 48, 57, 48, 17, 17, 17, 34, 57, 48, 4, 4, 4, 49, 1, 51, 22, 22, 22, 1, 1, 1, 34, 49, 57, 4, 4, 4, 5, 5, 49, 47, 56, 0, 0, 0, 5, 5, 5, 49, 47, 47, 5, 41, 20, 58, 1, 1, 1, 5, 5, 5, 50, 41, 41, 41, 50, 55, 16, 16, 16, 5, 5, 5, 50, 41, 41, 22, 22, 19, 19, 19, 48, 49, 19, 49, 41, 41, 22, 20, 20, 20, 52, 57, 52, 50, 47, 47, 21, 21, 21, 48, 56, 48, 55, 56, 52, 255, 255, 2, 3, 19, 18, 3, 2, 255, 2, 3, 19, 18, 3, 2, 2, 3, 19, 18, 3, 2, 5, 5, 34, 34, 2, 5, 49, 3, 56, 55, 54, 52, 4, 4, 4, 16, 17, 18, 0, 17, 1, 0, 1, 16, 19, 20, 21, 255, 255, 255, 2, 3, 19, 18, 3, 2, 23, 23, 44, 44, 49, 49, 58, 16, 23, 23, 23, 16, 16, 16, 44, 44, 59, 49, 58, 23, 23, 60, 17, 60, 6, 6, 6, 23, 23, 23, 17, 17, 17, 6, 6, 6, 61, 60, 23, 44, 44, 61, 61, 54, 62, 23, 23, 23, 18, 18, 18, 44, 44, 54, 18, 54, 23, 24, 24, 0, 54, 24, 60, 63, 21, 0, 0, 0, 44, 44, 54, 24, 24, 24, 24, 42, 57, 24, 63, 42, 42, 17, 17, 17, 44, 42, 57, 24, 24, 24, 49, 1, 24, 49, 57, 64, 1, 1, 1, 60, 49, 57, 24, 24, 24, 6, 6, 49, 42, 42, 0, 0, 0, 6, 6, 6, 42, 65, 65, 6, 59, 20, 58, 1, 1, 1, 6, 6, 6, 59, 54, 59, 63, 62, 62, 16, 16, 16, 6, 6, 6, 24, 24, 24, 23, 23, 19, 19, 19, 60, 49, 19, 49, 60, 23, 23, 20, 20, 20, 64, 42, 57, 42, 62, 23, 21, 21, 21, 58, 42, 64, 42, 58, 23, 255, 255, 2, 3, 19, 18, 3, 2, 255, 2, 3, 19, 18, 3, 2, 2, 3, 19, 18, 3, 2, 6, 6, 66, 58, 2, 6, 42, 3, 65, 59, 54, 59, 24, 24, 24, 25, 25, 67, 48, 67, 25, 59, 16, 25, 25, 25, 16, 16, 16, 48, 67, 48, 59, 67, 59, 25, 7, 7, 7, 25, 53, 68, 25, 25, 25, 17, 17, 17, 69, 53, 69, 7, 7, 7, 69, 69, 43, 25, 61, 43, 25, 25, 25, 18, 18, 18, 46, 43, 46, 18, 46, 43, 7, 7, 0, 53, 63, 53, 63, 21, 0, 0, 0, 69, 53, 69, 7, 7, 7, 7, 26, 26, 26, 48, 63, 48, 17, 17, 17, 26, 26, 26, 7, 7, 7, 61, 1, 43, 67, 46, 43, 1, 1, 1, 46, 43, 46, 7, 7, 7, 26, 26, 25, 25, 25, 0, 0, 0, 26, 26, 26, 38, 39, 70, 26, 53, 20, 71, 1, 1, 1, 26, 26, 26, 38, 39, 59, 63, 63, 43, 16, 16, 16, 26, 26, 26, 38, 39, 43, 25, 25, 19, 19, 19, 48, 53, 19, 59, 67, 59, 25, 20, 20, 20, 46, 68, 46, 68, 46, 68, 21, 21, 21, 48, 43, 48, 72, 72, 43, 255, 255, 2, 3, 19, 18, 3, 2, 255, 2, 3, 19, 18, 3, 2, 2, 3, 19, 18, 3, 2, 26, 26, 38, 39, 2, 26, 38, 3, 43, 38, 39, 59, 7, 7, 7, 255, 8, 9, 22, 25, 9, 8, 255, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 8, 9, 22, 25, 9, 8, 255, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 4, 4, 73, 74, 8, 8, 8, 8, 44, 45, 45, 44, 44, 45, 4, 4, 4, 4, 74, 9, 72, 9, 9, 9, 44, 66, 72, 44, 44, 48, 4, 4, 4, 30, 30, 30, 22, 22, 22, 27, 67, 74, 30, 30, 30, 4, 4, 4, 30, 30, 25, 25, 25, 47, 70, 29, 30, 30, 30, 49, 47, 40, 30, 9, 9, 9, 47, 70, 58, 30, 30, 30, 59, 47, 40, 8, 8, 8, 16, 16, 16, 30, 30, 30, 72, 72, 40, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 27, 28, 29, 10, 28, 11, 10, 11, 23, 16, 16, 44, 44, 73, 66, 47, 47, 16, 45, 28, 45, 45, 67, 70, 45, 75, 45, 45, 58, 70, 30, 30, 10, 58, 40, 30, 49, 67, 40, 45, 11, 40, 4, 4, 4, 8, 9, 22, 25, 9, 8, 255, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 7, 7, 73, 50, 8, 8, 8, 8, 50, 45, 45, 45, 35, 45, 7, 7, 7, 7, 51, 9, 51, 9, 9, 9, 17, 17, 17, 69, 35, 69, 7, 7, 7, 51, 61, 51, 22, 22, 22, 27, 51, 74, 60, 35, 73, 7, 7, 7, 6, 6, 25, 25, 25, 73, 51, 29, 6, 6, 6, 61, 65, 65, 6, 9, 9, 9, 50, 41, 53, 6, 6, 6, 50, 41, 41, 8, 8, 8, 50, 41, 68, 6, 6, 6, 50, 41, 41, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 27, 28, 29, 10, 28, 11, 10, 11, 23, 17, 17, 52, 75, 52, 50, 60, 52, 17, 45, 28, 45, 45, 41, 41, 45, 53, 45, 45, 65, 65, 6, 6, 10, 60, 52, 6, 35, 35, 35, 45, 11, 52, 7, 7, 7, 31, 31, 31, 54, 8, 8, 8, 8, 44, 54, 76, 44, 44, 54, 31, 31, 31, 31, 31, 9, 55, 9, 9, 9, 44, 55, 71, 44, 44, 55, 31, 31, 31, 31, 61, 43, 22, 22, 22, 27, 76, 46, 46, 43, 46, 31, 31, 31, 5, 5, 25, 25, 25, 77, 56, 29, 5, 5, 5, 31, 31, 31, 5, 9, 9, 9, 71, 54, 71, 5, 5, 5, 61, 54, 76, 8, 8, 8, 62, 55, 43, 5, 5, 5, 55, 62, 43, 255, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 27, 28, 29, 10, 28, 11, 10, 11, 23, 18, 18, 44, 44, 71, 18, 62, 62, 18, 77, 28, 54, 18, 54, 56, 46, 43, 46, 18, 46, 43, 5, 5, 10, 46, 78, 5, 78, 56, 43, 55, 11, 76, 31, 31, 31, 255, 31, 32, 24, 12, 13, 32, 33, 13, 12, 34, 35, 33, 255, 255, 255, 31, 32, 24, 12, 13, 32, 33, 13, 12, 34, 35, 33, 255, 255, 255, 36, 36, 73, 36, 79, 0, 0, 0, 36, 36, 36, 31, 31, 31, 36, 53, 36, 32, 50, 54, 53, 36, 36, 36, 32, 32, 32, 8, 8, 8, 50, 79, 63, 36, 36, 36, 24, 24, 24, 8, 8, 60, 67, 12, 60, 53, 73, 12, 12, 12, 8, 50, 13, 63, 36, 36, 36, 13, 13, 13, 21, 21, 21, 69, 79, 69, 32, 32, 32, 0, 0, 44, 44, 33, 33, 33, 33, 0, 45, 67, 45, 13, 13, 13, 45, 53, 45, 12, 12, 12, 36, 36, 34, 34, 34, 36, 35, 35, 35, 33, 33, 33, 255, 255, 255, 31, 32, 24, 12, 13, 32, 33, 13, 12, 34, 35, 33, 255, 255, 255, 26, 26, 51, 42, 42, 42, 51, 37, 26, 26, 26, 31, 31, 31, 26, 9, 9, 9, 71, 79, 37, 26, 26, 26, 32, 32, 32, 51, 63, 55, 80, 51, 37, 26, 26, 26, 24, 24, 24, 9, 9, 66, 51, 12, 48, 78, 48, 12, 12, 12, 9, 42, 13, 63, 80, 42, 57, 13, 13, 13, 42, 55, 71, 48, 42, 48, 32, 32, 32, 17, 17, 44, 44, 33, 33, 33, 33, 17, 66, 78, 55, 13, 13, 13, 37, 37, 37, 12, 12, 12, 26, 26, 34, 34, 34, 26, 35, 35, 35, 33, 33, 33, 255, 255, 255, 30, 30, 49, 64, 64, 73, 51, 74, 30, 30, 30, 31, 31, 31, 30, 81, 57, 32, 1, 1, 1, 30, 30, 30, 32, 32, 32, 51, 77, 43, 77, 51, 43, 30, 30, 30, 24, 24, 24, 22, 22, 27, 51, 12, 60, 49, 73, 12, 12, 12, 22, 27, 13, 46, 46, 57, 46, 13, 13, 13, 27, 64, 43, 64, 43, 64, 32, 32, 32, 1, 1, 60, 80, 33, 33, 33, 33, 1, 64, 67, 64, 13, 13, 13, 46, 43, 46, 12, 12, 12, 30, 30, 34, 34, 34, 30, 35, 35, 35, 33, 33, 33, 255, 255, 255, 255, 14, 36, 15, 14, 15, 37, 255, 255, 255, 38, 39, 40, 14, 36, 15, 14, 15, 37, 255, 255, 255, 38, 39, 40, 25, 25, 14, 51, 29, 14, 14, 14, 49, 65, 65, 25, 42, 64, 29, 36, 36, 36, 42, 47, 47, 42, 15, 29, 15, 15, 15, 42, 56, 56, 0, 0, 14, 14, 14, 42, 47, 47, 0, 15, 15, 15, 70, 56, 56, 37, 37, 37, 70, 65, 65, 255, 255, 38, 39, 40, 255, 38, 39, 40, 38, 39, 40, 31, 31, 31, 14, 36, 15, 14, 15, 37, 255, 255, 255, 38, 39, 40, 9, 9, 14, 41, 53, 14, 14, 14, 59, 41, 41, 9, 20, 20, 20, 36, 36, 36, 50, 47, 47, 71, 15, 58, 15, 15, 15, 32, 32, 32, 1, 1, 14, 14, 14, 50, 47, 47, 1, 15, 15, 15, 70, 41, 41, 37, 37, 37, 70, 58, 70, 255, 255, 38, 39, 40, 255, 38, 39, 40, 38, 39, 40, 32, 32, 32, 8, 8, 14, 41, 63, 14, 14, 14, 81, 41, 41, 8, 50, 77, 63, 36, 36, 36, 50, 62, 62, 62, 15, 43, 15, 15, 15, 55, 62, 43, 16, 16, 14, 14, 14, 50, 62, 62, 16, 15, 15, 15, 55, 41, 41, 37, 37, 37, 68, 72, 43, 255, 255, 38, 39, 40, 255, 38, 39, 40, 38, 39, 40, 24, 24, 24, 255, 27, 28, 29, 10, 28, 11, 10, 11, 23, 27, 28, 29, 10, 28, 11, 10, 11, 23, 19, 19, 14, 14, 14, 66, 60, 75, 19, 66, 28, 19, 66, 41, 41, 75, 53, 19, 12, 12, 12, 14, 14, 10, 60, 75, 14, 49, 65, 65, 59, 11, 59, 12, 12, 12, 27, 28, 29, 10, 28, 11, 10, 11, 23, 20, 20, 52, 42, 52, 42, 47, 47, 20, 64, 28, 64, 13, 13, 13, 46, 68, 46, 68, 46, 68, 36, 36, 10, 46, 52, 36, 42, 80, 68, 81, 11, 52, 13, 13, 13, 21, 21, 52, 42, 52, 42, 62, 52, 21, 15, 15, 15, 55, 56, 56, 58, 43, 71, 72, 58, 43, 15, 15, 10, 58, 52, 15, 42, 56, 43, 55, 11, 52, 32, 32, 32, 255, 2, 3, 19, 18, 3, 2, 2, 3, 19, 18, 3, 2, 14, 14, 66, 60, 2, 14, 42, 3, 75, 33, 33, 33, 33, 33, 33, 2, 3, 19, 18, 3, 2, 15, 15, 45, 82, 2, 15, 78, 3, 56, 45, 54, 76, 13, 13, 13, 37, 37, 45, 46, 2, 37, 68, 3, 43, 45, 46, 76, 12, 12, 12, 255, 38, 39, 40, 38, 39, 40, 34, 34, 34, 38, 39, 40, 35, 35, 35, 33, 33, 33, 255]

theorem triplesC_ok :
    (checkLoop1 vecCZ vecCQ subsetsC numCertsC 0 22 tripleKsC).1 = true := rfl

end Gupb24
-- ===== END Gupb24/TriplesC.lean =====

-- ===== BEGIN Gupb24.lean =====
/-!
Formal statement and complete, kernel-checked proof of the physics problem
`three-ququart-genuinely-unextendible-product-basis`:
Can 24 product states form a genuinely unextendible basis for three ququarts?
https://lefttosolve.com/physics/p/three-ququart-genuinely-unextendible-product-basis
-/

namespace OMA.Physics.three_ququart_genuinely_unextendible_product_basis

open Complex
open scoped BigOperators

/-- Standard Hermitian inner product `⟨u, v⟩ = ∑_x conj(u x) (v x)` on a finite basis `α`. -/
noncomputable def hermInner {α : Type*} [Fintype α] (u v : α → ℂ) : ℂ :=
  ∑ x : α, starRingEnd ℂ (u x) * v x

/-- Tensor product `y ⊗ z` of two single-ququart vectors viewed on `Fin 4 × Fin 4`. -/
def tensor2 (y z : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ :=
  fun (j, k) => y j * z k

/-- Tensor product `a ⊗ b ⊗ c` of three single-ququart vectors viewed on `Fin 4 × Fin 4 × Fin 4`. -/
def tensor3 (a b c : Fin 4 → ℂ) : Fin 4 × Fin 4 × Fin 4 → ℂ :=
  fun (i, j, k) => a i * b j * c k

/-- A 24-element family `(a_i, b_i, c_i)_{i ∈ Fin 24}` of product states `a_i ⊗ b_i ⊗ c_i`
    in `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴` forms a genuinely unextendible product basis (GUPB):
    the 24 product vectors are nonzero and pairwise orthogonal, and across each of the three
    bipartitions `A|BC`, `B|CA`, and `C|AB` no nonzero product vector `u ⊗ w` (with `w` ranging
    over all nonzero joint two-ququart states, including entangled states) is orthogonal to all 24. -/
def IsGenuinelyUnextendibleProductBasis24
    (a b c : Fin 24 → Fin 4 → ℂ) : Prop :=
  (∀ i : Fin 24, tensor3 (a i) (b i) (c i) ≠ 0) ∧
  (∀ i j : Fin 24, i ≠ j →
    hermInner (tensor3 (a i) (b i) (c i)) (tensor3 (a j) (b j) (c j)) = 0) ∧
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i : Fin 24, hermInner u (a i) * hermInner w (tensor2 (b i) (c i)) ≠ 0) ∧
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i : Fin 24, hermInner u (b i) * hermInner w (tensor2 (c i) (a i)) ≠ 0) ∧
  (∀ (u : Fin 4 → ℂ) (w : Fin 4 × Fin 4 → ℂ), u ≠ 0 → w ≠ 0 →
    ∃ i : Fin 24, hermInner u (c i) * hermInner w (tensor2 (a i) (b i)) ≠ 0)

private def allCertsA := Gupb24.certsA1 ++ Gupb24.certsA2 ++ Gupb24.certsA3
private def allCertsB := Gupb24.certsB1 ++ Gupb24.certsB2 ++ Gupb24.certsB3
private def allCertsC := Gupb24.certsC1 ++ Gupb24.certsC2 ++ Gupb24.certsC3

private lemma allCertsA_len : allCertsA.length = Gupb24.numCertsA := rfl
private lemma allCertsB_len : allCertsB.length = Gupb24.numCertsB := rfl
private lemma allCertsC_len : allCertsC.length = Gupb24.numCertsC := rfl

private lemma allCertsA_match : Gupb24.checkSubsetsMatch Gupb24.subsetsA allCertsA 0 = true := rfl
private lemma allCertsB_match : Gupb24.checkSubsetsMatch Gupb24.subsetsB allCertsB 0 = true := rfl
private lemma allCertsC_match : Gupb24.checkSubsetsMatch Gupb24.subsetsC allCertsC 0 = true := rfl

private lemma allCertsA_ok : Gupb24.checkCertList Gupb24.rowBC allCertsA = true := by
  simp only [allCertsA, Gupb24.checkCertList_append, Gupb24.certsA1_ok, Gupb24.certsA2_ok,
    Gupb24.certsA3_ok, Bool.and_self]

private lemma allCertsB_ok : Gupb24.checkCertList Gupb24.rowCA allCertsB = true := by
  simp only [allCertsB, Gupb24.checkCertList_append, Gupb24.certsB1_ok, Gupb24.certsB2_ok,
    Gupb24.certsB3_ok, Bool.and_self]

private lemma allCertsC_ok : Gupb24.checkCertList Gupb24.rowAB allCertsC = true := by
  simp only [allCertsC, Gupb24.checkCertList_append, Gupb24.certsC1_ok, Gupb24.certsC2_ok,
    Gupb24.certsC3_ok, Bool.and_self]

/-- Open question of Demianowicz (Quantum Inf. Process. 25, 67, 2026, Section IV.2.2):
    does `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴` contain a 24-element genuinely unextendible product basis? -/
theorem main :
    ∃ a b c : Fin 24 → Fin 4 → ℂ, IsGenuinelyUnextendibleProductBasis24 a b c := by
  refine ⟨fun i => Gupb24.lift4 (Gupb24.vecAZ i.val),
          fun i => Gupb24.lift4 (Gupb24.vecBZ i.val),
          fun i => Gupb24.lift4 (Gupb24.vecCZ i.val), ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact Gupb24.tensor3_ne_zero_of_dot_ne_zero
      (Gupb24.witness_nonzero_A i) (Gupb24.witness_nonzero_B i) (Gupb24.witness_nonzero_C i)
  · intro i j hij
    change ∑ x : Fin 4 × Fin 4 × Fin 4,
      starRingEnd ℂ (Gupb24.lift4 (Gupb24.vecAZ i.val) x.1 *
        Gupb24.lift4 (Gupb24.vecBZ i.val) x.2.1 * Gupb24.lift4 (Gupb24.vecCZ i.val) x.2.2) *
      (Gupb24.lift4 (Gupb24.vecAZ j.val) x.1 *
        Gupb24.lift4 (Gupb24.vecBZ j.val) x.2.1 * Gupb24.lift4 (Gupb24.vecCZ j.val) x.2.2) = 0
    rw [Gupb24.hermInner_tensor3_lift4, Gupb24.witness_ortho i j hij, Int.cast_zero]
  · exact Gupb24.bipartition_unextendible
      Gupb24.vecAZ Gupb24.vecBZ Gupb24.vecCZ
      Gupb24.vecAQ Gupb24.rowBC Gupb24.subsetsA Gupb24.numCertsA
      allCertsA Gupb24.tripleKsA
      (by decide) (by decide) (by decide) (by decide)
      Gupb24.span_det_A Gupb24.vecAQ_eq Gupb24.rowBC_eq
      allCertsA_len allCertsA_ok allCertsA_match Gupb24.triplesA_ok
  · exact Gupb24.bipartition_unextendible
      Gupb24.vecBZ Gupb24.vecCZ Gupb24.vecAZ
      Gupb24.vecBQ Gupb24.rowCA Gupb24.subsetsB Gupb24.numCertsB
      allCertsB Gupb24.tripleKsB
      (by decide) (by decide) (by decide) (by decide)
      Gupb24.span_det_B Gupb24.vecBQ_eq Gupb24.rowCA_eq
      allCertsB_len allCertsB_ok allCertsB_match Gupb24.triplesB_ok
  · exact Gupb24.bipartition_unextendible
      Gupb24.vecCZ Gupb24.vecAZ Gupb24.vecBZ
      Gupb24.vecCQ Gupb24.rowAB Gupb24.subsetsC Gupb24.numCertsC
      allCertsC Gupb24.tripleKsC
      (by decide) (by decide) (by decide) (by decide)
      Gupb24.span_det_C Gupb24.vecCQ_eq Gupb24.rowAB_eq
      allCertsC_len allCertsC_ok allCertsC_match Gupb24.triplesC_ok

end OMA.Physics.three_ququart_genuinely_unextendible_product_basis
-- ===== END Gupb24.lean =====
