import Mathlib
import Gupb24.LinearAlgebra
import Gupb24.WitnessData
import Gupb24.SubsetsA
import Gupb24.SubsetsB
import Gupb24.SubsetsC
import Gupb24.CertA1
import Gupb24.CertA2
import Gupb24.CertA3
import Gupb24.CertB1
import Gupb24.CertB2
import Gupb24.CertB3
import Gupb24.CertC1
import Gupb24.CertC2
import Gupb24.CertC3
import Gupb24.TriplesA
import Gupb24.TriplesB
import Gupb24.TriplesC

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
