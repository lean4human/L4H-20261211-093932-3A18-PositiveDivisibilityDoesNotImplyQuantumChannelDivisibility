import Kraus

open Matrix
open scoped BigOperators

namespace Davalos

/-- A singular complex two-by-two matrix factors as an outer product. -/
theorem singular_two_outer (A : QMat 2) (hA : A.det = 0) :
    ∃ u v : Fin 2 → ℂ, A = Matrix.vecMulVec u v := by
  obtain ⟨w, hw, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hA
  have heq (i : Fin 2) : A i 0 * w 0 + A i 1 * w 1 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker i
  by_cases h1 : w 1 = 0
  · have h0 : w 0 ≠ 0 := by
      intro h
      apply hw
      funext j
      fin_cases j <;> simp [h,h1]
    have hc (i : Fin 2) : A i 0 = 0 := by
      have h := heq i
      rw [h1,mul_zero,add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right h0
    refine ⟨fun i => A i 1, ![0,1], ?_⟩
    ext i j
    fin_cases j <;> simp [Matrix.vecMulVec_apply,hc]
  · have hc (i : Fin 2) : A i 1 = A i 0 * (-(w 0)/w 1) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff h1).2
      -- Multiplying by the nonzero second coordinate recovers the kernel equation.
      linear_combination heq i
    refine ⟨fun i => A i 0, ![1,-(w 0)/w 1], ?_⟩
    ext i j
    fin_cases j <;> simp [Matrix.vecMulVec_apply,hc]

/-- The two-by-two determinant polarization identity, without basis choices. -/
theorem two_mul_adjugate_mul (A B : QMat 2) :
    A * B.adjugate * A =
      ((A+B).det-A.det-B.det) • A - A.det • B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two,Matrix.det_fin_two,Matrix.mul_apply,
      Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- A complex linear subspace containing only singular two-by-two matrices has
a nonzero common right null vector or a nonzero common left null vector. -/
theorem singular_subspace_common_null (S : Submodule ℂ (QMat 2))
    (hsing : ∀ A ∈ S, A.det = 0) :
    (∃ u : Fin 2 → ℂ, u ≠ 0 ∧ ∀ A ∈ S, A *ᵥ u = 0) ∨
    (∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ A ∈ S, v ᵥ* A = 0) := by
  classical
  by_cases hS : ∃ B ∈ S, B ≠ 0
  · obtain ⟨B,hB,hBnz⟩ := hS
    have hadjdet : B.adjugate.det = 0 := by
      simp [Matrix.det_adjugate,hsing B hB]
    have hadjnz : B.adjugate ≠ 0 := by
      intro h
      have h2 : B.adjugate.adjugate = B := by simp [Matrix.adjugate_adjugate']
      rw [h] at h2
      exact hBnz (by simpa using h2.symm)
    obtain ⟨u,v,huv⟩ := singular_two_outer B.adjugate hadjdet
    have hu : u ≠ 0 := by
      intro h
      exact hadjnz (by simp [huv,h])
    have hv : v ≠ 0 := by
      intro h
      exact hadjnz (by simp [huv,h])
    have hdich (A : QMat 2) (hA : A ∈ S) :
        A *ᵥ u = 0 ∨ v ᵥ* A = 0 := by
      have h := two_mul_adjugate_mul A B
      rw [hsing (A+B) (S.add_mem hA hB),hsing A hA,hsing B hB] at h
      simp only [zero_smul,sub_self,huv,Matrix.mul_vecMulVec,
        Matrix.vecMulVec_mul] at h
      exact Matrix.vecMulVec_eq_zero.mp h
    by_cases hall : ∀ A ∈ S, A *ᵥ u = 0
    · exact Or.inl ⟨u,hu,hall⟩
    · push Not at hall
      obtain ⟨A,hA,hAu⟩ := hall
      have hvA := (hdich A hA).resolve_left hAu
      refine Or.inr ⟨v,hv,?_⟩
      intro C hC
      by_contra hvC
      have hCu := (hdich C hC).resolve_right hvC
      have hsum := hdich (A+C) (S.add_mem hA hC)
      rw [Matrix.add_mulVec,hCu,add_zero,Matrix.vecMul_add,hvA,zero_add] at hsum
      exact hsum.elim hAu hvC
  · push Not at hS
    left
    refine ⟨![1,0],?_,?_⟩
    · intro h
      have h0 := congrFun h (0:Fin 2)
      simp at h0
    · intro A hA
      simp [hS A hA]

/-- A common right null vector provides a nonzero matrix annihilated by the
Kraus map. -/
theorem not_injective_kraus_of_common_right_null {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (u : Fin 2 → ℂ) (hu : u ≠ 0)
    (hK : ∀ i, K i *ᵥ u = 0) : ¬ Function.Injective (krausMap K) := by
  intro hinj
  have hX : Matrix.vecMulVec u u ≠ 0 := Matrix.vecMulVec_ne_zero hu hu
  apply hX
  apply hinj
  rw [map_zero,krausMap_apply]
  simp [Matrix.mul_vecMulVec,hK]

/-- A common left null vector annihilates every output, excluding the identity
from the range of the Kraus map. Finite dimensionality excludes injectivity. -/
theorem not_injective_kraus_of_common_left_null {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (hK : ∀ i, v ᵥ* K i = 0) : ¬ Function.Injective (krausMap K) := by
  intro hinj
  obtain ⟨X,hX⟩ := LinearMap.injective_iff_surjective.mp hinj (1 : QMat 2)
  have h : v ᵥ* krausMap K X = 0 := by
    rw [krausMap_apply,Matrix.vecMul_sum]
    simp [← Matrix.vecMul_vecMul,hK]
  rw [hX,Matrix.vecMul_one] at h
  exact hv h

/-- Injectivity alone suffices for an invertible element of the Kraus span,
in dimension two. -/
theorem exists_det_ne_zero_mem_kraus_span_of_injective {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (hinj : Function.Injective (krausMap K)) :
    ∃ A ∈ Submodule.span ℂ (Set.range K), A.det ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hmem (i : ι) : K i ∈ Submodule.span ℂ (Set.range K) :=
    Submodule.subset_span (Set.mem_range_self i)
  rcases singular_subspace_common_null _ h with ⟨u,hu,hnull⟩ | ⟨v,hv,hnull⟩
  · exact not_injective_kraus_of_common_right_null K u hu (fun i => hnull _ (hmem i)) hinj
  · exact not_injective_kraus_of_common_left_null K v hv (fun i => hnull _ (hmem i)) hinj

/-- Interface including the trace-preserving premise used by the channel proof. -/
theorem exists_det_ne_zero_mem_kraus_span {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (_hTP : ∑ i, (K i)ᴴ * K i = 1)
    (hinj : Function.Injective (krausMap K)) :
    ∃ A ∈ Submodule.span ℂ (Set.range K), A.det ≠ 0 :=
  exists_det_ne_zero_mem_kraus_span_of_injective K hinj


end Davalos
