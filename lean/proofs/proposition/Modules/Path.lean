import Definitions

open Matrix
open scoped ComplexOrder Kronecker

namespace Davalos

noncomputable section

/-- Preserve the scalar diagonal part, scale the diagonal difference by b,
and scale the off-diagonal entries by a. -/
def scaleMap (a b : ℝ) : QMap 2 where
  toFun X := Matrix.of fun i j =>
    if i = j then ((1 + (b : ℂ)) / 2) * X i i + ((1 - (b : ℂ)) / 2) * X (i + 1) (i + 1)
    else (a : ℂ) * X i j
  map_add' X Y := by
    ext i j
    by_cases h : i = j
    · simp [h, Matrix.add_apply, mul_add]
      ring
    · simp [h, Matrix.add_apply, mul_add]
  map_smul' c X := by
    ext i j
    by_cases h : i = j <;>
      simp [h, Matrix.smul_apply, smul_eq_mul] <;> ring

theorem scaleMap_apply (a b : ℝ) (X : QMat 2) (i j : Fin 2) :
    scaleMap a b X i j =
      if i = j then ((1 + (b : ℂ)) / 2) * X i i + ((1 - (b : ℂ)) / 2) * X (i + 1) (i + 1)
      else (a : ℂ) * X i j := rfl

private theorem scaleMap_one : scaleMap 1 1 = LinearMap.id := by
  ext X i j
  fin_cases i <;> fin_cases j <;> norm_num [scaleMap_apply]

private theorem scaleMap_comp (a b c d : ℝ) :
    (scaleMap a b).comp (scaleMap c d) = scaleMap (a * c) (b * d) := by
  ext X i j
  fin_cases i <;> fin_cases j <;> norm_num [scaleMap_apply] <;> ring

private theorem trace_scaleMap (a b : ℝ) : preservesTrace 2 (scaleMap a b) := by
  intro X
  norm_num [Matrix.trace, Fin.sum_univ_two, scaleMap_apply]
  ring

private def pathConj {d : ℕ} (U : QMat d) : QMap d where
  toFun X := U * X * Uᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

private theorem pathConj_apply {d : ℕ} (U X : QMat d) :
    pathConj U X = U * X * Uᴴ := rfl

private def pauliX : QMat 2 := !![0, 1; 1, 0]
private def pauliY : QMat 2 := !![0, -Complex.I; Complex.I, 0]
private def pauliZ : QMat 2 := !![1, 0; 0, -1]

private theorem amplify_add {d k : ℕ} (F G : QMap d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    amplify d k (F + G) X = amplify d k F X + amplify d k G X := rfl

private theorem amplify_smul {d k : ℕ} (a : ℝ) (F : QMap d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    amplify d k (a • F) X = a • amplify d k F X := rfl

private theorem amplify_id {d k : ℕ} (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    amplify d k LinearMap.id X = X := rfl

private theorem amplify_pathConj {d k : ℕ} (U : QMat d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    amplify d k (pathConj U) X =
      ((1 : QMat k) ⊗ₖ U) * X * ((1 : QMat k) ⊗ₖ U)ᴴ := by
  classical
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [amplify, Matrix.of_apply, pathConj_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp [apply_ite, Finset.sum_ite_eq]

private theorem posSemidef_amplify_pathConj {d k : ℕ} (U : QMat d)
    {X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ} (hX : X.PosSemidef) :
    (amplify d k (pathConj U) X).PosSemidef := by
  rw [amplify_pathConj]
  exact hX.mul_mul_conjTranspose_same _

private def populationMap (b : ℝ) : QMap 2 :=
  ((1 + b) / 2) • LinearMap.id +
    ((1 - b) / 2) • (pathConj pauliX).comp
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℂ ℂ).toLinearMap

private def phaseMap (a : ℝ) : QMap 2 :=
  ((1 + a) / 2) • LinearMap.id + ((1 - a) / 2) • pathConj pauliZ

private theorem scaleMap_eq_phase_population (a b : ℝ) :
    scaleMap a b = (phaseMap a).comp (populationMap b) := by
  ext X i j
  fin_cases i <;> fin_cases j <;>
    simp only [LinearMap.comp_apply, scaleMap_apply, phaseMap, populationMap,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, pathConj_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply] <;>
    norm_num [pauliX, pauliZ, Matrix.transpose_apply, Complex.real_smul] <;> ring

private theorem positive_scaleMap {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : positiveTracePreserving 2 (scaleMap a b) := by
  refine ⟨trace_scaleMap a b, fun X hX => ?_⟩
  rw [scaleMap_eq_phase_population]
  have hPop : (populationMap b X).PosSemidef := by
    exact (hX.smul (by linarith : 0 ≤ (1 + b) / 2)).add
      ((hX.transpose.mul_mul_conjTranspose_same pauliX).smul (by linarith : 0 ≤ (1 - b) / 2))
  exact (hPop.smul (by linarith : 0 ≤ (1 + a) / 2)).add
    ((hPop.mul_mul_conjTranspose_same pauliZ).smul (by linarith : 0 ≤ (1 - a) / 2))

def trajectory (t : ℝ) : QMap 2 := scaleMap (1 - t / 5) (1 - 2 * t / 5)

private theorem trajectory_eq_mixture (t : ℝ) :
    trajectory t =
      (1 - t / 5) • LinearMap.id + (t / 10) • pathConj pauliX + (t / 10) • pathConj pauliY := by
  ext X i j
  fin_cases i <;> fin_cases j <;>
    simp only [trajectory, scaleMap_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, pathConj_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply] <;>
    norm_num [pauliX, pauliY, Complex.star_def, Complex.real_smul] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

theorem trajectory_channel {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    isChannel 2 (trajectory t) := by
  refine ⟨trace_scaleMap _ _, fun k X _ hX => ?_⟩
  rw [trajectory_eq_mixture, amplify_add, amplify_add,
    amplify_smul, amplify_smul, amplify_smul, amplify_id]
  have hw : 0 ≤ (1 - t / 5) := by linarith
  have ht10 : 0 ≤ t / 10 := by positivity
  exact ((hX.smul hw).add ((posSemidef_amplify_pathConj pauliX hX).smul ht10)).add
    ((posSemidef_amplify_pathConj pauliY hX).smul ht10)

private def scaleEquiv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    QMat 2 ≃ₗ[ℂ] QMat 2 :=
  LinearEquiv.ofLinearMap (scaleMap a b) (scaleMap a⁻¹ b⁻¹)
    (by rw [scaleMap_comp, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb, scaleMap_one])
    (by rw [scaleMap_comp, inv_mul_cancel₀ ha, inv_mul_cancel₀ hb, scaleMap_one])

private theorem continuous_trajectory : Continuous fun t => transferMatrix 2 (trajectory t) := by
  apply continuous_matrix
  rintro ⟨i, j⟩ ⟨k, l⟩
  by_cases h : i = j <;> simp only [transferMatrix, Matrix.of_apply, trajectory, scaleMap_apply, h,
    ite_true, ite_false] <;> fun_prop

theorem trajectory_positiveDivisibleOn : positiveDivisibleOn 2 1 trajectory := by
  refine ⟨?_, fun _ => trajectory_channel, continuous_trajectory.continuousOn, ?_⟩
  · simpa [trajectory] using scaleMap_one
  · intro t s ht hts hs
    have ha : 0 < 1 - t / 5 := by linarith
    have hb : 0 < 1 - 2 * t / 5 := by linarith
    refine ⟨scaleEquiv _ _ ha.ne' hb.ne', rfl, ?_⟩
    change positiveTracePreserving 2
      ((scaleMap (1 - t / 5)⁻¹ (1 - 2 * t / 5)⁻¹).comp (scaleMap (1 - s / 5) (1 - 2 * s / 5)))
    rw [scaleMap_comp, inv_mul_eq_div, inv_mul_eq_div]
    apply positive_scaleMap
    · exact div_nonneg (by linarith) ha.le
    · apply (div_le_one ha).2
      linarith
    · exact div_nonneg (by linarith) hb.le
    · apply (div_le_one hb).2
      linarith

theorem trajectory_endpoint_mem : transferMatrix 2 (trajectory 1) ∈ endpointClosure 2 := by
  apply subset_closure
  exact ⟨1, zero_le_one, trajectory, trajectory_positiveDivisibleOn, rfl⟩

end

end Davalos
