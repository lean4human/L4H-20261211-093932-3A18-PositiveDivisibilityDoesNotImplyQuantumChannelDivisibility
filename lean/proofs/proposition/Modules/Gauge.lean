import ProductDimension

open Matrix

namespace Davalos

theorem pairing_on_spans {α β : Type*} (Z : QMat 2) (K : α → QMat 2) (L : β → QMat 2)
    (h : ∀ i j, trace (Z * (K i * L j)) = 0)
    {A B : QMat 2} (hA : A ∈ Submodule.span ℂ (Set.range K))
    (hB : B ∈ Submodule.span ℂ (Set.range L)) : trace (Z * (A * B)) = 0 := by
  refine Submodule.span_induction₂ (p := fun A B _ _ => trace (Z * (A * B)) = 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA hB
  · rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    exact h i j
  · simp
  · simp
  · intro X Y W _ _ _ hX hY
    simp [Matrix.add_mul, Matrix.mul_add, trace_add, hX, hY]
  · intro X Y W _ _ _ hY hW
    simp [Matrix.mul_add, trace_add, hY, hW]
  · intro c X Y _ _ hXY
    simp [trace_smul, hXY]
  · intro c X Y _ _ hXY
    simp [trace_smul, hXY]

theorem span_two_of_trace_annihilator {α β : Type*} (Z : QMat 2)
    (K : α → QMat 2) (L : β → QMat 2) (A B : QMat 2)
    (hZ : det Z ≠ 0) (hA : det A ≠ 0) (hB : det B ≠ 0)
    (hmA : A ∈ Submodule.span ℂ (Set.range K))
    (hmB : B ∈ Submodule.span ℂ (Set.range L))
    (htest : ∀ i j, trace (Z * (K i * L j)) = 0)
    (hnK : ¬ ∀ i, ∃ a : ℂ, K i = a • A)
    (hnL : ¬ ∀ j, ∃ b : ℂ, L j = b • B) :
    ∃ C D : QMat 2, ∀ i j, ∃ a b : ℂ, K i * L j = a • C + b • D := by
  let N := B * Z * A
  let X (i : α) := A⁻¹ * K i
  let Y (j : β) := L j * B⁻¹
  have ua : IsUnit (det A) := isUnit_iff_ne_zero.mpr hA
  have ub : IsUnit (det B) := isUnit_iff_ne_zero.mpr hB
  have hX (i : α) : A * X i = K i := mul_nonsing_inv_cancel_left A _ ua
  have hY (j : β) : Y j * B = L j := nonsing_inv_mul_cancel_right B _ ub
  have tests {U V : QMat 2} (hU : U ∈ Submodule.span ℂ (Set.range K))
      (hV : V ∈ Submodule.span ℂ (Set.range L)) : trace (Z * (U * V)) = 0 :=
    pairing_on_spans Z K L htest hU hV
  have detN : det N ≠ 0 := by
    simp [N, det_mul, hA, hB, hZ]
  have trN : trace N = 0 := by
    change trace ((B*Z)*A) = _
    rw [Matrix.mul_assoc, trace_mul_comm B, Matrix.mul_assoc]
    exact tests hmA hmB
  have hxN (i : α) : N * X i = B * Z * K i := by
    change (B*Z*A) * X i = _
    rw [Matrix.mul_assoc (B*Z), hX i]
  have hxt (i : α) : trace (N * X i) = 0 := by
    rw [hxN i, Matrix.mul_assoc, trace_mul_comm B, Matrix.mul_assoc]
    exact tests (Submodule.subset_span (Set.mem_range_self i)) hmB
  have trace_rotate (M : QMat 2) :
      trace (B * M * B⁻¹) = trace M := by
    rw [trace_mul_cycle B M B⁻¹, nonsing_inv_mul B ub, Matrix.one_mul]
  have hyt (j : β) : trace (N * Y j) = 0 := by
    calc
      _ = trace (B * (Z * (A * L j)) * B⁻¹) := by
        simp only [N, Y, Matrix.mul_assoc]
      _ = 0 := (trace_rotate _).trans
        (tests hmA (Submodule.subset_span (Set.mem_range_self j)))
  have hpt (i : α) (j : β) : trace (N * X i * Y j) = 0 := by
    rw [hxN i]
    calc
      _ = trace (B * (Z * (K i * L j)) * B⁻¹) := by
        simp only [Y, Matrix.mul_assoc]
      _ = 0 := (trace_rotate _).trans (htest i j)
  have nonX : ∃ i, tracelessPart (X i) ≠ 0 := by
    by_contra! h
    apply hnK
    intro i
    have scal := eq_tracelessPart_add (X i)
    rw [h i, add_zero] at scal
    refine ⟨trace (X i) / 2, ?_⟩
    calc
      K i = A * X i := (hX i).symm
      _ = _ := by conv_lhs => rw [scal, Matrix.mul_smul, Matrix.mul_one]
  have nonY : ∃ j, tracelessPart (Y j) ≠ 0 := by
    by_contra! h
    apply hnL
    intro j
    have scal := eq_tracelessPart_add (Y j)
    rw [h j, add_zero] at scal
    refine ⟨trace (Y j) / 2, ?_⟩
    calc
      L j = Y j * B := (hY j).symm
      _ = _ := by conv_lhs => rw [scal, Matrix.smul_mul, Matrix.one_mul]
  obtain ⟨P, hP⟩ := scalar_and_traceless_products N X Y trN detN hxt hyt hpt nonX nonY
  refine ⟨A*B, A*P*B, fun i j => ?_⟩
  obtain ⟨a, b, hp⟩ := hP i j
  refine ⟨a, b, ?_⟩
  calc
    K i * L j = A * (X i * Y j) * B := by
      rw [← Matrix.mul_assoc A, Matrix.mul_assoc (A * X i), hX, hY]
    _ = _ := by
      rw [hp]
      simp [Matrix.mul_add, Matrix.add_mul]

end Davalos
