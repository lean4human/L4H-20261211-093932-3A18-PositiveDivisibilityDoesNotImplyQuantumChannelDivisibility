import TracelessProducts

open Matrix

namespace Davalos

noncomputable def tracelessPart (X : QMat 2) : QMat 2 :=
  X - (trace X / 2) • (1 : QMat 2)

theorem trace_tracelessPart (X : QMat 2) : trace (tracelessPart X) = 0 := by
  norm_num [tracelessPart, trace_sub, trace_smul, smul_eq_mul]

theorem eq_tracelessPart_add (X : QMat 2) :
    X = (trace X / 2) • (1 : QMat 2) + tracelessPart X := by
  unfold tracelessPart
  abel

theorem trace_mul_tracelessPart {N X : QMat 2}
    (hn : trace N = 0) (hx : trace (N * X) = 0) : trace (N * tracelessPart X) = 0 := by
  simp [tracelessPart, Matrix.mul_sub, trace_sub, trace_smul, hx, hn]

theorem trace_mul_tracelessPart_pair {N X Y : QMat 2}
    (hn : trace N = 0) (hx : trace (N * X) = 0)
    (hy : trace (N * Y) = 0) (hxy : trace (N * X * Y) = 0) :
    trace (N * tracelessPart X * tracelessPart Y) = 0 := by
  simp [tracelessPart, Matrix.mul_sub, Matrix.sub_mul,
    trace_sub, trace_smul, hxy, hx, hy, hn]

theorem traceless_square_scalar {P : QMat 2} (hP : trace P = 0) :
    P * P = (- det P) • (1 : QMat 2) := by
  have hp := trace_zero_diag hP
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul, det_fin_two, hp] <;> ring

theorem two_term_product {P : QMat 2} (hP : trace P = 0)
    (a b c d : ℂ) :
    (a • (1 : QMat 2) + b • P) * (c • (1 : QMat 2) + d • P) =
      (a*c-b*d*det P) • (1 : QMat 2) + (a*d+b*c) • P := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, Matrix.one_mul, Matrix.mul_one, traceless_square_scalar hP]
  module

theorem scalar_and_traceless_products {α β : Type*} (N : QMat 2)
    (X : α → QMat 2) (Y : β → QMat 2)
    (hNt : trace N = 0) (hN : det N ≠ 0)
    (hNX : ∀ i, trace (N * X i) = 0) (hNY : ∀ j, trace (N * Y j) = 0)
    (hprod : ∀ i j, trace (N * X i * Y j) = 0)
    (hX : ∃ i, tracelessPart (X i) ≠ 0)
    (hY : ∃ j, tracelessPart (Y j) ≠ 0) :
    ∃ P : QMat 2, ∀ i j, ∃ a b : ℂ, X i * Y j = a • (1 : QMat 2) + b • P := by
  obtain ⟨i0, hi0⟩ := hX
  obtain ⟨j0, hj0⟩ := hY
  let P := tracelessPart (X i0)
  let x i := tracelessPart (X i)
  let y j := tracelessPart (Y j)
  have hcent (i : α) (j : β) : trace (N * x i * y j) = 0 :=
    trace_mul_tracelessPart_pair hNt (hNX i) (hNY j) (hprod i j)
  have ys (j : β) : ∃ c : ℂ, y j = c • P :=
    traceless_proportional hNt (trace_tracelessPart (X i0)) (trace_tracelessPart (Y j))
      hN hi0 (trace_mul_tracelessPart hNt (hNX i0))
      (trace_mul_tracelessPart hNt (hNY j)) (hcent i0 j)
  obtain ⟨c0, hc0⟩ := ys j0
  have xs (i : α) : ∃ b : ℂ, x i = b • P := by
    by_cases hi : x i = 0
    · exact ⟨0, by simp [hi]⟩
    obtain ⟨c1, hc1⟩ := traceless_proportional hNt (trace_tracelessPart (X i))
      (trace_tracelessPart (Y j0)) hN hi (trace_mul_tracelessPart hNt (hNX i))
      (trace_mul_tracelessPart hNt (hNY j0)) (hcent i j0)
    have nz : c1 ≠ 0 := by
      intro hz
      exact hj0 (by simpa [hz] using hc1)
    refine ⟨c1⁻¹ * c0, ?_⟩
    have he := congrArg (fun W : QMat 2 => c1⁻¹ • W) (hc1.symm.trans hc0)
    simpa [smul_smul, nz] using he
  refine ⟨P, fun i j => ?_⟩
  obtain ⟨b, hb⟩ := xs i
  obtain ⟨d, hd⟩ := ys j
  let a := trace (X i) / 2
  let c := trace (Y j) / 2
  refine ⟨a*c-b*d*det P, a*d+b*c, ?_⟩
  have hXi : X i = a • (1 : QMat 2) + b • P :=
    (eq_tracelessPart_add (X i)).trans (congrArg (fun W : QMat 2 => a • (1 : QMat 2) + W) hb)
  have hYj : Y j = c • (1 : QMat 2) + d • P :=
    (eq_tracelessPart_add (Y j)).trans (congrArg (fun W : QMat 2 => c • (1 : QMat 2) + W) hd)
  exact (congrArg₂ (· * ·) hXi hYj).trans (two_term_product (trace_tracelessPart (X i0)) a b c d)

end Davalos
