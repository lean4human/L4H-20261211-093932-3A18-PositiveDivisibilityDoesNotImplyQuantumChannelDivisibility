import Definitions

open Matrix

namespace Davalos

private theorem coordinate_proportional (n b c x y z u v w : ℂ)
    (hn : n^2 + b*c ≠ 0) (hx : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hX : 2*n*x + c*y + b*z = 0) (hY : 2*n*u + c*v + b*w = 0)
    (hXY : n*(y*w-z*v) + b*(z*u-x*w) + c*(x*v-y*u) = 0) :
    ∃ a : ℂ, u = a*x ∧ v = a*y ∧ w = a*z := by
  let m0 := y*w-z*v
  let m1 := z*u-x*w
  let m2 := x*v-y*u
  change n*m0+b*m1+c*m2 = 0 at hXY
  have A : 2*n*m1 - c*m0 = 0 := by
    dsimp only [m0, m1]
    linear_combination z*hY - w*hX
  have B : 2*n*m2 - b*m0 = 0 := by
    dsimp only [m0, m2]
    linear_combination v*hX - y*hY
  have C : b*m1 - c*m2 = 0 := by
    dsimp only [m1, m2]
    linear_combination u*hX - x*hY
  have hprod : 2 * (n^2+b*c) ≠ 0 := mul_ne_zero (by norm_num) hn
  have h0 : m0 = 0 := (mul_eq_zero.mp (show (2*(n^2+b*c))*m0 = 0 by
    linear_combination (2*n)*hXY - b*A - c*B)).resolve_left hprod
  have h1 : m1 = 0 := (mul_eq_zero.mp (show (2*(n^2+b*c))*m1 = 0 by
    linear_combination c*hXY + n*A + c*C)).resolve_left hprod
  have h2 : m2 = 0 := (mul_eq_zero.mp (show (2*(n^2+b*c))*m2 = 0 by
    linear_combination b*hXY + n*B - b*C)).resolve_left hprod
  dsimp only [m0, m1, m2] at h0 h1 h2
  by_cases hx0 : x = 0
  · by_cases hy0 : y = 0
    · have hz : z ≠ 0 := (hx.resolve_left (not_not_intro hx0)).resolve_left (not_not_intro hy0)
      have hu : u = 0 := (mul_eq_zero.mp (by simpa [hx0] using h1)).resolve_left hz
      have hv : v = 0 := (mul_eq_zero.mp (by simpa [hy0] using h0)).resolve_left hz
      exact ⟨w/z, by simp [hx0, hu], by simp [hy0, hv], by field_simp⟩
    · have hu : u = 0 := (mul_eq_zero.mp (by simpa [hx0] using h2)).resolve_left hy0
      refine ⟨v/y, by simp [hx0, hu], by field_simp, ?_⟩
      field_simp [hy0]
      linear_combination h0
  · refine ⟨u/x, by field_simp, ?_, ?_⟩
    · field_simp [hx0]
      linear_combination h2
    · field_simp [hx0]
      linear_combination -h1

theorem trace_zero_diag {A : QMat 2} (h : trace A = 0) : A 1 1 = -A 0 0 := by
  simp only [trace, diag_apply, Fin.sum_univ_two] at h
  linear_combination h

theorem traceless_proportional {N X Y : QMat 2}
    (hNt : trace N = 0) (hXt : trace X = 0) (hYt : trace Y = 0)
    (hN : det N ≠ 0) (hX : X ≠ 0)
    (hNX : trace (N*X) = 0) (hNY : trace (N*Y) = 0) (hNXY : trace (N*X*Y) = 0) :
    ∃ a : ℂ, Y = a • X := by
  have n11 := trace_zero_diag hNt
  have x11 := trace_zero_diag hXt
  have y11 := trace_zero_diag hYt
  have hn : (N 0 0)^2 + N 0 1 * N 1 0 ≠ 0 := by
    intro h
    apply hN
    rw [det_fin_two, n11]
    linear_combination -h
  have hx : X 0 0 ≠ 0 ∨ X 0 1 ≠ 0 ∨ X 1 0 ≠ 0 := by
    by_contra! h
    apply hX
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2, x11]
  have H1 : 2*N 0 0*X 0 0 + N 1 0*X 0 1 + N 0 1*X 1 0 = 0 := by
    simp only [trace, diag_apply, mul_apply, Fin.sum_univ_two, n11, x11] at hNX
    linear_combination hNX
  have H2 : 2*N 0 0*Y 0 0 + N 1 0*Y 0 1 + N 0 1*Y 1 0 = 0 := by
    simp only [trace, diag_apply, mul_apply, Fin.sum_univ_two, n11, y11] at hNY
    linear_combination hNY
  have H3 : N 0 0*(X 0 1*Y 1 0-X 1 0*Y 0 1) +
      N 0 1*(X 1 0*Y 0 0-X 0 0*Y 1 0) + N 1 0*(X 0 0*Y 0 1-X 0 1*Y 0 0) = 0 := by
    simp only [trace, diag_apply, mul_apply, Fin.sum_univ_two, n11, x11, y11] at hNXY
    linear_combination hNXY
  obtain ⟨a, ha, hb, hc⟩ := coordinate_proportional _ _ _ _ _ _ _ _ _ hn hx H1 H2 H3
  refine ⟨a, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, smul_eq_mul, ha, hb, hc, x11, y11]

end Davalos
