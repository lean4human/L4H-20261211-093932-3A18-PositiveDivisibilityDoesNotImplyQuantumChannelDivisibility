import Kraus

open Matrix
open scoped BigOperators

namespace Davalos

private theorem scaled_adjoint_product {d : ℕ} (z : ℂ) (A : QMat d) :
    (z • A)ᴴ * (z • A) = (Complex.normSq z : ℂ) • (Aᴴ * A) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self]

private theorem scaled_conjugation {d : ℕ} (z : ℂ) (A X : QMat d) :
    (z • A) * X * (z • A)ᴴ = (Complex.normSq z : ℂ) • (A * X * Aᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.mul_conj]

/-- A trace-preserving finite Kraus family proportional to one matrix implements unitary conjugation. -/
theorem isUnitaryChannel_krausMap_of_proportional {d : ℕ} {ι : Type*} [Fintype ι]
    (K : ι → QMat d) (A : QMat d) (c : ι → ℂ) (hc : ∀ i, K i = c i • A)
    (hK : (∑ i, (K i)ᴴ * K i) = 1) : isUnitaryChannel d (krausMap K) := by
  let s : ℝ := ∑ i, Complex.normSq (c i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (c i)
  let z : ℂ := (Real.sqrt s : ℂ)
  have hz : Complex.normSq z = s := by
    exact (Complex.normSq_ofReal _).trans (Real.mul_self_sqrt hs)
  let U : QMat d := z • A
  have hU : Uᴴ * U = 1 := by
    dsimp only [U]
    rw [scaled_adjoint_product, hz, ← hK]
    dsimp only [s]
    rw [Complex.ofReal_sum, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [hc i, scaled_adjoint_product]
  refine ⟨U, mul_eq_one_comm.mp hU, hU, fun X => ?_⟩
  rw [krausMap_apply]
  dsimp only [U]
  rw [scaled_conjugation, hz]
  dsimp only [s]
  rw [Complex.ofReal_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [hc i, scaled_conjugation]

end Davalos
