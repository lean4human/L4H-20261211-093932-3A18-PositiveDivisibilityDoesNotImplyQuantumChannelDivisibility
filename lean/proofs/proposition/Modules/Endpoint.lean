import Kraus
import Path

open Matrix
open scoped BigOperators ComplexOrder

namespace Davalos

theorem trajectory_endpoint_injective : Function.Injective (trajectory 1) := by
  intro X Y h
  have h00 := congrArg (fun M : QMat 2 => M 0 0) h
  have h11 := congrArg (fun M : QMat 2 => M 1 1) h
  have h01 := congrArg (fun M : QMat 2 => M 0 1) h
  have h10 := congrArg (fun M : QMat 2 => M 1 0) h
  norm_num [trajectory, scaleMap_apply] at h00 h11 h01 h10
  ext i j
  fin_cases i <;> fin_cases j
  · change X 0 0 = Y 0 0
    linear_combination (4 / 3 : ℂ) * h00 - (1 / 3 : ℂ) * h11
  · exact h01
  · exact h10
  · change X 1 1 = Y 1 1
    linear_combination (4 / 3 : ℂ) * h11 - (1 / 3 : ℂ) * h00

theorem choi_trajectory_one_apply (p q : Fin 2 × Fin 2) :
    choi (trajectory 1) p q =
      if p.1 = p.2 ∧ q.1 = q.2 then (4 / 5 : ℂ) else if p = q then 1 / 5 else 0 := by
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  fin_cases i <;> fin_cases a <;> fin_cases j <;> fin_cases b <;>
    norm_num [choi, trajectory, scaleMap_apply, Matrix.single, Prod.ext_iff]

private theorem endpoint_kraus_entry_sum {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (hK : krausMap K = trajectory 1) (p q : Fin 2 × Fin 2) :
    (∑ k, K k p.2 p.1 * star (K k q.2 q.1)) = choi (trajectory 1) p q := by
  rw [← hK, choi_krausMap]
  simp [Matrix.sum_apply, Matrix.vecMulVec]

theorem endpoint_kraus_diagonal_eq {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (hK : krausMap K = trajectory 1) (k : ι) :
    K k 0 0 = K k 1 1 := by
  let f (k : ι) := K k 0 0 - K k 1 1
  have hn : ∑ k, Complex.normSq (f k) = 0 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, ← Complex.mul_conj, Complex.ofReal_zero]
    change (∑ k, f k * star (f k)) = 0
    calc
      _ = (∑ k, K k 0 0 * star (K k 0 0)) - (∑ k, K k 0 0 * star (K k 1 1)) -
          (∑ k, K k 1 1 * star (K k 0 0)) + (∑ k, K k 1 1 * star (K k 1 1)) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        simp only [f, star_sub]
        ring
      _ = 0 := by
        rw [endpoint_kraus_entry_sum K hK (0, 0) (0, 0),
          endpoint_kraus_entry_sum K hK (0, 0) (1, 1),
          endpoint_kraus_entry_sum K hK (1, 1) (0, 0),
          endpoint_kraus_entry_sum K hK (1, 1) (1, 1)]
        norm_num [choi_trajectory_one_apply]
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _) |>.mp hn)
    k (Finset.mem_univ k)
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hk)

theorem endpoint_kraus_trace_Z {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (hK : krausMap K = trajectory 1) (k : ι) :
    ((!![1, 0; 0, -1] : QMat 2) * K k).trace = 0 := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [endpoint_kraus_diagonal_eq K hK k]

private def choiCompression : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (0, 1), (1, 0)]

private noncomputable def choiCompressionDiagonal : Fin 3 → ℂ := ![4 / 5, 1 / 5, 1 / 5]

theorem endpoint_choi_compression :
    (choi (trajectory 1)).submatrix choiCompression choiCompression =
      diagonal choiCompressionDiagonal := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.submatrix_apply, choiCompression, choiCompressionDiagonal,
      choi_trajectory_one_apply, diagonal_apply, Prod.ext_iff]

theorem endpoint_choi_compression_rank :
    ((choi (trajectory 1)).submatrix choiCompression choiCompression).rank = 3 := by
  rw [endpoint_choi_compression, Matrix.rank_diagonal]
  have hn (i : Fin 3) : choiCompressionDiagonal i ≠ 0 := by
    fin_cases i <;> norm_num [choiCompressionDiagonal]
  simp [hn]

theorem endpoint_kraus_not_two_span {ι : Type*} [Fintype ι]
    (K : ι → QMat 2) (hK : krausMap K = trajectory 1) (A B : QMat 2) :
    ¬ ∀ k, ∃ a b : ℂ, K k = a • A + b • B := by
  classical
  intro hSpan
  choose a b h using hSpan
  let G : Matrix (Fin 3) ι ℂ :=
    fun i k => K k (choiCompression i).2 (choiCompression i).1
  let D : Matrix (Fin 3) (Fin 2) ℂ :=
    fun i j => (![A (choiCompression i).2 (choiCompression i).1,
      B (choiCompression i).2 (choiCompression i).1] : Fin 2 → ℂ) j
  let C : Matrix (Fin 2) ι ℂ := fun j k => (![a k, b k] : Fin 2 → ℂ) j
  have hFactor : G = D * C := by
    ext i k
    have hc := congrArg (fun M : QMat 2 => M (choiCompression i).2 (choiCompression i).1) (h k)
    rw [Matrix.mul_apply]
    simpa [G, D, C, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, mul_comm]
      using hc
  have hGram : (choi (trajectory 1)).submatrix choiCompression choiCompression = G * Gᴴ := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    change choi (trajectory 1) (choiCompression i) (choiCompression j) =
      ∑ k, G i k * star (G j k)
    simpa [G] using
      (endpoint_kraus_entry_sum K hK (choiCompression i) (choiCompression j)).symm
  have hle : (G * Gᴴ).rank ≤ 2 := by
    calc
      _ ≤ G.rank := Matrix.rank_mul_le_left _ _
      _ = (D * C).rank := congrArg Matrix.rank hFactor
      _ ≤ D.rank := Matrix.rank_mul_le_left _ _
      _ ≤ 2 := Matrix.rank_le_width D
  rw [← hGram, endpoint_choi_compression_rank] at hle
  omega

end Davalos
