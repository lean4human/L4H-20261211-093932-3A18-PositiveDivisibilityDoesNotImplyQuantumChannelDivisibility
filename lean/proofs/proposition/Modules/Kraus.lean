import Definitions

open Matrix
open scoped BigOperators ComplexOrder

namespace Davalos

/-- Choi coordinates use the input index first, as in the frozen amplification. -/
def choi {d : ℕ} (Φ : QMap d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single p.1 q.1 1) p.2 q.2

private def entangledVector (d : ℕ) (p : Fin d × Fin d) : ℂ :=
  if p.1 = p.2 then 1 else 0

theorem choi_posSemidef_of_isChannel {d : ℕ} (hd : 1 < d) {Φ : QMap d}
    (hΦ : isChannel d Φ) : (choi Φ).PosSemidef := by
  let Ω := entangledVector d
  let X := Matrix.vecMulVec Ω (star Ω)
  have hX : X.PosSemidef := Matrix.posSemidef_vecMulVec_self_star Ω
  have hA := hΦ.2 d X hd hX
  have hEq : amplify d d Φ X = choi Φ := by
    ext p q
    change Φ (Matrix.of fun i j => X (p.1, i) (q.1, j)) p.2 q.2 =
      Φ (Matrix.single p.1 q.1 1) p.2 q.2
    have hBlock : (Matrix.of fun i j => X (p.1, i) (q.1, j)) =
        Matrix.single p.1 q.1 (1 : ℂ) := by
      ext i j
      by_cases hi : i = p.1 <;> by_cases hj : j = q.1 <;>
        simp [X, Ω, entangledVector, Matrix.vecMulVec, Matrix.single, hi, hj,
          show p.1 = i ↔ i = p.1 from eq_comm, show q.1 = j ↔ j = q.1 from eq_comm]
    rw [hBlock]
  rwa [hEq] at hA

/-- The linear map of a finite family of Kraus operators. -/
def krausMap {d : ℕ} {ι : Type*} [Fintype ι] (K : ι → QMat d) : QMap d :=
  ∑ i, (LinearMap.mulRight ℂ (K i)ᴴ).comp (LinearMap.mulLeft ℂ (K i))

theorem krausMap_apply {d : ℕ} {ι : Type*} [Fintype ι] (K : ι → QMat d) (X : QMat d) :
    krausMap K X = ∑ i, K i * X * (K i)ᴴ := by
  simp [krausMap, LinearMap.sum_apply]

private theorem kraus_single_apply {d : ℕ} (K : QMat d) (a b i j : Fin d) :
    (K * Matrix.single i j 1 * Kᴴ : QMat d) a b = K a i * star (K b j) := by
  have h (t : Fin d) :
      (K * Matrix.single i j 1 : QMat d) a t = if t = j then K a i else 0 := by
    by_cases ht : t = j
    · subst t
      simp
    · simp [ht]
  rw [Matrix.mul_apply]
  simp [h, ite_mul]

/-- The Choi matrix is the Gram sum of the coordinate vectors of the Kraus operators. -/
theorem choi_krausMap {d : ℕ} {ι : Type*} [Fintype ι] (K : ι → QMat d) :
    choi (krausMap K) = ∑ l, Matrix.vecMulVec
      (fun p : Fin d × Fin d => K l p.2 p.1) (star (fun p : Fin d × Fin d => K l p.2 p.1)) := by
  ext p q
  change krausMap K (Matrix.single p.1 q.1 1) p.2 q.2 = _
  rw [krausMap_apply]
  simp [Matrix.sum_apply, Matrix.vecMulVec, kraus_single_apply]

theorem choi_injective {d : ℕ} : Function.Injective (choi (d := d)) := by
  intro Φ Ψ h
  apply Matrix.ext_linearMap
  intro i j
  apply LinearMap.ext
  intro z
  change Φ (Matrix.single i j z) = Ψ (Matrix.single i j z)
  have hb : Φ (Matrix.single i j 1) = Ψ (Matrix.single i j 1) := by
    ext a b
    exact congrArg (fun M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ =>
      M (i, a) (j, b)) h
  rw [show Matrix.single i j z = z • (Matrix.single i j 1 : QMat d) by
    simp [Matrix.smul_single], map_smul, map_smul, hb]

/-- The complete-positivity half of the finite Kraus representation. -/
theorem exists_kraus_of_choi_posSemidef {d : ℕ} {Φ : QMap d}
    (hΦ : (choi Φ).PosSemidef) : ∃ (m : ℕ) (K : Fin m → QMat d), Φ = krausMap K := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hΦ
  let K (i : Fin m) : QMat d := Matrix.of fun a j => v i (j, a)
  refine ⟨m, K, choi_injective ?_⟩
  rw [choi_krausMap, hv]
  rfl

theorem preservesTrace_krausMap_iff {d : ℕ} {ι : Type*} [Fintype ι] (K : ι → QMat d) :
    preservesTrace d (krausMap K) ↔ (∑ i, (K i)ᴴ * K i) = 1 := by
  rw [Matrix.ext_iff_trace_mul_right]
  have h (X : QMat d) : ((∑ i, (K i)ᴴ * K i) * X).trace = (krausMap K X).trace := by
    rw [krausMap_apply, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [h, one_mul, preservesTrace]

theorem exists_kraus_of_isChannel {d : ℕ} (hd : 1 < d) {Φ : QMap d} (hΦ : isChannel d Φ) :
    ∃ (m : ℕ) (K : Fin m → QMat d), Φ = krausMap K ∧ (∑ i, (K i)ᴴ * K i) = 1 := by
  obtain ⟨m, K, hK⟩ := exists_kraus_of_choi_posSemidef (choi_posSemidef_of_isChannel hd hΦ)
  exact ⟨m, K, hK, (preservesTrace_krausMap_iff K).mp (hK ▸ hΦ.1)⟩

theorem krausMap_comp {d : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : ι → QMat d) (B : κ → QMat d) :
    (krausMap A).comp (krausMap B) = krausMap (fun p : ι × κ => A p.1 * B p.2) := by
  ext X : 1
  rw [LinearMap.comp_apply, krausMap_apply, krausMap_apply, krausMap_apply,
    Fintype.sum_prod_type]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Davalos
