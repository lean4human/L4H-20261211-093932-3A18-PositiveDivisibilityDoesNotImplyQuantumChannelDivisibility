import Mathlib

open scoped ComplexOrder in
def wishpool_target_prop : Prop :=
  ¬ (∀ d : ℕ, 0 < d →
    let M := Matrix (Fin d) (Fin d) ℂ
    let ChannelMap := M →ₗ[ℂ] M
    let preservesTrace := fun (Φ : ChannelMap) =>
      ∀ X : M, Matrix.trace (Φ X) = Matrix.trace X
    let amplify := fun (k : ℕ) (Φ : ChannelMap)
        (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) =>
      Matrix.of (fun (row col : Fin k × Fin d) =>
        Φ (Matrix.of (fun (i j : Fin d) => X (row.1, i) (col.1, j))) row.2 col.2)
    let isChannel := fun (Φ : ChannelMap) =>
      preservesTrace Φ ∧
        (∀ (k : ℕ) (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ),
          1 < k → X.PosSemidef → (amplify k Φ X).PosSemidef)
    let positiveTracePreserving := fun (Φ : ChannelMap) =>
      preservesTrace Φ ∧ (∀ X : M, X.PosSemidef → (Φ X).PosSemidef)
    let isUnitaryChannel := fun (Φ : ChannelMap) =>
      ∃ U : M, U * Matrix.conjTranspose U = 1 ∧ Matrix.conjTranspose U * U = 1 ∧
        ∀ X : M, Φ X = U * X * Matrix.conjTranspose U
    let isDivisible := fun (Φ : ChannelMap) =>
      isUnitaryChannel Φ ∨
        (∃ Φ₁ Φ₂ : ChannelMap, isChannel Φ₁ ∧ isChannel Φ₂ ∧
          ¬ isUnitaryChannel Φ₁ ∧ ¬ isUnitaryChannel Φ₂ ∧ Φ = Φ₁.comp Φ₂)
    let transferMatrix := fun (Φ : ChannelMap) =>
      Matrix.of (fun (output input : Fin d × Fin d) =>
        Φ (Matrix.single input.1 input.2 (1 : ℂ)) output.1 output.2)
    let positiveDivisibleOn := fun (T : ℝ) (trajectory : ℝ → ChannelMap) =>
      trajectory 0 = LinearMap.id ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ T → isChannel (trajectory t)) ∧
        ContinuousOn (fun t => transferMatrix (trajectory t)) (Set.Icc 0 T) ∧
        (∀ t s : ℝ, 0 ≤ t → t < s → s ≤ T →
          ∃ F : M ≃ₗ[ℂ] M, F.toLinearMap = trajectory t ∧
            positiveTracePreserving (F.symm.toLinearMap.comp (trajectory s)))
    let endpointClosure := closure {A |
      ∃ T : ℝ, 0 ≤ T ∧ ∃ trajectory : ℝ → ChannelMap,
        positiveDivisibleOn T trajectory ∧ A = transferMatrix (trajectory T)}
    ∀ Φ : ChannelMap, isChannel Φ → transferMatrix Φ ∈ endpointClosure → isDivisible Φ)
