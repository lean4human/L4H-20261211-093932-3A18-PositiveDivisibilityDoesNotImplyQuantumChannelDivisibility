import Mathlib

open scoped ComplexOrder

namespace Davalos

abbrev QMat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev QMap (d : ℕ) := QMat d →ₗ[ℂ] QMat d

def preservesTrace (d : ℕ) (Φ : QMap d) : Prop :=
  ∀ X : QMat d, Matrix.trace (Φ X) = Matrix.trace X

def amplify (d k : ℕ) (Φ : QMap d)
    (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ) :
    Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ :=
  Matrix.of (fun (row col : Fin k × Fin d) =>
    Φ (Matrix.of (fun (i j : Fin d) => X (row.1, i) (col.1, j))) row.2 col.2)

def isChannel (d : ℕ) (Φ : QMap d) : Prop :=
  preservesTrace d Φ ∧
    (∀ (k : ℕ) (X : Matrix (Fin k × Fin d) (Fin k × Fin d) ℂ),
      1 < k → X.PosSemidef → (amplify d k Φ X).PosSemidef)

def positiveTracePreserving (d : ℕ) (Φ : QMap d) : Prop :=
  preservesTrace d Φ ∧ (∀ X : QMat d, X.PosSemidef → (Φ X).PosSemidef)

def isUnitaryChannel (d : ℕ) (Φ : QMap d) : Prop :=
  ∃ U : QMat d, U * Matrix.conjTranspose U = 1 ∧ Matrix.conjTranspose U * U = 1 ∧
    ∀ X : QMat d, Φ X = U * X * Matrix.conjTranspose U

def isDivisible (d : ℕ) (Φ : QMap d) : Prop :=
  isUnitaryChannel d Φ ∨
    (∃ Φ₁ Φ₂ : QMap d, isChannel d Φ₁ ∧ isChannel d Φ₂ ∧
      ¬ isUnitaryChannel d Φ₁ ∧ ¬ isUnitaryChannel d Φ₂ ∧ Φ = Φ₁.comp Φ₂)

def transferMatrix (d : ℕ) (Φ : QMap d) :=
  Matrix.of (fun (output input : Fin d × Fin d) =>
    Φ (Matrix.single input.1 input.2 (1 : ℂ)) output.1 output.2)

def positiveDivisibleOn (d : ℕ) (T : ℝ) (trajectory : ℝ → QMap d) : Prop :=
  trajectory 0 = LinearMap.id ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ T → isChannel d (trajectory t)) ∧
    ContinuousOn (fun t => transferMatrix d (trajectory t)) (Set.Icc 0 T) ∧
    (∀ t s : ℝ, 0 ≤ t → t < s → s ≤ T →
      ∃ F : QMat d ≃ₗ[ℂ] QMat d, F.toLinearMap = trajectory t ∧
        positiveTracePreserving d (F.symm.toLinearMap.comp (trajectory s)))

def endpointClosure (d : ℕ) : Set (Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  closure {A | ∃ T : ℝ, 0 ≤ T ∧ ∃ trajectory : ℝ → QMap d,
    positiveDivisibleOn d T trajectory ∧ A = transferMatrix d (trajectory T)}

end Davalos
