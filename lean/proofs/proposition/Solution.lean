import Target
import Gauge
import SingularSpan
import OneKraus
import Endpoint

open Matrix Davalos

private theorem endpoint_nonunitary : ¬ isUnitaryChannel 2 (trajectory 1) := by
  rintro ⟨U, _, _, hU⟩
  let F : Fin 1 → QMat 2 := fun _ => U
  have hF : krausMap F = trajectory 1 := by
    ext X : 1
    rw [hU X, krausMap_apply]
    simp [F]
  apply endpoint_kraus_not_two_span F hF U 0
  exact fun _ => ⟨1, 0, by simp [F]⟩

private theorem endpoint_indivisible : ¬ isDivisible 2 (trajectory 1) := by
  classical
  rintro (hunit | ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, nΦ₁, nΦ₂, hsplit⟩)
  · exact endpoint_nonunitary hunit
  obtain ⟨m, K, hK, tK⟩ := exists_kraus_of_isChannel (by decide) hΦ₁
  obtain ⟨n, L, hL, tL⟩ := exists_kraus_of_isChannel (by decide) hΦ₂
  have hComp : trajectory 1 = (krausMap K).comp (krausMap L) := by
    rw [hsplit, hK, hL]
  have compInj : Function.Injective ((krausMap K) ∘ (krausMap L)) := by
    rw [← LinearMap.coe_comp, ← hComp]
    exact trajectory_endpoint_injective
  have injL : Function.Injective (krausMap L) := compInj.of_comp
  have injK : Function.Injective (krausMap K) :=
    compInj.of_comp_right (LinearMap.injective_iff_surjective.mp injL)
  obtain ⟨A, mA, dA⟩ := exists_det_ne_zero_mem_kraus_span_of_injective K injK
  obtain ⟨B, mB, dB⟩ := exists_det_ne_zero_mem_kraus_span_of_injective L injL
  have hnK : ¬ ∀ i, ∃ a : ℂ, K i = a • A := by
    intro h
    choose c hc using h
    rw [hK] at nΦ₁
    exact nΦ₁ (isUnitaryChannel_krausMap_of_proportional K A c hc tK)
  have hnL : ¬ ∀ j, ∃ b : ℂ, L j = b • B := by
    intro h
    choose c hc using h
    rw [hL] at nΦ₂
    exact nΦ₂ (isUnitaryChannel_krausMap_of_proportional L B c hc tL)
  let Z : QMat 2 := !![1,0;0,-1]
  have ndZ : det Z ≠ 0 := by norm_num [Z, Matrix.det_fin_two]
  have eqK : krausMap (fun p : Fin m × Fin n => K p.1 * L p.2) = trajectory 1 :=
    (krausMap_comp K L).symm.trans hComp.symm
  have htest (i : Fin m) (j : Fin n) : trace (Z * (K i * L j)) = 0 :=
    endpoint_kraus_trace_Z _ eqK (i,j)
  obtain ⟨C, D, hCD⟩ := span_two_of_trace_annihilator Z K L A B ndZ dA dB mA mB htest hnK hnL
  exact endpoint_kraus_not_two_span _ eqK C D (fun p => hCD p.1 p.2)

theorem wishpool_solution : wishpool_target_prop := by
  intro h
  change ∀ d : ℕ, 0 < d → ∀ Φ : QMap d, isChannel d Φ →
    transferMatrix d Φ ∈ endpointClosure d → isDivisible d Φ at h
  exact endpoint_indivisible
    (h 2 (by decide) (trajectory 1) (trajectory_channel zero_le_one le_rfl) trajectory_endpoint_mem)
