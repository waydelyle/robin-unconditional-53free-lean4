import Robin.Kernel
open Real MeasureTheory Filter Topology Finset
noncomputable section
namespace Robin
set_option maxHeartbeats 1200000
def amp (v : ℝ) := 1/v+1/v^2
def ampD (v : ℝ) := -(1/v^2+2/v^3)
def wave (ρ : ℂ) (v : ℝ) := (Complex.exp ((ρ-1)*v) / ρ).re
def anti (ρ : ℂ) (v : ℝ) := (Complex.exp ((ρ-1)*v) / (ρ*(ρ-1))).re
def transform (ρ : ℂ) (u : ℝ) := ∫ v in Set.Ioi u, amp v * wave ρ v

theorem wave_deriv {ρ : ℂ} (hr : ρ.re < 1) (v : ℝ) :
    HasDerivAt (anti ρ) (wave ρ v) v := by
  have hn : ρ-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hr)
  have h := ((((hasDerivAt_id' (v:ℂ)).const_mul (ρ-1)).cexp).div_const (ρ*(ρ-1))).real_of_complex
  convert h using 1
  all_goals try rfl
  unfold wave
  congr 1
  rw [mul_one, mul_div_mul_right _ _ hn]

theorem amp_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt amp (ampD v) v := by
  convert ((hasDerivAt_const v (1:ℝ)).div (hasDerivAt_id' v) hv.ne').add
    ((hasDerivAt_const v (1:ℝ)).div ((hasDerivAt_id' v).pow 2) (show v^2 ≠ 0 by positivity)) using 1
  all_goals try rfl
  unfold ampD
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem transform_bound {ρ : ℂ} {u : ℝ} (hr : ρ.re < 1) (hu : 0 < u) :
    transform ρ u ≤ 2*amp u*(exp ((ρ.re-1)*u)/(‖ρ‖*‖ρ-1‖)) := by
  let A := exp ((ρ.re-1)*u)/(‖ρ‖*‖ρ-1‖)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (v : ℝ) (hv : u ≤ v) : |anti ρ v| ≤ A := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div,norm_mul,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,
      Complex.ofReal_im,mul_zero,sub_zero]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hv (by linarith))) (by positivity)
  unfold transform
  by_cases h : IntegrableOn (fun v => amp v * wave ρ v) (Set.Ioi u)
  · refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi u h tendsto_id) ?_
    filter_upwards [eventually_ge_atTop u] with b hb
    simp only [id_eq]
    have ha : ∀ v ∈ Set.uIcc u b, 0 < v := by
      rw [Set.uIcc_of_le hb]; exact fun _ hv => hu.trans_le hv.1
    have hd (v : ℝ) (hv : v ∈ Set.uIcc u b) := amp_deriv (ha v hv)
    have hi : IntervalIntegrable ampD volume u b := by
      apply ContinuousOn.intervalIntegrable
      unfold ampD; fun_prop (disch := intro v hv; exact pow_ne_zero _ (ha v hv).ne')
    have hj : IntervalIntegrable (wave ρ) volume u b := by
      apply Continuous.intervalIntegrable
      unfold wave; fun_prop
    have hk : ContinuousOn (anti ρ) (Set.uIcc u b) :=
      fun x _ => (wave_deriv hr x).continuousAt.continuousWithinAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hd (fun v _ => wave_deriv hr v) hi hj]
    have hi' := intervalIntegral.integral_mono_on hb (hi.mul_const A) (hi.mul_continuousOn hk)
      (fun v hv => mul_le_mul_of_nonpos_left (abs_le.mp (hB v hv.1)).2
        (show ampD v ≤ 0 by have := hu.trans_le hv.1; unfold ampD; exact neg_nonpos.mpr (by positivity)))
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hi'
    have hau : 0 ≤ amp u := by unfold amp; positivity
    have hab : 0 ≤ amp b := by have := hu.trans_le hb; unfold amp; positivity
    change _ ≤ 2*amp u*A
    nlinarith only [hi',mul_le_mul_of_nonneg_left (abs_le.mp (hB b hb)).2 hab,
      mul_le_mul_of_nonneg_left (abs_le.mp (hB u le_rfl)).1 hau]
  · rw [integral_undef h]
    unfold amp; positivity
end Robin
