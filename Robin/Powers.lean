import Robin.Kernel
open Real Chebyshev MeasureTheory Filter Topology
noncomputable section
namespace Robin
set_option maxHeartbeats 1200000
def RS12 := ∀ y : ℝ, 0 ≤ y → psi y ≤ 1.03883*y

theorem root6 {y : ℝ} (hy : 29996208012611 ≤ y) :
    y ^ (3:ℝ)⁻¹ ≤ √y / 200 * 1.2 := by
  have hp : 0 < y := by linarith
  have h6 : 167 ≤ y ^ (1/6:ℝ) := by
    apply le_of_pow_le_pow_left₀ (by decide : (6:ℕ) ≠ 0) (by positivity)
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
    linarith
  have he : √y = y ^ (3:ℝ)⁻¹ * y ^ (1/6:ℝ) := by
    rw [sqrt_eq_rpow,← rpow_add hp]; norm_num
  rw [he]
  have h0 := rpow_nonneg hp.le (3:ℝ)⁻¹
  linarith only [h0,mul_le_mul_of_nonneg_left h6 h0]

theorem power_point (h : RS12) {y : ℝ} (hy : 29996208012611 ≤ y) :
    psi y - theta y ≤ 1.07*√y := by
  have hp : 1 ≤ y := by linarith
  have hc := root6 hy
  have hf := rpow_le_rpow_of_exponent_le hp (show (5:ℝ)⁻¹ ≤ (3:ℝ)⁻¹ by norm_num)
  have hh : y ^ (2:ℝ)⁻¹ = √y := by rw [sqrt_eq_rpow,one_div]
  have hy0 : 0 ≤ y := by linarith
  linarith only [psi_sub_theta_le_psi_add_psi_add_psi y,hc,hf,hh,sqrt_nonneg y,
    h _ (rpow_nonneg hy0 (2:ℝ)⁻¹),h _ (rpow_nonneg hy0 (3:ℝ)⁻¹),h _ (rpow_nonneg hy0 (5:ℝ)⁻¹)]

def prim (y : ℝ) := -2.14/(√y*log y)
def primD (y : ℝ) := 1.07*(log y+2)/(y*√y*(log y)^2)

theorem prim_deriv {y : ℝ} (hy : 1 < y) : HasDerivAt prim (primD y) y := by
  have hp : 0 < y := by linarith
  have hl := log_pos hy
  convert (hasDerivAt_const y (-2.14:ℝ)).div
    ((Real.hasDerivAt_sqrt hp.ne').mul (Real.hasDerivAt_log hp.ne')) (show √y*log y ≠ 0 by positivity) using 1
  all_goals try rfl
  unfold primD
  simp only [Pi.mul_apply]
  field_simp
  nlinarith [congrArg (fun a => a*log y) (sq_sqrt hp.le),sq_sqrt hp.le]

theorem primePowers (h : RS12) {x : ℝ} (hx : 29996208012611 ≤ x) :
    IntegrableOn powers (Set.Ioi x) ∧ (∫ y in Set.Ioi x, powers y) ≤ 2.14/(√x*log x) := by
  have hd (y : ℝ) (hy : y ∈ Set.Ici x) : HasDerivAt prim (primD y) y :=
    prim_deriv (by have : x ≤ y := hy; linarith)
  have hn (y : ℝ) (hy : y ∈ Set.Ioi x) : 0 ≤ primD y := by
    have : x < y := hy
    have hp : 0 < y := by linarith
    have hl := log_pos (show 1 < y by linarith)
    unfold primD; positivity
  have ht : Tendsto prim atTop (𝓝 0) := by
    unfold prim
    simpa [div_eq_mul_inv] using
      (tendsto_sqrt_atTop.atTop_mul_atTop₀ tendsto_log_atTop).inv_tendsto_atTop.const_mul (-2.14:ℝ)
  have hm := integrableOn_Ioi_deriv_of_nonneg' hd hn ht
  have hi := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht
  have hb : ∀ᵐ y ∂volume.restrict (Set.Ioi x), 0 ≤ powers y ∧ powers y ≤ primD y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hxy : x < y := hy
    have hp : 0 < y := by linarith
    have hl := log_pos (show 1 < y by linarith)
    have hk : 0 ≤ kernel y := by unfold kernel; positivity
    refine ⟨mul_nonneg (sub_nonneg.mpr (theta_le_psi y)) hk, ?_⟩
    refine (mul_le_mul_of_nonneg_right (power_point h (hx.trans hxy.le)) hk).trans ?_
    unfold primD kernel
    field_simp
    nlinarith [sq_sqrt hp.le,congrArg (fun a => a * log y) (sq_sqrt hp.le)]
  have hi' : IntegrableOn powers (Set.Ioi x) := by
    refine hm.mono' ?_ ?_
    · have hmeas : Measurable powers := (psi_mono.measurable.sub theta_mono.measurable).mul
        (show Measurable kernel by unfold kernel; fun_prop)
      exact hmeas.aestronglyMeasurable
    · filter_upwards [hb] with y hy
      simpa [Real.norm_eq_abs,abs_of_nonneg hy.1] using hy.2
  refine ⟨hi',(integral_mono_ae hi' hm (hb.mono (fun _ k => k.2))).trans ?_⟩
  rw [hi,prim]; exact le_of_eq (by ring)
end Robin
