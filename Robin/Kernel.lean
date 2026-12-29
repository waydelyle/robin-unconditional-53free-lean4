import Robin.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Real MeasureTheory Filter Topology
noncomputable section
namespace Robin
set_option maxHeartbeats 1000000
theorem mellin_kernel {t : ℝ} (ht : 1 < t) :
    (∫ v : ℝ in Set.Ioi 1, v * t ^ (-v-1)) = kernel t := by
  have hp : 0 < t := by linarith
  have hu := log_pos ht
  let g := fun v : ℝ => -(v * exp (-log t*v) * log t + exp (-log t*v)) / (t*(log t)^2)
  have hd : ∀ v ∈ Set.Ici (1:ℝ), HasDerivAt g (v * t ^ (-v-1)) v := by
    intro v _
    have he := ((hasDerivAt_id' v).const_mul (-log t)).exp
    convert (((((hasDerivAt_id' v).mul he).mul_const (log t)).add he).neg.div_const (t*log t^2)) using 1
    rw [rpow_def_of_pos hp,show log t * (-v-1) = -log t*v + -log t by ring,
        exp_add,exp_neg (log t),exp_log hp]
    field_simp
    ring
  have htend (n : ℕ) : Tendsto (fun x : ℝ => x ^ (n : ℝ) * exp (-log t*x)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ hu
  have lim : Tendsto g atTop (𝓝 0) := by
    simpa [g] using (((((htend 1).mul_const (log t)).add (htend 0)).neg).div_const (t*log t^2))
  have hi := integrableOn_Ioi_deriv_of_nonneg' (g' := fun v : ℝ => v * t ^ (-v-1)) hd
    (fun v hv => mul_nonneg (by have : 1 < v := hv; linarith) (by positivity)) lim
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi lim]
  simp only [g,kernel,mul_one,one_mul,exp_neg,exp_log hp]
  field_simp
  ring

theorem log_span {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : a+b ≤ 2) :
    b-a ≤ log b - log a := by
  have hb := ha.trans_le hab
  have hp : 0 < b+a := by linarith
  have h := Real.sum_range_le_log_div
    (div_nonneg (sub_nonneg.mpr hab) hp.le) ((div_lt_one hp).mpr (by linarith)) 1
  rw [show (1+(b-a)/(b+a))/(1-(b-a)/(b+a)) = b/a by
        rw [div_eq_div_iff (by exact (sub_pos.mpr ((div_lt_one hp).mpr (by linarith))).ne' : 1-(b-a)/(b+a) ≠ 0) ha.ne']
        field_simp
        ring,
    log_div hb.ne' ha.ne'] at h
  norm_num at h
  have h' : b-a ≤ 2*((b-a)/(b+a)) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hab)]
  linarith

theorem boundary_le_h {u δ e : ℝ} (hu : 0 < u) (ha : |δ| ≤ e)
    (he : e < 1-exp (-u)) : boundary u (1+δ) ≤ boundary u (1-e) := by
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have h3 : exp (-u) < 1-e := by linarith
  have h4 := (exp_pos _).trans h3
  have h5 : 1-e ≤ 1+δ := by linarith
  have h6 := log_span h4 h5 (by linarith)
  have hlo : 0 < 1+log (1-e)/u := by
    have h := log_lt_log (exp_pos _) h3
    rw [log_exp] at h
    linarith [(lt_div_iff₀ hu).mpr (show -1*u < log (1-e) by linarith)]
  have hh := log_span hlo (add_le_add_right (div_le_div_of_nonneg_right
    (log_le_log h4 h5) hu.le) 1) (by
      have h : log (1-e) + log (1+δ) ≤ 0 := by
        linarith [log_le_sub_one_of_pos h4,log_le_sub_one_of_pos (h4.trans_le h5)]
      linarith [show log (1-e)/u + log (1+δ)/u ≤ 0 by
        rw [← add_div]; exact div_nonpos_of_nonpos_of_nonneg h hu.le])
  unfold boundary
  have h := div_le_div_of_nonneg_right h6 hu.le
  rw [sub_div,sub_div (log _)] at h
  rw [sub_div,sub_div (1-e)]
  linarith
end Robin
