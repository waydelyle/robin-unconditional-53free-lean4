import Robin.Bridge
open Real
noncomputable section
namespace Robin
set_option maxHeartbeats 1200000
theorem mesh_small {s u b c z : ℝ} (hs : 0 < s) (hu : 31 ≤ u) (hl : log s = u/2)
    (hb : 0 < b) (hc : 0 ≤ c) (hc' : c ≤ 2) (hz : log b ≤ z)
    (hm : c*(z+31/2) ≤ 31) : c*log (b*s) ≤ u := by
  rw [log_mul hb.ne' hs.ne',hl]
  nlinarith [mul_le_mul_of_nonneg_left hz hc,mul_nonneg (sub_nonneg.mpr hc') (sub_nonneg.mpr hu)]

theorem log_b {b z : ℝ} (hb : 0 < b) (n : ℕ) (hn : 0 < n)
    (k : ℕ) (h : b^n ≤ (2.71828:ℝ)^k) (hk : (k:ℝ) ≤ n*z) : log b ≤ z := by
  have hh := log_le_log (pow_pos hb n) (h.trans (pow_le_pow_left₀ (by norm_num)
    (show (2.71828:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) k))
  rw [log_pow,log_pow,log_exp,mul_one] at hh
  exact le_of_mul_le_mul_left (hh.trans hk) (show (0:ℝ)<n by exact_mod_cast hn)

theorem mesh_sqrt {r s : ℝ} (hr : 1 ≤ r) (hs : 5470000 ≤ s) :
    1.95 < (1-0.999)*√(r*s) := by
  have h : 2000 ≤ √(r*s) := Real.le_sqrt (by norm_num) (by nlinarith) |>.mpr (by nlinarith)
  linarith

theorem six_bins {s u : ℝ} (hs : 5470000 ≤ s) (hs' : s ≤ 1400000000)
    (hu : 31 ≤ u) (hl : log s = u/2) :
    ∃ L, Mesh s u 0.999 1000 1.383 L ∧ 2.68 < L := by
  have sp : 0 < s := by linarith
  have h0 := Mesh.start (s:=s) (u:=u) (d:=0.999) 1.395 (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=0.34) (by norm_num) 50 (by norm_num) 17 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith) (by linarith) (mesh_sqrt (by norm_num) hs)
  have h1 := h0.step 2 1.913 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=0.7) (by norm_num) 10 (by norm_num) 7 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  have h2 := h1.step 3 1.867 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=1.1) (by norm_num) 10 (by norm_num) 11 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  have h3 := h2.step 5 1.811 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=1.61) (by norm_num) 100 (by norm_num) 161 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  have h4 := h3.step 10 1.740 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=2.31) (by norm_num) 100 (by norm_num) 231 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  have h5 := h4.step 25 1.655 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=3.22) (by norm_num) 50 (by norm_num) 161 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  have h6 := h5.step 1000 1.383 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (mesh_small sp hu hl (by norm_num) (by norm_num) (by norm_num)
      (log_b (z:=6.91) (by norm_num) 11 (by norm_num) 76 (by norm_num) (by norm_num)) (by norm_num))
    (by linarith only [hs]) (by linarith only [hs']) (mesh_sqrt (by norm_num) hs)
  exact ⟨_,h6,by norm_num⟩
end Robin
