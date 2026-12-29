import Robin.Oscillation
open Real MeasureTheory Filter Topology Finset
noncomputable section
namespace Robin
set_option maxHeartbeats 1600000
-- Both conjugate signs and all multiplicities are indexed. These are weakened
-- forms of the indicated published estimates, restricted to the range used.
def HSW (ρ : ℕ → ℂ) := ∀ V : ℝ, 3000000000000 ≤ V → ∀ S : Finset ℕ,
  (∀ i ∈ S, |(ρ i).im| ≤ V) → (S.card : ℝ) ≤ V*log V
def PlattTrudgian (ρ : ℕ → ℂ) := ∀ i, |(ρ i).im| ≤ 3000000000000 → (ρ i).re = 1/2
def Hadamard (ρ : ℕ → ℂ) := ∀ S : Finset ℕ, (∀ i ∈ S, (ρ i).re = 1/2) →
  ∑ i ∈ S, 1/(‖ρ i‖*‖ρ i-1‖) ≤ 0.05
-- Nicolas, JNT 17 (1983), (17)-(19), in v = log t coordinates.
def Nicolas (ρ : ℕ → ℂ) := ∀ x : ℝ, 29996208012611 ≤ x →
  IntegrableOn osc (Set.Ioi x) ∧ ∃ J : ℝ, J ≤ 2/(x*log x) ∧
    HasSum (fun i => transform (ρ i) (log x)) ((∫ t in Set.Ioi x, osc t)-J)

theorem dyadic {ρ : ℕ → ℂ} (count : HSW ρ) (n : ℕ) {V : ℝ}
    (hv : 3000000000000 ≤ V) (S : Finset ℕ)
    (hs : ∀ i ∈ S, V < |(ρ i).im| ∧ |(ρ i).im| ≤ 2^n*V) :
    ∑ i ∈ S, 1/(‖ρ i‖*‖ρ i-1‖) ≤ 4*(log V+2)/V := by
  induction n generalizing V S with
  | zero =>
    have he : S = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (hs i hi).1.not_ge (by simpa using (hs i hi).2)
    have hp : 0 < V := by linarith
    have hl := log_nonneg (show 1 ≤ V by linarith)
    rw [he,sum_empty]; positivity
  | succ n ih =>
    have hp : 0 < V := by linarith
    have h := ih (V:=2*V) (by linarith) (S.filter fun i => ¬ |(ρ i).im| ≤ 2*V) (by
      intro i hi
      obtain ⟨hi,hj⟩ := mem_filter.mp hi
      exact ⟨lt_of_not_ge hj,(hs i hi).2.trans_eq (by rw [pow_succ];ring)⟩)
    let L := S.filter fun i => |(ρ i).im| ≤ 2*V
    have hc := count (2*V) (by linarith) L (fun i hi => (mem_filter.mp hi).2)
    have hb : ∑ i ∈ L, 1/(‖ρ i‖*‖ρ i-1‖) ≤ 2*V*log (2*V)*(1/V^2) := by
      calc
        _ ≤ ∑ _i ∈ L, 1/V^2 := by
          apply sum_le_sum
          intro i hi
          have hm := (hs i (mem_filter.mp hi).1).1.le
          apply one_div_le_one_div_of_le (by positivity)
          rw [sq]
          exact mul_le_mul (hm.trans (Complex.abs_im_le_norm _))
            (hm.trans (by simpa using Complex.abs_im_le_norm (ρ i-1))) hp.le (norm_nonneg _)
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (by positivity)
    rw [← sum_filter_add_sum_filter_not S (fun i => |(ρ i).im| ≤ 2*V)]
    refine (add_le_add hb h).trans ?_
    rw [log_mul (by norm_num) hp.ne']
    field_simp
    linarith [log_two_lt_d9]

theorem highMass {ρ : ℕ → ℂ} (count : HSW ρ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, 3000000000000 < |(ρ i).im|) :
    ∑ i ∈ S, 1/(‖ρ i‖*‖ρ i-1‖) ≤ 5/10^11 := by
  obtain ⟨b,hb⟩ := (S.finite_toSet.image (fun i => |(ρ i).im|)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt b (show (1:ℝ) < 2 by norm_num)
  have h := dyadic count n (V:=3000000000000) le_rfl S (by
    intro i hi
    have h1 : |(ρ i).im| ≤ b := hb ⟨i,hi,rfl⟩
    exact ⟨hs i hi,(h1.trans hn.le).trans (le_mul_of_one_le_right (by positivity) (by norm_num))⟩)
  refine h.trans ?_
  have hL : log 3000000000000 ≤ 30 := by
    rw [log_le_iff_le_exp (by norm_num),show (30:ℝ) = (30:ℕ)*1 by norm_num,exp_nat_mul]
    exact le_trans (by norm_num : (3000000000000:ℝ) ≤ 2.7^30)
      (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
  linarith

theorem zeroSum {ρ : ℕ → ℂ} (strip : ∀ i, (ρ i).re < 1)
    (pt : PlattTrudgian ρ) (had : Hadamard ρ) (count : HSW ρ)
    {x : ℝ} (hx : 29996208012611 ≤ x) (S : Finset ℕ) :
    ∑ i ∈ S, transform (ρ i) (log x) ≤
      2*amp (log x)*(0.05/√x+5/10^11) := by
  have hp : 0 < x := by linarith
  have hu := log_pos (show 1 < x by linarith)
  have ha : 0 ≤ 2*amp (log x) := by unfold amp; positivity
  refine (sum_le_sum (s:=S) (fun i _ => transform_bound (strip i) hu)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ ha
  rw [← sum_filter_add_sum_filter_not S (fun i => |(ρ i).im| ≤ 3000000000000)]
  apply add_le_add
  · let L := S.filter (fun i => |(ρ i).im| ≤ 3000000000000)
    have hL (i) (hi : i ∈ L) := pt i (mem_filter.mp hi).2
    refine le_trans ?_ (div_le_div_of_nonneg_right (had L hL) (sqrt_nonneg x))
    rw [Finset.sum_div]
    apply sum_le_sum
    intro i hi
    rw [hL i hi,show ((1:ℝ)/2-1)*log x = -log (√x) by rw [log_sqrt hp.le]; ring,
      exp_neg,exp_log (sqrt_pos.mpr hp)]
    exact le_of_eq (by ring)
  · refine le_trans ?_ (highMass count (S.filter fun i => ¬ |(ρ i).im| ≤ 3000000000000) (fun i hi => lt_of_not_ge (mem_filter.mp hi).2))
    apply sum_le_sum
    intro i _
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (strip i).le) hu.le)
end Robin
