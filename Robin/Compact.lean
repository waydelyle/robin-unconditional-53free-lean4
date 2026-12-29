import Robin.Mesh
import Robin.Prime
import Robin.Kernel
open Real Chebyshev
noncomputable section
namespace Robin
set_option maxHeartbeats 1600000
def cap34 := ⌊exp 41.8⌋₊
def compactEnv (x : ℕ) : Envelope :=
  ⟨x,2.14/(√x*log x),0.11/(√x*log x)+4/10^12,0,1/10^13,
    0.999999*x,1.000001*x⟩

theorem cap_range : (1100000000:ℝ)^2 ≤ exp 41.8 ∧ exp 41.8 ≤ (1400000000:ℝ)^2 := by
  have he : exp 41.8 ^ 5 = exp 1 ^ 209 := by
    rw [← exp_nat_mul,← exp_nat_mul]; norm_num
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [he]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (by linarith [exp_one_gt_d9] : (2.718:ℝ) ≤ exp 1) _)
    norm_num
  · apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
    rw [he]
    refine le_trans (pow_le_pow_left₀ (exp_pos _).le
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.719) _) ?_
    norm_num

theorem log_base {x : ℝ} (hx : 29996208012611 ≤ x) : 31 ≤ log x := by
  rw [le_log_iff_exp_le (by linarith),show (31:ℝ) = (31:ℕ)*1 by norm_num,exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos _).le
    (show exp 1 ≤ 2.719 by linarith [exp_one_lt_d9]) _).trans (le_trans (by norm_num) hx)

theorem sqrt_base {x : ℝ} (hx : 29996208012611 ≤ x) : 5470000 ≤ √x :=
  (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)

theorem log_lower {x : ℝ} (hx : 0 < x) : 1-1/x ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  rw [one_div]; linarith

theorem endpoint_bound {x T : ℝ} (hx : 29996208012611 ≤ x)
    (ht : T ∈ Set.Icc (0.999999*x) (1.000001*x)) : boundary (log x) (T/x) ≤ 1/10^13 := by
  have hp : 0 < x := by linarith
  have hu := log_base hx
  have hl : 0 < log x := by linarith
  have he : 0.000001 < 1-exp (-log x) := by
    rw [exp_neg,exp_log hp,← one_div]
    linarith [(one_div_le_one_div_of_le (by norm_num) hx)]
  have hδ : |T/x-1| ≤ 0.000001 := by
    rw [abs_le]
    constructor
    · linarith [(le_div_iff₀ hp).mpr ht.1]
    · linarith [(div_le_iff₀ hp).mpr ht.2]
  have h := boundary_le_h hl hδ he
  rw [add_sub_cancel] at h
  refine h.trans ?_
  have ha : -0.000001000002 ≤ log (1-0.000001) :=
    le_trans (by norm_num) (log_lower (by norm_num))
  have hb : 0.99999996 ≤ 1+log (1-0.000001)/log x := by
    linarith [(le_div_iff₀ hl).mpr (show -0.00000004*log x ≤ log (1-0.000001) by linarith)]
  have hc := log_lower (show 0 < 1+log (1-0.000001)/log x by linarith)
  unfold boundary
  refine le_trans (sub_le_sub_left hc _) ?_
  have hy : 0 < log x + log (1-0.000001) := by linarith
  rw [show 1+log (1-0.000001)/log x = (log x+log (1-0.000001))/log x by field_simp]
  rw [one_div_div]
  field_simp
  nlinarith only [hu,ha,mul_le_mul_of_nonneg_left ha hl.le,
    mul_le_mul_of_nonneg_left hu hl.le]

theorem deriv_bound {x s T : ℝ} (hx : 29996208012611 ≤ x) (hs : 5470000 ≤ s)
    (he : s^2=x) (ht : T ∈ Set.Icc (0.999999*x) (1.000001*x)) :
    0.999/(s^2*log x)*((T+3*s)*log (T+3*s)) ≤ 1 := by
  have hu := log_base hx
  have hp : 0 < x := by linarith
  have hl : 0 < log x := by linarith
  have h1 : 1 < T+3*s := by linarith [ht.1]
  have h2 : T+3*s ≤ 1.00001*x := by nlinarith [ht.2]
  have h3 := log_le_log (by linarith) h2
  rw [log_mul (by norm_num) hp.ne'] at h3
  have h4 : log (T+3*s) ≤ 1.00001*log x := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.00001)]
  rw [he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul h2 h4 (log_pos h1).le (by positivity),mul_pos hp hl]

theorem compact_bound {x : ℕ} :
    (compactEnv x).bound = 2.25/(√x*log x)+41/10^13 := by
  unfold Envelope.bound compactEnv; dsimp; ring

-- The rational endpoints and the six coefficients are common to the
-- three rows. A single uniform proof may therefore be used on each row.
def compactRanges : List (ℝ × ℝ) :=
  [(log 29996208012611,39),(39,40.5),(40.5,41.8)]

theorem compact_cover {x : ℕ} (hx : 29996208012611 ≤ (x:ℝ)) (hb : x ≤ cap34) :
    ∃ p ∈ compactRanges, log x ∈ Set.Icc p.1 p.2 := by
  have hlo := log_le_log (by norm_num) hx
  have hhi := (log_le_iff_le_exp (by linarith : (0:ℝ) < x)).mpr
    ((Nat.le_floor_iff (exp_pos 41.8).le).mp hb)
  rcases le_total (log x) 39 with h|h
  · exact ⟨(log 29996208012611,39),by simp [compactRanges],hlo,h⟩
  rcases le_total (log x) 40.5 with j|j
  · exact ⟨(39,40.5),by simp [compactRanges],h,j⟩
  exact ⟨(40.5,41.8),by simp [compactRanges],j,hhi⟩

theorem compact_row {x : ℕ} (hx : 29996208012611 ≤ (x:ℝ)) (p : ℝ × ℝ)
    (hp' : p ∈ compactRanges) (hu' : log x ∈ Set.Icc p.1 p.2) :
    Nonempty (CellNumbers x (compactEnv x)) := by
  have htop : p.2 ≤ 41.8 := by
    simp only [compactRanges,List.mem_cons,List.not_mem_nil,or_false] at hp'
    rcases hp' with rfl|rfl|rfl <;> norm_num
  have h := (log_le_iff_le_exp (by linarith : (0:ℝ) < x)).mp (hu'.2.trans htop)
  have hs := sqrt_base hx
  have hu := log_base hx
  have hp : 0 < (x:ℝ) := by linarith
  have hl : 0 < log (x:ℝ) := by linarith
  have hupper := (log_le_iff_le_exp hp).mpr h
  have hs' := sqrt_le_iff.mpr (And.intro (by norm_num) (h.trans cap_range.2))
  obtain ⟨L,hL,h2⟩ := six_bins hs hs' hu (log_sqrt hp.le)
  refine ⟨⟨√x,0.999,3,1000,1.383,L,by positivity,sq_sqrt hp.le,by norm_num,
    by norm_num,by norm_num,by norm_num,?_,fun _ ht => deriv_bound hx hs (sq_sqrt hp.le) ht,hL,?_⟩⟩
  · nlinarith [sq_sqrt hp.le]
  · rw [compact_bound,mul_add,mul_div_cancel₀ _ (show √(x:ℝ)*log x ≠ 0 by positivity)]
    have hsu := mul_le_mul hs' hupper hl.le (by norm_num)
    apply lt_min <;> linarith

theorem compact_cell {x : ℕ} (hx : 29996208012611 ≤ (x:ℝ)) (hb : x ≤ cap34) :
    Nonempty (CellNumbers x (compactEnv x)) := by
  obtain ⟨p,hp,hu⟩ := compact_cover hx hb
  exact compact_row hx p hp hu

theorem compact_far {x : ℕ} (hx : cap34 < x) :
    (compactEnv x).bound + full 29996208012611 < full (2^34) := by
  have h := (Nat.floor_lt (exp_pos 41.8).le).mp hx
  have he := cap_range.1.trans h.le
  have hp : 0 < (x:ℝ) := by linarith
  have hu := (lt_log_iff_exp_lt hp).mpr h
  have hs := (le_sqrt (by norm_num) hp.le).mpr he
  have hu' : 41.8*1100000000 ≤ √(x:ℝ)*log x := by
    rw [mul_comm]; exact mul_le_mul hs hu.le (by norm_num) (by positivity)
  have hlo := log_lower (show (0:ℝ)<1-1/29996208012611 by norm_num)
  have hhi := log_le_sub_one_of_pos (show (0:ℝ)<1-1/2^34 by norm_num)
  rw [compact_bound,full,full]
  push_cast
  linarith only [hlo,hhi,div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2.25) (by norm_num) hu']

theorem compact_numeric : Numeric 29996208012611 cap34 (2^34) compactEnv := by
  refine ⟨base_prime,Nat.le_floor (by push_cast; linarith [cap_range.1]),by norm_num,?_,?_,?_,
    fun _ _ hx => compact_far hx⟩
  · intro x _ h
    have hx : 29996208012611 ≤ (x:ℝ) := by exact_mod_cast h
    change 1 < 0.999999*(x:ℝ)
    linarith
  · intro x _ h T ht
    exact endpoint_bound (by exact_mod_cast h) ht
  · intro x _ h hx
    exact compact_cell (by exact_mod_cast h) hx
end Robin
