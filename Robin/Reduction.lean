import Robin.Bins
import Robin.Factors
open Finset Real Chebyshev
noncomputable section
namespace Robin
def excess (x : ℕ) := total x - eulerMascheroniConstant - log (log (theta x))

theorem close_good {n x : ℕ} (hn : n ≠ 0) (ht : 1 < theta x)
    (hnx : theta x ≤ log n)
    (h : excess x < (total x - log (ratio n)) + (log (log (log n)) - log (log (theta x)))) :
    Good n := by
  unfold Good
  have h1 := log_pos (ht.trans_le hnx)
  apply (log_lt_log_iff (ratio_pos hn) (mul_pos (exp_pos _) h1)).mp
  rw [log_mul (exp_pos _).ne' h1.ne', log_exp]
  unfold excess at h
  linarith

structure CellAt (x : ℕ) (E : ℝ) where
  s : ℝ
  d : ℝ
  K : ℝ
  b : ℝ
  c : ℝ
  L : ℝ
  hs : 0 < s
  hx : s^2 = x
  hd : 0 < d
  hd' : d ≤ 1
  hK : 0 < K
  hb : 0 < b
  cut : 2*(b*s) ≤ x
  deriv : d/(s^2*log x) * ((theta x+K*s)*log (theta x+K*s)) ≤ 1
  bins : Partition s (log x) d b c L
  margin : s*log x*E < min L (d*K)

abbrev Cell (x : ℕ) := CellAt x (excess x)

def charge (s u d : ℝ) (p a : ℕ) :=
  s*u*cost p a + d/s*((a:ℝ)*log p-log p)

theorem pay {x p : ℕ} {E : ℝ} (C : CellAt x E) (hx : x.Prime) (hp : p.Prime) (hpx : p ≤ x)
    (a : ℕ) :
    (if p ≤ ⌊C.b*C.s⌋₊ then weight C.s (log x) C.d p else 0) ≤
      charge C.s (log x) C.d p a := by
  have hs := C.hs
  have hd := C.hd
  have hu := log_pos (gp hx)
  have hl := log_pos (gp hp)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpx' : (p:ℝ) ≤ x := by exact_mod_cast hpx
  have hdlog : C.d*log p ≤ log x :=
    (mul_le_of_le_one_left hl.le C.hd').trans (log_le_log hp0 hpx')
  have hh (k : ℝ) (hk : 0 ≤ k) (hkx : k*p ≤ x) :
      k*(C.d*log p/C.s) ≤ C.s*log x*cost p 0 := by
    have h1 := mul_le_mul_of_nonneg_left (cost_lb hp 0) (mul_pos hs hu).le
    rw [pow_one] at h1
    refine le_trans ?_ h1
    field_simp
    have h2 := mul_le_mul hkx hdlog (mul_pos hd hl).le (Nat.cast_nonneg _)
    rw [C.hx]
    nlinarith only [h2]
  unfold charge
  rcases a with _|a
  · simp only [Nat.cast_zero,zero_mul,zero_sub,div_eq_mul_inv]
    split
    next h =>
      have hp' := (Nat.le_floor_iff (mul_pos C.hb hs).le).mp h
      have h2 := hh 2 (by norm_num) ((mul_le_mul_of_nonneg_left hp' (by norm_num : (0:ℝ) ≤ 2)).trans C.cut)
      refine (min_le_left _ _).trans ?_
      simp only [div_eq_mul_inv] at h2 ⊢
      linarith only [h2]
    next =>
      have h1 := hh 1 zero_le_one (by simpa)
      simp only [div_eq_mul_inv] at h1 ⊢
      linarith only [h1]
  · have hc := mul_nonneg (mul_pos hs hu).le (cost_nn hp (a+1))
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_sub_cancel_right]
    have hplus : 0 ≤ C.d/C.s*((a:ℝ)*log p) := by positivity
    split
    next =>
      rcases a with _|a
      · refine (min_le_right _ _).trans ?_
        have he := mul_le_mul_of_nonneg_left (cost_lb hp 1) (mul_pos hs hu).le
        simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
        simpa [div_eq_mul_inv,mul_assoc] using he
      · refine (min_le_left _ _).trans (le_add_of_nonneg_of_le hc ?_)
        rw [Nat.cast_succ]
        rw [show C.d * log p / C.s = C.d / C.s * log p by ring]
        nlinarith only [show 0 ≤ C.d/C.s*((a:ℝ)*log p) by positivity]
    next => exact add_nonneg hc hplus

theorem log_profile {x : ℕ} (a : ℕ → ℕ) :
    log ((∏ p ∈ x.primesLE, p ^ a p : ℕ) : ℝ) =
      ∑ p ∈ x.primesLE, (a p : ℝ)*log p := by
  push_cast
  rw [log_prod (fun p h => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE h).ne_zero))]
  exact sum_congr rfl fun p _ => log_pow _ _

theorem support_bound {n x : ℕ} (hn : n ≠ 0) (hx : x.Prime) (ht : 1 < theta x)
    (hnx : theta x ≤ log n) (hc : n.primeFactors.card ≤ x.primesLE.card) (C : Cell x) : Good n := by
  obtain ⟨a,hsmall,hratio⟩ := rearrange hn hc
  let N := ∏ p ∈ x.primesLE, p ^ a p
  have hpos : 0 < N := prod_pos fun p h => pow_pos (Nat.prime_of_mem_primesLE h).pos _
  have hs := C.hs
  have hd := C.hd
  have hu := log_pos (gp hx)
  have hsu := mul_pos hs hu
  have he : ∑ p ∈ x.primesLE, cost p (a p) ≤ total x - log (ratio n) := by
    have h := log_le_log (ratio_pos hn) hratio
    rw [product_ratio, log_prod (fun p _ => (geo_pos p _).ne')] at h
    have eq : ∑ p ∈ x.primesLE, log (geo p (a p)) = total x - ∑ p ∈ x.primesLE, cost p (a p) := by
      rw [total,← sum_sub_distrib]
      exact sum_congr rfl fun p hp => log_geo (Nat.prime_of_mem_primesLE hp) _
    linarith
  have hbudget : C.L ≤ C.s*log x*(total x-log (ratio n)) + C.d/C.s*(log n-theta x) := by
    have hl := partition_loss hs hd C.bins
    have hsub : ⌊C.b*C.s⌋₊ ≤ x :=
      Nat.floor_le_of_le (by linarith [C.cut,mul_pos C.hb hs])
    have eq : Nat.primesLE ⌊C.b*C.s⌋₊ = x.primesLE.filter (fun p => p ≤ ⌊C.b*C.s⌋₊) := by
      ext p
      simp only [Nat.mem_primesLE,mem_filter]
      grind
    rw [eq,sum_filter] at hl
    have hh := hl.trans (sum_le_sum (s := x.primesLE) fun p h =>
      pay C hx (Nat.mem_primesLE.mp h).2 (Nat.mem_primesLE.mp h).1 (a p))
    unfold charge at hh
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← log_profile,← theta_eq_sum_primesLE_log] at hh
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left he hsu.le)
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (log_le_log
        (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hsmall)) _) (by positivity)))
  apply close_good hn ht hnx
  apply lt_of_mul_lt_mul_left _ hsu.le
  let z := min (C.K*C.s) (log n-theta x)
  have hz : 0 ≤ z := le_min (mul_pos C.hK hs).le (sub_nonneg.mpr hnx)
  have hg := loglog_gain ht hz (add_le_add_right (min_le_left _ _) _)
    (by positivity : 0 < C.d/(C.s^2*log x)) C.deriv
  have hle : theta x + z ≤ log n := by dsimp [z]; linarith [min_le_right (C.K*C.s) (log n-theta x)]
  have hlog := log_le_log (log_pos (show 1 < theta x+z by linarith))
    (log_le_log (by linarith) hle)
  have hgain : C.d/C.s*z ≤ C.s*log x*(log (log (log n))-log (log (theta x))) := by
    calc
      _ = C.s*log x*(C.d/(C.s^2*log x)*z) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hg,hlog]) hsu.le
  rw [mul_add]
  refine C.margin.trans_le ?_
  by_cases h : C.K*C.s ≤ log n-theta x
  · rw [show z = C.K*C.s from min_eq_left h] at hgain
    have hnneg := (sum_nonneg (s := x.primesLE) fun p h => cost_nn (Nat.prime_of_mem_primesLE h) (a p)).trans he
    refine (min_le_right _ _).trans (le_add_of_nonneg_of_le (mul_nonneg hsu.le hnneg) ?_)
    exact le_trans (le_of_eq (by field_simp)) hgain
  · rw [show z = log n-theta x from min_eq_right (le_of_not_ge h)] at hgain
    exact (min_le_left _ _).trans (hbudget.trans (add_le_add_right hgain _))
end Robin
