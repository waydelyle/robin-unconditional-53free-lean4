import Robin.Published
open Finset Real Chebyshev
noncomputable section
namespace Robin
set_option maxHeartbeats 2000000

theorem withheld_minimum {x p d : ℝ} (hx : 1 < x) (hp : 0 < p)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    min (d*log p/(x*log x)) (1/p^2) ≤ 1/x := by
  have hx0 : 0 < x := by linarith
  rcases le_total p x with h|h
  · refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (mul_pos hx0 (log_pos hx)) hx0]
    have hl := mul_le_mul_of_nonneg_left (log_le_log hp h) hd
    nlinarith only [mul_le_mul_of_nonneg_right
      (hl.trans (mul_le_of_le_one_left (log_pos hx).le hd')) hx0.le]
  · exact (min_le_right _ _).trans (one_div_le_one_div_of_le hx0 (by nlinarith))

theorem matching {n x : ℕ} (hc : n.primeFactors.card = x.primesLE.card) :
    ∃ f : ℕ → ℕ, Set.InjOn f n.primeFactors ∧ n.primeFactors.image f = x.primesLE ∧
    (∀ q ∈ n.primeFactors, f q ≤ q) ∧ (∀ q ∈ n.primeFactors, q ≤ x → f q = q) := by
  obtain ⟨f,hm,hi,hl,hfix⟩ := matchSets (S:=n.primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h) hc.le
  refine ⟨f,hi,eq_of_subset_of_card_le ?_ ?_,hl,hfix⟩
  · intro r hr; obtain ⟨q,hq,rfl⟩ := mem_image.mp hr; exact hm hq
  · rw [card_image_of_injOn hi,hc]

def saving (n r q : ℕ) := full r - log (geo q (n.factorization q))
def extra (n r q : ℕ) := (n.factorization q:ℝ)*log q-log r

theorem joint_local {n r q : ℕ} (hr : r.Prime) (hq : q ∈ n.primeFactors) (hl : r ≤ q) :
    cost r (n.factorization q) ≤ saving n r q ∧
    (n.factorization q:ℝ)*log r-log r ≤ extra n r q ∧ 0 ≤ extra n r q := by
  have hq' := Nat.prime_of_mem_primeFactors hq
  have h1 := log_le_log (geo_pos q (n.factorization q)) (geo_mono hr hl _)
  rw [log_geo hr] at h1
  have h2 := log_le_log (show (0:ℝ) < r by exact_mod_cast hr.pos) (show (r:ℝ) ≤ q by exact_mod_cast hl)
  have h3 : 1 ≤ (n.factorization q:ℝ) := by
    have hne : n.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hq)
    exact_mod_cast (show 1 ≤ n.factorization q by omega)
  unfold saving extra
  refine ⟨by linarith,by linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) (n.factorization q))],?_⟩
  exact sub_nonneg.mpr (h2.trans (le_mul_of_one_le_left (log_pos (gp hq')).le h3))

theorem distinguished {n p x M q : ℕ} (hx : x.Prime) (hp : p.Prime)
    (hq : q ∈ n.primeFactors) (hmatch : q ≤ x → p = q)
    (hv : p^(n.factorization p+1) ≤ M)
    (hinj : p ∣ n → p = q) :
    1/(M:ℝ)-full x ≤ saving n p q := by
  have hpow : (p:ℝ)^(n.factorization p+1) ≤ M := by exact_mod_cast hv
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hlo := (one_div_le_one_div_of_le (by positivity) hpow).trans (cost_lb hp _)
  have hfx : 0 ≤ full x := cost_zero x ▸ cost_nn hx 0
  unfold saving
  by_cases h : p ∣ n
  · rw [← hinj h, log_geo hp]; linarith
  · have hqx : x ≤ q := le_of_not_ge fun hle => h ((hmatch hle).symm ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq' := Nat.prime_of_mem_primeFactors hq
    rw [Nat.factorization_eq_zero_of_not_dvd h,cost_zero] at hlo
    rw [log_geo hq']
    linarith [full_mono hx hqx,cost_nn hq' (n.factorization q)]

def jointE (x M : ℕ) := excess x - (1/(M:ℝ)-full x-1/(x:ℝ))

theorem joint_budget {n x p M : ℕ} (hn : n ≠ 0) (hx : x.Prime) (hp : p.Prime)
    (hc : n.primeFactors.card = x.primesLE.card) (hv : p^(n.factorization p+1) ≤ M)
    (hm : M ≤ x) (C : CellAt x (jointE x M)) :
    1/(M:ℝ)-full x ≤ total x-log (ratio n) ∧
    C.L ≤ C.s*log x*(total x-log (ratio n)-(1/(M:ℝ)-full x-1/(x:ℝ))) +
      C.d/C.s*(log n-theta x) := by
  obtain ⟨f,hi,he,hl,hfix⟩ := matching hc
  have hpx : p ≤ x := (Nat.le_self_pow (Nat.succ_ne_zero _) p).trans (hv.trans hm)
  have hmem : p ∈ n.primeFactors.image f := he.symm ▸ Nat.mem_primesLE.mpr ⟨hpx,hp⟩
  obtain ⟨q,hq,hfp⟩ := mem_image.mp hmem
  have hf (r : ℕ) (hr : r ∈ n.primeFactors) : f r ∈ x.primesLE := by
    rw [← he]; exact mem_image_of_mem f hr
  have hj (r : ℕ) (hr : r ∈ n.primeFactors) :=
    joint_local (Nat.prime_of_mem_primesLE (hf r hr)) hr (hl r hr)
  let A := fun r => saving n (f r) r
  let B := fun r => extra n (f r) r
  have hspecial : 1/(M:ℝ)-full x ≤ A q := by
    unfold A
    rw [hfp]
    exact distinguished hx hp hq (fun h => hfp.symm.trans (hfix q hq h)) hv (fun h => by
      have hpn := Nat.mem_primeFactors.mpr ⟨hp,h,hn⟩
      exact hi hpn hq ((hfix p hpn hpx).trans hfp.symm))
  have hA : ∑ r ∈ n.primeFactors, A r = total x-log (ratio n) := by
    unfold A saving total
    rw [sum_sub_distrib,← he,sum_image hi,ratio_prod hn,log_prod (fun r _ => (geo_pos r _).ne')]
  have hB : ∑ r ∈ n.primeFactors, B r = log n-theta x := by
    unfold B extra
    rw [sum_sub_distrib,theta_eq_sum_primesLE_log,← he,sum_image hi]
    congr 1
    conv_rhs => arg 1; arg 1; rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [log_prod (fun r h => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero))]
    exact sum_congr rfl fun r _ => (log_pow _ _).symm
  have hs := C.hs
  have hd := C.hd
  have hu := log_pos (gp hx)
  have hsu := mul_pos hs hu
  rw [← hA,← hB]
  refine ⟨hspecial.trans (single_le_sum (f:=A) (fun r hr =>
    (cost_nn (Nat.prime_of_mem_primesLE (hf r hr)) _).trans (hj r hr).1) hq),?_⟩
  let W := fun r => if f r ≤ ⌊C.b*C.s⌋₊ then weight C.s (log x) C.d (f r) else 0
  let Y := fun r => C.s*log x*A r + C.d/C.s*B r
  have hpay (r : ℕ) (hr : r ∈ n.primeFactors) : W r ≤ Y r := by
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp (hf r hr)
    exact (pay C hx h2 h1 (n.factorization r)).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hj r hr).1 hsu.le)
      (mul_le_mul_of_nonneg_left (hj r hr).2.1 (by positivity)))
  have hsum := partition_loss hs hd C.bins
  have hcut : ⌊C.b*C.s⌋₊ ≤ x := Nat.floor_le_of_le (by linarith [C.cut,mul_pos C.hb hs])
  have eq : Nat.primesLE ⌊C.b*C.s⌋₊ = x.primesLE.filter (fun r => r ≤ ⌊C.b*C.s⌋₊) := by
    ext r; simp only [Nat.mem_primesLE,mem_filter]; grind
  rw [eq,sum_filter,← he,sum_image hi] at hsum
  change C.L ≤ ∑ r ∈ n.primeFactors, W r at hsum
  have hw : W q ≤ C.s*log x*(1/(x:ℝ)) := by
    have hx0 : 0 < (x:ℝ) := by exact_mod_cast hx.pos
    unfold W
    rw [hfp]
    split
    · have ha := withheld_minimum (gp hx) (show 0 < (p:ℝ) by exact_mod_cast hp.pos) hd.le C.hd'
      have hb := mul_le_mul_of_nonneg_left ha hsu.le
      rw [mul_min_of_nonneg _ _ hsu.le] at hb
      refine le_trans (le_of_eq ?_) hb
      unfold weight
      congr 1
      · field_simp; rw [C.hx]
      · ring
    · positivity
  have hy : C.s*log x*(1/(M:ℝ)-full x) ≤ Y q :=
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hspecial hsu.le)
      (mul_nonneg (by positivity) (hj q hq).2.2)
  have hrest := sum_le_sum (s:=n.primeFactors.erase q) (fun r hr => hpay r (mem_erase.mp hr).2)
  have hy' : ∑ r ∈ n.primeFactors, Y r = C.s*log x*(∑ r ∈ n.primeFactors, A r) +
      C.d/C.s*(∑ r ∈ n.primeFactors, B r) := by unfold Y; rw [sum_add_distrib,← mul_sum,← mul_sum]
  rw [← add_sum_erase _ _ hq] at hsum hy'
  linarith only [hsum,hy',hrest,hy,hw]

theorem simultaneous {n x p M : ℕ} (hn : n ≠ 0) (hx : x.Prime) (hp : p.Prime)
    (hc : n.primeFactors.card = x.primesLE.card) (hv : p^(n.factorization p+1) ≤ M)
    (hm : M ≤ x) (ht : 1 < theta x) (hnx : theta x ≤ log n)
    (C : CellAt x (jointE x M)) : Good n := by
  have hs := C.hs
  have hd := C.hd
  have hu := log_pos (gp hx)
  have hsu := mul_pos hs hu
  obtain ⟨hcost,hbudget⟩ := joint_budget hn hx hp hc hv hm C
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

  have hmarg := C.margin
  unfold jointE at hmarg
  by_cases h : C.K*C.s ≤ log n-theta x
  · rw [show z = C.K*C.s from min_eq_left h, show C.d/C.s*(C.K*C.s) = C.d*C.K by field_simp] at hgain
    have hle' := mul_le_mul_of_nonneg_left hcost hsu.le
    have hnn : 0 ≤ C.s*log x*(1/(x:ℝ)) := by positivity
    linarith only [hmarg.trans_le (min_le_right _ _),hgain,hle',hnn]
  · rw [show z = log n-theta x from min_eq_right (le_of_not_ge h)] at hgain
    linarith only [hmarg.trans_le (min_le_left _ _),hbudget,hgain]

theorem paired_symmetry {u : ℝ} (hu : 0 ≤ u) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    exp (-(1-β)*u) + exp (-β*u) ≤ 1 + exp (-u) := by
  have h := mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
    (show -(1-β)*u ≤ 0 by nlinarith))) (sub_nonneg.mpr (exp_le_one_iff.mpr
    (show -β*u ≤ 0 by nlinarith)))
  rw [show -u = -(1-β)*u + -β*u by ring,exp_add]
  linarith

theorem reflected_sum {u W D : ℝ} (hu : 0 ≤ u) (β m : ℕ → ℝ)
    (strip : ∀ i, 0 ≤ β i ∧ β i ≤ 1) (pos : ∀ i, 0 ≤ m i)
    (h1 : HasSum (fun i => exp (-(1-β i)*u)*m i) W)
    (h2 : HasSum (fun i => exp (-β i*u)*m i) W)
    (hd : HasSum m D) : W ≤ (1+exp (-u))*D/2 := by
  have he := hasSum_le (f:=fun i => exp (-(1-β i)*u)*m i + exp (-β i*u)*m i)
    (fun i => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (paired_symmetry hu (strip i).1 (strip i).2) (pos i))
    (h1.add h2) (hd.mul_left (1+exp (-u)))
  linarith

structure JointChecks (cap M : ℕ) : Prop where
  order : 29996208012611 ≤ cap
  leCap : M ≤ cap
  small : ∀ x : ℕ, x.Prime → 29996208012611 ≤ x → x ≤ cap → Nonempty (Cell x)
  middle : ∀ x : ℕ, x.Prime → cap < x → log x ≤ 72 → Nonempty (CellAt x (jointE x M))
  far : ∀ x : ℕ, x.Prime → cap < x → 72 < log x → excess x + full x < full M

theorem joint_robin (a : Published) {cap M n p : ℕ} (checks : JointChecks cap M)
    (hn : 5040 < n) (hp : p.Prime) (hv : p^(n.factorization p+1) ≤ M) : Good n := by
  by_cases small : n ≤ primorial 29996208012611
  · exact a.mp n hn small
  obtain ⟨x,hx,hb,hc,he,hp'⟩ := choose_support base_prime (lt_of_not_ge small)
  have ht := (bridge a).thetaBase.trans_le (theta_mono (Nat.cast_le.mpr hb))
  rcases le_or_gt x cap with h|h
  · obtain ⟨C⟩ := checks.small x hx hb h
    exact support_bound (by omega) hx ht (theta_lower hp') hc C
  have heq := he (checks.order.trans_lt h)
  rcases le_or_gt (log x) 72 with k|k
  · obtain ⟨C⟩ := checks.middle x hx h k
    exact simultaneous (by omega) hx hp heq hv (checks.leCap.trans h.le) ht (theta_lower hp') C
  · have hM := (one_lt_pow₀ hp.one_lt (Nat.succ_ne_zero (n.factorization p))).trans_le hv
    exact remaining (by omega) hx hp heq ht (theta_lower hp') hv hM (checks.far x hx h k)

theorem joint_free (a : Published) {cap M n t : ℕ} (checks : JointChecks cap M)
    (hn : 5040 < n) (hf : Free t n) (h : 2^t ≤ M) : Good n ∧ Lagarias n := by
  have r := joint_robin a checks hn Nat.prime_two
    ((Nat.pow_le_pow_right (by decide : 0 < 2) (hf 2 Nat.prime_two)).trans h)
  exact ⟨r,lagarias_of_robin hn r⟩

theorem theorem_45free_simultaneous (a : Published)
    (checks : JointChecks ⌊exp 53.8⌋₊ 41642879777121)
    {n : ℕ} (hn : 5040 < n) (hf : Free 45 n) : Good n ∧ Lagarias n :=
  joint_free a checks hn hf (by norm_num)

theorem theorem_53free_simultaneous (a : Published)
    (checks : JointChecks ⌊exp 64.4⌋₊ 12175816685845571)
    {n : ℕ} (hn : 5040 < n) (hf : Free 53 n) : Good n ∧ Lagarias n :=
  joint_free a checks hn hf (by norm_num)
end Robin
