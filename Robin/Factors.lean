import Robin.Base
open Finset Real Chebyshev
noncomputable section
namespace Robin
def geo (p a : ℕ) : ℝ := ∑ i ∈ range (a+1), (p:ℝ)⁻¹ ^ i
def full (p : ℕ) : ℝ := -log (1-1/(p:ℝ))
def cost (p a : ℕ) : ℝ := -log (1-1/(p:ℝ)^(a+1))
def total (x : ℕ) : ℝ := ∑ p ∈ x.primesLE, full p

theorem gp {p : ℕ} (hp : p.Prime) : (1:ℝ) < p := by exact_mod_cast hp.one_lt
theorem gap {x : ℝ} (h : 1 < x) : 0 < 1-1/x :=
  sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
theorem cost_lb {p : ℕ} (hp : p.Prime) (a : ℕ) :
    1/(p:ℝ)^(a+1) ≤ cost p a := by
  have h := log_le_sub_one_of_pos (gap (one_lt_pow₀ (gp hp) (Nat.succ_ne_zero a)))
  rw [Nat.succ_eq_add_one] at h
  unfold cost
  linarith
theorem cost_nn {p : ℕ} (hp : p.Prime) (a : ℕ) : 0 ≤ cost p a :=
  le_trans (by positivity) (cost_lb hp a)
theorem cost_zero (p : ℕ) : cost p 0 = full p := by simp [cost,full]
theorem full_mono {p q : ℕ} (hp : p.Prime) (h : p ≤ q) : full q ≤ full p := by
  unfold full
  apply neg_le_neg
  apply log_le_log (gap (gp hp))
  exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one
    (by have := gp hp; linarith) (by exact_mod_cast h)) _
theorem geo_pos (p a : ℕ) : 0 < geo p a := by
  unfold geo
  exact sum_pos' (fun i _ => by positivity) ⟨0,by simp,by simp⟩
theorem geo_mono {p q : ℕ} (hp : p.Prime) (h : p ≤ q) (a : ℕ) : geo q a ≤ geo p a := by
  have hpp : (0:ℝ) < p := by have := gp hp; linarith
  have k := one_div_le_one_div_of_le hpp (show (p:ℝ) ≤ q by exact_mod_cast h)
  simp only [one_div] at k
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) k i

theorem log_geo {p : ℕ} (hp : p.Prime) (a : ℕ) :
    log (geo p a) = full p - cost p a := by
  have h := gp hp
  have hw := gap (one_lt_pow₀ h (Nat.succ_ne_zero a))
  have hu := gap h
  have he : geo p a = (1-1/(p:ℝ)^(a+1))/(1-1/(p:ℝ)) := by
    rw [geo, geom_sum_eq (show (p:ℝ)⁻¹ ≠ 1 by simp [h.ne']), inv_pow]
    simp only [one_div]
    exact (neg_div_neg_eq _ _).symm.trans (by simp)
  rw [he, log_div hw.ne' hu.ne',full,cost]
  ring

theorem ratio_prod {n : ℕ} (hn : n ≠ 0) :
    ratio n = ∏ p ∈ n.primeFactors, geo p (n.factorization p) := by
  unfold ratio
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  conv_lhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  push_cast
  rw [← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have h := gp (Nat.prime_of_mem_primeFactors hp)
  have hnz : (p:ℝ) ≠ 0 := by linarith
  simp only [mul_one]
  rw [geo, geom_sum_inv h.ne' hnz, geom_sum_eq h.ne', inv_pow]
  have hne := sub_ne_zero.mpr h.ne'
  rw [pow_succ]
  field_simp
theorem ratio_pos {n : ℕ} (hn : n ≠ 0) : 0 < ratio n := by
  rw [ratio_prod hn]
  exact prod_pos fun _ _ => geo_pos _ _
theorem log_ratio {n : ℕ} (hn : n ≠ 0) :
    log (ratio n) = ∑ p ∈ n.primeFactors, (full p - cost p (n.factorization p)) := by
  rw [ratio_prod hn, log_prod (fun p _ => (geo_pos p _).ne')]
  exact sum_congr rfl fun p hp => log_geo (Nat.prime_of_mem_primeFactors hp) _

theorem matchSets {S : Finset ℕ} {x : ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (hc : S.card ≤ x.primesLE.card) :
    ∃ f : ℕ → ℕ, Set.MapsTo f S x.primesLE ∧ Set.InjOn f S ∧
      (∀ p ∈ S, f p ≤ p) ∧ (∀ p ∈ S, p ≤ x → f p = p) := by
  let P := x.primesLE
  have hd : #(S \ P) ≤ #(P \ S) := by
    have h1 := card_sdiff_add_card_inter S P
    have h2 := card_sdiff_add_card_inter P S
    rw [inter_comm] at h2
    change #S ≤ #P at hc
    omega
  obtain ⟨B,hB,he⟩ := exists_subset_card_eq hd
  let e := (equivOfCardEq he).symm
  let f := fun p => if h : p ∈ S \ P then (e ⟨p,h⟩).val else p
  have ho (p : ℕ) (h : p ∈ S \ P) : f p ∈ P \ S := by
    simp only [f,dite_eq_left h]
    exact hB (e ⟨p,h⟩).property
  have hi (p : ℕ) (h : p ∈ P) : f p = p := by simp [f,h]
  refine ⟨f,?_,?_,?_,fun p h hp => hi p (Nat.mem_primesLE.mpr ⟨hp,hS p h⟩)⟩
  · intro p hp
    by_cases h : p ∈ P
    · rw [hi p h]; exact h
    · exact (mem_sdiff.mp (ho p (mem_sdiff.mpr ⟨hp,h⟩))).1
  · intro a ha b hb hab
    by_cases h : a ∈ P
    · rw [hi a h] at hab
      by_cases k : b ∈ P
      · rwa [hi b k] at hab
      · exact ((mem_sdiff.mp (ho b (mem_sdiff.mpr ⟨hb,k⟩))).2 (hab ▸ ha)).elim
    · have h' := mem_sdiff.mpr ⟨show a ∈ S from ha,h⟩
      by_cases k : b ∈ P
      · rw [hi b k] at hab
        exact ((mem_sdiff.mp (ho a h')).2 (hab.symm ▸ hb)).elim
      · have k' := mem_sdiff.mpr ⟨show b ∈ S from hb,k⟩
        simp only [f,dite_eq_left h',dite_eq_left k'] at hab
        exact congrArg Subtype.val (e.injective (Subtype.ext hab))
  · intro p hp
    by_cases h : p ∈ P
    · exact (hi p h).le
    · have hx : x < p := lt_of_not_ge fun hh => h (Nat.mem_primesLE.mpr ⟨hh,hS p hp⟩)
      exact (Nat.mem_primesLE.mp (mem_sdiff.mp (ho p (mem_sdiff.mpr ⟨hp,h⟩))).1).1.trans hx.le

theorem product_ratio {x : ℕ} (a : ℕ → ℕ) :
    ratio (∏ p ∈ x.primesLE, p ^ a p) = ∏ p ∈ x.primesLE, geo p (a p) := by
  let n := ∏ p ∈ x.primesLE, p ^ a p
  have hpos : ∀ p ∈ x.primesLE, p ^ a p ≠ 0 :=
    fun p h => pow_ne_zero _ (Nat.prime_of_mem_primesLE h).ne_zero
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr hpos
  have he (p : ℕ) : n.factorization p = if p ∈ x.primesLE then a p else 0 := by
    unfold n
    rw [Nat.factorization_prod hpos, Finsupp.finsetSum_apply]
    have zero (b : ℕ) (hb : b ∈ x.primesLE) (hne : b ≠ p) :
        (b ^ a b).factorization p = 0 := by
      rw [(Nat.prime_of_mem_primesLE hb).factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hne)]
    split
    next h => rw [sum_eq_single_of_mem p h zero, (Nat.prime_of_mem_primesLE h).factorization_pow, Finsupp.single_eq_same]
    next h => exact sum_eq_zero fun b hb => zero b hb (by rintro rfl; contradiction)
  have sub : n.primeFactors ⊆ x.primesLE := by
    intro p hp
    by_contra hh
    have hh' := he p
    rw [ite_eq_right hh] at hh'
    exact (Finsupp.mem_support_iff.mp (show p ∈ n.factorization.support by simpa using hp)) hh'
  rw [ratio_prod hn]
  refine (Finset.prod_subset (f := fun p => geo p (n.factorization p)) sub ?_).trans ?_
  · intro p hp hh
    have hz : n.factorization p = 0 := by
      by_contra hc
      exact hh (by simpa using (Finsupp.mem_support_iff.mpr hc))
    simp [hz,geo]
  · exact prod_congr rfl fun p hp => by rw [he, ite_eq_left hp]

set_option maxHeartbeats 600000 in
theorem rearrange {n x : ℕ} (hn : n ≠ 0) (hc : n.primeFactors.card ≤ x.primesLE.card) :
    ∃ a : ℕ → ℕ, (∏ p ∈ x.primesLE, p ^ a p) ≤ n ∧
      ratio n ≤ ratio (∏ p ∈ x.primesLE, p ^ a p) := by
  classical
  obtain ⟨f,hm,hi,hl,_⟩ := matchSets (S := n.primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h) hc
  let a := fun p => if p ∈ n.primeFactors.image f then
    n.factorization (Function.invFunOn f n.primeFactors p) else 0
  have ha (q : ℕ) (hq : q ∈ n.primeFactors) : a (f q) = n.factorization q := by
    simp only [a,ite_eq_left (mem_image_of_mem f hq),hi.leftInvOn_invFunOn hq]
  have sub : n.primeFactors.image f ⊆ x.primesLE :=
    fun _ h => by obtain ⟨q,hq,rfl⟩ := mem_image.mp h; exact hm hq
  refine ⟨a,?_,?_⟩
  · calc
      _ = ∏ p ∈ n.primeFactors.image f, p ^ a p :=
        (prod_subset sub (fun p _ h => by simp only [a,ite_eq_right h,pow_zero])).symm
      _ = ∏ q ∈ n.primeFactors, f q ^ a (f q) := prod_image hi
      _ ≤ ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
        apply prod_le_prod
        intro q hq
        rw [ha q hq]
        exact Nat.pow_le_pow_left (hl q hq) _
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  · rw [product_ratio, ratio_prod hn]
    calc
      _ ≤ ∏ q ∈ n.primeFactors, geo (f q) (a (f q)) := by
        apply prod_le_prod₀ (fun q _ => (geo_pos q _).le)
        intro q hq
        rw [ha q hq]
        exact geo_mono (Nat.prime_of_mem_primesLE (hm hq)) (hl q hq) _
      _ = ∏ p ∈ n.primeFactors.image f, geo p (a p) := (prod_image (f := fun p => geo p (a p)) hi).symm
      _ = _ := prod_subset sub (fun p _ h => by simp only [a,ite_eq_right h]; simp [geo])
end Robin
