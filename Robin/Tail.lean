import Robin.Reduction
open Finset Real Chebyshev
noncomputable section
namespace Robin

def surplus (x p : ℕ) := max 0 (full p - full x)

theorem surplus_total {x : ℕ} :
    (∑ p ∈ x.primesLE, surplus x p) = total x - x.primesLE.card * full x := by
  have he : (∑ p ∈ x.primesLE, surplus x p) =
      ∑ p ∈ x.primesLE, (full p - full x) := by
    apply sum_congr rfl
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    exact max_eq_right (sub_nonneg.mpr (full_mono hp' h))
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul,total]

theorem surplus_bound {x : ℕ} (hx : x.Prime) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    (∑ p ∈ S, surplus x p) ≤ total x - x.primesLE.card * full x := by
  rw [← surplus_total]
  have he : (∑ p ∈ S ∩ x.primesLE, surplus x p) = ∑ p ∈ S, surplus x p := by
    apply sum_subset inter_subset_left
    intro p hp h
    have hpx : x ≤ p := le_of_not_ge fun k => h (mem_inter.mpr ⟨hp,Nat.mem_primesLE.mpr ⟨k,hs p hp⟩⟩)
    exact max_eq_left (sub_nonpos.mpr (full_mono hx hpx))
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun p _ _ => le_max_left _ _

theorem remaining {n x p M : ℕ} (hn : n ≠ 0) (hx : x.Prime) (hp : p.Prime)
    (hc : n.primeFactors.card = x.primesLE.card) (ht : 1 < theta x) (hnx : theta x ≤ log n)
    (hv : p^(n.factorization p+1) ≤ M) (_hM : 1 < M) (hnet : excess x + full x < full M) :
    Good n := by
  have hlog : (∑ q ∈ n.primeFactors, full q) ≤
      (∑ q ∈ n.primeFactors, surplus x q) + (x.primesLE.card:ℝ)*full x := by
    rw [← hc, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    exact fun q _ => sub_le_iff_le_add.mp (le_max_right _ _)
  have hlose : full M ≤ cost p (n.factorization p) := by
    have hv' : (p:ℝ)^(n.factorization p+1) ≤ M := by exact_mod_cast hv
    have hpow := one_lt_pow₀ (gp hp) (show n.factorization p+1 ≠ 0 by omega)
    apply neg_le_neg
    apply log_le_log (gap hpow)
    exact sub_le_sub_left (div_le_div_of_nonneg_left zero_le_one (by linarith) hv') _
  have hpall : ∀ q ∈ n.primeFactors, Nat.Prime q := fun _ h => Nat.prime_of_mem_primeFactors h
  have hfull : 0 ≤ full x := cost_zero x ▸ cost_nn hx 0
  have hcost : 0 ≤ ∑ q ∈ n.primeFactors, cost q (n.factorization q) :=
    sum_nonneg fun _ h => cost_nn (hpall _ h) _
  have hsum : log (ratio n) + full M ≤ total x + full x := by
    rw [log_ratio hn,sum_sub_distrib]
    by_cases hpn : p ∣ n
    · have hp' := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn⟩
      have hc' := single_le_sum (f := fun q => cost q (n.factorization q))
        (fun q h => cost_nn (hpall q h) _) hp'
      linarith only [hcost,hc',hlose,hlog,surplus_bound hx _ hpall,hfull]
    · have hp' : p ∉ n.primeFactors := by simp [Nat.mem_primeFactors,hpn]
      have hsup := surplus_bound hx (insert p n.primeFactors) (by
        intro q hq
        rcases mem_insert.mp hq with rfl|h
        · exact hp
        · exact hpall q h)
      rw [sum_insert hp'] at hsup
      rw [Nat.factorization_eq_zero_of_not_dvd hpn,cost_zero] at hlose
      have hsp : full p - full x ≤ surplus x p := le_max_right _ _
      linarith only [hcost,hlose,hlog,hsup,hsp]
  apply close_good hn ht hnx
  have hh := log_le_log (log_pos ht) (log_le_log (by linarith) hnx)
  linarith

theorem primorial_lower {n x : ℕ} (hn : n ≠ 0)
    (hc : n.primeFactors.card = x.primesLE.card) : primorial x ≤ n := by
  obtain ⟨f,hm,hi,hl,_⟩ := matchSets (S := n.primeFactors)
    (fun _ h => Nat.prime_of_mem_primeFactors h) hc.le
  have he : n.primeFactors.image f = x.primesLE :=
    eq_of_subset_of_card_le (fun _ h => by obtain ⟨q,hq,rfl⟩ := mem_image.mp h; exact hm hq)
      (by rw [card_image_of_injOn hi,hc])
  rw [primorial_eq_prod_primesLE, ← he, prod_image hi]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn).symm.le
  apply prod_le_prod
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (by simpa using hp)
  exact (hl p hp).trans (Nat.le_self_pow hpos _)
end Robin
