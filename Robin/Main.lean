import Robin.Tail
open Finset Real Chebyshev
noncomputable section
namespace Robin

theorem choose_support {n base : ℕ} (hb : base.Prime) (hn : primorial base < n) :
    ∃ x : ℕ, x.Prime ∧ base ≤ x ∧ n.primeFactors.card ≤ x.primesLE.card ∧
      (base < x → n.primeFactors.card = x.primesLE.card) ∧ primorial x ≤ n := by
  by_cases h : n.primeFactors.card ≤ base.primesLE.card
  · exact ⟨base,hb,le_rfl,h,fun h' => (lt_irrefl _ h').elim,hn.le⟩
  let i := n.primeFactors.card-1
  let x := Nat.nth Nat.Prime i
  have hx : x.Prime := Nat.prime_nth_prime i
  have hc : n.primeFactors.card = x.primesLE.card := by
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primeCounting_eq_primeCounting'_succ,
      Nat.primeCounting', Nat.count_succ, ite_eq_left hx]
    have hi : Nat.count Nat.Prime x = i := Nat.primeCounting'_nth_eq i
    omega
  have hbx : base ≤ x := le_of_not_ge fun k =>
    h (hc.le.trans (card_le_card (Nat.primesLE_mono k)))
  exact ⟨x,hx,hbx,hc.le,fun _ => hc,primorial_lower (by omega) hc⟩

theorem theta_lower {n x : ℕ} (hp : primorial x ≤ n) : theta x ≤ log n := by
  rw [theta_eq_log_primorial,Nat.floor_natCast]
  exact log_le_log (Nat.cast_pos.mpr (primorial_pos _)) (Nat.cast_le.mpr hp)

theorem primorial_strict {x y : ℕ} (hx : x.Prime) (h : y < x) :
    primorial y < primorial x := by
  refine lt_of_le_of_ne (primorial_mono h.le) ?_
  intro he
  have hd := hx.dvd_primorial
  rw [← he] at hd
  exact h.not_ge (hx.dvd_primorial_iff.mp hd)

-- Explicit interface to the paper estimates. Each cell includes its theta
-- lower bounds, derivative restriction and strict primorial comparison.
structure Estimates (base cap M : ℕ) : Prop where
  prime : base.Prime
  ordered : base ≤ cap
  thetaBase : 1 < theta base
  cells : ∀ x : ℕ, x.Prime → base ≤ x → x ≤ cap → Nonempty (Cell x)
  large : ∀ x : ℕ, x.Prime → cap < x → excess x + full x < full M
  hM : 1 < M

def MorrillPlatt (base : ℕ) := ∀ n : ℕ, 5040 < n → n ≤ primorial base → Good n

theorem all_supports {base cap M n : ℕ} (h : Estimates base cap M)
    (hn : primorial base < n)
    (hs : n.primeFactors.card ≤ cap.primesLE.card ∨ n ≤ primorial cap) : Good n := by
  obtain ⟨x,hx,hb,hc,he,hp⟩ := choose_support h.prime hn
  have hcap : x ≤ cap := by
    by_contra! hk
    rcases hs with hk' | hk'
    · have hsub := Nat.primesLE_mono hk.le
      have hneq : cap.primesLE ≠ x.primesLE := by
        intro eq
        have hx' := Nat.mem_primesLE.mpr ⟨le_rfl,hx⟩
        rw [← eq] at hx'
        exact hk.not_ge (Nat.mem_primesLE.mp hx').1
      exact hneq (eq_of_subset_of_card_le hsub ((he (h.ordered.trans_lt hk)).symm.le.trans hk'))
    · exact (primorial_strict hx hk).not_ge (hp.trans hk')
  obtain ⟨C⟩ := h.cells x hx hb hcap
  exact support_bound (by omega) hx
    (h.thetaBase.trans_le (theta_mono (Nat.cast_le.mpr hb))) (theta_lower hp) hc C

theorem robin {base cap M n : ℕ} (mp : MorrillPlatt base) (h : Estimates base cap M)
    (hn : 5040 < n)
    (hs : n.primeFactors.card ≤ cap.primesLE.card ∨ n ≤ primorial cap ∨
      ∃ p : ℕ, p.Prime ∧ p^(n.factorization p+1) ≤ M) : Good n := by
  by_cases small : n ≤ primorial base
  · exact mp n hn small
  have hlarge := lt_of_not_ge small
  obtain ⟨x,hx,hb,hc,he,hp⟩ := choose_support h.prime hlarge
  rcases hs with hs|hs|⟨p,pp,pv⟩
  · exact all_supports h hlarge (.inl hs)
  · exact all_supports h hlarge (.inr hs)
  have ht := h.thetaBase.trans_le (theta_mono (Nat.cast_le.mpr hb))
  rcases le_or_gt x cap with hk|hk
  · obtain ⟨C⟩ := h.cells x hx hb hk
    exact support_bound (by omega) hx ht (theta_lower hp) hc C
  · exact remaining (by omega) hx pp (he (h.ordered.trans_lt hk)) ht (theta_lower hp)
      pv h.hM (h.large x hx hk)

def Free (t n : ℕ) := ∀ p : ℕ, p.Prime → n.factorization p < t

theorem free_both {base cap M n t : ℕ} (mp : MorrillPlatt base) (h : Estimates base cap M)
    (hn : 5040 < n) (ht : 2^t ≤ M) (hf : Free t n) : Good n ∧ Lagarias n := by
  have hp := hf 2 Nat.prime_two
  have hpow : 2^(n.factorization 2+1) ≤ M :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hp) ht
  have hg := robin mp h hn (.inr (.inr ⟨2,Nat.prime_two,hpow⟩))
  exact ⟨hg,lagarias_of_robin hn hg⟩

theorem frozen34 {n : ℕ}
    (mp : MorrillPlatt 29996208012611)
    (h : Estimates 29996208012611 ⌊exp (42229795/1000000)⌋₊ 22735417297)
    (hn : 5040 < n) (hf : Free 34 n) : Good n ∧ Lagarias n :=
  free_both mp h hn (by norm_num) hf
end Robin
