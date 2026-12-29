import Robin.Base
open Finset Real Chebyshev MeasureTheory
noncomputable section
namespace Robin

def mass (n : ℕ) : ℝ := if n.Prime then log n else 0

theorem mass_sum (x : ℝ) : ∑ n ∈ Icc 0 ⌊x⌋₊, mass n = theta x := by
  rw [theta_eq_sum_Icc, sum_filter]
  rfl

theorem abel {a b d : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hl : ∀ t ∈ Set.Icc a b, d*t ≤ theta t) :
    d*(1/a - 1/b) + (theta b-d*b)/b^2 - (theta a-d*a)/a^2 ≤
    ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (1/(n:ℝ)^2)*mass n := by
  let f := fun t : ℝ => 1/t^2
  have der (t : ℝ) (ht : 0 < t) : HasDerivAt f (-2/t^3) t := by
    convert ((hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).pow 2) (show t^2 ≠ 0 by positivity)) using 1
    norm_num
    field_simp
  have cont : IntegrableOn (deriv f) (Set.Icc a b) := by
    refine (show ContinuousOn (fun t : ℝ => -2/t^3) (Set.Icc a b) from
      (by fun_prop (disch := intro x hx; exact pow_ne_zero _ (ha.trans_le hx.1).ne'))).congr ?_ |>.integrableOn_Icc
    intro t ht
    exact (der t (ha.trans_le ht.1)).deriv
  rw [sum_mul_eq_sub_sub_integral_mul mass ha.le hab
    (fun t ht => (der t (ha.trans_le ht.1)).differentiableAt) cont]
  have cg : IntegrableOn (fun t : ℝ => -2*d/t^2) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    fun_prop (disch := intro x hx; exact pow_ne_zero _ (ha.trans_le hx.1).ne')
  have bound := setIntegral_mono_on
    ((integrableOn_mul_sum_Icc mass (m := 0) ha.le cont).mono_set Set.Ioc_subset_Icc_self)
    (cg.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc (by
      intro t ht
      have hp := ha.trans ht.1
      rw [(der t hp).deriv, mass_sum]
      calc
        _ ≤ (-2/t^3)*(d*t) := mul_le_mul_of_nonpos_left (hl t ⟨ht.1.le,ht.2⟩)
          (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
        _ = _ := by field_simp)
  have eq : (∫ t in Set.Ioc a b, -2*d/t^2) = 2*d/b-2*d/a := by
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 2*d/t)
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have hp := ha.trans_le ht.1
      convert (hasDerivAt_const t (2*d)).div (hasDerivAt_id' t) hp.ne' using 1
      ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr cg
  rw [eq] at bound
  rw [mass_sum, mass_sum]
  refine le_trans ?_ (sub_le_sub_left bound _)
  dsimp [f]
  have hb := ha.trans_le hab
  apply le_of_eq
  field_simp
  ring

def weight (s u d : ℝ) (p : ℕ) := min (d * log p / s) (s*u/(p:ℝ)^2)
def prefixMass (s u d x : ℝ) :=
  ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then weight s u d n else 0

theorem add_bin {s u d a b c L : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ c)
    (hl : ∀ t ∈ Set.Icc a b, d*t ≤ theta t)
    (hp : L + c*((theta a-d*a)/a^2) ≤ prefixMass s u d a)
    (hw : ∀ p : ℕ, p.Prime → a < p → (p:ℝ) ≤ b →
      c*(1/(p:ℝ)^2 * log p) ≤ weight s u d p) :
    L + c*d*(1/a-1/b) + c*((theta b-d*b)/b^2) ≤ prefixMass s u d b := by
  let g := fun n : ℕ => if n.Prime then weight s u d n else 0
  have step := mul_le_mul_of_nonneg_left (abel ha hab hl) hc
  rw [Finset.mul_sum] at step
  have hh : c * (d * (1 / a - 1 / b) + (theta b - d*b)/b^2 - (theta a - d*a)/a^2) ≤
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g n := by
    refine step.trans (sum_le_sum ?_)
    intro p h
    obtain ⟨h1,h2⟩ := mem_Ioc.mp h
    by_cases hpr : p.Prime
    · simpa [mass,g,hpr] using hw p hpr (Nat.floor_lt ha.le |>.mp h1)
        ((Nat.le_floor_iff (ha.le.trans hab)).mp h2)
    · simp [mass,g,hpr]
  have uni : Icc 0 ⌊a⌋₊ ∪ Ioc ⌊a⌋₊ ⌊b⌋₊ = Icc 0 ⌊b⌋₊ := by
    ext n
    simp only [mem_union,mem_Icc,mem_Ioc]
    have := Nat.floor_mono hab
    omega
  have dis : Disjoint (Icc 0 ⌊a⌋₊) (Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    exact disjoint_left.mpr fun p h k => (mem_Ioc.mp k).1.not_ge (mem_Icc.mp h).2
  change _ ≤ ∑ n ∈ Icc 0 ⌊b⌋₊, g n
  rw [← uni, sum_union dis]
  change _ ≤ prefixMass s u d a + _
  linarith only [hp,hh]

-- The second index is the coefficient available at the right boundary.
inductive Partition (s u d : ℝ) : ℝ → ℝ → ℝ → Prop
| start (r : ℝ) (hr : 0 < r) (small : d*r^2*log (r*s) ≤ u)
    (low : d*(r*s) ≤ theta (r*s)) : Partition s u d r (d*r^2) (d^2*r)
| step {r c L : ℝ} (old : Partition s u d r c L) (b w : ℝ) (hr : 0 < r)
    (hb : r ≤ b) (hw : 0 ≤ w) (hwc : w ≤ c) (hwr : w ≤ d*r^2)
    (hwb : w*log (b*s) ≤ u) (low : ∀ t ∈ Set.Icc (r*s) (b*s), d*t ≤ theta t) :
    Partition s u d b w (L+d*w*(1/r-1/b))

theorem telescope {s u d r c L : ℝ} (hs : 0 < s) (hd : 0 < d)
    (cert : Partition s u d r c L) :
    ∀ z, 0 ≤ z → z ≤ c →
    L + (z*s)*((theta (r*s)-d*(r*s))/(r*s)^2) ≤ prefixMass s u d (r*s) := by
  induction cert with
  | start r hr small low =>
    intro z hz hzc
    have hl : d/s*theta (r*s) ≤ prefixMass s u d (r*s) := by
      rw [← mass_sum, mul_sum]
      apply sum_le_sum
      intro p hp
      by_cases h : p.Prime
      · have hp0 : (0:ℝ) < p := by exact_mod_cast h.pos
        have hp1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
        have hpr := (Nat.le_floor_iff (mul_pos hr hs).le).mp (mem_Icc.mp hp).2
        simp only [mass, ite_eq_left h, weight]
        apply le_min (le_of_eq (by ring))
        rw [le_div_iff₀ (by positivity)]
        have he : d * (p:ℝ)^2 * log p ≤ d * (r*s)^2 * log (r*s) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp0.le hpr 2) hd.le)
            (log_le_log hp0 hpr) (log_pos hp1).le (by positivity)
        field_simp
        nlinarith only [he, mul_le_mul_of_nonneg_right small (sq_nonneg s)]
      · simp [mass,h]
    refine le_trans ?_ hl
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hzc hs.le)
      (div_nonneg (sub_nonneg.mpr low) (sq_nonneg _))) _) ?_
    apply le_of_eq
    field_simp
    ring
  | @step r c L old b w hr hb hw hwc hwr hwb low ih =>
    intro z hz hzc
    have hbs := mul_le_mul_of_nonneg_right hb hs.le
    have h := add_bin (mul_pos hr hs) hbs (mul_nonneg hw hs.le) low (ih w hw hwc) (by
      intro p hp hpa hpb
      have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
      have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
      unfold weight
      apply le_min
      · have hw' : w*s^2 ≤ d*(p:ℝ)^2 := by
          calc
            _ ≤ d*r^2*s^2 := mul_le_mul_of_nonneg_right hwr (sq_nonneg _)
            _ = d*(r*s)^2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hpa.le 2) hd.le
        field_simp
        nlinarith only [mul_le_mul_of_nonneg_right hw' (log_pos hp1).le]
      · have hl := (mul_le_mul_of_nonneg_left (log_le_log hp0 hpb) hw).trans hwb
        field_simp
        nlinarith only [hl, mul_le_mul_of_nonneg_left hl hs.le])
    have hbp := hr.trans_le hb
    have he : w*s*d*(1/(r*s)-1/(b*s)) = d*w*(1/r-1/b) := by field_simp
    rw [he] at h
    have hn := low (b*s) ⟨hbs,le_rfl⟩
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hzc hs.le)
      (div_nonneg (sub_nonneg.mpr hn) (sq_nonneg _))) _) h

theorem partition_loss {s u d r c L : ℝ} (hs : 0 < s) (hd : 0 < d)
    (cert : Partition s u d r c L) :
    L ≤ ∑ p ∈ Nat.primesLE ⌊r*s⌋₊, weight s u d p := by
  have hc : 0 ≤ c := by cases cert with
    | start => positivity
    | step _ _ _ _ _ hw => exact hw
  have h := telescope hs hd cert 0 le_rfl hc
  simpa [prefixMass, Nat.primesLE_eq_filter_Icc_zero, sum_filter] using h
end Robin
