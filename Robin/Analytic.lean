import Robin.Main
open Finset Real Chebyshev MeasureTheory
noncomputable section
namespace Robin

def correction (p : ℕ) := if p.Prime then full p - 1/(p:ℝ) else 0
def kernel (t : ℝ) := (1+log t)/(t^2*(log t)^2)
def thetaError (t : ℝ) := (t-theta t)*kernel t
def osc (t : ℝ) := (t-psi t)*kernel t
def powers (t : ℝ) := (psi t-theta t)*kernel t
def boundary (u z : ℝ) := (z-1)/u - log (1 + log z/u)

-- Rosser-Schoenfeld (4.20), with the defining constant B expanded.
structure RS420 (base : ℕ) : Prop where
  convergence : Summable correction
  identity : ∀ x : ℕ, x.Prime → base ≤ x →
    (∑ p ∈ x.primesLE, 1/(p:ℝ)) =
      log (log x) + (eulerMascheroniConstant - ∑' p, correction p) +
      (theta x/x-1)/log x + ∫ t in Set.Ioi (x:ℝ), thetaError t

theorem cancellation {base x : ℕ} (rs : RS420 base) (hx : x.Prime)
    (hb : base ≤ x) (ht : 1 < theta x) :
    excess x ≤ boundary (log x) (theta x/x) + ∫ t in Set.Ioi (x:ℝ), thetaError t := by
  have hc := rs.convergence.sum_le_tsum x.primesLE (by
    intro p _
    unfold correction
    split
    next h =>
      have hz := cost_lb h 0
      rw [pow_one,cost_zero] at hz
      exact sub_nonneg.mpr hz
    next => exact le_rfl)
  have hsum : (∑ p ∈ x.primesLE, correction p) =
      total x - ∑ p ∈ x.primesLE, 1/(p:ℝ) := by
    rw [total,← sum_sub_distrib]
    exact sum_congr rfl fun p h => ite_eq_left (Nat.prime_of_mem_primesLE h)
  have xu := gp hx
  have hx0 : (0:ℝ) < x := by linarith
  have hu := log_pos xu
  have ht0 : 0 < theta x := by linarith
  have eq : 1 + log (theta x/x)/log x = log (theta x)/log x := by
    rw [log_div ht0.ne' hx0.ne']
    field_simp
    ring
  rw [hsum,rs.identity x hx hb] at hc
  rw [excess,boundary,eq,log_div (log_pos ht).ne' hu.ne']
  linarith only [hc]

-- B may depend on x. B=x also permits a pure remote bound.
structure Integrals (x : ℕ) (B powerBound oscBound remoteBound : ℝ) : Prop where
  order : (x:ℝ) ≤ B
  oscInt : IntegrableOn osc (Set.Ioc (x:ℝ) B)
  powerInt : IntegrableOn powers (Set.Ioc (x:ℝ) B)
  remoteInt : IntegrableOn thetaError (Set.Ioi B)
  primePowers : (∫ t in Set.Ioc (x:ℝ) B, powers t) ≤ powerBound
  oscillation : (∫ t in Set.Ioc (x:ℝ) B, osc t) ≤ oscBound
  remote : (∫ t in Set.Ioi B, thetaError t) ≤ remoteBound

theorem kernel_split {x : ℕ} {B P O Q : ℝ} (h : Integrals x B P O Q) :
    (∫ t in Set.Ioi (x:ℝ), thetaError t) ≤ P + O + Q := by
  have eq : thetaError = fun t => osc t + powers t := by
    funext t
    unfold thetaError osc powers
    ring
  have hi : IntegrableOn thetaError (Set.Ioc (x:ℝ) B) := by
    rw [eq]
    exact h.oscInt.add h.powerInt
  have un : Set.Ioi (x:ℝ) = Set.Ioc (x:ℝ) B ∪ Set.Ioi B := by
    have ho := h.order
    ext t
    simp only [Set.mem_Ioi,Set.mem_union,Set.mem_Ioc]
    grind
  have dis : Disjoint (Set.Ioc (x:ℝ) B) (Set.Ioi B) :=
    Set.disjoint_left.mpr fun _ hu hv => (not_lt.mpr hu.2) hv
  rw [un,setIntegral_union dis measurableSet_Ioi hi h.remoteInt]
  refine add_le_add ?_ h.remote
  rw [eq,integral_add h.oscInt h.powerInt,add_comm]
  exact add_le_add h.primePowers h.oscillation

theorem primorial_bound {base x : ℕ} {B P O Q H : ℝ} (rs : RS420 base)
    (hx : x.Prime) (hb : base ≤ x) (ht : 1 < theta x)
    (h : Integrals x B P O Q) (hh : boundary (log x) (theta x/x) ≤ H) :
    excess x ≤ H + (P + O + Q) :=
  (cancellation rs hx hb ht).trans (add_le_add hh (kernel_split h))

def Buthe := ∀ t : ℝ, 1427 ≤ t → t ≤ 10^19 → t - 1.95*√t ≤ theta t

theorem buthe_cell (buthe : Buthe) {a b d : ℝ} (ha : 1427 ≤ a) (hb : b ≤ 10^19)
    (hd : 1.95 < (1-d)*√a) : ∀ t ∈ Set.Icc a b, d*t ≤ theta t := by
  intro t ht
  have hat := ha.trans ht.1
  have ht0 : 0 ≤ t := by linarith
  have hd' : 0 ≤ 1-d := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le (sqrt_nonneg a)
    linarith
  have hi := hd.le.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ht.1) hd')
  have hj := mul_le_mul_of_nonneg_right hi (sqrt_nonneg t)
  apply le_trans _ (buthe t hat (ht.2.trans hb))
  nlinarith only [hj,congrArg (fun y => (1-d)*y) (sq_sqrt ht0)]

end Robin
