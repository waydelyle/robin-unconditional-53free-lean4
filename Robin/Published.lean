import Robin.Compact
import Robin.Powers
import Robin.Zeros
open Real MeasureTheory Filter Topology Chebyshev
noncomputable section
namespace Robin
set_option maxHeartbeats 1600000

-- Weakened published estimates. The only zero data are properties of a
-- common indexing with multiplicities, both signs included.
structure Published : Prop where
  mp : MorrillPlatt 29996208012611
  rs : RS420 29996208012611
  psiUpper : RS12
  buthe : Buthe
  butheUpper : ∀ y : ℝ, 1427 ≤ y → y ≤ 10^19 → theta y ≤ y
  ptCor1 : ∀ y : ℝ, 10^19 ≤ y → log y ≤ 58 → |theta y-y| ≤ √y * (log y)^2 / (8*π)
  fks58 : ∀ y : ℝ, 58 ≤ log y → 0 < y → |theta y-y| ≤ 2.8393/10^11*y
  zeros : ∃ ρ : ℕ → ℂ, (∀ i, (ρ i).re < 1) ∧ PlattTrudgian ρ ∧
    Hadamard ρ ∧ HSW ρ ∧ Nicolas ρ

theorem thetaBracket (a : Published) {x : ℝ} (hx : 29996208012611 ≤ x) :
    theta x ∈ Set.Icc (0.999999*x) (1.000001*x) := by
  have hp : 0 < x := by linarith
  have he := sq_sqrt hp.le
  rcases le_total x (10^19) with h|h
  · have hs := sqrt_base hx
    constructor
    · nlinarith [a.buthe x (by linarith) h]
    · linarith [a.butheUpper x (by linarith) h]
  have hh : |theta x-x| ≤ 0.000001*x := by
    rcases le_total (log x) 58 with hu|hu
    · have h1 := log_base hx
      have h2 : 3000000000 ≤ √x := (le_sqrt (by norm_num) hp.le).mpr (by linarith)
      refine (a.ptCor1 x h hu).trans ?_
      have hpi : (2:ℝ) ≤ π := Real.two_le_pi
      rw [div_le_iff₀ (by positivity)]
      have h3 : (log x)^2 ≤ 58^2 := by nlinarith
      nlinarith only [he,mul_le_mul_of_nonneg_left h3 (sqrt_nonneg x),
        mul_le_mul_of_nonneg_right hpi hp.le,
        mul_le_mul_of_nonneg_right h2 (sqrt_nonneg x)]
    · exact (a.fks58 x hu hp).trans (by linarith)
  constructor <;> linarith [abs_le.mp hh |>.1,abs_le.mp hh |>.2]

theorem oscillation (a : Published) {x : ℝ} (hx : 29996208012611 ≤ x) :
    IntegrableOn osc (Set.Ioi x) ∧
    (∫ t in Set.Ioi x, osc t) ≤ 0.11/(√x*log x)+4/10^12 := by
  obtain ⟨ρ,hs,pt,had,count,nic⟩ := a.zeros
  obtain ⟨hi,J,hJ,h⟩ := nic x hx
  have hz := le_of_tendsto h (Eventually.of_forall (zeroSum hs pt had count hx))
  have hu := log_base hx
  have hp : 0 < x := by linarith
  have hl : 0 < log x := by linarith
  have h1 : 2*amp (log x) ≤ 2.07/log x := by
    unfold amp; field_simp; linarith
  have h2 : 2*amp (log x)*(0.05/√x+5/10^11) ≤ 0.105/(√x*log x)+3.5/10^12 := by
    apply (mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 0.05/√x+5/10^11)).trans
    rw [mul_add]
    apply add_le_add
    · field_simp; norm_num
    · field_simp; linarith
  have h3 : 2/(x*log x) ≤ 0.5/10^12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hx hu (by norm_num) hp.le]
  refine ⟨hi,?_⟩
  linarith only [hz,hJ,h2,h3,div_le_div_of_nonneg_right
    (show (0.105:ℝ) ≤ 0.11 by norm_num) (show 0 ≤ √x*log x by positivity)]

theorem bridge (a : Published) : Estimates 29996208012611 cap34 (2^34) := by
  have hb (x : ℕ) (_ : x.Prime) (hx : 29996208012611 ≤ x) :
      theta x ∈ Set.Icc (compactEnv x).lo (compactEnv x).hi :=
    thetaBracket a (by exact_mod_cast hx)
  refine assemble a.buthe compact_numeric hb ?_
  intro x hp hx
  have h := hb x hp hx
  have hr : 29996208012611 ≤ (x:ℝ) := by exact_mod_cast hx
  have h1 := (compact_numeric.positive x hp hx).trans_le h.1
  have hend := compact_numeric.endpoint x hp hx _ h
  obtain ⟨hi,hp'⟩ := primePowers a.psiUpper hr
  obtain ⟨hj,ho⟩ := oscillation a hr
  refine (cancellation a.rs hp hx h1).trans (add_le_add hend ?_)
  have eq : thetaError = fun t => powers t + osc t := by
    funext t; unfold thetaError powers osc; ring
  rw [eq,integral_add hi hj]
  change _ ≤ 2.14/(√x*log x) + (0.11/(√x*log x)+4/10^12) + 0
  rw [add_zero]
  exact add_le_add hp' ho

theorem theorem_34free_robin (a : Published) {n : ℕ} (hn : 5040 < n) (hf : Free 34 n) :
    Good n := (free_both a.mp (bridge a) hn le_rfl hf).1

theorem theorem_34free_lagarias (a : Published) {n : ℕ} (hn : 5040 < n) (hf : Free 34 n) :
    Lagarias n := lagarias_of_robin hn (theorem_34free_robin a hn hf)
end Robin
