import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
open Finset Real Chebyshev
noncomputable section
namespace Robin
def ratio (n : ℕ) := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) / n
def Good (n : ℕ) := ratio n < exp eulerMascheroniConstant * log (log n)
def Lagarias (n : ℕ) := ((ArithmeticFunction.sigma 1 n : ℕ) : ℝ) ≤
  (harmonic n : ℝ) + exp (harmonic n) * log (harmonic n)
theorem lagarias_of_robin {n : ℕ} (hn : 5040 < n) (h : Good n) : Lagarias n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc := eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  simp only [eulerMascheroniSeq', show n ≠ 0 by omega, ite_false] at hc
  have hl : 1 < log (n : ℝ) := (lt_log_iff_exp_lt hp).2
    (exp_one_lt_d9.trans (by have : (5040 : ℝ) < n := by exact_mod_cast hn
                             linarith))
  have ha := one_half_lt_eulerMascheroniConstant
  have hh : log n < (harmonic n : ℝ) := by linarith
  have he : exp eulerMascheroniConstant * n ≤ exp (harmonic n) := by
    conv_lhs => rhs; rw [← exp_log hp]
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  unfold Good ratio at h
  unfold Lagarias
  refine ((div_lt_iff₀ hp).mp h).le.trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul he (log_le_log (by linarith) hh.le)
    (log_nonneg hl.le) (exp_pos _).le).trans (le_add_of_nonneg_left (show 0 ≤ (harmonic n : ℝ) by linarith))

theorem loglog_gain {T z U w : ℝ} (hT : 1 < T) (hz : 0 ≤ z)
    (hU : T + z ≤ U) (hw : 0 < w) (hb : w * (U * log U) ≤ 1) :
    w * z ≤ log (log (T + z)) - log (log T) := by
  have ht : 0 < T := by linarith
  have ht' : 1 < T + z := by linarith
  have h1 := log_pos hT
  have h2 := log_pos ht'
  have aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
      (b-a)/b ≤ log b - log a := by
    have hh := log_le_sub_one_of_pos (div_pos ha hb)
    rw [log_div ha.ne' hb.ne'] at hh
    rw [sub_div, div_self hb.ne']
    linarith
  have hp : 0 < T + z := by linarith
  apply le_trans _ (aux h1 h2)
  rw [le_div_iff₀ h2]
  have hh := aux ht hp
  rw [add_sub_cancel_left] at hh
  apply le_trans _ hh
  rw [le_div_iff₀ hp]
  have hu : w * ((T + z) * log (T + z)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (mul_le_mul hU (log_le_log hp hU)
      h2.le (hp.le.trans hU)) hw.le) hb
  nlinarith only [mul_le_mul_of_nonneg_right hu hz]

end Robin
