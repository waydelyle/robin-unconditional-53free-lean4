import Robin.Analytic
open Real Chebyshev
noncomputable section
namespace Robin

-- Purely real inequalities for a list of bins. The second index is the
-- largest coefficient allowed for the next bin.
inductive Mesh (s u d : ℝ) : ℝ → ℝ → ℝ → Prop
| start (r : ℝ) (hr : 0 < r) (small : d*r^2*log (r*s) ≤ u)
    (ha : 1427 ≤ r*s) (hb : r*s ≤ 10^19) (hd : 1.95 < (1-d)*√(r*s)) :
    Mesh s u d r (d*r^2) (d^2*r)
| step {r c L : ℝ} (old : Mesh s u d r c L) (b w : ℝ) (hr : 0 < r)
    (hb : r ≤ b) (hw : 0 ≤ w) (hwc : w ≤ c) (hwr : w ≤ d*r^2)
    (hwb : w*log (b*s) ≤ u) (ha : 1427 ≤ r*s) (hend : b*s ≤ 10^19)
    (hd : 1.95 < (1-d)*√(r*s)) : Mesh s u d b w (L+d*w*(1/r-1/b))

theorem Mesh.certify {s u d b c L : ℝ} (buthe : Buthe) (h : Mesh s u d b c L) :
    Partition s u d b c L := by
  induction h with
  | start r hr h ha hb hd =>
    exact .start r hr h (buthe_cell buthe ha hb hd _ ⟨le_rfl,le_rfl⟩)
  | step _ b w hr hb hw hwc hwr hwb ha hend hd ih =>
    exact .step ih b w hr hb hw hwc hwr hwb (buthe_cell buthe ha hend hd)

structure Envelope where
  B : ℝ
  P : ℝ
  O : ℝ
  Q : ℝ
  H : ℝ
  lo : ℝ
  hi : ℝ

def Envelope.bound (E : Envelope) := E.H + (E.P + E.O + E.Q)

structure CellNumbers (x : ℕ) (E : Envelope) where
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
  deriv : ∀ T ∈ Set.Icc E.lo E.hi, d/(s^2*log x) * ((T+K*s)*log (T+K*s)) ≤ 1
  bins : Mesh s (log x) d b c L
  margin : s*log x*E.bound < min L (d*K)

structure Numeric (base cap M : ℕ) (env : ℕ → Envelope) : Prop where
  prime : base.Prime
  ordered : base ≤ cap
  cutoff : 1 < M
  positive : ∀ x : ℕ, x.Prime → base ≤ x → 1 < (env x).lo
  endpoint : ∀ x : ℕ, x.Prime → base ≤ x → ∀ T ∈ Set.Icc (env x).lo (env x).hi,
    boundary (log x) (T/x) ≤ (env x).H
  cells : ∀ x : ℕ, x.Prime → base ≤ x → x ≤ cap → Nonempty (CellNumbers x (env x))
  far : ∀ x : ℕ, x.Prime → cap < x → (env x).bound + full base < full M

theorem assemble {base cap M : ℕ} {env : ℕ → Envelope}
    (buthe : Buthe) (n : Numeric base cap M env)
    (bracket : ∀ x : ℕ, x.Prime → base ≤ x → theta x ∈ Set.Icc (env x).lo (env x).hi)
    (he : ∀ x : ℕ, x.Prime → base ≤ x → excess x ≤ (env x).bound) : Estimates base cap M := by
  have hx (x : ℕ) (h : x.Prime) (k : base ≤ x) : 1 < theta x :=
    (n.positive x h k).trans_le (bracket x h k).1
  refine ⟨n.prime,n.ordered,hx base n.prime le_rfl,?_,?_,n.cutoff⟩
  · intro x h k hh
    obtain ⟨D⟩ := n.cells x h k hh
    exact ⟨⟨D.s,D.d,D.K,D.b,D.c,D.L,D.hs,D.hx,D.hd,D.hd',D.hK,D.hb,D.cut,
      D.deriv _ (bracket x h k),Mesh.certify buthe D.bins,
      (mul_le_mul_of_nonneg_left (he x h k) (mul_pos D.hs (log_pos (gp h))).le).trans_lt
        D.margin⟩⟩
  · intro x h hh
    have hb := n.ordered.trans hh.le
    exact (add_le_add (he x h hb) (full_mono n.prime hb)).trans_lt (n.far x h hh)

end Robin
