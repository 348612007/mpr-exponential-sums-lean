/-
Copyright (c) 2026 The Goldbach formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

set_option maxHeartbeats 8000000

/-!
# Mellin bounds for smooth weights supported on [1/2, 5/2]

This file states and partly proves Lemma 3.1 of arXiv:2608.14777.

For a smooth compactly supported weight `w` with `tsupport w ⊆ [1/2, 5/2]`,
`x > 0` and `ε ≥ 0` we define

`W w x ε s = ∫_0^∞ w (u / x) * e (u * ε) * u ^ (s - 1) du`,  `e(u) = exp(2 π i u)`,

and record the four bounds of the lemma: the large-`|t|` bound, the small-`t`
bound, the bound away from the saddle point, and the saddle-point bound.

The elementary parts (support, integrability, continuity in `s`, the change of
variables formula, and the integration-by-parts identity) are proved.  The four
oscillatory bounds are stated precisely; their proofs require van der Corput
estimates for oscillatory integrals which are not available in Mathlib and are
left as documented `sorry`s.
-/

open MeasureTheory Set Filter
open scoped Topology Interval ContDiff

namespace Conjectures.Goldbach.MPR

noncomputable section

/-! ## The additive character `e(u) = exp(2 π i u)` -/

/-- The additive character `e(u) = exp(2 π i u)`. -/
def e (u : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * u) * Complex.I)

@[simp]
lemma e_zero : e 0 = 1 := by simp [e]

lemma e_add (u v : ℝ) : e (u + v) = e u * e v := by
  rw [e, e, e, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_neg (u : ℝ) : e (-u) = (e u)⁻¹ := by
  rw [e, e, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

@[simp]
lemma norm_e (u : ℝ) : ‖e u‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

lemma continuous_e : Continuous e := by
  unfold e
  fun_prop

lemma contDiff_e : ContDiff ℝ ∞ e := by
  unfold e
  have h1 : ContDiff ℝ ∞ (fun u : ℝ => (↑(2 * Real.pi * u) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => 2 * Real.pi * u)
  exact Complex.contDiff_exp.comp (h1.mul contDiff_const)

lemma hasDerivAt_e (x ε u : ℝ) :
    HasDerivAt (fun v : ℝ => e (v * x * ε))
      ((2 * Real.pi * Complex.I * x * ε) * e (u * x * ε)) u := by
  unfold e
  have hreal : HasDerivAt (fun v : ℝ => (2 * Real.pi * (v * x * ε) : ℝ)) (2 * Real.pi * (x * ε)) u := by
    have h := (hasDerivAt_id u).mul_const (x * ε)
    have h2 := h.const_mul (2 * Real.pi)
    simpa [mul_assoc] using h2
  have harg : HasDerivAt (fun v : ℝ => (↑(2 * Real.pi * (v * x * ε)) : ℂ) * Complex.I)
      ((↑(2 * Real.pi * (x * ε)) : ℂ) * Complex.I) u := by
    simpa using hreal.ofReal_comp.mul_const Complex.I
  have hexp := harg.cexp
  convert hexp using 1
  push_cast
  ring_nf

lemma deriv_mul_e {w : ℝ → ℂ} {u x ε : ℝ} (hw : DifferentiableAt ℝ w u) :
    deriv (fun v : ℝ => w v * e (v * x * ε)) u =
      deriv w u * e (u * x * ε) +
        w u * ((2 * Real.pi * Complex.I * x * ε) * e (u * x * ε)) := by
  have h := hw.hasDerivAt.mul (hasDerivAt_e x ε u)
  have h' : HasDerivAt (fun v : ℝ => w v * e (v * x * ε))
      (deriv w u * e (u * x * ε) +
        w u * ((2 * Real.pi * Complex.I * x * ε) * e (u * x * ε))) u := by
    convert h using 1
  exact h'.deriv


/-! ## Admissible weights and the Mellin transform `W` -/

/-- Admissible weights for Lemma 3.1.

`w` is smooth, supported on `[1/2, 5/2]`, vanishes outside the *open* interval
(this harmless strengthening makes all boundary terms in integration by parts
vanish), and its `j`-th derivative is bounded by `C j`. -/
structure IsMellinWeight (w : ℝ → ℂ) (C : ℕ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ w
  support_subset : tsupport w ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2)
  vanish_outside : ∀ u : ℝ, u ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) → w u = 0
  deriv_bound : ∀ (j : ℕ) (u : ℝ), ‖iteratedDeriv j w u‖ ≤ C j

/-- The Mellin transform `W_{x,ε}(s) = ∫_0^∞ w(u/x) e(uε) u^{s-1} du`. -/
def W (w : ℝ → ℂ) (x ε : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), w (u / x) * e (u * ε) * (u : ℂ) ^ (s - 1)

/-- The integrand of `W`. -/
def WIntegrand (w : ℝ → ℂ) (x ε : ℝ) (s : ℂ) (u : ℝ) : ℂ :=
  w (u / x) * e (u * ε) * (u : ℂ) ^ (s - 1)

lemma W_eq_integral (w : ℝ → ℂ) (x ε : ℝ) (s : ℂ) :
    W w x ε s = ∫ u in Set.Ioi (0 : ℝ), WIntegrand w x ε s u := rfl

/-! ## Support, continuity and integrability of the integrand -/

lemma WIntegrand_eq_zero_of_notMem {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) {s : ℂ} {u : ℝ}
    (hu : u ∉ Set.Ioo (x / 2) (5 * x / 2)) :
    WIntegrand w x ε s u = 0 := by
  have hux : u / x ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
    intro h
    apply hu
    constructor
    · have h' : (1 / 2 : ℝ) * x < u := by
        have h'' := mul_lt_mul_of_pos_right h.1 hx
        rwa [div_mul_cancel₀ u hx.ne'] at h''
      linarith
    · have h' : u < (5 / 2 : ℝ) * x := by
        have h'' := mul_lt_mul_of_pos_right h.2 hx
        rwa [div_mul_cancel₀ u hx.ne'] at h''
      linarith
  simp only [WIntegrand, hw.vanish_outside (u / x) hux, zero_mul]

lemma tsupport_WIntegrand_subset {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (s : ℂ) :
    tsupport (WIntegrand w x ε s) ⊆ Set.Icc (x / 2) (5 * x / 2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  by_contra hmem
  exact hu (WIntegrand_eq_zero_of_notMem hw hx (fun h => hmem (Set.Ioo_subset_Icc_self h)))

lemma continuousOn_WIntegrand {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (s : ℂ) :
    ContinuousOn (WIntegrand w x ε s) (Set.Icc (x / 2) (5 * x / 2)) := by
  have hpos : ∀ u ∈ Set.Icc (x / 2) (5 * x / 2), 0 < u := by
    intro u hu
    have hx2 : 0 < x / 2 := by positivity
    linarith [hu.1]
  have h1 : ContinuousOn (fun u : ℝ => w (u / x)) (Set.Icc (x / 2) (5 * x / 2)) :=
    (hw.contDiff.continuous.comp (by fun_prop : Continuous fun u : ℝ => u / x)).continuousOn
  have h2 : ContinuousOn (fun u : ℝ => e (u * ε)) (Set.Icc (x / 2) (5 * x / 2)) :=
    (continuous_e.comp (by fun_prop : Continuous fun u : ℝ => u * ε)).continuousOn
  have h3 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1)) (Set.Icc (x / 2) (5 * x / 2)) :=
    (Complex.continuous_ofReal.continuousOn).cpow_const
      (fun u hu => Complex.ofReal_mem_slitPlane.2 (hpos u hu))
  exact (h1.mul h2).mul h3

lemma integrableOn_WIntegrand {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (s : ℂ) :
    IntegrableOn (WIntegrand w x ε s) (Set.Ioi (0 : ℝ)) := by
  set K : Set ℝ := Set.Icc (x / 2) (5 * x / 2) with hK
  have hKmeas : MeasurableSet K := measurableSet_Icc
  have hIntK : IntegrableOn (WIntegrand w x ε s) K :=
    (continuousOn_WIntegrand hw hx s).integrableOn_compact isCompact_Icc
  have hzero : IntegrableOn (WIntegrand w x ε s) (Set.Ioi (0 : ℝ) \ K) := by
    have h0 : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Ioi (0 : ℝ) \ K) := integrableOn_zero
    refine h0.congr_fun ?_ (measurableSet_Ioi.diff hKmeas)
    intro u hu
    exact (WIntegrand_eq_zero_of_notMem hw hx (fun hmem => hu.2 (Set.Ioo_subset_Icc_self hmem))).symm
  have hsubset : K ⊆ Set.Ioi (0 : ℝ) := by
    intro u hu
    have hx2 : 0 < x / 2 := by positivity
    exact lt_of_lt_of_le hx2 hu.1
  have hunion : K ∪ (Set.Ioi (0 : ℝ) \ K) = Set.Ioi (0 : ℝ) := by
    ext u
    constructor
    · rintro (hu | ⟨hu, _⟩)
      · exact hsubset hu
      · exact hu
    · intro hu
      by_cases hmem : u ∈ K
      · exact Or.inl hmem
      · exact Or.inr ⟨hu, hmem⟩
  have h := hIntK.union hzero
  rwa [hunion] at h

/-! ## Change of variables: the scaled form of the Mellin transform -/

/-- Change of variables `u = x v` in the definition of `W`. -/
theorem W_eq_scaled {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (s : ℂ) :
    W w x ε s =
      (x : ℂ) ^ s * ∫ u in (1 / 2 : ℝ)..(5 / 2),
        w u * e (u * x * ε) * (u : ℂ) ^ (s - 1) := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hg : ∀ v ∈ Set.Ioi (0 : ℝ),
      WIntegrand w x ε s (x * v) =
        (x : ℂ) ^ (s - 1) * (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) := by
    intro v hv
    have hvpos : 0 < v := hv
    simp only [WIntegrand]
    rw [show x * v / x = v by field_simp]
    rw [show (↑(x * v) : ℂ) = (x : ℂ) * (v : ℂ) by push_cast; ring]
    rw [Complex.mul_cpow_ofReal_nonneg hx.le hvpos.le]
    have he : e (x * v * ε) = e (v * x * ε) := by
      congr 1
      ring
    rw [he]
    ring
  have hcomp := integral_comp_mul_left_Ioi' (g := WIntegrand w x ε s) (a := 0) (b := x) hx
  have hcomp' : x • (∫ v in Set.Ioi (0 : ℝ), WIntegrand w x ε s (x * v)) = W w x ε s := by
    simpa [W, WIntegrand] using hcomp
  have hW : W w x ε s =
      (x : ℂ) * ∫ v in Set.Ioi (0 : ℝ), WIntegrand w x ε s (x * v) := by
    rw [← hcomp']
    simp [Complex.real_smul]
  have hJ : (∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) =
      ∫ v in (1 / 2 : ℝ)..(5 / 2), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) := by
    have hzero : ∀ v : ℝ, v ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) →
        w v * e (v * x * ε) * (v : ℂ) ^ (s - 1) = 0 := by
      intro v hv
      rw [hw.vanish_outside v hv, zero_mul, zero_mul]
    have h1 : (∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) =
        ∫ v : ℝ, (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
        (fun v hv => hzero v (fun h => hv (show (0 : ℝ) < v from by linarith [h.1])))
    have h2 : (∫ v in (1 / 2 : ℝ)..(5 / 2), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) =
        ∫ v : ℝ, (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc (1 / 2 : ℝ) (5 / 2))
        (fun v hv => hzero v (fun h => hv ⟨h.1, le_of_lt h.2⟩))
    rw [h1, h2]
  have hxpow : (x : ℂ) * (x : ℂ) ^ (s - 1) = (x : ℂ) ^ s := by
    have h := Complex.cpow_add (x := (x : ℂ)) (s - 1) 1 hxne
    rw [Complex.cpow_one, show s - 1 + 1 = s by ring] at h
    rw [mul_comm, ← h]
  have hIntEq : (∫ v in Set.Ioi (0 : ℝ), WIntegrand w x ε s (x * v)) =
      ∫ v in Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ (s - 1) * (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) :=
    setIntegral_congr_fun measurableSet_Ioi hg
  have hStep2 : (x : ℂ) * ∫ v in Set.Ioi (0 : ℝ), WIntegrand w x ε s (x * v) =
      (x : ℂ) * ((x : ℂ) ^ (s - 1) *
        ∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) := by
    rw [hIntEq, integral_const_mul]
  calc W w x ε s
      = (x : ℂ) * ∫ v in Set.Ioi (0 : ℝ), WIntegrand w x ε s (x * v) := hW
    _ = (x : ℂ) * ((x : ℂ) ^ (s - 1) *
          ∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1))) := hStep2
    _ = ((x : ℂ) * (x : ℂ) ^ (s - 1)) *
          ∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) := by
          ring
    _ = (x : ℂ) ^ s *
          ∫ v in Set.Ioi (0 : ℝ), (w v * e (v * x * ε) * (v : ℂ) ^ (s - 1)) := by
          rw [hxpow]
    _ = (x : ℂ) ^ s * ∫ u in (1 / 2 : ℝ)..(5 / 2),
          w u * e (u * x * ε) * (u : ℂ) ^ (s - 1) := by rw [hJ]



/-- If a smooth weight vanishes to the left of a point and its derivative is continuous there,
then the derivative vanishes at that point. -/
lemma deriv_eq_zero_of_eventually_zero_left {w : ℝ → ℂ} {a : ℝ}
    (hcont : ContinuousAt (deriv w) a) (hzero : ∀ v : ℝ, v < a → deriv w v = 0) :
    deriv w a = 0 := by
  have hev : deriv w =ᶠ[𝓝[<] a] (fun _ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with v hv using hzero v hv
  have hleft : Tendsto (deriv w) (𝓝[<] a) (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' hev.symm
  have hcont' : Tendsto (deriv w) (𝓝[<] a) (𝓝 (deriv w a)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont' hleft

lemma deriv_eq_zero_of_eventually_zero_right {w : ℝ → ℂ} {a : ℝ}
    (hcont : ContinuousAt (deriv w) a) (hzero : ∀ v : ℝ, a < v → deriv w v = 0) :
    deriv w a = 0 := by
  have hev : deriv w =ᶠ[𝓝[>] a] (fun _ => (0 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with v hv using hzero v hv
  have hright : Tendsto (deriv w) (𝓝[>] a) (𝓝 (0 : ℂ)) :=
    tendsto_const_nhds.congr' hev.symm
  have hcont' : Tendsto (deriv w) (𝓝[>] a) (𝓝 (deriv w a)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hcont' hright

lemma IsMellinWeight.deriv {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C) :
    IsMellinWeight (_root_.deriv w) (fun j => C (j + 1)) where
  contDiff := by
    exact (contDiff_infty_iff_deriv (𝕜 := ℝ) (f := w)).mp hw.contDiff |>.2
  support_subset := tsupport_deriv_subset.trans hw.support_subset
  vanish_outside := by
    intro u hu
    have hd : ContDiff ℝ ∞ (_root_.deriv w) := by
      exact (contDiff_infty_iff_deriv (𝕜 := ℝ) (f := w)).mp hw.contDiff |>.2
    have hcont : Continuous (_root_.deriv w) := hd.continuous
    rcases lt_or_ge u (1 / 2) with h | h
    · exact deriv_of_notMem_tsupport (fun hmem => by linarith [(hw.support_subset hmem).1])
    rcases eq_or_lt_of_le h with h' | h'
    · subst h'
      refine deriv_eq_zero_of_eventually_zero_left hcont.continuousAt (fun v hv => ?_)
      exact deriv_of_notMem_tsupport (fun hmem => by linarith [(hw.support_subset hmem).1])
    rcases lt_or_ge u (5 / 2) with h2 | h2
    · exact absurd ⟨h', h2⟩ hu
    rcases eq_or_lt_of_le h2 with h3 | h3
    · subst h3
      refine deriv_eq_zero_of_eventually_zero_right hcont.continuousAt (fun v hv => ?_)
      exact deriv_of_notMem_tsupport (fun hmem => by linarith [(hw.support_subset hmem).2])
    · exact deriv_of_notMem_tsupport (fun hmem => by linarith [(hw.support_subset hmem).2])
  deriv_bound := by
    intro j u
    rw [← iteratedDeriv_succ']
    exact hw.deriv_bound (j + 1) u

/-! ## Integration by parts -/


/-- W as an integral over the fixed interval [x/2, 5x/2]; this only needs the
weight to vanish strictly outside (1/2, 5/2). -/
lemma W_eq_interval {w : ℝ → ℂ} {x ε : ℝ} (hx : 0 < x) (s : ℂ)
    (hvan : ∀ v : ℝ, v < 1 / 2 ∨ 5 / 2 < v → w v = 0) :
    W w x ε s = ∫ u in (x / 2)..(5 * x / 2), w (u / x) * e (u * ε) * (u : ℂ) ^ (s - 1) := by
  let f : ℝ → ℂ := fun u => w (u / x) * e (u * ε) * (u : ℂ) ^ (s - 1)
  have hzero : ∀ u : ℝ, u ∉ Set.Icc (x / 2) (5 * x / 2) → f u = 0 := by
    intro u hu
    have hux : u / x < 1 / 2 ∨ 5 / 2 < u / x := by
      rcases not_and_or.mp hu with h | h
      · left
        have hle : u < x / 2 := not_le.mp h
        rw [div_lt_iff₀ hx]
        linarith
      · right
        have hle : 5 * x / 2 < u := not_le.mp h
        rw [lt_div_iff₀ hx]
        linarith
    simp only [f, hvan (u / x) hux, zero_mul]
  have h1 : W w x ε s = ∫ u : ℝ, f u := by
    rw [W]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioi (0 : ℝ))
      (fun u hu => hzero u (fun hmem => hu (show (0 : ℝ) < u from by linarith [hmem.1, hx])))
  have h2 : (∫ u : ℝ, f u) = ∫ u in Set.Icc (x / 2) (5 * x / 2), f u :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (x / 2) (5 * x / 2))
      (fun u hu => hzero u hu)).symm
  have h3 : (∫ u in Set.Icc (x / 2) (5 * x / 2), f u) =
      ∫ u in Set.Ioc (x / 2) (5 * x / 2), f u := integral_Icc_eq_integral_Ioc
  have h4 : (∫ u in Set.Ioc (x / 2) (5 * x / 2), f u) =
      ∫ u in (x / 2)..(5 * x / 2), f u :=
    (intervalIntegral.integral_of_le (by nlinarith [hx] : x / 2 ≤ 5 * x / 2)).symm
  rw [h1, h2, h3, h4]

lemma deriv_scaled_mul_e {w : ℝ → ℂ} {x ε u : ℝ} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w (u / x)) :
    deriv (fun v : ℝ => w (v / x) * e (v * ε)) u =
      (1 / x) * deriv w (u / x) * e (u * ε) +
        w (u / x) * ((2 * Real.pi * Complex.I * ε) * e (u * ε)) := by
  have hinner : HasDerivAt (fun v : ℝ => w (v / x)) ((1 / x) * deriv w (u / x)) u := by
    have h := hw.hasDerivAt.scomp (x := u) (h := fun v : ℝ => v / x)
      ((hasDerivAt_id u).div_const x)
    simpa [Function.comp_def, Complex.real_smul, mul_comm, one_div] using h
  have he : HasDerivAt (fun v : ℝ => e (v * ε)) ((2 * Real.pi * Complex.I * ε) * e (u * ε)) u := by
    simpa [mul_assoc] using hasDerivAt_e 1 ε u
  have h := hinner.mul he
  have h' : HasDerivAt (fun v : ℝ => w (v / x) * e (v * ε))
      ((1 / x) * deriv w (u / x) * e (u * ε) +
        w (u / x) * ((2 * Real.pi * Complex.I * ε) * e (u * ε))) u := by
    convert h using 1
  exact h'.deriv

/-- The basic integration-by-parts identity in the scaled variable:
differentiating u^s and integrating w u times e (u x ε). -/
lemma integral_mul_cpow_eq_neg_integral_deriv_mul_cpow {w : ℝ → ℂ} {C : ℕ → ℝ}
    (hw : IsMellinWeight w C) (x ε : ℝ) (s : ℂ) :
    s * (∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)) =
      -∫ u in (1 / 2 : ℝ)..(5 / 2),
          deriv (fun v : ℝ => w v * e (v * x * ε)) u * (u : ℂ) ^ s := by
  let F : ℝ → ℂ := fun u => w u * e (u * x * ε)
  have hF : ContDiff ℝ ∞ F := by
    refine hw.contDiff.mul ?_
    exact contDiff_e.comp (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => u * x * ε)
  have hF' : ∀ u ∈ [[(1 / 2 : ℝ), 5 / 2]], HasDerivAt F (deriv F u) u := by
    intro u _
    exact (hF.differentiable (by simp) u).hasDerivAt
  have hG' : ∀ u ∈ [[(1 / 2 : ℝ), 5 / 2]],
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
    intro u hu
    have huI : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
      simpa only [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
    have hu0 : u ≠ 0 := by linarith [huI.1]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using hasDerivAt_const (x := u) (c := (1 : ℂ))
    · exact hasDerivAt_ofReal_cpow_const hu0 hs
  have hFi : IntervalIntegrable (deriv F) volume (1 / 2 : ℝ) (5 / 2) :=
    (hF.continuous_deriv (by simp)).intervalIntegrable _ _
  have hGi : IntervalIntegrable (fun u : ℝ => s * (u : ℂ) ^ (s - 1))
      volume (1 / 2 : ℝ) (5 / 2) := by
    have hpos : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2), 0 < u := by
      intro u hu
      have huI : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
        simpa only [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
      linarith [huI.1]
    have hcont : ContinuousOn (fun u : ℝ => s * (u : ℂ) ^ (s - 1))
        (Set.uIcc (1 / 2 : ℝ) (5 / 2)) :=
      continuousOn_const.mul ((Complex.continuous_ofReal.continuousOn).cpow_const
        (fun u hu => Complex.ofReal_mem_slitPlane.2 (hpos u hu)))
    exact hcont.intervalIntegrable
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF' hG' hFi hGi
  have hbdry1 : F (1 / 2) = 0 := by
    simp only [F]
    rw [hw.vanish_outside (1 / 2) (by simp)]
    simp
  have hbdry2 : F (5 / 2) = 0 := by
    simp only [F]
    rw [hw.vanish_outside (5 / 2) (by simp)]
    simp
  have hLHS : (∫ u in (1 / 2 : ℝ)..(5 / 2), F u * (s * (u : ℂ) ^ (s - 1))) =
      s * ∫ u in (1 / 2 : ℝ)..(5 / 2), F u * (u : ℂ) ^ (s - 1) := by
    rw [show (∫ u in (1 / 2 : ℝ)..(5 / 2), F u * (s * (u : ℂ) ^ (s - 1))) =
        ∫ u in (1 / 2 : ℝ)..(5 / 2), s * (F u * (u : ℂ) ^ (s - 1)) by
      apply intervalIntegral.integral_congr
      intro u _
      ring]
    rw [intervalIntegral.integral_const_mul]
  have hEq : (∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)) =
      ∫ u in (1 / 2 : ℝ)..(5 / 2), F u * (u : ℂ) ^ (s - 1) := by
    apply intervalIntegral.integral_congr
    intro u _
    rfl
  rw [hEq, ← hLHS, hIBP, hbdry1, hbdry2]
  ring

/-! ## The integration-by-parts identity for W -/

/-- The integration-by-parts identity for the Mellin transform:
differentiating w and integrating u^s gives the recurrence relating
W (deriv w) (s+1), W w (s+1) and W w s. -/
theorem W_deriv_eq {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (s : ℂ) :
    W (_root_.deriv w) x ε (s + 1) +
      2 * Real.pi * Complex.I * ε * x * W w x ε (s + 1) =
      - (x : ℂ) * s * W w x ε s := by
  have hd : IsMellinWeight (_root_.deriv w) (fun j => C (j + 1)) := hw.deriv
  let Is : ℂ := ∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)
  let Id : ℂ := ∫ u in (1 / 2 : ℝ)..(5 / 2), _root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ s
  let I1 : ℂ := ∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ s
  have hWs : W w x ε s = (x : ℂ) ^ s * Is := by
    rw [W_eq_scaled hw hx s]
  have hWd : W (_root_.deriv w) x ε (s + 1) = (x : ℂ) ^ (s + 1) * Id := by
    rw [W_eq_scaled hd hx (s + 1)]
    have hIntEq : (∫ u in (1 / 2 : ℝ)..(5 / 2),
        _root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ (s + 1 - 1)) = Id := by
      apply intervalIntegral.integral_congr
      intro u _
      rw [add_sub_cancel_right]
    rw [hIntEq]
  have hW1 : W w x ε (s + 1) = (x : ℂ) ^ (s + 1) * I1 := by
    rw [W_eq_scaled hw hx (s + 1)]
    have hIntEq : (∫ u in (1 / 2 : ℝ)..(5 / 2),
        w u * e (u * x * ε) * (u : ℂ) ^ (s + 1 - 1)) = I1 := by
      apply intervalIntegral.integral_congr
      intro u _
      rw [add_sub_cancel_right]
    rw [hIntEq]
  have hIBP := integral_mul_cpow_eq_neg_integral_deriv_mul_cpow hw x ε s
  have hsplit : (∫ u in (1 / 2 : ℝ)..(5 / 2),
        _root_.deriv (fun v : ℝ => w v * e (v * x * ε)) u * (u : ℂ) ^ s) =
      Id + (2 * Real.pi * Complex.I * x * ε) * I1 := by
    have hpoint : ∀ u ∈ [[(1 / 2 : ℝ), 5 / 2]],
        _root_.deriv (fun v : ℝ => w v * e (v * x * ε)) u * (u : ℂ) ^ s =
          _root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ s +
            (2 * Real.pi * Complex.I * x * ε) * (w u * e (u * x * ε) * (u : ℂ) ^ s) := by
      intro u hu
      have hdiff : DifferentiableAt ℝ w u := hw.contDiff.differentiable (by simp) u
      rw [deriv_mul_e (w := w) (u := u) (x := x) (ε := ε) hdiff]
      ring
    have hpos : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) (5 / 2), 0 < u := by
      intro u hu
      have huI : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) := by
        simpa only [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
      linarith [huI.1]
    have hAcont : ContinuousOn (fun u : ℝ => _root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ s)
        (Set.uIcc (1 / 2 : ℝ) (5 / 2)) := by
      have h1 : ContinuousOn (fun u : ℝ => _root_.deriv w u * e (u * x * ε))
          (Set.uIcc (1 / 2 : ℝ) (5 / 2)) :=
        ((hd.contDiff.continuous.mul (continuous_e.comp (by fun_prop)))).continuousOn
      exact h1.mul ((Complex.continuous_ofReal.continuousOn).cpow_const
        (fun u hu => Complex.ofReal_mem_slitPlane.2 (hpos u hu)))
    have hBcont : ContinuousOn (fun u : ℝ => w u * e (u * x * ε) * (u : ℂ) ^ s)
        (Set.uIcc (1 / 2 : ℝ) (5 / 2)) := by
      have h1 : ContinuousOn (fun u : ℝ => w u * e (u * x * ε))
          (Set.uIcc (1 / 2 : ℝ) (5 / 2)) :=
        ((hw.contDiff.continuous.mul (continuous_e.comp (by fun_prop)))).continuousOn
      exact h1.mul ((Complex.continuous_ofReal.continuousOn).cpow_const
        (fun u hu => Complex.ofReal_mem_slitPlane.2 (hpos u hu)))
    have hAint : IntervalIntegrable (fun u : ℝ => _root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ s)
        volume (1 / 2 : ℝ) (5 / 2) := hAcont.intervalIntegrable
    have hBint : IntervalIntegrable (fun u : ℝ => w u * e (u * x * ε) * (u : ℂ) ^ s)
        volume (1 / 2 : ℝ) (5 / 2) := hBcont.intervalIntegrable
    rw [show (∫ u in (1 / 2 : ℝ)..(5 / 2),
          _root_.deriv (fun v : ℝ => w v * e (v * x * ε)) u * (u : ℂ) ^ s) =
        ∫ u in (1 / 2 : ℝ)..(5 / 2),
          (_root_.deriv w u * e (u * x * ε) * (u : ℂ) ^ s +
            (2 * Real.pi * Complex.I * x * ε) * (w u * e (u * x * ε) * (u : ℂ) ^ s)) by
      apply intervalIntegral.integral_congr
      exact hpoint]
    rw [intervalIntegral.integral_add hAint
      (hBint.const_mul (2 * Real.pi * Complex.I * x * ε))]
    rw [intervalIntegral.integral_const_mul]
  have hmain : s * Is = -(Id + (2 * Real.pi * Complex.I * x * ε) * I1) := by
    rw [hIBP, hsplit]
  have hxpow : (x : ℂ) ^ (s + 1) = (x : ℂ) * (x : ℂ) ^ s := by
    rw [Complex.cpow_add s 1 (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_one]
    ring
  rw [hWs, hWd, hW1]
  rw [hxpow]
  have halg : (x : ℂ) * (x : ℂ) ^ s * Id +
      2 * Real.pi * Complex.I * ε * x * ((x : ℂ) * (x : ℂ) ^ s * I1) =
      - (x : ℂ) * s * ((x : ℂ) ^ s * Is) := by
    have hc : Id + (2 * Real.pi * Complex.I * x * ε) * I1 = -s * Is := by
      calc Id + (2 * Real.pi * Complex.I * x * ε) * I1
          = -(-(Id + (2 * Real.pi * Complex.I * x * ε) * I1)) := by ring
        _ = -(s * Is) := by rw [← hmain]
        _ = -s * Is := by ring
    calc (x : ℂ) * (x : ℂ) ^ s * Id +
        2 * Real.pi * Complex.I * ε * x * ((x : ℂ) * (x : ℂ) ^ s * I1)
        = (x : ℂ) * (x : ℂ) ^ s * (Id + (2 * Real.pi * Complex.I * x * ε) * I1) := by ring
      _ = (x : ℂ) * (x : ℂ) ^ s * (-s * Is) := by rw [hc]
      _ = - (x : ℂ) * s * ((x : ℂ) ^ s * Is) := by ring
  exact halg



/-! ## The four bounds of Lemma 3.1

The following four statements are the precise Lean forms of the four displayed
bounds in Lemma 3.1 of arXiv:2608.14777.  Their proofs require the standard
first- and second-derivative estimates for oscillatory integrals (van der
Corput type estimates, see Titchmarsh, The theory of the Riemann zeta-function,
Lemmas 4.3 and 4.5).  These estimates are not available in Mathlib; the proofs
are therefore left as documented sorries, while all the structural reductions
(change of variables, support, continuity, integration by parts) are proved
above. -/

/-- Lemma 3.1, first bound: for large |t|,
|W_{x,ε}(σ+it)| ≤ K x^σ ((1+xε)/|t|)^j. -/
theorem W_bound_large_im {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) (j : ℕ) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, 1 + x * ε ≤ |t| →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ K * x ^ σ * ((1 + x * ε) / |t|) ^ j := by
  sorry

/-- Lemma 3.1, second bound: for small |t| (and ε > 0),
|W_{x,ε}(σ+it)| ≤ K x^σ ((1+|t|)/(xε))^j. -/
theorem W_bound_small_im {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) (j : ℕ) (hj : 1 ≤ j) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ, |t| ≤ x * ε →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ K * x ^ σ * ((1 + |t|) / (x * ε)) ^ j := by
  sorry

/-- Lemma 3.1, third bound: away from the saddle point,
|W_{x,ε}(σ+it)| ≤ K x^σ / (1+xε). -/
theorem W_bound_far_from_saddle {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      (t ≤ -10 * Real.pi * x * ε ∨ -Real.pi / 2 * x * ε ≤ t) →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ K * x ^ σ / (1 + x * ε) := by
  sorry

/-- Lemma 3.1, fourth bound: in the saddle-point window,
|W_{x,ε}(σ+it)| ≤ K x^σ / (1+xε)^(1/2). -/
theorem W_bound_near_saddle {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) (hε : 0 ≤ ε) (σ : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t : ℝ,
      -10 * Real.pi * x * ε ≤ t ∧ t ≤ -Real.pi / 2 * x * ε →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ K * x ^ σ / (1 + x * ε) ^ (1 / 2 : ℝ) := by
  sorry

/-! ## Continuity in the spectral parameter -/

/-- A uniform bound for `u ↦ u ^ σ` on the interval `[1/2, 5/2]`. -/
def rpowBoxBound (σ : ℝ) : ℝ := max ((1 / 2 : ℝ) ^ σ) ((5 / 2 : ℝ) ^ σ)

lemma rpow_le_rpowBoxBound {σ u : ℝ} (h1 : 1 / 2 ≤ u) (h2 : u ≤ 5 / 2) :
    u ^ σ ≤ rpowBoxBound σ := by
  rcases le_total 0 σ with hσ | hσ
  · exact (Real.rpow_le_rpow (le_of_lt (lt_of_lt_of_le (by norm_num) h1)) h2 hσ).trans
      (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) h1 hσ).trans (le_max_left _ _)

lemma rpowBoxBound_nonneg (σ : ℝ) : 0 ≤ rpowBoxBound σ :=
  le_max_of_le_left (Real.rpow_nonneg (by norm_num) σ)

lemma continuous_intervalIntegral_cpow {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (_hx : 0 < x) :
    Continuous fun s : ℂ =>
      ∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ (s - 1) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let σ₀ : ℝ := s₀.re
  let M : ℝ := C 0 * (rpowBoxBound (σ₀ - 2) + rpowBoxBound σ₀)
  have hC0 : 0 ≤ C 0 :=
    (norm_nonneg (w 0)).trans (by simpa using hw.deriv_bound 0 0)
  have hM : 0 ≤ M := by
    have h1 : 0 ≤ rpowBoxBound (σ₀ - 2) := rpowBoxBound_nonneg _
    have h2 : 0 ≤ rpowBoxBound σ₀ := rpowBoxBound_nonneg _
    positivity
  have hF_meas : ∀ᶠ s in 𝓝 s₀,
      AEStronglyMeasurable (fun u : ℝ => w u * e (u * x * ε) * (u : ℂ) ^ (s - 1))
        (volume.restrict (Ι (1 / 2 : ℝ) (5 / 2))) := by
    refine Eventually.of_forall (fun s => ?_)
    have hpos : ∀ u ∈ Ι (1 / 2 : ℝ) (5 / 2), 0 < u := by
      intro u hu
      have huI : u ∈ Set.Ioc (1 / 2 : ℝ) (5 / 2) := by
        simpa only [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
      linarith [huI.1]
    have hcont : ContinuousOn (fun u : ℝ => w u * e (u * x * ε) * (u : ℂ) ^ (s - 1))
        (Ι (1 / 2 : ℝ) (5 / 2)) := by
      have h1 : ContinuousOn (fun u : ℝ => w u * e (u * x * ε))
          (Ι (1 / 2 : ℝ) (5 / 2)) :=
        ((hw.contDiff.continuous.mul
          (continuous_e.comp (by fun_prop : Continuous fun u : ℝ => u * x * ε)))).continuousOn
      have h2 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1))
          (Ι (1 / 2 : ℝ) (5 / 2)) :=
        (Complex.continuous_ofReal.continuousOn).cpow_const
          (fun u hu => Complex.ofReal_mem_slitPlane.2 (hpos u hu))
      exact h1.mul h2
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᶠ s in 𝓝 s₀,
      ∀ᵐ u ∂volume, u ∈ Ι (1 / 2 : ℝ) (5 / 2) →
        ‖w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)‖ ≤ (fun _ : ℝ => M) u := by
    filter_upwards [Metric.ball_mem_nhds s₀ (by norm_num : (0 : ℝ) < 1)] with s hs
    refine Eventually.of_forall (fun u hu => ?_)
    have huI : u ∈ Set.Ioc (1 / 2 : ℝ) (5 / 2) := by
      simpa only [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
    have hu0 : 0 < u := by linarith [huI.1]
    have hdist : ‖s - s₀‖ < 1 := by simpa [dist_eq_norm] using hs
    have hre : |s.re - σ₀| < 1 := by
      have h := Complex.abs_re_le_norm (s - s₀)
      have h' : (s - s₀).re = s.re - σ₀ := by simp [σ₀]
      rw [h'] at h
      exact lt_of_le_of_lt h hdist
    have hexp : u ^ (s.re - 1) ≤ u ^ (σ₀ - 2) + u ^ σ₀ := by
      rcases le_total 1 u with h1u | h1u
      · have hs' : s.re - 1 ≤ σ₀ := by
          have := (abs_lt.mp hre).2
          linarith
        have h := Real.rpow_le_rpow_of_exponent_le h1u hs'
        have hnn : 0 ≤ u ^ (σ₀ - 2) := Real.rpow_nonneg (le_of_lt hu0) _
        linarith
      · have hs' : σ₀ - 2 ≤ s.re - 1 := by
          have := (abs_lt.mp hre).1
          linarith
        have h := Real.rpow_le_rpow_of_exponent_ge hu0 h1u hs'
        have hnn : 0 ≤ u ^ σ₀ := Real.rpow_nonneg (le_of_lt hu0) _
        linarith
    have hnorm : ‖w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)‖
        = ‖w u‖ * u ^ (s.re - 1) := by
      rw [norm_mul, norm_mul, norm_e, mul_one, Complex.norm_cpow_eq_rpow_re_of_pos hu0]
      simp
    rw [hnorm]
    have hwle : ‖w u‖ ≤ C 0 := hw.deriv_bound 0 u
    have hK1 : u ^ (σ₀ - 2) ≤ rpowBoxBound (σ₀ - 2) := rpow_le_rpowBoxBound huI.1.le huI.2
    have hK2 : u ^ σ₀ ≤ rpowBoxBound σ₀ := rpow_le_rpowBoxBound huI.1.le huI.2
    have hnn1 : 0 ≤ u ^ (s.re - 1) := Real.rpow_nonneg (le_of_lt hu0) _
    have hsum : u ^ (s.re - 1) ≤ rpowBoxBound (σ₀ - 2) + rpowBoxBound σ₀ := by
      linarith
    calc ‖w u‖ * u ^ (s.re - 1) ≤ C 0 * (rpowBoxBound (σ₀ - 2) + rpowBoxBound σ₀) := by
          apply mul_le_mul hwle hsum hnn1 hC0
      _ = M := rfl
  have h_cont : ∀ᵐ u ∂volume, u ∈ Ι (1 / 2 : ℝ) (5 / 2) →
      ContinuousAt (fun s : ℂ => w u * e (u * x * ε) * (u : ℂ) ^ (s - 1)) s₀ := by
    refine Eventually.of_forall (fun u hu => ?_)
    have huI : u ∈ Set.Ioc (1 / 2 : ℝ) (5 / 2) := by
      simpa only [Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 2)] using hu
    have hu0 : 0 < u := by linarith [huI.1]
    have hbase : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hsub : ContinuousAt (fun s : ℂ => s - 1) s₀ :=
      continuousAt_id.sub continuousAt_const
    have hcp0 : ContinuousAt (fun z : ℂ => (u : ℂ) ^ z) (s₀ - 1) :=
      continuousAt_const_cpow hbase
    have hcp : ContinuousAt (fun s : ℂ => (u : ℂ) ^ (s - 1)) s₀ :=
      hcp0.comp (f := fun s : ℂ => s - 1) (x := s₀) hsub
    have hconst : ContinuousAt (fun _ : ℂ => w u * e (u * x * ε)) s₀ := continuousAt_const
    exact hconst.mul hcp
  exact intervalIntegral.continuousAt_of_dominated_interval hF_meas h_bound intervalIntegrable_const h_cont

/-- W is continuous in the complex spectral parameter s. -/
lemma continuous_W {w : ℝ → ℂ} {C : ℕ → ℝ} (hw : IsMellinWeight w C)
    {x ε : ℝ} (hx : 0 < x) :
    Continuous fun s : ℂ => W w x ε s := by
  have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : Continuous fun s : ℂ => (x : ℂ) ^ s := continuous_const_cpow' hxne
  have h2 := continuous_intervalIntegral_cpow (w := w) (C := C) (x := x) (ε := ε) hw hx
  have hmul : Continuous fun s : ℂ =>
      (x : ℂ) ^ s * ∫ u in (1 / 2 : ℝ)..(5 / 2), w u * e (u * x * ε) * (u : ℂ) ^ (s - 1) :=
    h1.mul h2
  refine hmul.congr (fun s => ?_)
  exact (W_eq_scaled hw hx s).symm

end

end Conjectures.Goldbach.MPR
