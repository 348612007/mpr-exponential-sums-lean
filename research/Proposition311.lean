/-
Copyright 2026 The Goldbach Formalization Authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Skeleton for Proposition 3.11 of arXiv:2608.14777

Paper: *Exponential sums over primes* (Maynard--Pandey--Radziwiłł),
arXiv:2608.14777, Section 3 ("Proof of Proposition 3.11").

The paper proves, for `α = a/q + ε` with `(a,q) = 1` and
`B = max(q, q x |ε|) ∈ [x^{4/9}, x^{1/2}]`,

  `|∑_{n ~ x} Λ(n) e(α n)| ⪅ x / B^{1/2} + x^{19/24}`.

This file is a *skeleton*: it fixes precise Lean statements for Lemma 3.1--3.10
and Proposition 3.11, records their dependency graph, and gives the assembly
proof with clearly marked `sorry`s.  There is no `axiom` in this file.

## Encoding conventions

* `e t = exp(2 π i t)`.
* `∑_{n ~ x}` is `∑ n ∈ Finset.Ioc x (2*x)`.
* `A ⪅ B` is `LessApprox x A B`, i.e. for every `δ > 0` there is `C > 0`
  with `A ≤ C x^δ B` (Vinogradov's `≪` up to `x^{o(1)}`).
* `a_n ≪ n^{o(1)}` is `CoeffSubpoly a`.
* All analytic inputs which are not proved here are *explicit hypotheses* of the
  assembly theorems (`Lemma31`, ..., `Lemma310`, `SmoothBumpExists`, ...).
  Nothing is postulated via `axiom`; the only gaps are `sorry`s in the
  composition theorems, see the final section.

## Dependency graph (edges: conclusion ← premises)

```
Lemma 3.1 ─────────────────────────────┐
                                       ├─► MellinBound ─┐
(character decomposition, Mellin)      │                │
                                       │                ├─► Proposition 3.11
Lemma 3.3 ─┐                           │                │
           ├─► HB reduction ─► TIntegralBound ──────────┘
Lemma 3.10 ┘

Lemma 3.2 ─┐
Lemma 3.5 ─┼─► Lemma 3.9 ─┐
Lemma 3.7 ─┘               ├─► Lemma 3.10
Lemma 3.8 ─────────────────┘

Lemma 3.4 ─► Lemma 3.5
Lemma 3.4, Lemma 3.6 ─► Lemma 3.7
```
-/

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

open Finset MeasureTheory

namespace Conjectures.Goldbach.MPR311

/-! ### 0. Elementary objects and asymptotic notation -/

/-- The additive character `e(t) = exp(2 π i t)`. -/
def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The dyadic von Mangoldt exponential sum `∑_{x < n ≤ 2x} Λ(n) e(n α)`. -/
def dyadicVonMangoldtSum (x : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc x (2 * x), (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)

/-- `∑_{x < n ≤ 2x} Λ(n) χ(n) n^{-s}`, the Dirichlet series of `Λ χ` truncated
to the dyadic interval. -/
def LambdaCharSum (x : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioc x (2 * x),
    (ArithmeticFunction.vonMangoldt n : ℂ) * χ n * (n : ℂ) ^ (-s)

/-- `a_n ≪ n^{o(1)}`: for every `δ > 0` there is `C > 0` with
`|a_n| ≤ C n^δ` for all `n ≥ 1`. -/
def CoeffSubpoly (a : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ δ

/-- Vinogradov's `⪅`: `A ⪅ B` means `A ≤ C x^δ B` for every `δ > 0`. -/
def LessApprox (x : ℕ) (A B : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ A ≤ C * (x : ℝ) ^ δ * B

/-! ### 1. Lemma 3.1: bounds for the Mellin transform `W_{x,ε}` -/

/-- The class of smooth weights of Lemma 3.1: smooth, supported in `[1/2, 5/2]`,
with all derivatives bounded. -/
def IsMPRWeight (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ w ∧
  Function.support w ⊆ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) ∧
  ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, ‖iteratedDeriv j w u‖ ≤ C

/-- The Mellin transform
`W_{x,ε}(s) = ∫_0^∞ w(u/x) e(u ε) u^{s-1} du`. -/
def W (w : ℝ → ℝ) (x ε : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), (w (u / x) : ℂ) * e (u * ε) * (u : ℂ) ^ (s - 1)

/-- The four bounds of Lemma 3.1, for a fixed weight `w`. -/
def WBounds (w : ℝ → ℝ) : Prop :=
  -- (a) bound for large `t`
  (∀ (j : ℕ) (σ : ℝ), 1 ≤ j → ∃ C : ℝ, 0 < C ∧
    ∀ x ε t : ℝ, 0 < x → 0 ≤ ε → 1 ≤ |t| →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ C * x ^ σ * ((1 + x * ε) / |t|) ^ j) ∧
  -- (b) bound for small `t` (when `ε > 0`)
  (∀ (j : ℕ) (σ : ℝ), 1 ≤ j → ∃ C : ℝ, 0 < C ∧
    ∀ x ε t : ℝ, 0 < x → 0 < ε →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ C * x ^ σ * ((1 + |t|) / (x * ε)) ^ j) ∧
  -- (c) bound when `t` is not close to the saddle point
  (∀ σ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ x ε t : ℝ, 0 < x → 0 ≤ ε →
      (t ≤ -10 * Real.pi * x * ε ∨ -(Real.pi / 2) * x * ε ≤ t) →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ C * x ^ σ / (1 + x * ε)) ∧
  -- (d) bound at the saddle point
  (∀ σ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ x ε t : ℝ, 0 < x → 0 ≤ ε →
      -10 * Real.pi * x * ε ≤ t → t ≤ -(Real.pi / 2) * x * ε →
      ‖W w x ε (σ + t * Complex.I)‖ ≤ C * x ^ σ / (1 + x * ε) ^ ((1 : ℝ) / 2))

/-- **Lemma 3.1** (paper, Section 3).  For every admissible weight `w` the four
bounds `WBounds w` hold.  (The paper states them for `ε ≥ 0`; the remark after
the lemma extends them to `ε < 0` by conjugation.) -/
def Lemma31 : Prop :=
  ∀ w : ℝ → ℝ, IsMPRWeight w → WBounds w

/-- There exists a smooth weight supported in `[1/2, 5/2]`, equal to `1` on
`[1,2]`, with bounded derivatives (used to insert `w(n/x)` in the proof of
Proposition 3.11). -/
def SmoothBumpExists : Prop :=
  ∃ w : ℝ → ℝ, IsMPRWeight w ∧ ∀ u ∈ Set.Icc (1 : ℝ) 2, w u = 1

/-! ### 2. Lemma 3.2: the combinatorial alternative -/

/-- There is a non-empty subsum in `[5/12 - η, 7/12 + η]`. -/
def HasSubsum {k : ℕ} (a : Fin k → ℝ) (η : ℝ) : Prop :=
  ∃ J : Finset (Fin k), (5 / 12 - η : ℝ) ≤ ∑ i ∈ J, a i ∧ (∑ i ∈ J, a i) ≤ 7 / 12 + η

/-- There is a partition `I₁ ⊔ I₂ ⊔ I₃` of `{1,...,k}` with
`5/12 ≥ Σ I₁ ≥ Σ I₂ ≥ 2 Σ I₃ ≥ 1/3`. -/
def HasThreePartition {k : ℕ} (a : Fin k → ℝ) : Prop :=
  ∃ I₁ I₂ I₃ : Finset (Fin k),
    I₁ ∪ I₂ ∪ I₃ = Finset.univ ∧
    Disjoint I₁ I₂ ∧ Disjoint I₁ I₃ ∧ Disjoint I₂ I₃ ∧
    (5 / 12 : ℝ) ≥ ∑ i ∈ I₁, a i ∧
    (∑ i ∈ I₁, a i) ≥ ∑ i ∈ I₂, a i ∧
    (∑ i ∈ I₂, a i) ≥ 2 * ∑ i ∈ I₃, a i ∧
    2 * ∑ i ∈ I₃, a i ≥ (1 / 3 : ℝ)

/-- **Lemma 3.2** (paper, Section 3).  For `0 ≤ η ≤ 1/100`, `k ≥ 5` and
`a₁,...,a_k ∈ [0,1]` with sum `1` and pairwise sums `≥ 2/9 - η`, either a
subsum lies in `[5/12 - η, 7/12 + η]`, or there is a three-part partition with
the stated ordering. -/
def Lemma32 : Prop :=
  ∀ (k : ℕ), 5 ≤ k → ∀ (η : ℝ), 0 ≤ η → η ≤ 1 / 100 →
  ∀ a : Fin k → ℝ,
    (∀ i, 0 ≤ a i) → (∀ i, a i ≤ 1) →
    (∑ i, a i) = 1 →
    (∀ i j, i ≠ j → 2 / 9 - η ≤ a i + a j) →
    HasSubsum a η ∨ HasThreePartition a

/-! ### 3. Lemma 3.3: the Heath--Brown identity -/

/-- One factor `S_i(s,χ) = ∑_{n ∈ I_i} a_i(n) χ(n) n^{-s}` of a Heath--Brown
product. -/
structure DirFactor where
  /-- The support interval `I_i`. -/
  I : Finset ℕ
  /-- The coefficient sequence `a_i(n)`. -/
  a : ℕ → ℂ

/-- Evaluation of a single Dirichlet polynomial factor at `(s,χ)`. -/
def DirFactor.eval {q : ℕ} (S : DirFactor) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ S.I, S.a n * χ n * (n : ℂ) ^ (-s)

/-- Coefficient of the product of the first `k` factors:
`prodCoeff fac 0 = δ_1`, and `prodCoeff fac (k+1)` is the Dirichlet convolution
of `fac k` with `prodCoeff fac k`. -/
def prodCoeff (fac : ℕ → DirFactor) : ℕ → ℕ → ℂ
  | 0, n => if n = 1 then 1 else 0
  | k + 1, n => ∑ d ∈ n.divisors, (fac k).a d * prodCoeff fac k (n / d)

/-- A product `F = ∏_{i<k} S_i` of at most ten Dirichlet polynomials, with the
length and coefficient conditions of Lemma 3.3.  The fields `hprod`, `hcoeff`
are part of the certificate; `eval` and `evalSharp` are the product and its
restriction to `n ∈ [x,2x]`. -/
structure DirichletProduct (q x : ℕ) where
  /-- Number of factors. -/
  k : ℕ
  /-- `k ≤ 10`. -/
  hk : k ≤ 10
  /-- The factors. -/
  fac : ℕ → DirFactor
  /-- The nominal lengths `N_i`. -/
  N : ℕ → ℝ
  /-- `N_i ≥ 1`. -/
  hN : ∀ i, i < k → 1 ≤ N i
  /-- The support `I_i` lies in `[N_i, 2^10 N_i]`. -/
  hsupp : ∀ i, i < k → (fac i).I ⊆ Finset.Icc ⌊N i⌋₊ ⌊2 ^ 10 * N i⌋₊
  /-- All coefficients are `≪ n^{o(1)}`. -/
  hcoeff : ∀ i, i < k → CoeffSubpoly (fac i).a
  /-- `∏ N_i ≍ x`, with explicit constants. -/
  hprod : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    c₁ * (x : ℝ) ≤ ∏ i ∈ Finset.range k, N i ∧
    (∏ i ∈ Finset.range k, N i) ≤ c₂ * (x : ℝ)

namespace DirichletProduct

/-- The product `F(s,χ) = ∏_{i<k} S_i(s,χ)`. -/
def eval {q x : ℕ} (P : DirichletProduct q x) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range P.k, (P.fac i).eval χ s

/-- The restriction `F^♯` of the product to `n ∈ [x,2x]`. -/
def evalSharp {q x : ℕ} (P : DirichletProduct q x) (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Ioc x (2 * x), prodCoeff P.fac P.k n * χ n * (n : ℂ) ^ (-s)

end DirichletProduct

/-- The extra structural conditions on a Heath--Brown product from Lemma 3.3:
pairwise length separation, and long factors having coefficients `1` or `log n`. -/
def IsHeathBrownProduct {q x : ℕ} (P : DirichletProduct q x) (B : ℝ) : Prop :=
  (∀ i, i < P.k → ∀ j, j < P.k → i ≠ j →
    2 ^ (-20 : ℝ) * B ^ ((1 : ℝ) / 2) ≤ P.N i * P.N j) ∧
  (∀ i, i < P.k → B ^ ((1 : ℝ) / 2) < P.N i →
    (∀ n ∈ (P.fac i).I, (P.fac i).a n = 1) ∨
    (∀ n ∈ (P.fac i).I, (P.fac i).a n = (Real.log n : ℂ)))

/-- A certificate for the decomposition produced by Lemma 3.3: finitely many
Heath--Brown products `F_j`, coefficients `c_j`, and the identity
`Λ χ = ∑_j c_j F_j^♯` on the dyadic interval. -/
structure HBDecomposition (q x : ℕ) (B : ℝ) where
  /-- Index set of the decomposition. -/
  ι : Type
  /-- The index set is finite. -/
  [fintype : Fintype ι]
  /-- The coefficients `c_j`. -/
  c : ι → ℂ
  /-- The products `F_j`. -/
  P : ι → DirichletProduct q x
  /-- `|c_j| ≤ 1`. -/
  hc : ∀ j, ‖c j‖ ≤ 1
  /-- Each `F_j` satisfies the Lemma 3.3 structural conditions. -/
  hP : ∀ j, IsHeathBrownProduct (P j) B
  /-- The number of terms is `≪ (log x)^10`. -/
  hcard : ∃ C : ℝ, 0 < C ∧ (Fintype.card ι : ℝ) ≤ C * (Real.log x) ^ 10
  /-- The Heath--Brown identity. -/
  hsum : ∀ (χ : DirichletCharacter ℂ q) (s : ℂ),
    LambdaCharSum x χ s = ∑ j : ι, c j * (P j).evalSharp χ s

namespace HBDecomposition

/-- The number of terms in a Heath--Brown decomposition. -/
def card {q x : ℕ} {B : ℝ} (H : HBDecomposition q x B) : ℕ :=
  @Fintype.card H.ι H.fintype

end HBDecomposition

/-- **Lemma 3.3** (Heath--Brown identity, paper Section 3).  For `x ≥ 2`,
`x^{4/9} ≤ B ≤ x`, every Dirichlet character `χ mod q` and every `s ∈ ℂ`, the
sum `∑_{n ~ x} Λ(n)χ(n)n^{-s}` is a linear combination of at most
`≪ (log x)^10` restrictions `F_j^♯` of products of at most ten Dirichlet
polynomials satisfying (i)--(iv) of the paper. -/
def Lemma33 : Prop :=
  ∀ (x : ℕ) (B : ℝ) (q : ℕ), 2 ≤ x → (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) →
    ∀ (χ : DirichletCharacter ℂ q) (s : ℂ), Nonempty (HBDecomposition q x B)


/-! ### 4. Lemma 3.4: the mean value theorem -/

/-- Evaluation of a Dirichlet polynomial on a dyadic-type interval at `s = i t`:
`∑_{n ∈ I} a_n χ(n) n^{-it}`. -/
def polyEval {q : ℕ} (I : Finset ℕ) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ I, a n * χ n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)

/-- **Lemma 3.4** (mean value theorem, paper Section 3).  For every `N,T,q ≥ 1`
and every complex sequence `a_n`,
`∑_χ ∫_{-T}^{T} |∑_{n≤N} a_n χ(n) n^{it}|^2 dt ≪ (N + qT) ∑_{n≤N} |a_n|^2`. -/
def Lemma34 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N T q : ℕ) (a : ℕ → ℂ),
      1 ≤ N → 1 ≤ T → 1 ≤ q →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-(T : ℝ))..(T : ℝ),
          ‖∑ n ∈ Finset.Icc 1 N, a n * χ n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2)
      ≤ C * ((N : ℝ) + (q : ℝ) * (T : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-! ### 5. Lemma 3.5: the easy Type II estimate -/

/-- **Lemma 3.5** (easy Type II estimate, paper Section 3).  If
`F = ∏_{i≤k} S_i` with `k ≤ 10`, `I_i ⊆ [N_i, 2^10 N_i]`, coefficients
`≪ n^{o(1)}`, `∏ N_i ≍ x`, and some subproduct has length between
`x^{5/12}` and `x^{7/12}` up to `x^{o(1)}`, then
`∑_χ ∫_{-T}^{T} |F(it,χ)| dt ⪅ x + (qT)^{1/2} x^{19/24} + qT x^{1/2}`. -/
def Lemma35 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ (T : ℝ) (q : ℕ) (P : DirichletProduct q x),
    2 ≤ x → 1 ≤ T → 1 ≤ q →
    (∃ J : Finset ℕ, J ⊆ Finset.range P.k ∧
      LessApprox x ((x : ℝ) ^ ((5 : ℝ) / 12)) (∏ i ∈ J, P.N i) ∧
      LessApprox x (∏ i ∈ J, P.N i) ((x : ℝ) ^ ((7 : ℝ) / 12))) →
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T, ‖P.eval χ ((t : ℂ) * Complex.I)‖)
      ≤ (x : ℝ) ^ η *
        ((x : ℝ) + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((19 : ℝ) / 24)
          + (q : ℝ) * T * (x : ℝ) ^ ((1 : ℝ) / 2))

/-! ### 6. Lemma 3.6: the large values estimate -/

/-- **Lemma 3.6** (large values estimate, paper Section 3).  For a Dirichlet
polynomial `D(s,χ) = ∑_{n∈I} a_n χ(n) n^{-s}` supported in `I ⊆ [N,4N]` with
coefficients `≪ n^{o(1)}`, and a `1`-separated set
`W ⊆ {χ mod q} × [-T,T]` on which `|D(it,χ)| ≥ N^σ`, one has
`|W| ≪_η N^η (N^{2-2σ} + q^{4/3} T N^{2-4σ} + qT N^{12/5-4σ} + (qT)^{1/2} N^{3-4σ})`. -/
def Lemma36 : Prop :=
  ∀ η : ℝ, 0 < η →
  ∀ (I : Finset ℕ) (a : ℕ → ℂ), CoeffSubpoly a →
    ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (T : ℝ) (q : ℕ) (σ : ℝ)
      (W : Finset (DirichletCharacter ℂ q × ℝ)),
      1 ≤ N → 1 ≤ T → 1 ≤ q → 0 ≤ σ → σ ≤ 1 →
      I ⊆ Finset.Icc N (4 * N) →
      (∀ p ∈ W, |p.2| ≤ T) →
      (∀ p ∈ W, (N : ℝ) ^ σ ≤ ‖polyEval I a p.1 p.2‖) →
      (∀ p ∈ W, ∀ r ∈ W, p ≠ r → p.1 ≠ r.1 ∨ 1 ≤ |p.2 - r.2|) →
      (W.card : ℝ) ≤ C * (N : ℝ) ^ η *
        ((N : ℝ) ^ (2 - 2 * σ)
          + (q : ℝ) ^ ((4 : ℝ) / 3) * T * (N : ℝ) ^ (2 - 4 * σ)
          + (q : ℝ) * T * (N : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ)
          + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (3 - 4 * σ))

/-! ### 7. Lemma 3.7: the new Type II estimate -/

/-- **Lemma 3.7** (new Type II estimate, paper Section 3).  For
`x^{5/12} < qT ⪅ x^{1/2}` and three Dirichlet polynomials of lengths
`M₁ ⪆ M₂ ⪆ M₃² ⪆ x^{1/3}` with `M₁M₂M₃ ≍ x` and coefficients
`≪ n^{o(1)}`, one has
`∑_χ ∫_{-T}^{T} |M₁ M₂ M₃ (it,χ)| dt ⪅ x + (qT)^{7/8} x^{29/48}`. -/
def Lemma37 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ (T : ℝ) (q : ℕ) (M₁ M₂ M₃ : ℝ)
    (α β γ : ℕ → ℂ) (I₁ I₂ I₃ : Finset ℕ),
    2 ≤ x → 1 ≤ T → 1 ≤ q →
    (x : ℝ) ^ ((5 : ℝ) / 12) < (q : ℝ) * T →
    LessApprox x ((q : ℝ) * T) ((x : ℝ) ^ ((1 : ℝ) / 2)) →
    1 ≤ M₁ → 1 ≤ M₂ → 1 ≤ M₃ →
    LessApprox x M₁ ((x : ℝ) ^ ((5 : ℝ) / 12)) →
    LessApprox x M₂ M₁ →
    LessApprox x (M₃ ^ 2) M₂ →
    LessApprox x ((x : ℝ) ^ ((1 : ℝ) / 3)) (M₃ ^ 2) →
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      c₁ * (x : ℝ) ≤ M₁ * M₂ * M₃ ∧ M₁ * M₂ * M₃ ≤ c₂ * (x : ℝ)) →
    I₁ ⊆ Finset.Icc ⌊M₁⌋₊ ⌊2 * M₁⌋₊ →
    I₂ ⊆ Finset.Icc ⌊M₂⌋₊ ⌊2 * M₂⌋₊ →
    I₃ ⊆ Finset.Icc ⌊M₃⌋₊ ⌊2 * M₃⌋₊ →
    CoeffSubpoly α → CoeffSubpoly β → CoeffSubpoly γ →
    (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T, ‖polyEval I₁ α χ t * polyEval I₂ β χ t * polyEval I₃ γ χ t‖)
      ≤ (x : ℝ) ^ η *
        ((x : ℝ) + ((q : ℝ) * T) ^ ((7 : ℝ) / 8) * (x : ℝ) ^ ((29 : ℝ) / 48))

/-! ### 8. Lemma 3.8: long factors -/

/-- **Lemma 3.8** (long factors, paper Section 3).  If `F` is one of the
products of Lemma 3.3 with `k ≤ 4`, `B ⪅ qT`, `1 ≤ T ≪ x` and `1 ≤ q ≤ x`,
then `sup_{|t₀|<x} ∑_χ ∫_{-T}^{T} |F(i(t+t₀),χ)| dt ⪅ (qT) x^{1/2} + x`. -/
def Lemma38 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ (B T : ℝ) (q : ℕ) (P : DirichletProduct q x),
    2 ≤ x → 1 ≤ T → 1 ≤ q → (q : ℝ) ≤ (x : ℝ) →
    (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) →
    IsHeathBrownProduct P B → P.k ≤ 4 →
    LessApprox x B ((q : ℝ) * T) →
    (∃ C : ℝ, 0 < C ∧ T ≤ C * (x : ℝ)) →
    ∀ t₀ : ℝ, |t₀| < (x : ℝ) →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖P.eval χ (((t + t₀ : ℝ) : ℂ) * Complex.I)‖)
      ≤ (x : ℝ) ^ η * ((q : ℝ) * T * (x : ℝ) ^ ((1 : ℝ) / 2) + (x : ℝ))

/-! ### 9. Lemma 3.9: short factors -/

/-- **Lemma 3.9** (short factors, paper Section 3).  If `F` is one of the
products of Lemma 3.3 with `k ≥ 5`, `B ⪅ qT ⪅ x^{1/2}`, then
`sup_{t₀} ∑_χ ∫_{-T}^{T} |F(it+it₀,χ)| dt ⪅ x + (qT)^{1/2} x^{19/24}`. -/
def Lemma39 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ (B T : ℝ) (q : ℕ) (P : DirichletProduct q x),
    2 ≤ x → 1 ≤ T → 1 ≤ q →
    (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) →
    IsHeathBrownProduct P B → 5 ≤ P.k →
    LessApprox x B ((q : ℝ) * T) →
    LessApprox x ((q : ℝ) * T) ((x : ℝ) ^ ((1 : ℝ) / 2)) →
    ∀ t₀ : ℝ,
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖P.eval χ (((t + t₀ : ℝ) : ℂ) * Complex.I)‖)
      ≤ (x : ℝ) ^ η *
        ((x : ℝ) + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((19 : ℝ) / 24))

/-! ### 10. Lemma 3.10: removal of the cutoff -/

/-- **Lemma 3.10** (removal of the cutoff, paper Section 3).  For one of the
products `F` of Lemma 3.3 with `B ⪅ qT`, the restricted polynomial `F^♯`
satisfies the same bounds as `F`: for `k ≤ 4`,
`∑_χ ∫_{-T}^{T} |F^♯(it,χ)| dt ⪅ (qT) x^{1/2} + x`, and for `k ≥ 5` and
`qT ⪅ x^{1/2}`, `∑_χ ∫_{-T}^{T} |F^♯(it,χ)| dt ⪅ x + (qT)^{1/2} x^{19/24}`. -/
def Lemma310 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
  ∀ (B T : ℝ) (q : ℕ) (P : DirichletProduct q x),
    2 ≤ x → 1 ≤ T → 1 ≤ q →
    (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) →
    IsHeathBrownProduct P B →
    LessApprox x B ((q : ℝ) * T) →
    (P.k ≤ 4 →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖P.evalSharp χ ((t : ℂ) * Complex.I)‖)
      ≤ (x : ℝ) ^ η * ((q : ℝ) * T * (x : ℝ) ^ ((1 : ℝ) / 2) + (x : ℝ))) ∧
    (5 ≤ P.k →
      LessApprox x ((q : ℝ) * T) ((x : ℝ) ^ ((1 : ℝ) / 2)) →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖P.evalSharp χ ((t : ℂ) * Complex.I)‖)
      ≤ (x : ℝ) ^ η *
        ((x : ℝ) + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((19 : ℝ) / 24)))


/-! ### 11. Proposition 3.11 and the two halves of its proof -/

/-- **Proposition 3.11** (paper, Section 3), in the x^{o(1)} form used by the
downstream argument: for α = a/q + ε with (a,q)=1 and B = max(q, qx|ε|) in
[x^{4/9}, x^{1/2}],

  |∑_{n ~ x} Λ(n) e(α n)| ⪅ x / B^{1/2} + x^{19/24}. -/
def MPRProposition311 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖dyadicVonMangoldtSum x ((a : ℝ) / (q : ℝ) + ε)‖ ≤
          (x : ℝ) ^ η * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24))

/-- The first half of the proof of Proposition 3.11: character decomposition,
Mellin inversion, and Lemma 3.1 reduce the pointwise bound to a bound for a
short integral of the Dirichlet polynomials ∑_{n~x} Λ(n)χ(n)n^{-it}, with
the truncation height T satisfying T ≍ B/q up to x^{o(1)}. -/
def MellinBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        0 ≤ ε → |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ∃ T : ℝ, 1 ≤ T ∧ T ≤ (x : ℝ) ^ ((1 : ℝ) / 2) ∧
          LessApprox x (B / (q : ℝ)) T ∧ LessApprox x T (B / (q : ℝ)) ∧
          ‖dyadicVonMangoldtSum x ((a : ℝ) / (q : ℝ) + ε)‖ ≤
            ((q : ℝ) ^ ((1 : ℝ) / 2) / (Nat.totient q : ℝ)) *
              ((x : ℝ) / Real.sqrt T + (x : ℝ) ^ ((19 : ℝ) / 24))
            + (x : ℝ) ^ (-100 : ℤ)

/-- The second half of the proof of Proposition 3.11: the integral of the
Dirichlet polynomials is bounded using the Heath--Brown identity (Lemma 3.3)
and the removal of the cutoff (Lemma 3.10). -/
def TIntegralBound : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        0 ≤ ε → |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ∃ T : ℝ, 1 ≤ T ∧ T ≤ (x : ℝ) ^ ((1 : ℝ) / 2) ∧
          LessApprox x (B / (q : ℝ)) T ∧ LessApprox x T (B / (q : ℝ)) ∧
          (∑ χ : DirichletCharacter ℂ q,
            ∫ t in (-T)..T, ‖LambdaCharSum x χ ((t : ℂ) * Complex.I)‖)
            ≤ (x : ℝ) ^ η *
              ((x : ℝ) + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((19 : ℝ) / 24))

/-! ### 12. Proof skeleton: dependency edges between the lemmas -/

/-- Lemma 3.1 gives the four Mellin bounds for every admissible weight. -/
theorem lemma31_bounds {w : ℝ → ℝ} (h31 : Lemma31) (hw : IsMPRWeight w) :
    WBounds w :=
  h31 w hw

/-- **Lemma 3.5 from Lemma 3.4**: Cauchy--Schwarz followed by the mean value
theorem applied to the two subproducts.  (Paper proof of Lemma 3.5; the
elementary coefficient-mass estimate is also missing.) -/
theorem lemma35_of_lemma34 (h34 : Lemma34) : Lemma35 := by
  sorry

/-- **Lemma 3.7 from Lemmas 3.4 and 3.6**: the eight-case casework of the paper.
The eight cases arise from choosing, for each of (M₁,σ₁), (M₂,σ₂),
(M₃²,σ₃), which term of the maximum in Lemma 3.6 dominates. -/
theorem lemma37_of_lemma34_lemma36 (h34 : Lemma34) (h36 : Lemma36) : Lemma37 := by
  sorry

/-- **Lemma 3.9 from Lemmas 3.2, 3.5 and 3.7**: apply Lemma 3.2 to the
exponents α_j = log N_j / log x.  In the first alternative Lemma 3.5
applies; in the second, split each of the three subproducts into O(1)
dyadic pieces and apply Lemma 3.7. -/
theorem lemma39_of_lemma32_lemma35_lemma37
    (h32 : Lemma32) (h35 : Lemma35) (h37 : Lemma37) : Lemma39 := by
  sorry

/-- **Lemma 3.10 from Lemmas 3.8 and 3.9**: Perron's formula on the line
Re(w)=0 with truncation at height x turns F^♯(it,χ) into a weighted
average of F(i(t+u),χ), and then Lemma 3.8 (for k ≤ 4) or Lemma 3.9 (for
k ≥ 5) applies.  The Perron step itself is an external analytic input. -/
theorem lemma310_of_lemma38_lemma39 (h38 : Lemma38) (h39 : Lemma39) : Lemma310 := by
  sorry

/-- **The Mellin half of Proposition 3.11**: from Lemma 3.1 and the existence
of a smooth bump.  Steps (paper): reduce to ε ≥ 0; remove (n,q) ≠ 1;
insert w(n/x); decompose into Dirichlet characters and apply Mellin
inversion; use Lemma 3.1 to truncate at T = x^η(1+xε) and bound
|W_{x,ε}(it)| ⪅ (1+xε)^{-1/2}. -/
theorem mellinBound_of_lemma31 (hbump : SmoothBumpExists) (h31 : Lemma31) :
    MellinBound := by
  sorry

/-- **The integral half of Proposition 3.11**: Lemma 3.3 replaces the
von Mangoldt sum by a bounded linear combination of the F_j^♯, and Lemma 3.10
bounds each of them; the factor (log x)^10 and the supremum over j are
absorbed into x^η. -/
theorem tIntegralBound_of_lemma33_lemma310 (h33 : Lemma33) (h310 : Lemma310) :
    TIntegralBound := by
  sorry

/-- **Proposition 3.11 from the two halves**: combine MellinBound and
TIntegralBound; use T ≍ B/q and q/φ(q) ⪅ 1 to obtain
x/B^{1/2} + x^{19/24}, and handle ε < 0 by conjugation. -/
theorem prop311_of_mellin_tIntegral (hM : MellinBound) (hI : TIntegralBound) :
    MPRProposition311 := by
  sorry

/-- **Proposition 3.11 from Lemmas 3.1, 3.3 and 3.10** (the Section 3
dependencies), together with the existence of the smooth bump. -/
theorem prop311_of_lemmas (hbump : SmoothBumpExists) (h31 : Lemma31)
    (h33 : Lemma33) (h310 : Lemma310) : MPRProposition311 :=
  prop311_of_mellin_tIntegral (mellinBound_of_lemma31 hbump h31)
    (tIntegralBound_of_lemma33_lemma310 h33 h310)

/-! ### 13. Machine-readable dependency graph and status table -/

/-- Edges of the dependency graph: (conclusion, premises). -/
def dependencyGraph : List (String × List String) :=
  [ ("Proposition 3.11", ["MellinBound", "TIntegralBound"]),
    ("MellinBound", ["Lemma 3.1", "SmoothBumpExists"]),
    ("TIntegralBound", ["Lemma 3.3", "Lemma 3.10"]),
    ("Lemma 3.10", ["Lemma 3.8", "Lemma 3.9", "Perron formula"]),
    ("Lemma 3.9", ["Lemma 3.2", "Lemma 3.5", "Lemma 3.7"]),
    ("Lemma 3.7", ["Lemma 3.4", "Lemma 3.6"]),
    ("Lemma 3.5", ["Lemma 3.4"]) ]

/-- Status of each ingredient in this skeleton (short machine-readable form;
the long form is in the module docstring and in the accompanying report). -/
def statusTable : List (String × String) :=
  [ ("Lemma 3.1", "statement only here; partial infrastructure in MPRMellinBounds.lean"),
    ("Lemma 3.2", "statement only here; proved in MPRCombinatorial.lean (MPRLemma32)"),
    ("Lemma 3.3", "statement only here; needs Heath-Brown identity, not in repository"),
    ("Lemma 3.4", "statement only here; partial in MPRLargeValues.lean (meanValueTheorem, sorry)"),
    ("Lemma 3.5", "statement only here; conditional skeleton in MPRLargeValues.lean"),
    ("Lemma 3.6", "statement only here; conditional skeleton in MPRLargeValues.lean"),
    ("Lemma 3.7", "statement only here; new, not in repository"),
    ("Lemma 3.8", "statement only here; new, not in repository"),
    ("Lemma 3.9", "statement only here; new, not in repository"),
    ("Lemma 3.10", "statement only here; new, not in repository"),
    ("Proposition 3.11", "statement and assembly skeleton in this file") ]

end Conjectures.Goldbach.MPR311
