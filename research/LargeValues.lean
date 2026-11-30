import Mathlib
import Conjectures.Goldbach.MultiplicativeLargeSieve

/-!
Copyright: formalization-preparation file for arXiv:2608.14777, Section 3.

# Dirichlet-polynomial large-value and mean-value lemmas (MPR, Section 3)

This file records the exact shapes of three inputs used in the proof of
Proposition 3.11 of Maynard--Pandey--Radziwill, *Exponential sums over primes*
(arXiv:2608.14777):

* Lemma 3.4, the mean value theorem for Dirichlet polynomials twisted by
  Dirichlet characters;
* Lemma 3.5, the easy Type II estimate;
* Lemma 3.6, the large-values estimate (including its "in particular" form).

The file also contains the parts that can be proved immediately from the
repository and Mathlib infrastructure:

* character orthogonality and Parseval for Dirichlet characters
  (charOrthUnits, charParseval, charParseval_normSq);
* the pointwise (fixed-frequency) discrete L2 bound
  sum_char_normSq_dirichletPolyIT_le;
* its finite-sampling version discrete_l2_meanValue;
* the trivial integrated bound meanValue_trivial, and the exact
  Lemma 3.4 shape in the range 0 < T <= 1 (lemma34_meanValue_T_le_one),
  where the trivial pointwise estimate is already sharp enough.

The genuinely analytic statements are isolated as Prop-valued definitions
and then stated as theorems with clearly marked sorries.  No axioms are
introduced and no proof is faked.

## Interface map (reusable inputs found in the repository)

* Conjectures.Goldbach.AnalyticLargeSieve
  - Ex, norm_Ex, orth, parseval: finite additive Fourier/Parseval
    identities on an interval of length one.
  - large_sieve: the sharp additive large sieve with constant pi N + Q^2.
  - gallagher_midpoint, sum_windows_le: Gallagher's inequality and
    disjoint-window summation; the natural route from a sampled large sieve
    to the full t-integral in Lemma 3.4.
* Conjectures.Goldbach.MultiplicativeLargeSieve
  - charOrthUnits, charParseval_normSq: character orthogonality and
    Parseval (the versions below are copied here only to keep the present
    file independent of the local Fintype instance used there).
  - per_modulus, weighted_le_addSum: passage from characters to reduced
    residue classes.
  - Conjectures.Goldbach.MultiplicativeLargeSieve: the multiplicative large
    sieve sum_{q<=Q} (q/phi(q)) sum_{chi primitive mod q} ||...||^2
    <= (pi N + Q^2) sum |a_n|^2.
* Conjectures.Goldbach.FiniteLargeSieve
  - Conjectures.Goldbach.FiniteLargeSieve: the additive finite large sieve
    sum_{r mod Q} ||sum_{n<=N} a_n e(rn/Q)||^2 <= (N+Q) sum |a_n|^2.
* Conjectures.Goldbach.SelbergSharpLargeSieve
  - sieve_application: the sharp finite large sieve for separated points.
* Conjectures.Goldbach.SharpMultiplicativeLargeSieve
  - Conjectures.Goldbach.SharpMultiplicativeLargeSieve: the sharp
    multiplicative form with constant L + Q^2.
* Conjectures.Goldbach.GrhWindowsClassEnergy
  - character mean/remainder estimates (charMean_eq,
    norm_integerRemainder_le) but no Dirichlet-polynomial mean value theorem.
* Conjectures.Goldbach.VinogradovThreePrimes
  - Vaughan/Abel summation machinery and character discrepancy estimates;
    no direct mean-value theorem.
* Mathlib
  - DirichletCharacter.sum_char_inv_mul_char_eq,
    DirichletCharacter.sum_characters_eq,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity;
  - Finset.sum_fiberwise, Finset.sum_fiberwise_of_maps_to;
  - sq_sum_le_card_mul_sum_sq;
  - Complex.norm_exp_ofReal_mul_I, interval-integral API.

## Remaining gaps

1. Lemma 3.4 for general T: the pointwise character L2 bound gives only
   2T(N+q) sum |a_n|^2; the desired (N+qT) sum |a_n|^2 needs cancellation in
   the t-integral (Montgomery--Vaughan, [6, Theorem 6.4]).  This is the main
   missing analytic input.
2. Lemma 3.5: follows from Lemma 3.4 by Cauchy--Schwarz after splitting the
   product into two merged factors, together with the coefficient mass bound
   sum_{n in I} |a_i(n)|^2 << N_i^{1+o(1)}.  The latter is not formalized here.
3. Lemma 3.6: the q^{4/3} and qT terms require the Guth--Maynard /
   Chen--Gupta--Li large-value machinery; the present file only records the
   statement and the elementary large-sieve reductions as comments.
-/


noncomputable section

open Finset MeasureTheory
open scoped BigOperators ComplexConjugate Interval

namespace Conjectures.Goldbach

/-!
### Paper statements being formalized

Lemma 3.4 (Mean value theorem).  Let a_n be a sequence of complex numbers
and N,T,q >= 1.  Then
  sum_{chi (mod q)} int_{-T}^{T} |sum_{n <= N} a_n chi(n) n^{it}|^2 dt
    << (N + q T) sum_{n <= N} |a_n|^2.

Lemma 3.5 (Easy Type II estimate).  Let x >= 2, T >= 1, q >= 1, and
F(s,chi) = prod_{i=1}^{k} S_i(s,chi) be a product of k <= 10 Dirichlet
polynomials S_i(s,chi) = sum_{n in I_i} a_i(n) chi(n) n^{-s}, where
I_i subset [N_i, 2^10 N_i], a_i(n) << n^{o(1)}, and prod_i N_i ~ x.  If there
is a subset J of {1,...,k} with
  x^{5/12} <~ prod_{i in J} N_i <~ x^{7/12},
then
  sum_{chi (mod q)} int_{-T}^{T} |F(it,chi)| dt
    <~ x + (qT)^{1/2} x^{19/24} + qT x^{1/2}.

Lemma 3.6 (Large Values estimate).  Let x >= 2, N,T >= 1, q >= 1 and
eta > 0.  Let D(s,chi) = sum_{n in I} a_n chi(n) n^{-s} be a Dirichlet
polynomial supported on I subset [N,4N] with a_n << n^{o(1)}.  Let
W subset {chi (mod q)} x [-T,T] satisfy |D(it,chi)| >= N^sigma on W and,
for distinct points, either the characters differ or |t_1 - t_2| >= 1.
Then
  |W| <<_eta N^eta (N^{2-2sigma} + q^{4/3} T N^{2-4sigma}
    + qT N^{12/5-4sigma} + (qT)^{1/2} N^{3-4sigma}).
In particular, if N <~ x^{5/12} and qT <~ x^{1/2}, then
  |W| <~ N^{2-2sigma} + (qT)^{1/2} x^{5/12} N^{2-4sigma}.
-/

/-! ### Basic Dirichlet-polynomial notation -/

/-- The Dirichlet monomial n^{-s}, written as exp (-s log n) so that no
complex power convention is needed.  For n = 0 the Lean value of log 0
is 0; all intervals below are supported on positive integers. -/
def dirichletTerm (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-s * (Real.log (n : ℝ) : ℂ))

/-- The Dirichlet monomial n^{it}. -/
def dirichletMonomial (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (((t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)

/-- A Dirichlet polynomial sum_{n in I} a_n chi(n) n^{-s} at the character chi. -/
def dirichletPoly (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ) (s : ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ I, a n * χ (n : ZMod q) * dirichletTerm n s

/-- The same polynomial at s = it, i.e. sum_{n in I} a_n chi(n) n^{it}. -/
def dirichletPolyIT (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ) (t : ℝ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ I, a n * χ (n : ZMod q) * dirichletMonomial n t

/-- The unit-group coefficient obtained by grouping a_n n^{it} according to
the residue class modulo q. -/
def unitCoeff (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ) (t : ℝ) : (ZMod q)ˣ → ℂ :=
  fun r => ∑ n ∈ I, if (n : ZMod q) = (r : ZMod q) then a n * dirichletMonomial n t else 0

lemma norm_dirichletMonomial (n : ℕ) (t : ℝ) : ‖dirichletMonomial n t‖ = 1 := by
  rw [dirichletMonomial]
  exact Complex.norm_exp_ofReal_mul_I _

lemma dirichletTerm_neg_mul_I (n : ℕ) (t : ℝ) :
    dirichletTerm n (-(t * Complex.I)) = dirichletMonomial n t := by
  unfold dirichletTerm dirichletMonomial
  congr 1
  push_cast
  ring

lemma dirichletPolyIT_eq_dirichletPoly (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ) (t : ℝ)
    (χ : DirichletCharacter ℂ q) :
    dirichletPolyIT q a I t χ = dirichletPoly q a I (-(t * Complex.I)) χ := by
  unfold dirichletPolyIT dirichletPoly
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [dirichletTerm_neg_mul_I]

/-! ### Character orthogonality and Parseval -/

/-- The finite character transform of a function on the unit group. -/
def unitCharSum {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ x : (ZMod q)ˣ, b x * χ (x : ZMod q)

theorem star_char_unit {q : ℕ} (χ : DirichletCharacter ℂ q) (x : (ZMod q)ˣ) :
    star (χ (x : ZMod q)) = χ ((x : ZMod q)⁻¹) := by
  rw [MulChar.star_apply']
  rw [MulChar.inv_apply_eq_inv']
  simp

/-- Orthogonality of all complex Dirichlet characters on the unit group. -/
theorem charOrthUnits {q : ℕ} [NeZero q] (x y : (ZMod q)ˣ) :
    (∑ χ : DirichletCharacter ℂ q, star (χ (x : ZMod q)) * χ (y : ZMod q)) =
      if x = y then (q.totient : ℂ) else 0 := by
  simp_rw [star_char_unit]
  simpa only [Units.val_inj] using
    (DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) x.isUnit (y : ZMod q))

/-- Finite Parseval identity for the Dirichlet-character transform on
(ZMod q)^*. -/
theorem charParseval {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, star (unitCharSum b χ) * unitCharSum b χ) =
      (q.totient : ℂ) * ∑ x : (ZMod q)ˣ, star (b x) * b x := by
  classical
  unfold unitCharSum
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, y]
    rw [Finset.sum_comm]
  have rearrange (χ : DirichletCharacter ℂ q) (x y : (ZMod q)ˣ) :
      star (χ (x : ZMod q)) * star (b x) * (b y * χ (y : ZMod q)) =
        (star (b x) * b y) * (star (χ (x : ZMod q)) * χ (y : ZMod q)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← Finset.mul_sum]
  simp_rw [charOrthUnits]
  simp [mul_ite]
  rw [← Finset.sum_mul]
  ring

/-- Real norm-squared form of character Parseval. -/
theorem charParseval_normSq {q : ℕ} [NeZero q] (b : (ZMod q)ˣ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, ‖unitCharSum b χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ x : (ZMod q)ˣ, ‖b x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp_rw [← Complex.normSq_eq_norm_sq]
  push_cast
  simpa only [Complex.normSq_eq_conj_mul_self, RCLike.star_def] using (charParseval b)

/-! ### Recorded reusable Parseval input

The following one-line corollary records the finite additive Parseval identity
already proved in `Conjectures.Goldbach.AnalyticLargeSieve.parseval`.  It is
the exact Mathlib/repository Parseval result available without integration in
the character variable (the frequency variable is an integer). -/

/-- Finite additive Parseval: for integer frequencies, the mean square over
one period equals the l2 mass of the coefficients. -/
theorem additive_parseval_reference (s : Finset ℕ) (z : ℕ → ℂ) (a : ℝ) :
    (∫ t in a..(a + 1), ‖∑ k ∈ s,
        z k * Conjectures.Goldbach.AnalyticLargeSieve_aux.Ex ((k : ℝ) * t)‖ ^ 2) =
      ∑ k ∈ s, ‖z k‖ ^ 2 :=
  Conjectures.Goldbach.AnalyticLargeSieve_aux.parseval s z a

/-! ### The Dirichlet polynomial as a character transform -/

lemma dirichletPolyIT_eq_unitCharSum (q : ℕ) [NeZero q] (a : ℕ → ℂ) (I : Finset ℕ)
    (t : ℝ) (χ : DirichletCharacter ℂ q) :
    dirichletPolyIT q a I t χ = unitCharSum (unitCoeff q a I t) χ := by
  classical
  unfold dirichletPolyIT unitCharSum unitCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h : IsUnit (n : ZMod q)
  · obtain ⟨r, hr⟩ := h
    rw [Finset.sum_eq_single r]
    · simp [hr, mul_assoc, mul_comm, mul_left_comm]
    · intro b _ hbr
      have hne : (n : ZMod q) ≠ (b : ZMod q) := by
        intro hnb
        apply hbr
        exact Units.ext (by simpa [hr] using hnb.symm)
      simp [hne]
    · intro hrnot
      exact absurd (Finset.mem_univ r) hrnot
  · rw [MulChar.map_nonunit χ h]
    simp only [mul_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hne : (n : ZMod q) ≠ (r : ZMod q) := by
      intro hnr
      exact h (hnr ▸ r.isUnit)
    simp [hne]

/-- Exact character-Parseval identity for a Dirichlet polynomial at a fixed
frequency.  This is the discrete L2 statement: no integration in t is
involved. -/
theorem sum_char_normSq_dirichletPolyIT (q : ℕ) [NeZero q] (a : ℕ → ℂ)
    (I : Finset ℕ) (t : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, ‖dirichletPolyIT q a I t χ‖ ^ 2) =
      (q.totient : ℝ) * ∑ r : (ZMod q)ˣ, ‖unitCoeff q a I t r‖ ^ 2 := by
  classical
  simp_rw [dirichletPolyIT_eq_unitCharSum]
  exact charParseval_normSq (unitCoeff q a I t)


/-! ### Counting a fixed residue class and the pointwise L2 bound -/

/-- In {1,...,N} a fixed residue class modulo q contains at most N / q + 1
integers. -/
lemma card_filter_mod_eq_le (q N : ℕ) [NeZero q] (r : (ZMod q)ˣ) :
    ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))).card ≤
      N / q + 1 := by
  classical
  have hq : 0 < q := NeZero.pos q
  have h : ((Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q))).card ≤
      (Finset.range (N / q + 1)).card := by
    refine Finset.card_le_card_of_injOn
      (s := (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)))
      (t := Finset.range (N / q + 1)) (f := fun n : ℕ => n / q) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)
    · intro n1 hn1 n2 hn2 hdiv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn1 hn2
      have hdiv' : n1 / q = n2 / q := hdiv
      have hmod : n1 % q = n2 % q := by
        have hEq : (n1 : ZMod q) = (n2 : ZMod q) := by
          rw [show (n1 : ZMod q) = (r : ZMod q) from hn1.2,
              show (n2 : ZMod q) = (r : ZMod q) from hn2.2]
        exact (ZMod.natCast_eq_natCast_iff n1 n2 q).mp hEq
      calc n1 = q * (n1 / q) + n1 % q := (Nat.div_add_mod n1 q).symm
        _ = q * (n2 / q) + n2 % q := by rw [hdiv', hmod]
        _ = n2 := Nat.div_add_mod n2 q
  simpa using h

/-- Cauchy--Schwarz in one residue class. -/
lemma normSq_unitCoeff_le (q N : ℕ) [NeZero q] (a : ℕ → ℂ) (t : ℝ)
    (r : (ZMod q)ˣ) :
    ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2 ≤
      ((N / q + 1 : ℕ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
          ‖a n‖ ^ 2 := by
  classical
  set s : Finset ℕ :=
    (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)) with hs
  have hsum : unitCoeff q a (Finset.Icc 1 N) t r =
      ∑ n ∈ s, a n * dirichletMonomial n t := by
    rw [unitCoeff, hs, Finset.sum_filter]
  rw [hsum]
  have hnorm : ‖∑ n ∈ s, a n * dirichletMonomial n t‖ ≤ ∑ n ∈ s, ‖a n‖ := by
    calc _ ≤ ∑ n ∈ s, ‖a n * dirichletMonomial n t‖ := norm_sum_le _ _
      _ = ∑ n ∈ s, ‖a n‖ := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [norm_mul, norm_dirichletMonomial, mul_one]
  have hsq : ‖∑ n ∈ s, a n * dirichletMonomial n t‖ ^ 2 ≤ (∑ n ∈ s, ‖a n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs : (∑ n ∈ s, ‖a n‖) ^ 2 ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := fun n : ℕ => ‖a n‖)
  have hcard : (s.card : ℝ) ≤ ((N / q + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_filter_mod_eq_le q N r
  calc ‖∑ n ∈ s, a n * dirichletMonomial n t‖ ^ 2
      ≤ (∑ n ∈ s, ‖a n‖) ^ 2 := hsq
    _ ≤ (s.card : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 := hcs
    _ ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ s, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun n _ => by positivity))

/-- Summing the one-class estimate over all units. -/
lemma sum_units_filter_le (q N : ℕ) [NeZero q] (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ r : (ZMod q)ˣ,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)), f n) ≤
      ∑ n ∈ Finset.Icc 1 N, f n := by
  classical
  let g : ℕ → ZMod q := fun n => (n : ZMod q)
  have hfib : (∑ x : ZMod q,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => g n = x), f n) =
      ∑ n ∈ Finset.Icc 1 N, f n :=
    Finset.sum_fiberwise (s := Finset.Icc 1 N) (g := g) (f := f)
  rw [← hfib]
  let e : (ZMod q)ˣ → ZMod q := fun r => (r : ZMod q)
  have hinj : Function.Injective e := fun a b h => Units.ext h
  have himage : (∑ r : (ZMod q)ˣ,
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => g n = e r), f n) =
      ∑ x ∈ (Finset.univ : Finset (ZMod q)ˣ).image e,
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => g n = x), f n := by
    rw [Finset.sum_image]
    intro a _ b _ h
    exact hinj h
  rw [himage]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
  intro x _ _
  exact Finset.sum_nonneg (fun n _ => hf n)

lemma sum_unitCoeff_normSq_le (q N : ℕ) [NeZero q] (a : ℕ → ℂ) (t : ℝ) :
    (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2) ≤
      ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  classical
  have hstep : (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2) ≤
      ∑ r : (ZMod q)ˣ, ((N / q + 1 : ℕ) : ℝ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
          ‖a n‖ ^ 2 :=
    Finset.sum_le_sum (fun r _ => normSq_unitCoeff_le q N a t r)
  calc (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2)
      ≤ ∑ r : (ZMod q)ˣ, ((N / q + 1 : ℕ) : ℝ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
            ‖a n‖ ^ 2 := hstep
    _ = ((N / q + 1 : ℕ) : ℝ) *
        ∑ r : (ZMod q)ˣ,
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod q) = (r : ZMod q)),
            ‖a n‖ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ ((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left
          (sum_units_filter_le q N (fun n => ‖a n‖ ^ 2) (fun n => by positivity))
          (by positivity)

/-- **Discrete/pointwise L2 bound.**  For every fixed frequency t,
the sum over all Dirichlet characters modulo q of |sum_{n<=N} a_n chi(n) n^{it}|^2
is at most (N+q) sum |a_n|^2.  This is the T = 1 skeleton of Lemma 3.4 and
is fully proved. -/
theorem sum_char_normSq_dirichletPolyIT_le (q N : ℕ) [NeZero q] (a : ℕ → ℂ)
    (t : ℝ) :
    (∑ χ : DirichletCharacter ℂ q,
        ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  classical
  rw [sum_char_normSq_dirichletPolyIT]
  have hphi : (q.totient : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.totient_le q
  have hnonneg : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => by positivity)
  have hmain : (q.totient : ℝ) *
      (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2) ≤
      (q : ℝ) * (((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
    calc (q.totient : ℝ) *
        (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2)
        ≤ (q : ℝ) *
            (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hphi (Finset.sum_nonneg (fun r _ => by positivity))
      _ ≤ (q : ℝ) * (((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_unitCoeff_normSq_le q N a t) (by positivity)
  have hC : (q : ℝ) * ((N / q + 1 : ℕ) : ℝ) ≤ (N : ℝ) + (q : ℝ) := by
    have hdiv : (q : ℝ) * ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.mul_div_le N q
    have hcast : ((N / q + 1 : ℕ) : ℝ) = ((N / q : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hcast]
    nlinarith
  calc (q.totient : ℝ) *
      (∑ r : (ZMod q)ˣ, ‖unitCoeff q a (Finset.Icc 1 N) t r‖ ^ 2)
      ≤ (q : ℝ) * (((N / q + 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := hmain
    _ = ((q : ℝ) * ((N / q + 1 : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        ring
    _ ≤ ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hC hnonneg


/-! ### Finite sampling, integration and the elementary part of Lemma 3.4 -/

lemma continuous_dirichletPolyIT (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ)
    (χ : DirichletCharacter ℂ q) :
    Continuous (fun t : ℝ => dirichletPolyIT q a I t χ) := by
  unfold dirichletPolyIT dirichletMonomial
  fun_prop

lemma continuous_sum_char_normSq (q : ℕ) (a : ℕ → ℂ) (I : Finset ℕ) :
    Continuous (fun t : ℝ =>
      ∑ χ : DirichletCharacter ℂ q, ‖dirichletPolyIT q a I t χ‖ ^ 2) := by
  unfold dirichletPolyIT dirichletMonomial
  fun_prop

/-- **Discrete L2 mean-value bound.**  For any finite set S of frequencies,
sum_{t in S} sum_chi |D(chi,t)|^2 <= |S| (N+q) sum |a_n|^2. -/
theorem discrete_l2_meanValue (q N : ℕ) [NeZero q] (a : ℕ → ℂ) (S : Finset ℝ) :
    (∑ t ∈ S, ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      (S.card : ℝ) * (((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
  classical
  have hstep : (∑ t ∈ S, ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      ∑ _t ∈ S, ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    refine Finset.sum_le_sum (fun t _ => ?_)
    exact sum_char_normSq_dirichletPolyIT_le q N a t
  calc (∑ t ∈ S, ∑ χ : DirichletCharacter ℂ q,
        ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2)
      ≤ ∑ _t ∈ S, ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := hstep
    _ = (S.card : ℝ) * (((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The trivial integral bound obtained by integrating the pointwise estimate:
sum_chi int_{-T}^{T} |D(chi,t)|^2 dt <= 2T (N+q) sum |a_n|^2.  This is weaker
than Lemma 3.4 by a factor T in the N term, but it is unconditional. -/
theorem meanValue_trivial (q N : ℕ) [NeZero q] (a : ℕ → ℂ) (T : ℝ) (hT : 0 ≤ T) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      2 * T * (((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := by
  classical
  let C : ℝ := ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  let f : ℝ → ℝ := fun t =>
    ∑ χ : DirichletCharacter ℂ q, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2
  have hf : Continuous f := continuous_sum_char_normSq q a (Finset.Icc 1 N)
  have hfint : IntervalIntegrable f MeasureTheory.volume (-T) T := hf.intervalIntegrable _ _
  have hswap : (∑ χ : DirichletCharacter ℂ q,
      ∫ t in (-T)..T, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) =
      ∫ t in (-T)..T, f t := by
    symm
    exact intervalIntegral.integral_finsetSum
      (fun χ _ =>
        ((continuous_dirichletPolyIT q a (Finset.Icc 1 N) χ).norm.pow 2).intervalIntegrable _ _)
  rw [hswap]
  have hmono : (∫ t in (-T)..T, f t) ≤ ∫ _t in (-T)..T, C := by
    refine intervalIntegral.integral_mono (by linarith) hfint intervalIntegrable_const ?_
    intro t
    exact sum_char_normSq_dirichletPolyIT_le q N a t
  calc (∫ t in (-T)..T, f t) ≤ ∫ _t in (-T)..T, C := hmono
    _ = C * (T - (-T)) := by rw [intervalIntegral.integral_const]; ring
    _ = 2 * T * C := by ring

/-- **Lemma 3.4 in the range 0 < T <= 1**, with the explicit constant 2.
Here the pointwise estimate suffices because T N <= N. -/
theorem lemma34_meanValue_T_le_one (q N : ℕ) [NeZero q] (a : ℕ → ℂ) (T : ℝ)
    (hT0 : 0 < T) (hT1 : T ≤ 1) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      2 * ((N : ℝ) + (q : ℝ) * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have htriv := meanValue_trivial q N a T hT0.le
  have hcoef : T * ((N : ℝ) + (q : ℝ)) ≤ (N : ℝ) + (q : ℝ) * T := by
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    nlinarith
  calc (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2)
      ≤ 2 * T * (((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2) := htriv
    _ = 2 * (T * ((N : ℝ) + (q : ℝ))) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 2 * ((N : ℝ) + (q : ℝ) * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef (by norm_num)) (by positivity)

/-- The T = 1 case of Lemma 3.4 with constant 2. -/
theorem lemma34_meanValue_T_one (q N : ℕ) [NeZero q] (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-1 : ℝ)..1, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2) ≤
      2 * ((N : ℝ) + (q : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  simpa using lemma34_meanValue_T_le_one q N a 1 zero_lt_one le_rfl


/-! ### Exact statements of Lemmas 3.4, 3.5 and 3.6 -/

/-- a_n << n^{o(1)}: for every eps > 0 there is a constant C with
|a_n| <= C n^eps for all positive n. -/
def CoeffSubpoly (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ ε

/-- A << B up to x^{o(1)} (Vinogradov's weak asymptotic notation):
for every eps > 0, A <= C_eps x^eps B. -/
def LessApprox (x A B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ A ≤ C * x ^ ε * B

/-- **Lemma 3.4 (Mean value theorem)**, exact shape.

For every q, N >= 1, T >= 1 and every complex sequence a_n,
sum_{chi mod q} int_{-T}^{T} |sum_{n<=N} a_n chi(n) n^{it}|^2 dt
  << (N + qT) sum_{n<=N} |a_n|^2.

The statement is kept as a Prop with an unspecified absolute constant,
matching the paper's <<.  The T = 1 and 0 < T <= 1 cases are proved above;
the general case is the Montgomery--Vaughan mean value theorem
([6, Theorem 6.4], [4, Chapter 9]). -/
def MeanValueTheorem : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (q N : ℕ) [NeZero q] (T : ℝ) (a : ℕ → ℂ),
      1 ≤ N → 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖dirichletPolyIT q a (Finset.Icc 1 N) t χ‖ ^ 2)
      ≤ C * ((N : ℝ) + (q : ℝ) * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2

/-- **Lemma 3.5 (Easy Type II estimate)**, exact shape.

F(s,chi) = prod_{i=1}^{k} S_i(s,chi), k <= 10, each S_i is a Dirichlet
polynomial on I_i subset [N_i, 2^10 N_i] with coefficients << n^{o(1)},
prod N_i ~ x, and some subproduct has length between x^{5/12} and
x^{7/12} up to x^{o(1)}.  Then
sum_{chi mod q} int_{-T}^{T} |F(it,chi)| dt
  <~ x + (qT)^{1/2} x^{19/24} + qT x^{1/2}.

The length constants c1,c2 are explicit parameters so that the conclusion's
constant may depend on them (the paper suppresses this dependence in ~). -/
def EasyTypeIIEstimate : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ (k : ℕ) (N : Fin k → ℕ) (I : Fin k → Finset ℕ) (a : Fin k → ℕ → ℂ),
    k ≤ 10 →
    (∀ i, 1 ≤ N i) →
    (∀ i, I i ⊆ Finset.Icc (N i) (2 ^ 10 * N i)) →
    (∀ i, CoeffSubpoly (a i)) →
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x T : ℝ) (q : ℕ) [NeZero q],
        2 ≤ x → 1 ≤ T →
        c₁ * x ≤ ∏ i : Fin k, (N i : ℝ) →
        (∏ i : Fin k, (N i : ℝ)) ≤ c₂ * x →
        (∃ J : Finset (Fin k),
          LessApprox x (x ^ ((5 : ℝ) / 12)) (∏ i ∈ J, (N i : ℝ)) ∧
          LessApprox x (∏ i ∈ J, (N i : ℝ)) (x ^ ((7 : ℝ) / 12))) →
        (∑ χ : DirichletCharacter ℂ q,
          ∫ t in (-T)..T,
            ‖∏ i : Fin k, dirichletPoly q (a i) (I i) (t * Complex.I) χ‖)
        ≤ C * x ^ ε *
            (x + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * x ^ ((19 : ℝ) / 24)
              + (q : ℝ) * T * x ^ ((1 : ℝ) / 2))

/-- **Lemma 3.6 (Large Values estimate)**, exact shape.

D(s,chi) = sum_{n in I} a_n chi(n) n^{-s}, I subset [N,4N],
a_n << n^{o(1)}.  W subset {chi mod q} x [-T,T] consists of pairs where
|D(it,chi)| >= N^sigma, and distinct points are separated either by a
different character or by |t1-t2| >= 1.  Then
|W| <<_eta N^eta (N^{2-2sigma} + q^{4/3} T N^{2-4sigma}
  + qT N^{12/5-4sigma} + (qT)^{1/2} N^{3-4sigma}).

The range condition |t| <= T is made explicit in the hypothesis
forall p in W, |p.2| <= T. -/
def LargeValuesEstimate : Prop :=
  ∀ η : ℝ, 0 < η →
  ∀ (I : Finset ℕ) (a : ℕ → ℂ), CoeffSubpoly a →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (T : ℝ) (q : ℕ) [NeZero q] (σ : ℝ)
        (W : Finset (DirichletCharacter ℂ q × ℝ)),
        1 ≤ N → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        I ⊆ Finset.Icc N (4 * N) →
        (∀ p ∈ W, |p.2| ≤ T) →
        (∀ p ∈ W, (N : ℝ) ^ σ ≤ ‖dirichletPoly q a I (p.2 * Complex.I) p.1‖) →
        (∀ p ∈ W, ∀ r ∈ W, p ≠ r → p.1 ≠ r.1 ∨ 1 ≤ |p.2 - r.2|) →
        (W.card : ℝ) ≤ C * (N : ℝ) ^ η *
          ((N : ℝ) ^ (2 - 2 * σ)
            + (q : ℝ) ^ ((4 : ℝ) / 3) * T * (N : ℝ) ^ (2 - 4 * σ)
            + (q : ℝ) * T * (N : ℝ) ^ ((12 : ℝ) / 5 - 4 * σ)
            + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ (3 - 4 * σ))

/-- The "in particular" form of Lemma 3.6: if N <~ x^{5/12} and
qT <~ x^{1/2}, then
|W| <~ N^{2-2sigma} + (qT)^{1/2} x^{5/12} N^{2-4sigma}. -/
def LargeValuesEstimateCorollary : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ (I : Finset ℕ) (a : ℕ → ℂ), CoeffSubpoly a →
    ∃ C : ℝ, 0 < C ∧
      ∀ (x : ℝ) (N : ℕ) (T : ℝ) (q : ℕ) [NeZero q] (σ : ℝ)
        (W : Finset (DirichletCharacter ℂ q × ℝ)),
        2 ≤ x → 1 ≤ N → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        I ⊆ Finset.Icc N (4 * N) →
        LessApprox x (N : ℝ) (x ^ ((5 : ℝ) / 12)) →
        LessApprox x ((q : ℝ) * T) (x ^ ((1 : ℝ) / 2)) →
        (∀ p ∈ W, |p.2| ≤ T) →
        (∀ p ∈ W, (N : ℝ) ^ σ ≤ ‖dirichletPoly q a I (p.2 * Complex.I) p.1‖) →
        (∀ p ∈ W, ∀ r ∈ W, p ≠ r → p.1 ≠ r.1 ∨ 1 ≤ |p.2 - r.2|) →
        (W.card : ℝ) ≤ C * x ^ ε *
          ((N : ℝ) ^ (2 - 2 * σ)
            + ((q : ℝ) * T) ^ ((1 : ℝ) / 2) * x ^ ((5 : ℝ) / 12)
                * (N : ℝ) ^ (2 - 4 * σ))

/-! ### Declarations with the remaining analytic gaps -/

/-- Lemma 3.4 in full generality.

**Status: sorry.**  The missing input is the Montgomery--Vaughan mean value
theorem for Dirichlet polynomials.  The pointwise character Parseval bound
sum_char_normSq_dirichletPolyIT_le proves the qT part at T = 1 and the
range 0 < T <= 1 exactly (lemma34_meanValue_T_le_one); the N term for
large T requires cancellation in the integral. -/
theorem meanValueTheorem : MeanValueTheorem := by
  sorry

/-- Lemma 3.5, conditional on Lemma 3.4.

**Status: sorry.**  Paper proof: split F = M1 M2 using the index set I,
apply Cauchy--Schwarz, then Lemma 3.4 to M1 and M2.  The extra missing
elementary input is the coefficient mass estimate
sum_{n in I_i} |a_i(n)|^2 << N_i^{1+o(1)} from a_i(n) << n^{o(1)}. -/
theorem easyTypeIIEstimate_of_meanValue (h34 : MeanValueTheorem) :
    EasyTypeIIEstimate := by
  sorry

/-- Lemma 3.5 as a standalone statement, derived from the conditional
bridge above and the (still open) full mean value theorem. -/
theorem easyTypeIIEstimate : EasyTypeIIEstimate :=
  easyTypeIIEstimate_of_meanValue meanValueTheorem

/-- Lemma 3.6 in full generality.

**Status: sorry.**  The N^{2-2sigma} term is the diagonal/large-sieve term;
the q^{4/3} and qT terms require the Guth--Maynard and
Chen--Gupta--Li large-value estimates, neither of which is present in the
repository.  The file records the exact target and the elementary L2 bounds
that can be used as inputs. -/
theorem largeValuesEstimate : LargeValuesEstimate := by
  sorry

/-- The "in particular" corollary of Lemma 3.6.

**Status: sorry.**  It follows from LargeValuesEstimate by absorbing
N <~ x^{5/12} and qT <~ x^{1/2} into x^eps; the exponent arithmetic is
routine but not formalized here. -/
theorem largeValuesEstimateCorollary_of_largeValues (h36 : LargeValuesEstimate) :
    LargeValuesEstimateCorollary := by
  sorry

/-- The corollary as a standalone statement, derived from the conditional
reduction above and the (still open) full large-values estimate. -/
theorem largeValuesEstimateCorollary : LargeValuesEstimateCorollary :=
  largeValuesEstimateCorollary_of_largeValues largeValuesEstimate

end Conjectures.Goldbach

