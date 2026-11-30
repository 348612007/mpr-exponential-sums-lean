import Mathlib

/-!
# Heath-Brown identity (Lemma 3.3)

This file formalizes the arithmetic-function core of the Heath-Brown identity
used in Lemma 3.3.  The truncation parameter is `Y = (2*x)^(1/5)`; the
`j`-th summand is `log * ζ^(j-1) * μ_Y^j`, where `μ_Y` is the Möbius function
truncated at height `Y`.

The elementary parts (the scalar binomial sum, the coefficient bound, and the
`K = 1` case) are proved.  The full `K = 5` convolution identity is stated in
`heathBrown_identity`; its remaining proof is the truncated-Möbius binomial
support argument described at the `sorry` below.
-/


noncomputable section
open Finset
open scoped ArithmeticFunction
namespace Conjectures.Goldbach

/-- Truncated Möbius function: `μ(n)` if `n ≤ Y`, and `0` otherwise. -/
def moebiusTrunc (Y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Y then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩


lemma moebiusTrunc_apply_of_le {Y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    moebiusTrunc Y n = (ArithmeticFunction.moebius n : ℝ) := by
  simp [moebiusTrunc, hn]

lemma moebiusTrunc_apply_of_gt {Y : ℝ} {n : ℕ} (hn : Y < (n : ℝ)) :
    moebiusTrunc Y n = 0 := by
  simp [moebiusTrunc, show ¬ (n : ℝ) ≤ Y from by linarith]

/-- The coefficient `(-1)^(j-1) * C(K,j)` in the Heath-Brown identity. -/
def heathBrownCoeff (K j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)

/-- The `j`-th convolution factor in the Heath-Brown identity:
`log * 1^(j-1) * μ_Y^j`. -/
def heathBrownTerm (Y : ℝ) (j : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
    (moebiusTrunc Y) ^ j

/-- The full Heath-Brown sum with parameter `K` and truncation height `Y`. -/
def heathBrownSum (K : ℕ) (Y : ℝ) : ArithmeticFunction ℝ :=
  ∑ j ∈ Finset.Icc 1 K, heathBrownCoeff K j • heathBrownTerm Y j

/-- The scalar binomial identity used in the Heath-Brown expansion. -/
lemma sum_heathBrownCoeff_five :
    (∑ j ∈ Finset.Icc 1 5, heathBrownCoeff 5 j) = 1 := by
  norm_num [heathBrownCoeff, Finset.sum_Icc_succ_top, Nat.choose]

/-- The K = 1 case: if `n ≤ Y` then the truncated convolution is the full
von Mangoldt convolution `log * μ = Λ`. -/
lemma heathBrownSum_one_apply {Y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    heathBrownSum 1 Y n = ArithmeticFunction.vonMangoldt n := by
  have hterm : heathBrownSum 1 Y n = (ArithmeticFunction.log * moebiusTrunc Y) n := by
    simp [heathBrownSum, heathBrownTerm, heathBrownCoeff]
  rw [hterm]
  have htrunc : (ArithmeticFunction.log * moebiusTrunc Y) n =
      (ArithmeticFunction.log * ArithmeticFunction.moebius) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hmem := Nat.mem_divisorsAntidiagonal.mp hx
    have hprod : x.fst * x.snd = n := hmem.1
    have hn0 : n ≠ 0 := hmem.2
    have hle : x.snd ≤ n := by
      rcases Nat.eq_zero_or_pos x.snd with h0 | h0
      · simp [h0]
      · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.fst, by rw [mul_comm, hprod]⟩
    have hleY : (x.snd : ℝ) ≤ Y := (by exact_mod_cast hle : (x.snd : ℝ) ≤ (n : ℝ)).trans hn
    simp [moebiusTrunc, hleY]
  rw [htrunc, ArithmeticFunction.log_mul_moebius_eq_vonMangoldt]


/-- The five Heath-Brown coefficients are uniformly bounded (the `c_j ≪ 1`
part of Lemma 3.3). -/
lemma abs_heathBrownCoeff_five_le (j : ℕ) (hj : j ∈ Finset.Icc 1 5) :
    |heathBrownCoeff 5 j| ≤ 10 := by
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hj5 : j ≤ 5 := (Finset.mem_Icc.mp hj).2
  interval_cases j <;> norm_num [heathBrownCoeff, Nat.choose]

/-- Heath-Brown identity with `K = 5`, in the exact form needed for Lemma 3.3:
for `n ≤ 2x`, the von Mangoldt function is the alternating sum of the five
convolution powers of the truncated Möbius function, with truncation height
`(2x)^(1/5)`. -/
theorem heathBrown_identity
    (x : ℕ) (hx : 2 ≤ x) :
    ∀ n : ℕ, n ≤ 2 * x →
      ArithmeticFunction.vonMangoldt n =
        heathBrownSum 5 ((2 * (x : ℝ)) ^ ((1 : ℝ) / 5)) n := by
  -- The remaining step is the truncated-Möbius binomial identity:
  -- with `c = μ_Y * ζ`, the convolution `(1 - c)^5` is supported on
  -- `n > Y^5`; for `n ≤ 2x = Y^5` the alternating binomial expansion
  -- therefore collapses to `log * μ = Λ`.  Formalizing this support
  -- argument (together with the Dirichlet-inverse cancellation) is the
  -- main remaining work.
  sorry

end Conjectures.Goldbach
