import Mathlib

noncomputable section
open Finset
namespace Conjectures.Goldbach

/-- The additive character e(t) = exp(2*pi*i*t). -/
def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

/-- The von Mangoldt exponential sum over n < N. -/
def primeExpSum (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * x)

/-- The N^{o(1)} form of Maynard--Pandey--Radziwill Theorem 1.1. -/
def MPRMain : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ N →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ x : ℝ,
        |x - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |x - (a : ℝ) / (q : ℝ)|)
        ‖primeExpSum N x‖ ≤ (N : ℝ) ^ η * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24))

/-- The dyadic form of Proposition 3.11. -/
def MPRDyadic : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ η * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24))

/-- Kumchev's small-B estimate in the form needed for Section 4. -/
def KumchevSmallB : Prop :=
  ∀ η : ℝ, 0 < η → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ η * ((x : ℝ) / Real.sqrt B)

/-! ### Elementary estimates used in the Section 4 reduction -/

/-- The exponential kernel has unit modulus. -/
lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

/-- The norm of a single von Mangoldt summand. -/
lemma norm_vonMangoldt_mul_e (n : ℕ) (x : ℝ) :
    ‖(ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * x)‖ =
      ArithmeticFunction.vonMangoldt n := by
  rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Chebyshev's bound for the (complex) von Mangoldt sum over an initial segment. -/
lemma norm_sum_range_le_chebyshev (N : ℕ) (x : ℝ) :
    ‖∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * x)‖ ≤
      (Real.log 4 + 4) * (N : ℝ) := by
  calc
    ‖∑ n ∈ Finset.range N, (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * x)‖
        ≤ ∑ n ∈ Finset.range N,
            ‖(ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * x)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_vonMangoldt_mul_e]
    _ ≤ (Real.log 4 + 4) * (N : ℝ) := Chebyshev.sum_range_vonMangoldt_le N

/-- Chebyshev's bound in the notation of the file. -/
lemma norm_primeExpSum_le_chebyshev (N : ℕ) (x : ℝ) :
    ‖primeExpSum N x‖ ≤ (Real.log 4 + 4) * (N : ℝ) := by
  simpa [primeExpSum] using norm_sum_range_le_chebyshev N x

/-! ### Section 4 reduction: dyadic partition, block estimates and final assembly -/






lemma m_div_sqrt_B'_le_N_div_sqrt_B {N m q : ℕ} {ε : ℝ}
    (hm : 0 < m) (hmN : m ≤ N) (hq : 0 < q) :
    (m : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (m : ℝ) * |ε|)) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|)) := by
  set B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) with hBdef
  set B' : ℝ := max (q : ℝ) ((q : ℝ) * (m : ℝ) * |ε|) with hB'def
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hmR (by exact_mod_cast hmN)
  have hBpos : 0 < B := lt_of_lt_of_le hqR (le_max_left _ _)
  have hB'pos : 0 < B' := lt_of_lt_of_le hqR (le_max_left _ _)
  have hmN' : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hcoef : 0 ≤ (m : ℝ) / (N : ℝ) := by positivity
  have hB'ge : (m : ℝ) / (N : ℝ) * B ≤ B' := by
    rw [hBdef, hB'def, mul_max_of_nonneg ((q : ℝ)) ((q : ℝ) * (N : ℝ) * |ε|) hcoef]
    apply max_le_max
    · have hdiv : (m : ℝ) / (N : ℝ) ≤ 1 := div_le_one_of_le₀ hmN' hNpos.le
      have h := mul_le_mul_of_nonneg_left hdiv hqR.le
      simpa [mul_comm] using h
    · field_simp
      exact le_rfl
  have hsqrt_le : Real.sqrt ((m : ℝ) / (N : ℝ) * B) ≤ Real.sqrt B' := Real.sqrt_le_sqrt hB'ge
  have hquot : (m : ℝ) / Real.sqrt B' ≤ (m : ℝ) / Real.sqrt ((m : ℝ) / (N : ℝ) * B) := by
    gcongr
  calc
    (m : ℝ) / Real.sqrt B' ≤ (m : ℝ) / Real.sqrt ((m : ℝ) / (N : ℝ) * B) := hquot
    _ = (Real.sqrt (m : ℝ) * Real.sqrt (N : ℝ)) / Real.sqrt B := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hmR), ne_of_gt (Real.sqrt_pos.mpr hNpos),
          ne_of_gt (Real.sqrt_pos.mpr hBpos)]
        nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ))]
    _ ≤ (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / Real.sqrt B := by
        gcongr
    _ = (N : ℝ) / Real.sqrt B := by rw [Real.mul_self_sqrt hNpos.le]



lemma Rat.den_divInt_eq_natAbs {a b : ℤ} (hb : 0 < b) (h : a.natAbs.Coprime b.natAbs) :
    (Rat.divInt a b).den = b.natAbs := by
  have hEq : ((Rat.divInt a b).den : ℤ) = b := by
    rw [Rat.divInt_eq_div]
    exact Rat.den_div_eq_of_coprime hb h
  have := congrArg Int.natAbs hEq
  simpa using this

lemma Rat.den_div_eq_den {a : ℤ} {q : ℕ} (hq : 0 < q) (h : a.natAbs.Coprime q) :
    ((a : ℚ) / (q : ℚ)).den = q := by
  have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have h' : a.natAbs.Coprime ((q : ℤ).natAbs) := by simpa using h
  rw [show (a : ℚ) / (q : ℚ) = Rat.divInt a (q : ℤ) by
    rw [Rat.divInt_eq_div]; push_cast; rfl]
  rw [Rat.den_divInt_eq_natAbs hqZ h']
  simp





lemma m_div_sqrt_sqrt_div_two_le {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) / Real.sqrt (Real.sqrt (N : ℝ) / 2) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hmR (by exact_mod_cast hmN)
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hpow : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  have hsqrt : Real.sqrt (Real.sqrt (N : ℝ) / 2) =
      (N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt 2 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow (Real.sqrt (N : ℝ)),
      Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_mul (by positivity)]
    norm_num
  have hdiv : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)
        = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 4) := by rw [Real.rpow_sub hNpos]
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  rw [hsqrt]
  calc
    (m : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt 2)
        = (m : ℝ) * Real.sqrt 2 / (N : ℝ) ^ ((1 : ℝ) / 4) := by field_simp
    _ ≤ (N : ℝ) * Real.sqrt 2 / (N : ℝ) ^ ((1 : ℝ) / 4) := by gcongr
    _ = Real.sqrt 2 * ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by ring
    _ = Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hdiv]
    _ ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by gcongr


lemma B'_ge_of_small {N m q q' : ℕ} {ε ε' : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hm : 0 < m)
    (hqN : (q : ℝ) ≤ Real.sqrt (N : ℝ))
    (hε : |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    (hsmall : (q' : ℝ) < Real.sqrt (N : ℝ) / 2)
    (hfrac : 1 / ((q : ℝ) * (q' : ℝ)) ≤ |ε| + |ε'|) :
    (m : ℝ) / (2 * Real.sqrt (N : ℝ)) ≤
      max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |ε'|) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := by
    have hq_sq : (q : ℝ) ^ 2 ≤ (N : ℝ) := by
      nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)), Real.sqrt_nonneg (N : ℝ)]
    have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    linarith
  have hsqrtN : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hden2 : 0 < 2 * (q : ℝ) * (q' : ℝ) := by positivity
  have hlt : 2 * (q : ℝ) * (q' : ℝ) < (q : ℝ) * Real.sqrt (N : ℝ) := by
    nlinarith
  have hε_lt : |ε| < 1 / (2 * (q : ℝ) * (q' : ℝ)) := by
    calc |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)) := hε
      _ < 1 / (2 * (q : ℝ) * (q' : ℝ)) := one_div_lt_one_div_of_lt hden2 hlt
  have htwo : 1 / ((q : ℝ) * (q' : ℝ)) = 2 * (1 / (2 * (q : ℝ) * (q' : ℝ))) := by
    field_simp
  have hε'_gt : 1 / (2 * (q : ℝ) * (q' : ℝ)) ≤ |ε'| := by
    linarith
  have hmain : (m : ℝ) / (2 * Real.sqrt (N : ℝ)) ≤ (q' : ℝ) * (m : ℝ) * |ε'| := by
    have h1 : (q' : ℝ) * (m : ℝ) * (1 / (2 * (q : ℝ) * (q' : ℝ))) =
        (m : ℝ) / (2 * (q : ℝ)) := by field_simp
    have h2 : (q' : ℝ) * (m : ℝ) * (1 / (2 * (q : ℝ) * (q' : ℝ))) ≤
        (q' : ℝ) * (m : ℝ) * |ε'| := by
      gcongr
    have h3 : (m : ℝ) / (2 * Real.sqrt (N : ℝ)) ≤ (m : ℝ) / (2 * (q : ℝ)) := by
      gcongr
    linarith
  exact hmain.trans (le_max_right _ _)


lemma m_div_sqrt_div_le {N m : ℕ} (hm : 0 < m) (hmN : m ≤ N) :
    (m : ℝ) / Real.sqrt ((m : ℝ) / (2 * Real.sqrt (N : ℝ))) ≤
      2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hmR (by exact_mod_cast hmN)
  have hsqrtN : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtm : (0 : ℝ) < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hsqrt_den : Real.sqrt (2 * Real.sqrt (N : ℝ)) =
      Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (Real.sqrt (N : ℝ)),
      Real.sqrt_eq_rpow (N : ℝ), ← Real.rpow_mul (by positivity)]
    norm_num
  have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hmN)
  have hsqrtN_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hpow_mul : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) =
      (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [← Real.rpow_add hNpos]
    norm_num
  calc
    (m : ℝ) / Real.sqrt ((m : ℝ) / (2 * Real.sqrt (N : ℝ)))
        = (m : ℝ) / (Real.sqrt (m : ℝ) / Real.sqrt (2 * Real.sqrt (N : ℝ))) := by
            rw [Real.sqrt_div (by positivity)]
    _ = (m : ℝ) * Real.sqrt (2 * Real.sqrt (N : ℝ)) / Real.sqrt (m : ℝ) := by rw [div_div_eq_mul_div]
    _ = (m : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4)) / Real.sqrt (m : ℝ) := by
        rw [hsqrt_den]
    _ = Real.sqrt (m : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
        field_simp
        rw [Real.sq_sqrt hmR.le]
    _ ≤ Real.sqrt (N : ℝ) * (Real.sqrt 2 * (N : ℝ) ^ ((1 : ℝ) / 4)) := by gcongr
    _ = Real.sqrt 2 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [hsqrtN_eq]; ring
    _ = Real.sqrt 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hpow_mul]
    _ ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by gcongr


lemma inv_qq'_le_abs_add {q q' : ℕ} {a a' : ℤ} {α : ℝ}
    (hq : 0 < q) (hq' : 0 < q')
    (hne : (a' : ℝ) / (q' : ℝ) ≠ (a : ℝ) / (q : ℝ)) :
    1 / ((q : ℝ) * (q' : ℝ)) ≤
      |α - (a : ℝ) / (q : ℝ)| + |α - (a' : ℝ) / (q' : ℝ)| := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hden : (0 : ℝ) < (q : ℝ) * (q' : ℝ) := by positivity
  have hne_int : (a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ) ≠ 0 := by
    intro h
    apply hne
    have hreal : (a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ) = 0 := by exact_mod_cast h
    field_simp [hqR.ne', hq'R.ne']
    nlinarith
  have hnum_abs_ge : (1 : ℝ) ≤ |(a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)| := by
    have hInt : (1 : ℤ) ≤ |(a : ℤ) * (q' : ℤ) - (a' : ℤ) * (q : ℤ)| :=
      Int.one_le_abs hne_int
    exact_mod_cast hInt
  have hfrac : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| =
      |(a : ℝ) * (q' : ℝ) - (a' : ℝ) * (q : ℝ)| / ((q : ℝ) * (q' : ℝ)) := by
    rw [div_sub_div _ _ hqR.ne' hq'R.ne', abs_div, abs_of_pos hden]
    congr 1
    ring_nf
  have h1 : 1 / ((q : ℝ) * (q' : ℝ)) ≤
      |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| := by
    rw [hfrac]
    gcongr
  have h2 : |(a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ)| ≤
      |α - (a : ℝ) / (q : ℝ)| + |α - (a' : ℝ) / (q' : ℝ)| := by
    have hEq : (a : ℝ) / (q : ℝ) - (a' : ℝ) / (q' : ℝ) =
        ((a : ℝ) / (q : ℝ) - α) + (α - (a' : ℝ) / (q' : ℝ)) := by ring
    rw [hEq]
    calc |((a : ℝ) / (q : ℝ) - α) + (α - (a' : ℝ) / (q' : ℝ))|
        ≤ |(a : ℝ) / (q : ℝ) - α| + |α - (a' : ℝ) / (q' : ℝ)| := abs_add_le _ _
      _ = |α - (a : ℝ) / (q : ℝ)| + |α - (a' : ℝ) / (q' : ℝ)| := by
          rw [abs_sub_comm]
  exact h1.trans h2

lemma m_div_sqrt_B'_le_of_ge {N m : ℕ} {B' : ℝ} (hm : 0 < m) (hmN : m ≤ N)
    (_hB'pos : 0 < B')
    (hge : (m : ℝ) / (2 * Real.sqrt (N : ℝ)) ≤ B') :
    (m : ℝ) / Real.sqrt B' ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hmR (by exact_mod_cast hmN)
  have hbase : 0 < (m : ℝ) / (2 * Real.sqrt (N : ℝ)) := by positivity
  have hsqrt : Real.sqrt ((m : ℝ) / (2 * Real.sqrt (N : ℝ))) ≤ Real.sqrt B' := Real.sqrt_le_sqrt hge
  have hquot : (m : ℝ) / Real.sqrt B' ≤ (m : ℝ) / Real.sqrt ((m : ℝ) / (2 * Real.sqrt (N : ℝ))) := by
    gcongr
  exact hquot.trans (m_div_sqrt_div_le hm hmN)


lemma m_div_sqrt_B'_le_of_q'_ge {N m : ℕ} {B' : ℝ} (hm : 0 < m) (hmN : m ≤ N)
    (hge : Real.sqrt (N : ℝ) / 2 ≤ B') :
    (m : ℝ) / Real.sqrt B' ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hmR (by exact_mod_cast hmN)
  have hbase : 0 < Real.sqrt (N : ℝ) / 2 := by positivity
  have hsqrt : Real.sqrt (Real.sqrt (N : ℝ) / 2) ≤ Real.sqrt B' := Real.sqrt_le_sqrt hge
  have hquot : (m : ℝ) / Real.sqrt B' ≤ (m : ℝ) / Real.sqrt (Real.sqrt (N : ℝ) / 2) := by
    gcongr
  exact hquot.trans (m_div_sqrt_sqrt_div_two_le hm hmN)

lemma m_div_sqrt_B'_le_of_ne {N m q q' : ℕ} {a a' : ℤ} {α : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hm : 0 < m) (hmN : m ≤ N)
    (hqN : (q : ℝ) ≤ Real.sqrt (N : ℝ))
    (hε : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    (_hε' : |α - (a' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * Real.sqrt (m : ℝ)))
    (hne : (a' : ℝ) / (q' : ℝ) ≠ (a : ℝ) / (q : ℝ)) :
    (m : ℝ) / Real.sqrt (max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|)) ≤
      2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
        (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hB'pos : 0 < max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|) :=
    lt_of_lt_of_le hq'R (le_max_left _ _)
  by_cases hbig : Real.sqrt (N : ℝ) / 2 ≤ (q' : ℝ)
  · have hB'ge : Real.sqrt (N : ℝ) / 2 ≤
        max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|) :=
      hbig.trans (le_max_left _ _)
    have hbound := m_div_sqrt_B'_le_of_q'_ge hm hmN hB'ge
    calc
      (m : ℝ) / Real.sqrt (max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|))
          ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := hbound
      _ ≤ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
            (N : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hnonneg : 0 ≤ (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) := by positivity
        nlinarith
  · have hsmall : (q' : ℝ) < Real.sqrt (N : ℝ) / 2 := lt_of_not_ge hbig
    have hfrac := inv_qq'_le_abs_add (α := α) hq hq' hne
    have hB'ge := B'_ge_of_small hq hq' hm hqN hε hsmall hfrac
    have hbound := m_div_sqrt_B'_le_of_ge hm hmN hB'pos hB'ge
    calc
      (m : ℝ) / Real.sqrt (max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|))
          ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := hbound
      _ ≤ 2 * ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
            (N : ℝ) ^ ((3 : ℝ) / 4)) := by
        have hnonneg : 0 ≤ (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) := by positivity
        nlinarith


lemma max_q_qNeps_le_sqrt {q N : ℕ} {ε : ℝ} (hq : 0 < q) (hqN : q ^ 2 ≤ N)
    (hε : |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ))) :
    max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) ≤ Real.sqrt (N : ℝ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have : (q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hqN
    linarith
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hq_le : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hqR.le]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hqN)
  have hqN_le : (q : ℝ) * (N : ℝ) * |ε| ≤ Real.sqrt (N : ℝ) := by
    calc (q : ℝ) * (N : ℝ) * |ε|
        ≤ (q : ℝ) * (N : ℝ) * (1 / ((q : ℝ) * Real.sqrt (N : ℝ))) := by gcongr
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := by field_simp
      _ = Real.sqrt (N : ℝ) := by
          rw [Real.div_sqrt]
  exact max_le hq_le hqN_le



lemma exists_coprime_approx (α : ℝ) {x : ℕ} (hx : 1 ≤ x) :
    ∃ a' : ℤ, ∃ q' : ℕ, 0 < q' ∧ q' ^ 2 ≤ x ∧ Nat.Coprime a'.natAbs q' ∧
      |α - (a' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * Real.sqrt (x : ℝ)) := by
  let n := Nat.sqrt x
  have hn : 0 < n := by
    rw [Nat.sqrt_pos]
    omega
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  refine ⟨r.num, r.den, r.den_pos, ?_, r.reduced, ?_⟩
  · calc r.den ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hden 2
      _ ≤ x := Nat.sqrt_le' x
  · have hcast : (r.num : ℝ) / (r.den : ℝ) = (r : ℝ) := (Rat.cast_def r).symm
    rw [hcast]
    have hqpos : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (x : ℝ) := by
      exact Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < x by omega))
    have hsqrt_lt : Real.sqrt (x : ℝ) < (n : ℝ) + 1 := by
      simpa [n] using Real.real_sqrt_lt_nat_sqrt_succ (a := x)
    have hlt : r.den * Real.sqrt (x : ℝ) < r.den * ((n : ℝ) + 1) := by
      nlinarith
    have hdenpos : 0 < r.den * Real.sqrt (x : ℝ) := by positivity
    calc |α - (r : ℝ)| ≤ 1 / (((n : ℝ) + 1) * r.den) := hr
      _ ≤ 1 / (r.den * Real.sqrt (x : ℝ)) := by
          apply one_div_le_one_div_of_le
          · exact hdenpos
          · nlinarith
lemma m_div_sqrt_B'_le_of_eq {N m q q' : ℕ} {a a' : ℤ} {α : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hm : 0 < m) (hmN : m ≤ N)
    (hcop : Nat.Coprime a'.natAbs q') (hcopq : Nat.Coprime a.natAbs q)
    (heq : (a' : ℝ) / (q' : ℝ) = (a : ℝ) / (q : ℝ)) :
    (m : ℝ) / Real.sqrt (max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |α - (a' : ℝ) / (q' : ℝ)|)) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) := by
  let r : ℚ := (a' : ℚ) / (q' : ℚ)
  let s : ℚ := (a : ℚ) / (q : ℚ)
  have hrs : r = s := by
    apply Rat.cast_injective (α := ℝ)
    dsimp [r, s]
    exact_mod_cast heq
  have hdenr : r.den = q' := by
    dsimp [r]
    exact Rat.den_div_eq_den hq' hcop
  have hdens : s.den = q := by
    dsimp [s]
    exact Rat.den_div_eq_den hq hcopq
  have hq'_eq : q' = q := by
    have := congrArg Rat.den hrs
    simpa [hdenr, hdens] using this
  rw [hq'_eq] at heq ⊢
  rw [heq]
  exact m_div_sqrt_B'_le_N_div_sqrt_B hm hmN hq


lemma dyadic_block_bound
    {δ : ℝ} (hδ : 0 < δ) {xD xK : ℕ}
    (hDx : ∀ x : ℕ, xD ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)))
    (hKx : ∀ x : ℕ, xK ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B))
    {N : ℕ} {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (hcop : Nat.Coprime a.natAbs q)
    (hε : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    {m : ℕ} (hmD : xD ≤ m) (hmK : xK ≤ m) (hmN : m ≤ N) (hm1 : 1 ≤ m) :
    ‖∑ n ∈ Finset.Ioc m (2 * m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      3 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) := by
  obtain ⟨a', q', hq', hq'm', hcop', hε'⟩ := exists_coprime_approx α hm1
  set ε : ℝ := α - (a : ℝ) / (q : ℝ) with hεdef
  set ε' : ℝ := α - (a' : ℝ) / (q' : ℝ) with hε'def
  set B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) with hBdef
  set B' : ℝ := max (q' : ℝ) ((q' : ℝ) * (m : ℝ) * |ε'|) with hB'def
  have hm0 : 0 < m := by omega
  have hN1 : 1 ≤ N := le_trans hm1 hmN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hBpos : 0 < B := lt_of_lt_of_le hqR (by rw [hBdef]; exact le_max_left _ _)
  have hq'R : (0 : ℝ) < q' := by exact_mod_cast hq'
  have hB'pos : 0 < B' := by
    rw [hB'def]
    exact lt_of_lt_of_le hq'R (le_max_left _ _)
  have hεB : |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)) := by simpa [hεdef] using hε
  have hεB' : |ε'| ≤ 1 / ((q' : ℝ) * Real.sqrt (m : ℝ)) := by simpa [hε'def] using hε'
  have hB'le_sqrt : B' ≤ Real.sqrt (m : ℝ) := by
    simpa [hB'def, hε'def] using max_q_qNeps_le_sqrt hq' hq'm' hεB'
  have hB'le_half : B' ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact hB'le_sqrt
  have hq_le_sqrtN : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (q : ℝ))]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hqN)
  have hmain_sum : ‖∑ n ∈ Finset.Ioc m (2 * m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B' + (m : ℝ) ^ ((19 : ℝ) / 24)) := by
    by_cases hge : (m : ℝ) ^ ((4 : ℝ) / 9) ≤ B'
    · have hDapp := hDx m hmD q' hq' hq'm' a' hcop' ε' hεB' hge hB'le_half
      simpa [hB'def, hε'def] using hDapp
    · have hlt : B' < (m : ℝ) ^ ((4 : ℝ) / 9) := lt_of_not_ge hge
      have hm_exp : (m : ℝ) ^ ((4 : ℝ) / 9) ≤ (m : ℝ) ^ ((9 : ℝ) / 20) := by
        apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm1)
        norm_num
      have hle920 : B' ≤ (m : ℝ) ^ ((9 : ℝ) / 20) := hlt.le.trans hm_exp
      have hKapp := hKx m hmK q' hq' hq'm' a' hcop' ε' hεB' hle920
      have hK' : ‖∑ n ∈ Finset.Ioc m (2 * m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
          (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B') := by
        simpa [hB'def, hε'def] using hKapp
      calc
        ‖∑ n ∈ Finset.Ioc m (2 * m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖
            ≤ (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B') := hK'
        _ ≤ (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B' + (m : ℝ) ^ ((19 : ℝ) / 24)) := by
            have hnonneg : 0 ≤ (m : ℝ) ^ ((19 : ℝ) / 24) :=
              Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) _
            have hmδ_nonneg : 0 ≤ (m : ℝ) ^ δ :=
              Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)) _
            rw [mul_add]
            exact le_add_of_nonneg_right (mul_nonneg hmδ_nonneg hnonneg)
  have hcomp : (m : ℝ) / Real.sqrt B' ≤
      2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) := by
    by_cases heq : (a' : ℝ) / (q' : ℝ) = (a : ℝ) / (q : ℝ)
    · have heqB := m_div_sqrt_B'_le_of_eq (α := α) hq hq' hm0 hmN hcop' hcop heq
      have : (m : ℝ) / Real.sqrt B' ≤ (N : ℝ) / Real.sqrt B := by
        simpa [hBdef, hB'def, hεdef, hε'def] using heqB
      have hnonneg : 0 ≤ (N : ℝ) / Real.sqrt B := by positivity
      have hZ : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
      calc (m : ℝ) / Real.sqrt B' ≤ (N : ℝ) / Real.sqrt B := this
        _ ≤ 2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) := by nlinarith
    · have hne := m_div_sqrt_B'_le_of_ne (α := α) hq hq' hm0 hmN hq_le_sqrtN hεB hεB' heq
      have : (m : ℝ) / Real.sqrt B' ≤
          2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) := by
        simpa [hBdef, hB'def, hεdef, hε'def] using hne
      exact this
  calc
    ‖∑ n ∈ Finset.Ioc m (2 * m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖
        ≤ (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B' + (m : ℝ) ^ ((19 : ℝ) / 24)) := hmain_sum
    _ ≤ (N : ℝ) ^ δ *
          (2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
        have hmδ : (m : ℝ) ^ δ ≤ (N : ℝ) ^ δ :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmN) hδ.le
        have hY : (m : ℝ) ^ ((19 : ℝ) / 24) ≤ (N : ℝ) ^ ((19 : ℝ) / 24) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmN) (by norm_num : (0 : ℝ) ≤ (19 : ℝ) / 24)
        have hbracket : (m : ℝ) / Real.sqrt B' + (m : ℝ) ^ ((19 : ℝ) / 24) ≤
            2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) + (N : ℝ) ^ ((19 : ℝ) / 24) := by
          nlinarith
        exact mul_le_mul hmδ hbracket (by positivity) (by positivity)
    _ ≤ 3 * (N : ℝ) ^ δ *
          ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
        have hN34 : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((19 : ℝ) / 24) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
          norm_num
        have hnonneg : 0 ≤ (N : ℝ) / Real.sqrt B := by positivity
        have hNδ_nonneg : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (by positivity) _
        have hbracket : 2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) +
            (N : ℝ) ^ ((19 : ℝ) / 24) ≤
            3 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
          nlinarith
        calc
          (N : ℝ) ^ δ * (2 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((3 : ℝ) / 4)) +
              (N : ℝ) ^ ((19 : ℝ) / 24))
              ≤ (N : ℝ) ^ δ * (3 * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24))) :=
                mul_le_mul_of_nonneg_left hbracket hNδ_nonneg
          _ = 3 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by ring


lemma cast_div_ge_sub_one (m n : ℕ) (hn : 0 < n) :
    ((m / n : ℕ) : ℝ) ≥ (m : ℝ) / (n : ℝ) - 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Nat.div_add_mod m n
  have hr := Nat.mod_lt m hn
  have hm : (m : ℝ) = (n : ℝ) * ((m / n : ℕ) : ℝ) + ((m % n : ℕ) : ℝ) := by
    exact_mod_cast h.symm
  have hrR : ((m % n : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hr
  have hq : (m : ℝ) / (n : ℝ) < ((m / n : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hnR]
    nlinarith
  linarith

noncomputable def Jfun (N : ℕ) : ℕ := Nat.floor (Real.log (N : ℝ) / (4 * Real.log 2))

lemma Jfun_two_pow_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 4) / 2 < ((2 ^ (Jfun N) : ℕ) : ℝ) ∧
      ((2 ^ (Jfun N) : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let L : ℝ := Real.log (N : ℝ) / (4 * Real.log 2)
  have hLnonneg : 0 ≤ L := by positivity
  have hJL : (Jfun N : ℝ) ≤ L := Nat.floor_le hLnonneg
  have hJlt : L < (Jfun N : ℝ) + 1 := Nat.lt_floor_add_one L
  have h2L : (2 : ℝ) ^ L = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    dsimp [L]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hNpos]
    congr 1
    field_simp
  have h2J_nat : (2 : ℝ) ^ (Jfun N) = ((2 ^ (Jfun N) : ℕ) : ℝ) := by norm_cast
  have hle : (2 : ℝ) ^ (Jfun N) ≤ (2 : ℝ) ^ L := by
    simpa [Real.rpow_natCast] using
      (Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hJL)
  have hlt : (2 : ℝ) ^ L < (2 : ℝ) ^ ((Jfun N : ℝ) + 1) := by
    exact (Real.rpow_lt_rpow_left_iff (x := (2 : ℝ)) (by norm_num)).mpr (by linarith)
  have hsplit : (2 : ℝ) ^ ((Jfun N : ℝ) + 1) = 2 * (2 : ℝ) ^ (Jfun N) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    ring
  constructor
  · rw [← h2J_nat]
    rw [h2L] at hlt
    rw [hsplit] at hlt
    linarith
  · rw [← h2J_nat]
    rw [h2L] at hle
    exact hle

lemma Jfun_upper (N : ℕ) (hN : 1 ≤ N) :
    ((N / 2 ^ (Jfun N) : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hgt, hle⟩ := Jfun_two_pow_bounds N hN
  have hdpos : (0 : ℝ) < ((2 ^ (Jfun N) : ℕ) : ℝ) := by positivity
  have hquot : (N : ℝ) / ((2 ^ (Jfun N) : ℕ) : ℝ) < 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (N : ℝ) / ((2 ^ (Jfun N) : ℕ) : ℝ) < (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4) / 2) := by
      gcongr
    have hdiv : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)
          = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 4) := by rw [Real.rpow_sub hNpos]
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
    have h2 : (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4) / 2) = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4) / 2)
          = 2 * ((N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) := by field_simp
        _ = 2 * (N : ℝ) ^ ((3 : ℝ) / 4) := by rw [hdiv]
    exact h1.trans_eq h2
  exact (Nat.cast_div_le.trans hquot.le)

lemma Jfun_lower (N : ℕ) (hN : 16 ≤ N) :
    (N : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ ((N / 2 ^ (Jfun N) : ℕ) : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hgt, hle⟩ := Jfun_two_pow_bounds N hN1
  have hdpos : (0 : ℝ) < ((2 ^ (Jfun N) : ℕ) : ℝ) := by positivity
  have hquot : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / ((2 ^ (Jfun N) : ℕ) : ℝ) := by
    have h1 : (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4)) ≤ (N : ℝ) / ((2 ^ (Jfun N) : ℕ) : ℝ) := by
      gcongr
    have h2 : (N : ℝ) / ((N : ℝ) ^ ((1 : ℝ) / 4)) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
      calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)
          = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 4) := by rw [Real.rpow_sub hNpos]
        _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
    rwa [h2] at h1
  have hcast := cast_div_ge_sub_one N (2 ^ (Jfun N)) (pow_pos (by norm_num) _)
  have hNpow_ge : 4 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
    have hN16 : (16 : ℝ) ≤ N := by exact_mod_cast hN
    have h : (16 : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by norm_num) hN16 (by norm_num)
    norm_num at h
    linarith
  have h1 : (N : ℝ) ^ ((3 : ℝ) / 4) / 2 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) - 1 := by
    nlinarith
  have h2 : (N : ℝ) ^ ((3 : ℝ) / 4) - 1 ≤ ((N / 2 ^ (Jfun N) : ℕ) : ℝ) := by
    linarith
  exact h1.trans h2



lemma sum_Ico_eq_sum_Ioc_add (f : ℕ → ℂ) {x Y : ℕ} (hx : 0 < x)
    (hlo : 2 * x ≤ Y) (hhi : Y ≤ 2 * x + 1) :
    (∑ n ∈ Finset.Ico x Y, f n) =
      (∑ n ∈ Finset.Ioc x (2 * x), f n) + f x -
        (if Y = 2 * x then f (2 * x) else 0) := by
  have hY : Y = 2 * x ∨ Y = 2 * x + 1 := by omega
  rcases hY with rfl | rfl
  · have hIco : Finset.Ico x (2 * x) = insert x (Finset.Ico (x + 1) (2 * x)) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Ico]
      omega
    have hIoc : Finset.Ioc x (2 * x) = insert (2 * x) (Finset.Ico (x + 1) (2 * x)) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIco, hIoc]
    rw [Finset.sum_insert (by simp [Finset.mem_Ico])]
    rw [Finset.sum_insert (by simp [Finset.mem_Ico])]
    simp
    ring
  · have hIco : Finset.Ico x (2 * x + 1) = insert x (Finset.Ioc x (2 * x)) := by
      ext n
      simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ioc]
      omega
    rw [hIco, Finset.sum_insert (by simp [Finset.mem_Ioc])]
    simp
    ring

lemma div_two_pow_succ (N j : ℕ) : N / 2 ^ (j + 1) = N / 2 / 2 ^ j := by
  rw [Nat.div_div_eq_div_mul, pow_succ]
  ring_nf

lemma two_mul_div_two_pow_succ_le_div_two_pow (N j : ℕ) :
    2 * (N / 2 ^ (j + 1)) ≤ N / 2 ^ j := by
  have h2 : 0 < 2 ^ j := pow_pos (by norm_num) j
  rw [Nat.le_div_iff_mul_le h2]
  rw [div_two_pow_succ]
  have h := Nat.div_mul_le_self (N / 2) (2 ^ j)
  have hN : (N / 2) * 2 ≤ N := Nat.div_mul_le_self N 2
  nlinarith

lemma div_two_pow_le_two_mul_div_two_pow_succ_add_one (N j : ℕ) :
    N / 2 ^ j ≤ 2 * (N / 2 ^ (j + 1)) + 1 := by
  have h2 : 0 < 2 ^ j := pow_pos (by norm_num) j
  rw [Nat.div_le_iff_le_mul_add_pred h2]
  have hlt : N < 2 ^ j * (2 * (N / 2 ^ (j + 1)) + 2) := by
    have h := Nat.div_add_mod N (2 ^ (j + 1))
    have hr : N % 2 ^ (j + 1) < 2 ^ (j + 1) := Nat.mod_lt _ (pow_pos (by norm_num) _)
    have hp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    nlinarith
  have heq : 2 ^ j * (2 * (N / 2 ^ (j + 1)) + 2) =
      2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) + (2 ^ j - 1) + 1 := by
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
    calc
      2 ^ j * (2 * (N / 2 ^ (j + 1)) + 2)
          = 2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) + 2 ^ j := by ring
      _ = 2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) + ((2 ^ j - 1) + 1) := by
            rw [Nat.sub_add_cancel h1]
      _ = 2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) + (2 ^ j - 1) + 1 := by ring
  exact Nat.lt_succ_iff.mp (by rwa [heq] at hlt)


lemma N_div_sqrt_B_ge_rpow {N q : ℕ} {ε : ℝ} (hN : 1 ≤ N) (hq : 0 < q)
    (hqN : q ^ 2 ≤ N)
    (hε : |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ))) :
    (N : ℝ) ^ ((3 : ℝ) / 4) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hB_le : max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) ≤ Real.sqrt (N : ℝ) :=
    max_q_qNeps_le_sqrt hq hqN hε
  have hsqrt_le : Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|)) ≤
      Real.sqrt (Real.sqrt (N : ℝ)) := Real.sqrt_le_sqrt hB_le
  have hquot : (N : ℝ) / Real.sqrt (Real.sqrt (N : ℝ)) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|)) := by
    gcongr
  have hsqrt_sqrt : Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [Real.sqrt_eq_rpow (Real.sqrt (N : ℝ)), Real.sqrt_eq_rpow (N : ℝ),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hdiv : (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) = (N : ℝ) ^ ((3 : ℝ) / 4) := by
    calc (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)
        = (N : ℝ) ^ (1 : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / 4) := by rw [Real.rpow_sub hNpos]
      _ = (N : ℝ) ^ ((3 : ℝ) / 4) := by norm_num
  rw [hsqrt_sqrt] at hquot
  rwa [hdiv] at hquot





/-- Partition `range N` into an initial segment and `J` dyadic blocks. -/
lemma sum_range_eq_blocks (f : ℕ → ℂ) (N J : ℕ) :
    (∑ n ∈ Finset.range N, f n) =
      (∑ n ∈ Finset.range (N / 2 ^ J), f n) +
        ∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n := by
  induction J with
  | zero =>
      simp
  | succ J ih =>
      let g : ℕ → ℂ := fun j =>
        ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n
      have hle : N / 2 ^ (J + 1) ≤ N / 2 ^ J := by
        exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : J ≤ J + 1)) (by positivity)
      have hsplit : Finset.range (N / 2 ^ J) =
          Finset.range (N / 2 ^ (J + 1)) ∪
            Finset.Ico (N / 2 ^ (J + 1)) (N / 2 ^ J) := by
        ext n
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (N / 2 ^ (J + 1)))
          (Finset.Ico (N / 2 ^ (J + 1)) (N / 2 ^ J)) := by
        rw [Finset.disjoint_left]
        intro n hn hn'
        simp only [Finset.mem_range] at hn
        simp only [Finset.mem_Ico] at hn'
        omega
      calc
        (∑ n ∈ Finset.range N, f n)
            = (∑ n ∈ Finset.range (N / 2 ^ J), f n) +
                ∑ j ∈ Finset.range J, g j := ih
        _ = ((∑ n ∈ Finset.range (N / 2 ^ (J + 1)), f n) +
                ∑ n ∈ Finset.Ico (N / 2 ^ (J + 1)) (N / 2 ^ J), f n) +
                ∑ j ∈ Finset.range J, g j := by
              rw [hsplit, Finset.sum_union hdisj]
        _ = (∑ n ∈ Finset.range (N / 2 ^ (J + 1)), f n) +
              (∑ j ∈ Finset.range J, g j + g J) := by
              simp only [g]
              abel
        _ = (∑ n ∈ Finset.range (N / 2 ^ (J + 1)), f n) +
              ∑ j ∈ Finset.range (J + 1), g j := by
              rw [Finset.sum_range_succ]

/-- Triangle inequality over the dyadic partition. -/
lemma norm_sum_range_le_blocks (f : ℕ → ℂ) (N J : ℕ) (C : ℝ)
    (hblock : ∀ j ∈ Finset.range J,
      ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ ≤ C)
    (htail : ‖∑ n ∈ Finset.range (N / 2 ^ J), f n‖ ≤ C) :
    ‖∑ n ∈ Finset.range N, f n‖ ≤ ((J : ℝ) + 1) * C := by
  rw [sum_range_eq_blocks]
  calc
    ‖(∑ n ∈ Finset.range (N / 2 ^ J), f n) +
        ∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖
        ≤ ‖∑ n ∈ Finset.range (N / 2 ^ J), f n‖ +
            ‖∑ j ∈ Finset.range J,
              ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ := norm_add_le _ _
    _ ≤ C + ∑ j ∈ Finset.range J, C := by
      apply add_le_add htail
      calc
        ‖∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖
            ≤ ∑ j ∈ Finset.range J,
                ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ :=
              norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, C := by
              apply Finset.sum_le_sum
              intro j hj
              exact hblock j hj
    _ = ((J : ℝ) + 1) * C := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

/-- General triangle inequality over the dyadic partition, with separate tail and block bounds. -/
lemma norm_sum_range_le_blocks_general (f : ℕ → ℂ) (N J : ℕ) (Ctail Cblock : ℝ)
    (htail : ‖∑ n ∈ Finset.range (N / 2 ^ J), f n‖ ≤ Ctail)
    (hblock : ∀ j ∈ Finset.range J,
      ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ ≤ Cblock) :
    ‖∑ n ∈ Finset.range N, f n‖ ≤ Ctail + (J : ℝ) * Cblock := by
  rw [sum_range_eq_blocks]
  calc
    ‖(∑ n ∈ Finset.range (N / 2 ^ J), f n) +
        ∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖
        ≤ ‖∑ n ∈ Finset.range (N / 2 ^ J), f n‖ +
            ‖∑ j ∈ Finset.range J,
              ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ := norm_add_le _ _
    _ ≤ Ctail + ∑ j ∈ Finset.range J, Cblock := by
      apply add_le_add htail
      calc
        ‖∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖
            ≤ ∑ j ∈ Finset.range J,
                ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), f n‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range J, Cblock := by
              apply Finset.sum_le_sum
              intro j hj
              exact hblock j hj
    _ = Ctail + (J : ℝ) * Cblock := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]



/-- For every fixed `C`, `k`, and `η > 0`, `C * (log N)^k` is eventually at most `N^η`. -/
lemma eventually_const_mul_log_pow_le_rpow
    (C : ℝ) (η : ℝ) (hη : 0 < η) (k : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, C * (Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ η := by
  let C0 : ℝ := max C 1
  have hC0 : 0 < C0 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hη2 : 0 < η / 2 := by positivity
  have hlittle :
      (fun x : ℝ => (Real.log x) ^ k) =o[Filter.atTop]
        (fun x : ℝ => x ^ (η / 2 : ℝ)) := by
    simpa [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (k : ℝ) hη2)
  have htend :
      Filter.Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ (η / 2 : ℝ))
        Filter.atTop (nhds 0) :=
    hlittle.tendsto_div_nhds_zero
  have htendNat :
      Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ (η / 2 : ℝ))
        Filter.atTop (nhds 0) :=
    htend.comp tendsto_natCast_atTop_atTop
  have hsmall :
      ∀ᶠ N : ℕ in Filter.atTop,
        (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ (η / 2 : ℝ) < 1 / C0 :=
    Filter.Tendsto.eventually_lt_const (show (0 : ℝ) < 1 / C0 by positivity) htendNat
  filter_upwards [hsmall, Filter.eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hpow_pos : 0 < (N : ℝ) ^ (η / 2 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hC0log : C0 * (Real.log (N : ℝ)) ^ k < (N : ℝ) ^ (η / 2 : ℝ) := by
    have h := (div_lt_iff₀ hpow_pos).mp hN
    have h' := mul_lt_mul_of_pos_left h hC0
    field_simp [hC0.ne'] at h'
    linarith
  have hlog_nonneg : 0 ≤ (Real.log (N : ℝ)) ^ k := by
    exact pow_nonneg (Real.log_nonneg hN1) k
  have hC_le_C0 : C ≤ C0 := le_max_left C 1
  have h1 : C * (Real.log (N : ℝ)) ^ k ≤ C0 * (Real.log (N : ℝ)) ^ k := by
    gcongr
  have h2 : (N : ℝ) ^ (η / 2 : ℝ) ≤ (N : ℝ) ^ η := by
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  exact h1.trans (hC0log.le.trans h2)

/-- The Diophantine quantity `B = max(q, q N |ε|)` is at most `sqrt N`. -/
lemma B_le_sqrt {N q : ℕ} {ε : ℝ} (hq : 0 < q) (hqN : q ^ 2 ≤ N)
    (hε : |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ))) :
    max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) ≤ Real.sqrt (N : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq2 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hqN' : (q : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hqN
  have hNpos : (0 : ℝ) < (N : ℝ) := by nlinarith
  have hsqrtpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
  have hq_le : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq hqpos.le]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hqN)
  have hsecond : (q : ℝ) * (N : ℝ) * |ε| ≤ Real.sqrt (N : ℝ) := by
    calc
      (q : ℝ) * (N : ℝ) * |ε| ≤ (q : ℝ) * (N : ℝ) *
          (1 / ((q : ℝ) * Real.sqrt (N : ℝ))) := by
            gcongr
      _ = (N : ℝ) / Real.sqrt (N : ℝ) := by
            field_simp [hqpos.ne', hsqrtpos.ne']
      _ = Real.sqrt (N : ℝ) := by
            rw [Real.div_sqrt]
  exact max_le hq_le hsecond

/-- Positivity of `B = max(q, q N |ε|)`. -/
lemma B_pos {N q : ℕ} {ε : ℝ} (hq : 0 < q) :
    0 < max (q : ℝ) ((q : ℝ) * (N : ℝ) * |ε|) := by
  exact lt_of_lt_of_le (by exact_mod_cast hq) (le_max_left _ _)

/-- If the rational approximation is unchanged, the dyadic `B'` is at least
`(x/N) * B`. -/
lemma scaled_B_le {x N q B B' : ℝ} {ε : ℝ} (hq : 0 < q) (hx0 : 0 < x)
    (hxN : x ≤ N) (hB : B = max q (q * N * |ε|))
    (hB' : B' = max q (q * x * |ε|)) :
    (x / N) * B ≤ B' := by
  have hNpos : 0 < N := lt_of_lt_of_le hx0 hxN
  have hxN_nonneg : 0 ≤ x / N := by positivity
  rw [hB, hB']
  rw [mul_max_of_nonneg _ _ hxN_nonneg]
  apply max_le
  · calc
      (x / N) * q ≤ 1 * q := by gcongr; exact (div_le_one hNpos).mpr hxN
      _ = q := one_mul q
      _ ≤ max q (q * x * |ε|) := le_max_left _ _
  · calc
      (x / N) * (q * N * |ε|) = q * x * |ε| := by
        field_simp [hNpos.ne']
      _ ≤ max q (q * x * |ε|) := le_max_right _ _

/-- If `B' ≥ (x/N) B`, then `x / sqrt B' ≤ N / sqrt B`. -/
lemma div_sqrt_le_of_scaled {x N B B' : ℝ} (hx0 : 0 < x) (hxN : x ≤ N)
    (hB : 0 < B) (hscaled : (x / N) * B ≤ B') :
    x / Real.sqrt B' ≤ N / Real.sqrt B := by
  have hNpos : 0 < N := lt_of_lt_of_le hx0 hxN
  have hB'pos : 0 < B' := lt_of_lt_of_le (mul_pos (div_pos hx0 hNpos) hB) hscaled
  have hsq : (x / Real.sqrt B') ^ 2 ≤ (N / Real.sqrt B) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hB'pos.le, Real.sq_sqrt hB.le]
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < B') (by positivity : (0 : ℝ) < B)]
    have h3 : x * N * B ≤ N ^ 2 * B' := by
      calc
        x * N * B = N ^ 2 * ((x / N) * B) := by
          field_simp [hNpos.ne']
        _ ≤ N ^ 2 * B' := mul_le_mul_of_nonneg_left hscaled (by positivity)
    have h4 : x ^ 2 * B ≤ x * N * B := by
      have hx_sq : x ^ 2 ≤ x * N := by nlinarith
      exact mul_le_mul_of_nonneg_right hx_sq hB.le
    exact h4.trans h3
  have hleft : 0 ≤ x / Real.sqrt B' := by positivity
  have hright : 0 ≤ N / Real.sqrt B := by positivity
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hleft, Real.sqrt_sq hright] at this

lemma block_Ico_bound
    {δ : ℝ} (hδ : 0 < δ) {xD xK : ℕ}
    (hDx : ∀ x : ℕ, xD ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)))
    (hKx : ∀ x : ℕ, xK ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B))
    {N : ℕ} {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (hcop : Nat.Coprime a.natAbs q)
    (hε : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    {J j : ℕ} (hj : j < J)
    (hx_thresh : max xD xK ≤ N / 2 ^ J)
    (hNJ1 : 1 ≤ N / 2 ^ J) :
    ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      3 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) + 2 * Real.log (2 * (N : ℝ)) := by
  let x : ℕ := N / 2 ^ (j + 1)
  let Y : ℕ := N / 2 ^ j
  have hpow_le : 2 ^ (j + 1) ≤ 2 ^ J := by
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hx_ge : N / 2 ^ J ≤ x := by
    dsimp [x]
    exact Nat.div_le_div_left hpow_le (by positivity)
  have hx_thresh' : max xD xK ≤ x := hx_thresh.trans hx_ge
  have hx1' : 1 ≤ x := hNJ1.trans hx_ge
  have hx0 : 0 < x := by omega
  have hxN : x ≤ N := by
    dsimp [x]
    exact Nat.div_le_self N (2 ^ (j + 1))
  have hlo : 2 * x ≤ Y := by
    dsimp [x, Y]
    exact two_mul_div_two_pow_succ_le_div_two_pow N j
  have hhi : Y ≤ 2 * x + 1 := by
    dsimp [x, Y]
    exact div_two_pow_le_two_mul_div_two_pow_succ_add_one N j
  have hconv := sum_Ico_eq_sum_Ioc_add
      (f := fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α))
      (x := x) (Y := Y) hx0 hlo hhi
  have hdyad := dyadic_block_bound hδ hDx hKx hq hqN hcop hε
      (le_trans (le_max_left xD xK) hx_thresh')
      (le_trans (le_max_right xD xK) hx_thresh')
      hxN hx1'
  have hdyad' : ‖∑ n ∈ Finset.Ioc x (2 * x),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      3 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) := by
    simpa [e, e] using hdyad
  rw [show (∑ n ∈ Finset.Ico x Y,
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)) =
      (∑ n ∈ Finset.Ioc x (2 * x),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)) +
        (ArithmeticFunction.vonMangoldt x : ℂ) * e ((x : ℝ) * α) -
        (if Y = 2 * x then (ArithmeticFunction.vonMangoldt (2 * x) : ℂ) * e ((↑(2 * x) : ℝ) * α) else 0) from hconv]
  have hx_le : ‖(ArithmeticFunction.vonMangoldt x : ℂ) * e ((x : ℝ) * α)‖ ≤ Real.log (2 * (N : ℝ)) := by
    rw [norm_vonMangoldt_mul_e]
    calc ArithmeticFunction.vonMangoldt x ≤ Real.log (x : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (2 * (N : ℝ)) := by
          apply Real.log_le_log (by exact_mod_cast hx0)
          nlinarith [show (x:ℝ) ≤ N by exact_mod_cast hxN]
  have h2x_le : ‖(if Y = 2 * x then (ArithmeticFunction.vonMangoldt (2 * x) : ℂ) * e ((↑(2 * x) : ℝ) * α) else 0)‖ ≤ Real.log (2 * (N : ℝ)) := by
    by_cases h : Y = 2 * x
    · rw [ite_eq_left h, norm_vonMangoldt_mul_e]
      calc ArithmeticFunction.vonMangoldt (2 * x) ≤ Real.log ((2 * x : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_le_log
        _ = Real.log (2 * (x : ℝ)) := by norm_num
        _ ≤ Real.log (2 * (N : ℝ)) := by
            apply Real.log_le_log (by positivity)
            nlinarith [show (x:ℝ) ≤ N by exact_mod_cast hxN]
    · rw [ite_eq_right h, norm_zero]
      exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  calc
    ‖(∑ n ∈ Finset.Ioc x (2 * x),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)) +
        (ArithmeticFunction.vonMangoldt x : ℂ) * e ((x : ℝ) * α) -
        (if Y = 2 * x then (ArithmeticFunction.vonMangoldt (2 * x) : ℂ) * e ((↑(2 * x) : ℝ) * α) else 0)‖
        ≤ ‖(∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)) +
            (ArithmeticFunction.vonMangoldt x : ℂ) * e ((x : ℝ) * α)‖ +
          ‖(if Y = 2 * x then (ArithmeticFunction.vonMangoldt (2 * x) : ℂ) * e ((↑(2 * x) : ℝ) * α) else 0)‖ := norm_sub_le _ _
    _ ≤ (‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ +
          ‖(ArithmeticFunction.vonMangoldt x : ℂ) * e ((x : ℝ) * α)‖) +
          ‖(if Y = 2 * x then (ArithmeticFunction.vonMangoldt (2 * x) : ℂ) * e ((↑(2 * x) : ℝ) * α) else 0)‖ := by
        gcongr
        exact norm_add_le _ _
    _ ≤ (3 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) + Real.log (2 * (N : ℝ))) +
          Real.log (2 * (N : ℝ)) := by
        gcongr
    _ = 3 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) + 2 * Real.log (2 * (N : ℝ)) := by ring


lemma primeExpSum_bound_fixed
    {η δ : ℝ} (_hη : 0 < η) (hδ : 0 < δ) {xD xK : ℕ}
    (hDx : ∀ x : ℕ, xD ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)))
    (hKx : ∀ x : ℕ, xK ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B))
    {N : ℕ} {q : ℕ} {a : ℤ} {α : ℝ}
    (hN : 16 ≤ N)
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (hcop : Nat.Coprime a.natAbs q)
    (hε : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    (hthresh : max xD xK ≤ N / 2 ^ (Jfun N))
    (hNJ1 : 1 ≤ N / 2 ^ (Jfun N))
    (hJ2 : (Jfun N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ δ)
    (hlog : Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ δ)
    (hfinal : 16 * (N : ℝ) ^ (2 * δ) ≤ (N : ℝ) ^ η)
    (hbase_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)))
    (hTail : ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      4 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) + 4 * Real.log (2 * (N : ℝ))) :
    ‖primeExpSum N α‖ ≤
      (N : ℝ) ^ η *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) := by
  let B : ℝ := max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)
  let C : ℝ := 4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) +
    4 * Real.log (2 * (N : ℝ))
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hBpos : 0 < B := by
    dsimp [B]
    exact B_pos hq
  have hbase_nonneg : 0 ≤ (N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24) := by positivity
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    have h1 : 0 ≤ 4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by positivity
    linarith
  have hblock : ∀ j ∈ Finset.range (Jfun N),
      ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j),
          (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤ C := by
    intro j hj
    have hjJ : j < Jfun N := Finset.mem_range.mp hj
    have hb := block_Ico_bound hδ hDx hKx hq hqN hcop hε hjJ hthresh hNJ1
    have hb' : ‖∑ n ∈ Finset.Ico (N / 2 ^ (j + 1)) (N / 2 ^ j),
          (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
        3 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) +
          2 * Real.log (2 * (N : ℝ)) := by
      simpa [B] using hb
    have h1 : 3 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) ≤
        4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
      have hnonneg : 0 ≤ (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by positivity
      nlinarith
    have h2 : 2 * Real.log (2 * (N : ℝ)) ≤ 4 * Real.log (2 * (N : ℝ)) := by linarith
    dsimp [C]
    linarith
  have htail : ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤ C := by
    simpa [C] using hTail
  have hmain := norm_sum_range_le_blocks
    (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)) N (Jfun N) C hblock htail
  have hmain' : ‖primeExpSum N α‖ ≤ ((Jfun N : ℝ) + 1) * C := by
    simpa [primeExpSum] using hmain
  have hstep1 : ((Jfun N : ℝ) + 1) * C ≤ (2 * (N : ℝ) ^ δ) * C :=
    mul_le_mul_of_nonneg_right hJ2 hC_nonneg
  have hCbound : (2 * (N : ℝ) ^ δ) * C ≤ 16 * (N : ℝ) ^ (2 * δ) *
      ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
    dsimp [C]
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ δ := hlog
    have h1 : (2 * (N : ℝ) ^ δ) * (4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) +
        4 * Real.log (2 * (N : ℝ))) =
        8 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) +
          8 * (N : ℝ) ^ δ * Real.log (2 * (N : ℝ)) := by
      rw [show (N : ℝ) ^ (2 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ δ by
        rw [show (2:ℝ) * δ = δ + δ by ring, Real.rpow_add (by positivity)]]
      ring
    rw [h1]
    have h2 : 8 * (N : ℝ) ^ δ * Real.log (2 * (N : ℝ)) ≤ 8 * (N : ℝ) ^ (2 * δ) := by
      rw [show (N : ℝ) ^ (2 * δ) = (N : ℝ) ^ δ * (N : ℝ) ^ δ by
        rw [show (2:ℝ) * δ = δ + δ by ring, Real.rpow_add (by positivity)]]
      have hp : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (by positivity) _
      nlinarith
    have hbase1 : 1 ≤ (N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24) := by
      have hN34 : 1 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := by
        have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
        simpa using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) h1N (by norm_num : (0:ℝ) ≤ (3:ℝ)/4)
      have h := hbase_ge
      dsimp [B] at h ⊢
      have hnonneg : 0 ≤ (N : ℝ) ^ ((19 : ℝ) / 24) := Real.rpow_nonneg (by positivity) _
      linarith
    have hYle : 8 * (N : ℝ) ^ (2 * δ) ≤ 8 * (N : ℝ) ^ (2 * δ) *
        ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
      have hp : 0 ≤ 8 * (N : ℝ) ^ (2 * δ) := by positivity
      have := mul_le_mul_of_nonneg_left hbase1 hp
      simpa using this
    nlinarith
  have hfinal' : 16 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) ≤
      (N : ℝ) ^ η * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := by
    exact mul_le_mul_of_nonneg_right hfinal hbase_nonneg
  calc
    ‖primeExpSum N α‖ ≤ ((Jfun N : ℝ) + 1) * C := hmain'
    _ ≤ (2 * (N : ℝ) ^ δ) * C := hstep1
    _ ≤ 16 * (N : ℝ) ^ (2 * δ) * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := hCbound
    _ ≤ (N : ℝ) ^ η * ((N : ℝ) / Real.sqrt B + (N : ℝ) ^ ((19 : ℝ) / 24)) := hfinal'
    _ = (N : ℝ) ^ η *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) := rfl

lemma eventually_NJ_ge (M : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, M ≤ N / 2 ^ (Jfun N) := by
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ ((3 : ℝ) / 4))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ) / 4)).comp tendsto_natCast_atTop_atTop
  have hM : ∀ᶠ N : ℕ in Filter.atTop, (2 * (M : ℝ)) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) :=
    htend.eventually_ge_atTop (2 * (M : ℝ))
  filter_upwards [hM, Filter.eventually_ge_atTop 16] with N hM hN
  have hlow := Jfun_lower N hN
  have h : (M : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 4) / 2 := by linarith
  exact_mod_cast h.trans hlow

lemma eventually_Jfun_le_two_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, (Jfun N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ δ := by
  have hJlog : ∀ᶠ N : ℕ in Filter.atTop,
      (Jfun N : ℝ) ≤ (1 / (4 * Real.log 2)) * Real.log (N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hL : (Jfun N : ℝ) ≤ Real.log (N : ℝ) / (4 * Real.log 2) := by
      exact Nat.floor_le (by positivity)
    calc (Jfun N : ℝ) ≤ Real.log (N : ℝ) / (4 * Real.log 2) := hL
      _ = (1 / (4 * Real.log 2)) * Real.log (N : ℝ) := by ring
  have hlog : ∀ᶠ N : ℕ in Filter.atTop,
      (1 / (4 * Real.log 2)) * Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
    simpa using eventually_const_mul_log_pow_le_rpow (1 / (4 * Real.log 2)) δ hδ 1
  have hone : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ (N : ℝ) ^ δ := by
    have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_ge_atTop 1
  filter_upwards [hJlog, hlog, hone] with N h1 h2 h3
  linarith

lemma eventually_log_two_mul_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop, Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ δ := by
  have hlogN : ∀ᶠ N : ℕ in Filter.atTop, 2 * Real.log (N : ℝ) ≤ (N : ℝ) ^ δ := by
    simpa using eventually_const_mul_log_pow_le_rpow 2 δ hδ 1
  have hlog2 : ∀ᶠ N : ℕ in Filter.atTop, 2 * Real.log 2 ≤ (N : ℝ) ^ δ :=
    (by
      have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
      exact htend.eventually_ge_atTop (2 * Real.log 2))
  filter_upwards [hlogN, hlog2, Filter.eventually_ge_atTop 1] with N h1 h2 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmul : Real.log (2 * (N : ℝ)) = Real.log 2 + Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) hNpos.ne']
  rw [hmul]
  linarith

lemma eventually_tail_const {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) ≤
        4 * (N : ℝ) ^ δ * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in Filter.atTop,
      2 * (Real.log 4 + 4) ≤ 4 * (N : ℝ) ^ δ := by
    have h := htend.eventually_ge_atTop ((Real.log 4 + 4) / 2)
    filter_upwards [h] with N hN
    nlinarith
  filter_upwards [hbig, Filter.eventually_ge_atTop 1] with N h hN
  have hpow : 0 ≤ (N : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
  nlinarith

lemma tail_bound_of_const {N : ℕ} {q : ℕ} {a : ℤ} {α δ : ℝ}
    (hN : 1 ≤ N)
    (hTailConst : (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) ≤
      4 * (N : ℝ) ^ δ * (N : ℝ) ^ ((3 : ℝ) / 4))
    (hbase_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤
      (N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|))) :
    ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      4 * (N : ℝ) ^ δ *
        ((N : ℝ) / Real.sqrt (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
          (N : ℝ) ^ ((19 : ℝ) / 24)) + 4 * Real.log (2 * (N : ℝ)) := by
  have hcheb := norm_sum_range_le_chebyshev (N / 2 ^ (Jfun N)) α
  have hupper := Jfun_upper N hN
  have hstep1 : ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖ ≤
      (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
    calc ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
          (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖
        ≤ (Real.log 4 + 4) * ((N / 2 ^ (Jfun N) : ℕ) : ℝ) := hcheb
      _ ≤ (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
          exact mul_le_mul_of_nonneg_left hupper (by positivity)
  have hlog_nonneg : 0 ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * N by omega))
  have hpow_nonneg : 0 ≤ (N : ℝ) ^ δ := Real.rpow_nonneg (by positivity) _
  have hbase_nonneg : 0 ≤ (N : ℝ) / Real.sqrt
      (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) :=
    div_nonneg (by positivity) (Real.sqrt_nonneg _)
  calc
    ‖∑ n ∈ Finset.range (N / 2 ^ (Jfun N)),
        (ArithmeticFunction.vonMangoldt n : ℂ) * e ((n : ℝ) * α)‖
        ≤ (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) := hstep1
    _ ≤ 4 * (N : ℝ) ^ δ * (N : ℝ) ^ ((3 : ℝ) / 4) := hTailConst
    _ ≤ 4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt
          (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|))) := by
        exact mul_le_mul_of_nonneg_left hbase_ge (by positivity)
    _ ≤ 4 * (N : ℝ) ^ δ * ((N : ℝ) / Real.sqrt
          (max (q : ℝ) ((q : ℝ) * (N : ℝ) * |α - (a : ℝ) / (q : ℝ)|)) +
            (N : ℝ) ^ ((19 : ℝ) / 24)) + 4 * Real.log (2 * (N : ℝ)) := by
        have hY : 0 ≤ (N : ℝ) ^ ((19 : ℝ) / 24) := Real.rpow_nonneg (by positivity) _
        have := mul_nonneg hpow_nonneg (add_nonneg hbase_nonneg hY)
        nlinarith



lemma eventually_sixteen_rpow_le {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      16 * (N : ℝ) ^ (η / 10) ≤ (N : ℝ) ^ η := by
  have htend : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (9 * η / 10))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 9 * η / 10)).comp tendsto_natCast_atTop_atTop
  have hbig : ∀ᶠ N : ℕ in Filter.atTop, (16 : ℝ) ≤ (N : ℝ) ^ (9 * η / 10) :=
    htend.eventually_ge_atTop 16
  filter_upwards [hbig, Filter.eventually_ge_atTop 1] with N h hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  calc
    16 * (N : ℝ) ^ (η / 10) ≤ (N : ℝ) ^ (9 * η / 10) * (N : ℝ) ^ (η / 10) := by
      gcongr
    _ = (N : ℝ) ^ ((9 * η / 10) + (η / 10)) := by rw [Real.rpow_add hNpos]
    _ = (N : ℝ) ^ η := by ring_nf


/-- Section 4 of the paper: Theorem 1.1 follows from Proposition 3.11
(`MPRDyadic`) and Kumchev's Lemma 4.1 (`KumchevSmallB`). -/
theorem mprMain_of_dyadic (hD : MPRDyadic) (hK : KumchevSmallB) : MPRMain := by
  intro η hη
  let δ : ℝ := η / 20
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨xD, hDx⟩ := hD δ hδ
  obtain ⟨xK, hKx⟩ := hK δ hδ
  have hDx' : ∀ x : ℕ, xD ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        (x : ℝ) ^ ((4 : ℝ) / 9) ≤ B → B ≤ (x : ℝ) ^ ((1 : ℝ) / 2) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)) := by
    intro x hx q hq hq2 a hcop ε hε
    simpa using hDx x hx q hq hq2 a hcop ε hε
  have hKx' : ∀ x : ℕ, xK ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              e ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B) := by
    intro x hx q hq hq2 a hcop ε hε
    simpa using hKx x hx q hq hq2 a hcop ε hε
  have hfinal_ev : ∀ᶠ N : ℕ in Filter.atTop, 16 * (N : ℝ) ^ (2 * δ) ≤ (N : ℝ) ^ η := by
    have h := eventually_sixteen_rpow_le hη
    simpa [δ, show 2 * (η / 20) = η / 10 by ring] using h
  have hEv : ∀ᶠ N : ℕ in Filter.atTop,
      16 ≤ N ∧ max xD xK ≤ N / 2 ^ (Jfun N) ∧ 1 ≤ N / 2 ^ (Jfun N) ∧
        (Jfun N : ℝ) + 1 ≤ 2 * (N : ℝ) ^ δ ∧
        Real.log (2 * (N : ℝ)) ≤ (N : ℝ) ^ δ ∧
        16 * (N : ℝ) ^ (2 * δ) ≤ (N : ℝ) ^ η ∧
        (Real.log 4 + 4) * (2 * (N : ℝ) ^ ((3 : ℝ) / 4)) ≤
          4 * (N : ℝ) ^ δ * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    filter_upwards [Filter.eventually_ge_atTop 16, eventually_NJ_ge (max xD xK),
      eventually_NJ_ge 1, eventually_Jfun_le_two_rpow hδ,
      eventually_log_two_mul_le_rpow hδ, hfinal_ev, eventually_tail_const hδ]
      with N hN hthresh hNJ1 hJ2 hlog hfinal htail
    exact ⟨hN, hthresh, hNJ1, hJ2, hlog, hfinal, htail⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hEv
  refine ⟨N₀, ?_⟩
  intro N hNN q hq hqN a hcop α hα
  obtain ⟨hN16, hthresh, hNJ1, hJ2, hlog, hfinal, htailconst⟩ := hN₀ N hNN
  have hbase_ge := N_div_sqrt_B_ge_rpow (by omega : 1 ≤ N) hq hqN hα
  have htail := tail_bound_of_const (by omega : 1 ≤ N) htailconst hbase_ge
  simpa using primeExpSum_bound_fixed hη hδ hDx' hKx' hN16 hq hqN hcop hα hthresh hNJ1 hJ2 hlog hfinal hbase_ge htail




end Conjectures.Goldbach
