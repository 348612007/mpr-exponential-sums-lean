import Mathlib

noncomputable section
open Finset
namespace Conjectures.Goldbach


noncomputable section

def mprE (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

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
    (hB'pos : 0 < B')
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
    (hε' : |α - (a' : ℝ) / (q' : ℝ)| ≤ 1 / ((q' : ℝ) * Real.sqrt (m : ℝ)))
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


open Finset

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
              mprE ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B + (x : ℝ) ^ ((19 : ℝ) / 24)))
    (hKx : ∀ x : ℕ, xK ≤ x → ∀ q : ℕ, 0 < q → q ^ 2 ≤ x →
      ∀ a : ℤ, Nat.Coprime a.natAbs q → ∀ ε : ℝ,
        |ε| ≤ 1 / ((q : ℝ) * Real.sqrt (x : ℝ)) →
        let B : ℝ := max (q : ℝ) ((q : ℝ) * (x : ℝ) * |ε|)
        B ≤ (x : ℝ) ^ ((9 : ℝ) / 20) →
        ‖∑ n ∈ Finset.Ioc x (2 * x),
            (ArithmeticFunction.vonMangoldt n : ℂ) *
              mprE ((n : ℝ) * ((a : ℝ) / (q : ℝ) + ε))‖ ≤
          (x : ℝ) ^ δ * ((x : ℝ) / Real.sqrt B))
    {N : ℕ} {q : ℕ} {a : ℤ} {α : ℝ}
    (hq : 0 < q) (hqN : q ^ 2 ≤ N) (hcop : Nat.Coprime a.natAbs q)
    (hε : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * Real.sqrt (N : ℝ)))
    {m : ℕ} (hmD : xD ≤ m) (hmK : xK ≤ m) (hmN : m ≤ N) (hm1 : 1 ≤ m) :
    ‖∑ n ∈ Finset.Ioc m (2 * m),
        (ArithmeticFunction.vonMangoldt n : ℂ) * mprE ((n : ℝ) * α)‖ ≤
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
        (ArithmeticFunction.vonMangoldt n : ℂ) * mprE ((n : ℝ) * α)‖ ≤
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
            (ArithmeticFunction.vonMangoldt n : ℂ) * mprE ((n : ℝ) * α)‖ ≤
          (m : ℝ) ^ δ * ((m : ℝ) / Real.sqrt B') := by
        simpa [hB'def, hε'def] using hKapp
      calc
        ‖∑ n ∈ Finset.Ioc m (2 * m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * mprE ((n : ℝ) * α)‖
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
        (ArithmeticFunction.vonMangoldt n : ℂ) * mprE ((n : ℝ) * α)‖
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


end

end Conjectures.Goldbach
