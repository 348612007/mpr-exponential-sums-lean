import Mathlib

namespace Conjectures.Goldbach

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

end Conjectures.Goldbach