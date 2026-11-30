import Mathlib

noncomputable section
open Finset
open scoped ArithmeticFunction
namespace Conjectures.Goldbach

/-- Truncated Möbius function with real cutoff, matching the paper's `Y`. -/
def moebiusTrunc (Y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Y then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

lemma moebiusTrunc_apply_of_le {Y : ℝ} {n : ℕ} (hn : (n : ℝ) ≤ Y) :
    moebiusTrunc Y n = (ArithmeticFunction.moebius n : ℝ) := by
  simp [moebiusTrunc, hn]

lemma moebiusTrunc_apply_of_gt {Y : ℝ} {n : ℕ} (hn : Y < (n : ℝ)) :
    moebiusTrunc Y n = 0 := by
  simp [moebiusTrunc, show ¬ (n : ℝ) ≤ Y from by linarith]

/-- The coefficient `(-1)^(j-1) * C(K,j)`. -/
def heathBrownCoeff (K j : ℕ) : ℝ :=
  (-1 : ℝ) ^ (j - 1) * (Nat.choose K j : ℝ)

/-- The j-th convolution factor. -/
def heathBrownTerm (Y : ℝ) (j : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ (j - 1) *
    (moebiusTrunc Y) ^ j

/-- The alternating Heath-Brown sum. -/
def heathBrownSum (K : ℕ) (Y : ℝ) : ArithmeticFunction ℝ :=
  ∑ j ∈ Finset.Icc 1 K, heathBrownCoeff K j • heathBrownTerm Y j

/-- Truncated Möbius function with a natural cutoff. -/
def truncateMobius (H : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ H then (ArithmeticFunction.moebius n : ℝ) else 0, by simp⟩

@[simp] lemma truncateMobius_apply (H n : ℕ) :
    truncateMobius H n = if n ≤ H then (ArithmeticFunction.moebius n : ℝ) else 0 := rfl

private theorem convolution_vanishes_below {f g : ArithmeticFunction ℝ} {a b : ℕ}
    (hf : ∀ n < a, f n = 0) (hg : ∀ n < b, g n = 0) :
    ∀ n < a * b, (f * g) n = 0 := by
  intro n hn
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases ha : p.1 < a
  · rw [hf _ ha, zero_mul]
  · have hb : p.2 < b := by
      by_contra! h
      exact (not_le_of_gt hn) (hp' ▸ Nat.mul_le_mul (Nat.le_of_not_gt ha) h)
    rw [hg _ hb, mul_zero]

private theorem power_vanishes_below {f : ArithmeticFunction ℝ} {a : ℕ}
    (hf : ∀ n < a, f n = 0) (k : ℕ) :
    ∀ n < a ^ k, (f ^ k) n = 0 := by
  induction k with
  | zero =>
      intro n hn
      have hn' : n = 0 := by simpa using hn
      simp [hn']
  | succ k ih => simpa only [pow_succ] using convolution_vanishes_below ih hf

theorem heathBrown_remainder_vanishes (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    (ArithmeticFunction.vonMangoldt *
      (1 - truncateMobius H * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) ^ k) n = 0 := by
  have hinv : (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  have heq : 1 - truncateMobius H * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - truncateMobius H) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := by
    rw [sub_mul, hinv]
  have hcut : ∀ m < H + 1, ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - truncateMobius H) m = 0 := by
    intro m hm
    change (ArithmeticFunction.moebius : ArithmeticFunction ℝ) m - truncateMobius H m = 0
    simp [Nat.le_of_lt_succ hm]
  have hbase (f : ArithmeticFunction ℝ) : ∀ m < 1, f m = 0 := by
    intro m hm
    have hm' : m = 0 := by omega
    simp [hm']
  have herror : ∀ m < H + 1,
      (1 - truncateMobius H * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) : ArithmeticFunction ℝ) m = 0 := by
    rw [heq]
    simpa only [mul_one] using convolution_vanishes_below hcut (hbase (ArithmeticFunction.zeta : ArithmeticFunction ℝ))
  exact convolution_vanishes_below (hbase ArithmeticFunction.vonMangoldt)
    (power_vanishes_below herror k) n (by simpa using hn)

def hbBlock (H j : ℕ) : ArithmeticFunction ℝ :=
  ArithmeticFunction.log * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j *
    (truncateMobius H) ^ (j + 1)

private theorem alternating_expansion (F : ArithmeticFunction ℝ) (k : ℕ) :
    1 - (1 - F) ^ k =
      ∑ j ∈ Finset.range k,
        ((-1 : ArithmeticFunction ℝ) ^ j * (k.choose (j + 1) : ArithmeticFunction ℝ)) * F ^ (j + 1) := by
  rw [sub_eq_add_neg 1 F, add_comm 1 (-F), add_pow, Finset.sum_range_succ']
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
  rw [show 1 - ((∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : ArithmeticFunction ℝ)) + 1) =
      -(∑ j ∈ Finset.range k, (-F) ^ (j + 1) * (k.choose (j + 1) : ArithmeticFunction ℝ)) by abel,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_pow F (j + 1), pow_succ (-1 : ArithmeticFunction ℝ) j]
  ring

private theorem eval_sum {ι : Type*} (S : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ S, f i) n = ∑ i ∈ S, f i n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => simp [Finset.sum_insert hi, ih]

private theorem coefficient_apply (k j : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    (((-1 : ArithmeticFunction ℝ) ^ j * (k.choose (j + 1) : ArithmeticFunction ℝ)) * f) n =
      ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * f n := by
  have hcast (z : ℤ) (f : ArithmeticFunction ℝ) :
      ((z : ArithmeticFunction ℝ) * f) n = (z : ℝ) * f n := by
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    rfl
  calc
    _ = ((((-1 : ℤ) ^ j * (k.choose (j + 1) : ℤ)) : ℤ) : ArithmeticFunction ℝ) * f) n := by
      push_cast
      rfl
    _ = _ := by
      rw [hcast]
      push_cast
      rfl

theorem heathBrown_apply (H k n : ℕ) (hn : n < (H + 1) ^ k) :
    ArithmeticFunction.vonMangoldt n =
      ∑ j ∈ Finset.range k,
        ((-1 : ℝ) ^ j * (k.choose (j + 1) : ℝ)) * hbBlock H j n := by
  let F : ArithmeticFunction ℝ := truncateMobius H * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
  have hzero : (ArithmeticFunction.vonMangoldt * (1 - F) ^ k) n = 0 := by
    simpa [F] using heathBrown_remainder_vanishes H k n hn
  have hfinite : ArithmeticFunction.vonMangoldt n =
      (ArithmeticFunction.vonMangoldt * (1 - (1 - F) ^ k)) n := by
    rw [mul_sub, mul_one]
    change ArithmeticFunction.vonMangoldt n = ArithmeticFunction.vonMangoldt n -
      (ArithmeticFunction.vonMangoldt * (1 - F) ^ k) n
    rw [hzero, sub_zero]
  rw [hfinite, alternating_expansion, Finset.mul_sum, eval_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show ArithmeticFunction.vonMangoldt *
      (((-1 : ArithmeticFunction ℝ) ^ j * (k.choose (j + 1) : ArithmeticFunction ℝ)) * F ^ (j + 1)) =
      ((-1 : ArithmeticFunction ℝ) ^ j * (k.choose (j + 1) : ArithmeticFunction ℝ)) *
        (ArithmeticFunction.vonMangoldt * F ^ (j + 1)) by ring,
    coefficient_apply]
  have hblock : ArithmeticFunction.vonMangoldt * F ^ (j + 1) = hbBlock H j := by
    calc
      _ = (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ^ j * (truncateMobius H) ^ (j + 1) := by
        dsimp only [F]
        rw [mul_pow, pow_succ' (ArithmeticFunction.zeta : ArithmeticFunction ℝ)]
        ring
      _ = _ := by rw [ArithmeticFunction.vonMangoldt_mul_zeta]; rfl
  rw [hblock]

/-- Reindex `Icc 1 K` as `range K` with index shift. -/
lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    (∑ j ∈ Finset.Icc 1 K, f j) = ∑ i ∈ Finset.range K, f (i + 1) := by
  have himg : Finset.Icc 1 K = (Finset.range K).image (fun i => i + 1) := by
    ext j
    constructor
    · intro hj
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      omega
  rw [himg, Finset.sum_image]
  intro a _ b _ hab
  omega

/-- The five-term Heath-Brown identity at truncation height `(2x)^(1/5)`. -/
theorem heathBrown_identity (x : ℕ) (hx : 2 ≤ x) :
    ∀ n : ℕ, n ≤ 2 * x →
      ArithmeticFunction.vonMangoldt n = heathBrownSum 5 ((2 * (x : ℝ)) ^ ((1 : ℝ) / 5)) n := by
  intro n hn
  let Y : ℝ := (2 * (x : ℝ)) ^ ((1 : ℝ) / 5)
  let H : ℕ := ⌊Y⌋₊
  have hY0 : 0 ≤ Y := by dsimp [Y]; positivity
  have hHle : (H : ℝ) ≤ Y := Nat.floor_le hY0
  have hYlt : Y < (H : ℝ) + 1 := Nat.lt_floor_add_one Y
  have hnY : (n : ℝ) ≤ Y ^ 5 := by
    have hxY : Y ^ 5 = (2 * (x : ℝ)) := by
      dsimp [Y]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (x : ℝ))]
      norm_num
    rw [hxY]
    exact_mod_cast hn
  have hnlt : n < (H + 1) ^ 5 := by
    have hpow : (Y : ℝ) ^ 5 < ((H : ℝ) + 1) ^ 5 := by
      exact pow_lt_pow_left₀ hYlt (by positivity) (by norm_num)
    exact_mod_cast (hnY.trans_lt hpow)
  have htrunc : truncateMobius H = moebiusTrunc Y := by
    ext m
    rw [truncateMobius_apply, moebiusTrunc]
    simp only
    have hm : m ≤ H ↔ (m : ℝ) ≤ Y := by
      constructor
      · intro hm; exact (by exact_mod_cast hm : (m : ℝ) ≤ (H : ℝ)).trans hHle
      · intro hm; exact Nat.le_floor (by simpa using hm)
    by_cases h : m ≤ H <;> simp [h, hm.mp h]
  have hterm : ∀ j, hbBlock H j = heathBrownTerm Y (j + 1) := by
    intro j
    simp only [hbBlock, heathBrownTerm, htrunc]
  have h := heathBrown_apply H 5 n hnlt
  rw [h]
  rw [heathBrownSum, sum_Icc_one_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [heathBrownCoeff, heathBrownTerm, hterm i]
  have hi1 : 1 ≤ i + 1 := by omega
  have hi' : (i + 1) - 1 = i := by omega
  rw [hi']
  ring

end Conjectures.Goldbach