import Mathlib

open Finset
namespace Conjectures.Goldbach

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

end Conjectures.Goldbach