import Mathlib

set_option maxHeartbeats 4000000
set_option linter.style.haveILetI false

/-!
# MPR combinatorial lemma (Lemma 3.2 of arXiv:2608.14777)

We formalize the following elementary combinatorial lemma used in the proof of
the exponential-sum estimate of Maynard--Pandey--Radziwiłł.

Let 0 ≤ η ≤ 1/100, k ≥ 5, and let a : Fin k → ℝ satisfy
0 ≤ a i ≤ 1, ∑ i, a i = 1, and a i + a j ≥ 2/9 - η for all i ≠ j.
Then either some subsum of the a i lies in [5/12 - η, 7/12 + η], or the
indices can be partitioned into three parts whose sums satisfy
5/12 ≥ S₁ ≥ S₂ ≥ 2 S₃ ≥ 1/3.
-/

open Finset
open scoped BigOperators

namespace Conjectures.Goldbach

/-- A subsum of the family a lies in the interval [5/12 - η, 7/12 + η]. -/
def HasSubsum {k : ℕ} (a : Fin k → ℝ) (η : ℝ) : Prop :=
  ∃ s : Finset (Fin k),
    5 / 12 - η ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i ≤ 7 / 12 + η

/-- The three-part partition alternative of Lemma 3.2. -/
def HasPartition {k : ℕ} (a : Fin k → ℝ) : Prop :=
  ∃ I1 I2 I3 : Finset (Fin k),
    Disjoint I1 I2 ∧ Disjoint I1 I3 ∧ Disjoint I2 I3 ∧
      I1 ∪ I2 ∪ I3 = univ ∧
        (∑ i ∈ I1, a i) ≤ 5 / 12 ∧
          (∑ i ∈ I2, a i) ≤ ∑ i ∈ I1, a i ∧
            2 * (∑ i ∈ I3, a i) ≤ ∑ i ∈ I2, a i ∧
              1 / 3 ≤ 2 * (∑ i ∈ I3, a i)

/-- **Lemma 3.2** of arXiv:2608.14777. -/
theorem MPRLemma32 {k : ℕ} (hk : 5 ≤ k) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 100)
    {a : Fin k → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1)
    (hsum : ∑ i, a i = 1) (hpair : ∀ i j : Fin k, i ≠ j → 2 / 9 - η ≤ a i + a j) :
    HasSubsum a η ∨ HasPartition a := by
  classical
  by_cases hA : HasSubsum a η
  · exact Or.inl hA
  · right
    set L : ℝ := 5 / 12 - η with hLdef
    set U : ℝ := 7 / 12 + η with hUdef
    have hL_pos : 0 < L := by rw [hLdef]; linarith
    have hL_lt_U : L < U := by rw [hLdef, hUdef]; linarith
    have hU_lt_one : U < 1 := by rw [hUdef]; linarith
    have hL_lt_one : L < 1 := lt_trans hL_lt_U hU_lt_one
    -- Sort the indices by decreasing value of `a` (ties broken by the index).
    let f : Fin k → (ℝ ×ₗ Fin k) := fun i => toLex (-(a i), i)
    have hf_inj : Function.Injective f := by
      intro i j h
      have h' : (-(a i), i) = (-(a j), j) := by simpa [f] using h
      exact congrArg Prod.snd h'
    let r : Fin k → Fin k → Prop := fun i j => f i ≤ f j
    have hr_trans : IsTrans (Fin k) r := ⟨fun i j l hij hjl => le_trans hij hjl⟩
    have hr_antisymm : Std.Antisymm r :=
      ⟨fun i j hij hji => hf_inj (le_antisymm hij hji)⟩
    have hr_total : Std.Total r := ⟨fun i j => le_total (f i) (f j)⟩
    letI : IsTrans (Fin k) r := hr_trans
    letI : Std.Antisymm r := hr_antisymm
    letI : Std.Total r := hr_total
    let l : List (Fin k) := (Finset.univ : Finset (Fin k)).sort r
    have hl_nodup : l.Nodup := Finset.sort_nodup _ _
    have hl_length : l.length = k := by simp [l]
    have hl_toFinset : l.toFinset = Finset.univ := by simp [l]
    have hl_sorted : l.Pairwise r := Finset.pairwise_sort _ _
    have hr_le : ∀ {i j : Fin k}, r i j → a j ≤ a i := by
      intro i j h
      have h' : (toLex (-(a i), i) : ℝ ×ₗ Fin k) ≤ toLex (-(a j), j) :=
        by simpa [f] using h
      rcases (Prod.Lex.toLex_le_toLex).mp h' with hlt | ⟨heq, hle⟩
      · linarith
      · linarith
    -- The sorted values and their prefix sums.
    let c : ℕ → ℝ := fun n => if h : n < l.length then a (l.get ⟨n, h⟩) else 0
    let S : ℕ → ℝ := fun n => ((l.take n).map a).sum
    have hc_anti : ∀ ⦃i j : ℕ⦄, i ≤ j → j < k → c j ≤ c i := by
      intro i j hij hj
      have hi : i < k := lt_of_le_of_lt hij hj
      have hil : i < l.length := by simpa [hl_length] using hi
      have hjl : j < l.length := by simpa [hl_length] using hj
      have hci : c i = a (l.get ⟨i, hil⟩) := by simp [c, hil]
      have hcj : c j = a (l.get ⟨j, hjl⟩) := by simp [c, hjl]
      rw [hci, hcj]
      have hij' : (⟨i, hil⟩ : Fin l.length) ≤ ⟨j, hjl⟩ := by simp [hij]
      exact hr_le (hl_sorted.rel_get_of_le hij')
    have hc_nonneg : ∀ n, n < k → 0 ≤ c n := by
      intro n hn
      have hnl : n < l.length := by simpa [hl_length] using hn
      have hcn : c n = a (l.get ⟨n, hnl⟩) := by simp [c, hnl]
      rw [hcn]
      exact ha0 _
    have hc_le_one : ∀ n, n < k → c n ≤ 1 := by
      intro n hn
      have hnl : n < l.length := by simpa [hl_length] using hn
      have hcn : c n = a (l.get ⟨n, hnl⟩) := by simp [c, hnl]
      rw [hcn]
      exact ha1 _
    let ii : (n : ℕ) → n < k → Fin k :=
      fun n hn => l.get ⟨n, by simpa [hl_length] using hn⟩
    let i0 : Fin k := ii 0 (by omega)
    let i1 : Fin k := ii 1 (by omega)
    let i2 : Fin k := ii 2 (by omega)
    let i3 : Fin k := ii 3 (by omega)
    let i4 : Fin k := ii 4 (by omega)
    have hc0 : c 0 = a i0 := by
      have h0 : 0 < l.length := by omega
      simp [c, i0, ii, h0]
    have hc1 : c 1 = a i1 := by
      have h1 : 1 < l.length := by omega
      simp [c, i1, ii, h1]
    have hc2 : c 2 = a i2 := by
      have h2 : 2 < l.length := by omega
      simp [c, i2, ii, h2]
    have hc3 : c 3 = a i3 := by
      have h3 : 3 < l.length := by omega
      simp [c, i3, ii, h3]
    have hc4 : c 4 = a i4 := by
      have h4 : 4 < l.length := by omega
      simp [c, i4, ii, h4]
    have hii_ne : ∀ {m n : ℕ} (hm : m < k) (hn : n < k), m ≠ n →
        ii m hm ≠ ii n hn := by
      intro m n hm hn hmn h
      have h' : l.get ⟨m, by simpa [hl_length] using hm⟩ =
          l.get ⟨n, by simpa [hl_length] using hn⟩ := by simpa [ii] using h
      have hfin := hl_nodup.get_inj_iff.mp h'
      exact hmn (congrArg Fin.val hfin)
    have h01 : i0 ≠ i1 := by simpa [i0, i1] using hii_ne (m := 0) (n := 1) (by omega) (by omega) (by omega)
    have h02 : i0 ≠ i2 := by simpa [i0, i2] using hii_ne (m := 0) (n := 2) (by omega) (by omega) (by omega)
    have h03 : i0 ≠ i3 := by simpa [i0, i3] using hii_ne (m := 0) (n := 3) (by omega) (by omega) (by omega)
    have h04 : i0 ≠ i4 := by simpa [i0, i4] using hii_ne (m := 0) (n := 4) (by omega) (by omega) (by omega)
    have h12 : i1 ≠ i2 := by simpa [i1, i2] using hii_ne (m := 1) (n := 2) (by omega) (by omega) (by omega)
    have h13 : i1 ≠ i3 := by simpa [i1, i3] using hii_ne (m := 1) (n := 3) (by omega) (by omega) (by omega)
    have h14 : i1 ≠ i4 := by simpa [i1, i4] using hii_ne (m := 1) (n := 4) (by omega) (by omega) (by omega)
    have h23 : i2 ≠ i3 := by simpa [i2, i3] using hii_ne (m := 2) (n := 3) (by omega) (by omega) (by omega)
    have h24 : i2 ≠ i4 := by simpa [i2, i4] using hii_ne (m := 2) (n := 4) (by omega) (by omega) (by omega)
    have h34 : i3 ≠ i4 := by simpa [i3, i4] using hii_ne (m := 3) (n := 4) (by omega) (by omega) (by omega)
    have hpair12 : 2 / 9 - η ≤ a i1 + a i2 := hpair i1 i2 h12
    have hpair34 : 2 / 9 - η ≤ a i3 + a i4 := hpair i3 i4 h34
    have hS_zero : S 0 = 0 := by simp [S]
    have hS_succ : ∀ n, n < k → S (n + 1) = S n + c n := by
      intro n hn
      have hnlen : n < l.length := by simpa [hl_length] using hn
      have hmap : n < (l.map a).length := by simpa using hnlen
      change ((l.take (n + 1)).map a).sum = ((l.take n).map a).sum + c n
      have htake : (l.take (n + 1)).map a = (l.map a).take (n + 1) := by simp
      rw [htake, List.sum_take_succ (l.map a) n hmap]
      have htake' : (l.map a).take n = (l.take n).map a := by simp
      rw [htake']
      have hget : (l.map a)[n] = a (l.get ⟨n, hnlen⟩) := by
        rw [List.getElem_map, List.get_eq_getElem]
      rw [hget]
      simp [c, hnlen]
    have hS_k : S k = 1 := by
      have htake : l.take k = l := by
        rw [List.take_eq_self_iff]
        omega
      change ((l.take k).map a).sum = 1
      rw [htake]
      rw [← List.sum_toFinset a hl_nodup]
      rw [hl_toFinset]
      exact hsum
    have hTotal : ((l.map a).sum) = 1 := by
      rw [← hS_k]
      change ((l.map a).sum) = ((l.take k).map a).sum
      have htakek : l.take k = l := by
        rw [List.take_eq_self_iff]
        omega
      rw [htakek]
    have hS_eq_range : ∀ n, n ≤ k → S n = ∑ i ∈ Finset.range n, c i := by
      intro n hn
      induction n with
      | zero => simp [S]
      | succ n ih =>
          have hnk : n < k := Nat.lt_of_succ_le hn
          calc
            S (n + 1) = S n + c n := hS_succ n hnk
            _ = (∑ i ∈ Finset.range n, c i) + c n := by rw [ih (Nat.le_of_succ_le hn)]
            _ = ∑ i ∈ Finset.range (n + 1), c i := by rw [Finset.sum_range_succ]
    have hS_add : ∀ m n, n + m ≤ k → S (n + m) = S n + ∑ i ∈ Finset.range m, c (n + i) := by
      intro m n hmn
      rw [hS_eq_range (n + m) hmn, hS_eq_range n (by omega), Finset.sum_range_add]
    have hS_mono : ∀ {m n : ℕ}, m ≤ n → n ≤ k → S m ≤ S n := by
      intro m n hmn hn
      rw [hS_eq_range m (le_trans hmn hn), hS_eq_range n hn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) (by
        intro i hi _hni
        exact hc_nonneg i (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
    have hS_one : S 1 = c 0 := by
      have h := hS_succ 0 (by omega)
      simpa [hS_zero] using h
    have hS_two : S 2 = c 0 + c 1 := by
      have h1 : S 1 = S 0 + c 0 := by simpa using hS_succ 0 (by omega)
      have h2 : S 2 = S 1 + c 1 := by simpa using hS_succ 1 (by omega)
      rw [h2, h1]
      simp [hS_zero]
    have hS_three : S 3 = c 0 + c 1 + c 2 := by
      have h1 : S 1 = S 0 + c 0 := by simpa using hS_succ 0 (by omega)
      have h2 : S 2 = S 1 + c 1 := by simpa using hS_succ 1 (by omega)
      have h3 : S 3 = S 2 + c 2 := by simpa using hS_succ 2 (by omega)
      rw [h3, h2, h1]
      simp [hS_zero]
    have hS_four : S 4 = c 0 + c 1 + c 2 + c 3 := by
      have h1 : S 1 = S 0 + c 0 := by simpa using hS_succ 0 (by omega)
      have h2 : S 2 = S 1 + c 1 := by simpa using hS_succ 1 (by omega)
      have h3 : S 3 = S 2 + c 2 := by simpa using hS_succ 2 (by omega)
      have h4 : S 4 = S 3 + c 3 := by simpa using hS_succ 3 (by omega)
      rw [h4, h3, h2, h1]
      simp [hS_zero]
    have hS_five : S 5 = c 0 + c 1 + c 2 + c 3 + c 4 := by
      have h1 : S 1 = S 0 + c 0 := by simpa using hS_succ 0 (by omega)
      have h2 : S 2 = S 1 + c 1 := by simpa using hS_succ 1 (by omega)
      have h3 : S 3 = S 2 + c 2 := by simpa using hS_succ 2 (by omega)
      have h4 : S 4 = S 3 + c 3 := by simpa using hS_succ 3 (by omega)
      have h5 : S 5 = S 4 + c 4 := by simpa using hS_succ 4 (by omega)
      rw [h5, h4, h3, h2, h1]
      simp [hS_zero]
    -- Every prefix sum is a subsum, hence it cannot lie in the interval `[L, U]`.
    have hNoSum : ∀ s : Finset (Fin k),
        ¬ (L ≤ ∑ i ∈ s, a i ∧ ∑ i ∈ s, a i ≤ U) := by
      intro s hs
      apply hA
      refine ⟨s, ?_, ?_⟩
      · simpa [hLdef] using hs.1
      · simpa [hUdef] using hs.2
    have hAbove_sum : ∀ s : Finset (Fin k), L ≤ ∑ i ∈ s, a i → U < ∑ i ∈ s, a i := by
      intro s hs
      exact lt_of_not_ge (fun hsu => hNoSum s ⟨hs, hsu⟩)
    have hBelow_sum : ∀ s : Finset (Fin k), (∑ i ∈ s, a i) ≤ U → (∑ i ∈ s, a i) < L := by
      intro s hs
      exact lt_of_not_ge (fun hls => hNoSum s ⟨hls, hs⟩)
    have hS_sum : ∀ n, ∑ i ∈ (l.take n).toFinset, a i = S n := by
      intro n
      have hnodup : (l.take n).Nodup := hl_nodup.take
      rw [List.sum_toFinset a hnodup]
    have hAboveS : ∀ n, n ≤ k → L ≤ S n → U < S n := by
      intro n hn hln
      have h := hAbove_sum (l.take n).toFinset (by simpa [hS_sum n] using hln)
      simpa [hS_sum n] using h
    have hBelowS : ∀ n, n ≤ k → S n ≤ U → S n < L := by
      intro n hn hsu
      have h := hBelow_sum (l.take n).toFinset (by simpa [hS_sum n] using hsu)
      simpa [hS_sum n] using h
    -- `j` is the maximal initial segment whose sum is still below `L`.
    let j : ℕ := Nat.findGreatest (fun n => S n < L) k
    have hj_le : j ≤ k := Nat.findGreatest_le k
    have hS0_lt : S 0 < L := by rw [hS_zero]; exact hL_pos
    have hjP : S j < L :=
      Nat.findGreatest_spec (P := fun n => S n < L) (Nat.zero_le k) hS0_lt
    have hj_lt : j < k := by
      by_contra h
      have hjk : j = k := le_antisymm hj_le (Nat.le_of_not_lt h)
      have : S k < L := hjk ▸ hjP
      rw [hS_k] at this
      linarith
    have hjP1 : ¬ S (j + 1) < L :=
      Nat.findGreatest_is_greatest (P := fun n => S n < L)
        (by omega : j < j + 1) (by omega : j + 1 ≤ k)
    have hjL : L ≤ S (j + 1) := le_of_not_gt hjP1
    have hjU : U < S (j + 1) := hAboveS (j + 1) (by omega) hjL
    have hS_succ_j : S (j + 1) = S j + c j := hS_succ j hj_lt
    have hcj_gt : 1 / 6 + 2 * η < c j := by
      linarith [hS_succ_j, hjU, hjP, hLdef, hUdef]
    have hcj_two : j ≤ 2 := by
      have hterm : ∀ i, i ∈ Finset.range j → 1 / 6 + 2 * η ≤ c i := by
        intro i hi
        have hij : i ≤ j := Nat.le_of_lt (Finset.mem_range.mp hi)
        have hji : c j ≤ c i := hc_anti hij hj_lt
        linarith
      have hSj_ge : (j : ℝ) * (1 / 6 + 2 * η) ≤ S j := by
        rw [hS_eq_range j hj_le]
        calc
          (j : ℝ) * (1 / 6 + 2 * η) = ∑ _i ∈ Finset.range j, (1 / 6 + 2 * η) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
          _ ≤ ∑ i ∈ Finset.range j, c i := Finset.sum_le_sum hterm
      have hj_bound : (j : ℝ) * (1 / 6 + 2 * η) < L := lt_of_le_of_lt hSj_ge hjP
      by_contra h
      have hj3 : 3 ≤ j := by omega
      have h3le : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj3
      have hthr_pos : 0 ≤ 1 / 6 + 2 * η := by linarith
      have hprod : (3 : ℝ) * (1 / 6 + 2 * η) ≤ (j : ℝ) * (1 / 6 + 2 * η) :=
        mul_le_mul_of_nonneg_right h3le hthr_pos
      have hcontr : (3 : ℝ) * (1 / 6 + 2 * η) < L := lt_of_le_of_lt hprod hj_bound
      rw [hLdef] at hcontr
      linarith
    -- The maximality of `j` gives `j ≤ 2`.
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with h0 | h1 | h2
    · -- Case j = 0.
      exfalso
      have hjU0 : U < S 1 := by simpa [h0] using hjU
      have hc0_gt : U < c 0 := by
        rwa [hS_one] at hjU0
      have hpair12c : 2 / 9 - η ≤ c 1 + c 2 := by
        rw [hc1, hc2]
        exact hpair12
      have hpair34c : 2 / 9 - η ≤ c 3 + c 4 := by
        rw [hc3, hc4]
        exact hpair34
      have h5le : S 5 ≤ S k := hS_mono (by omega) (le_refl k)
      have htail_ge : 4 / 9 - 2 * η ≤ S k - S 1 := by
        nlinarith [h5le, hS_five, hS_one, hpair12c, hpair34c]
      have htail_lt : S k - S 1 < L := by
        have hSk1 : S k - S 1 = 1 - c 0 := by rw [hS_k, hS_one]
        rw [hSk1]
        linarith [hc0_gt, hLdef, hUdef]
      have hL_lt_tail : L < 4 / 9 - 2 * η := by
        rw [hLdef]
        linarith [hη1]
      linarith
    · -- Case j = 1.
      exfalso
      have hjP1' : S 1 < L := by simpa [h1] using hjP
      have hjU1 : U < S 2 := by simpa [h1] using hjU
      have hc0_lt_L : c 0 < L := by
        rwa [hS_one] at hjP1'
      -- If `k ≥ 6`, the tail after the first two terms is both `< L` and `≥ 4/9 - 2η`.
      have hk_eq5 : k = 5 := by
        by_contra hkne
        have hk6 : 6 ≤ k := by omega
        let i5 : Fin k := ii 5 (by omega)
        have hc5 : c 5 = a i5 := by
          have h5 : 5 < l.length := by omega
          simp [c, i5, ii, h5]
        have h45i : i4 ≠ i5 := by
          simpa [i4, i5] using hii_ne (m := 4) (n := 5) (by omega) (by omega) (by omega)
        have hpair23c : 2 / 9 - η ≤ c 2 + c 3 := by
          rw [hc2, hc3]
          exact hpair i2 i3 h23
        have hpair45c : 2 / 9 - η ≤ c 4 + c 5 := by
          rw [hc4, hc5]
          exact hpair i4 i5 h45i
        have h6le : S 6 ≤ S k := hS_mono (by omega) (le_refl k)
        have hS6 : S 6 = S 2 + (c 2 + c 3 + c 4 + c 5) := by
          have h := hS_add 4 2 (by omega : 2 + 4 ≤ k)
          simpa [Finset.sum_range_succ, add_assoc] using h
        have htail_ge : 4 / 9 - 2 * η ≤ S k - S 2 := by
          nlinarith [h6le, hS6, hpair23c, hpair45c]
        have htail_lt : S k - S 2 < L := by
          have hk2 : S k - S 2 = 1 - S 2 := by rw [hS_k]
          rw [hk2]
          linarith [hjU1, hLdef, hUdef]
        have hL_lt_tail : L < 4 / 9 - 2 * η := by
          rw [hLdef]
          linarith [hη1]
        linarith
      have hS5_one : S 5 = 1 := by simpa [hk_eq5] using hS_k
      have h45 : S 5 = S 4 + c 4 := by simpa using hS_succ 4 (by omega)
      have hfour : c 0 + c 1 + c 2 + c 3 = 1 - c 4 := by
        rw [← hS_four]
        linarith
      have hS5_decomp : S 5 = S 2 + (c 2 + c 3 + c 4) := by
        have h := hS_add 3 2 (by omega : 2 + 3 ≤ k)
        simpa [Finset.sum_range_succ, add_assoc] using h
      have htail3_lt : c 2 + c 3 + c 4 < L := by
        have hdiff : S 5 - S 2 = c 2 + c 3 + c 4 := by rw [hS5_decomp]; ring
        linarith [hS5_one, hjU1, hLdef, hUdef, hdiff]
      have hc4_lt : c 4 < 5 / 36 := by
        have hc24 : c 4 ≤ c 2 := hc_anti (by omega) (by omega)
        have hc34 : c 4 ≤ c 3 := hc_anti (by omega) (by omega)
        have h3c4 : 3 * c 4 ≤ c 2 + c 3 + c 4 := by nlinarith
        have h3c4_lt : 3 * c 4 < L := lt_of_le_of_lt h3c4 htail3_lt
        rw [hLdef] at h3c4_lt
        linarith [hη0]
      have hc01le : c 1 ≤ c 0 := hc_anti (by omega) (by omega)
      have hc23le : c 3 ≤ c 2 := hc_anti (by omega) (by omega)
      have hc0c2_gt_31 : 31 / 72 < c 0 + c 2 := by
        have hhalf : (c 0 + c 1 + c 2 + c 3) / 2 ≤ c 0 + c 2 := by nlinarith
        have hc4le : c 4 ≤ 5 / 36 := le_of_lt hc4_lt
        have hlow : (1 - (5 : ℝ) / 36) / 2 ≤ (c 0 + c 1 + c 2 + c 3) / 2 := by
          nlinarith [hfour, hc4le]
        norm_num at hlow
        linarith
      have hL_le : L ≤ 5 / 12 := by rw [hLdef]; linarith [hη0]
      have hc0c2_gt_L : L < c 0 + c 2 := by linarith
      have hsum02 : ∑ x ∈ ({i0, i2} : Finset (Fin k)), a x = c 0 + c 2 := by
        rw [Finset.sum_pair h02, hc0, hc2]
      have hc0c2_gt_U : U < c 0 + c 2 := by
        have h := hAbove_sum ({i0, i2} : Finset (Fin k)) (by rw [hsum02]; exact le_of_lt hc0c2_gt_L)
        rwa [hsum02] at h
      have hsum04 : ∑ x ∈ ({i0, i4} : Finset (Fin k)), a x = c 0 + c 4 := by
        rw [Finset.sum_pair h04, hc0, hc4]
      have hL_add : L + 5 / 36 < U := by rw [hLdef, hUdef]; linarith [hη0]
      have hc0c4_lt_U : c 0 + c 4 < U := by linarith
      have hc0c4_lt_L : c 0 + c 4 < L := by
        have h := hBelow_sum ({i0, i4} : Finset (Fin k)) (by rw [hsum04]; exact le_of_lt hc0c4_lt_U)
        rwa [hsum04] at h
      have htotal : c 0 + c 1 + c 2 + c 3 + c 4 = 1 := by
        rw [← hS_five]
        exact hS5_one
      have hmid_gt : U < c 1 + c 2 + c 3 := by
        linarith [htotal, hc0c4_lt_L, hLdef, hUdef]
      have hc21 : c 2 ≤ c 1 := hc_anti (by omega) (by omega)
      have hc31 : c 3 ≤ c 1 := hc_anti (by omega) (by omega)
      have hc1_gt : U / 3 < c 1 := by nlinarith
      have h34eq : c 3 + c 4 = 1 - (c 0 + c 2) - c 1 := by linarith [htotal]
      have h34_lt : c 3 + c 4 < 2 / 9 - 4 * η / 3 := by
        nlinarith [h34eq, hc0c2_gt_U, hc1_gt, hUdef]
      have h34_lt' : c 3 + c 4 < 2 / 9 - η := by nlinarith [h34_lt, hη0]
      have hpair34c : 2 / 9 - η ≤ c 3 + c 4 := by
        rw [hc3, hc4]
        exact hpair34
      linarith
    · -- Case j = 2
      have hjP2 : S 2 < L := by simpa [h2] using hjP
      have hjL3 : L ≤ S 3 := by
        have h : ¬ S 3 < L := by simpa [h2] using hjP1
        exact le_of_not_gt h
      have hjU3 : U < S 3 := hAboveS 3 (by omega) hjL3
      let l2 : List (Fin k) := l.drop 2
      let T : ℕ → ℝ := fun m => ((l2.take m).map a).sum
      have hl2_length : l2.length = k - 2 := by simp [l2, hl_length]
      have hT_zero : T 0 = 0 := by simp [T]
      have hT_succ : ∀ m, m < k - 2 → T (m + 1) = T m + c (m + 2) := by
        intro m hm
        have hm_len : m < l2.length := by omega
        have hmap : m < (l2.map a).length := by simpa using hm_len
        have hm2 : m + 2 < k := by omega
        have hm2len : m + 2 < l.length := by simpa [hl_length] using hm2
        change ((l2.take (m + 1)).map a).sum = ((l2.take m).map a).sum + c (m + 2)
        have htake : (l2.take (m + 1)).map a = (l2.map a).take (m + 1) := by simp
        rw [htake, List.sum_take_succ (l2.map a) m hmap]
        have htake' : (l2.map a).take m = (l2.take m).map a := by simp
        rw [htake']
        have hget : (l2.map a)[m] = a (l.get ⟨m + 2, hm2len⟩) := by
          rw [List.getElem_map]
          have hdrop : l2[m] = l[m + 2] := by
            change (l.drop 2)[m] = l[m + 2]
            rw [List.getElem_drop]
            congr 1
            omega
          rw [hdrop, List.get_eq_getElem]
        rw [hget]
        simp [c, hm2len]
      have hT_sum : ∀ m, ∑ i ∈ (l2.take m).toFinset, a i = T m := by
        intro m
        have hnodup2 : (l.drop 2).Nodup := hl_nodup.drop
        have hnodup : (l2.take m).Nodup := by
          dsimp [l2]
          exact hnodup2.take
        rw [List.sum_toFinset a hnodup]
      have hT_eq_range : ∀ m, m ≤ k - 2 → T m = ∑ i ∈ Finset.range m, c (2 + i) := by
        intro m hm
        induction m with
        | zero => simp [T]
        | succ m ih =>
            have hmk : m < k - 2 := Nat.lt_of_succ_le hm
            calc
              T (m + 1) = T m + c (m + 2) := hT_succ m hmk
              _ = (∑ i ∈ Finset.range m, c (2 + i)) + c (m + 2) :=
                by rw [ih (Nat.le_of_succ_le hm)]
              _ = ∑ i ∈ Finset.range (m + 1), c (2 + i) := by
                rw [Finset.sum_range_succ]
                simp [Nat.add_comm]
      have hT_last : T (k - 2) = 1 - S 2 := by
        have htake : l2.take (k - 2) = l2 := by
          rw [List.take_eq_self_iff]
          omega
        change ((l2.take (k - 2)).map a).sum = 1 - S 2
        rw [htake]
        have hmapdrop : (l2.map a).sum = ((l.map a).drop 2).sum := by simp [l2]
        rw [hmapdrop]
        have hsplit := List.sum_take_add_sum_drop (l.map a) 2
        have htakeS : S 2 = ((l.map a).take 2).sum := by
          change ((l.take 2).map a).sum = ((l.map a).take 2).sum
          simp
        have htakek : l.take k = l := by
          rw [List.take_eq_self_iff]
          omega
        have htotal : ((l.map a).sum) = 1 := by
          rw [← hS_k]
          change ((l.map a).sum) = ((l.take k).map a).sum
          rw [htakek]
        linarith [hsplit, htakeS, htotal]
      have hT2 : T 2 = c 2 + c 3 := by
        rw [hT_eq_range 2 (by omega)]
        norm_num [Finset.sum_range_succ]
      have hT3 : T 3 = c 2 + c 3 + c 4 := by
        rw [hT_eq_range 3 (by omega)]
        norm_num [Finset.sum_range_succ]
      have hc23_le : c 2 + c 3 ≤ c 0 + c 1 := by
        have h20 : c 2 ≤ c 0 := hc_anti (by omega) (by omega)
        have h31 : c 3 ≤ c 1 := hc_anti (by omega) (by omega)
        nlinarith
      have hmP2 : T 2 < L := by rw [hT2]; linarith
      let m : ℕ := Nat.findGreatest (fun m => T m < L) (k - 2)
      have hm_le : m ≤ k - 2 := Nat.findGreatest_le (k - 2)
      have hT0_lt : T 0 < L := by rw [hT_zero]; exact hL_pos
      have hmP : T m < L := Nat.findGreatest_spec (P := fun m => T m < L) (Nat.zero_le (k - 2)) hT0_lt
      have hm_lt : m < k - 2 := by
        by_contra h
        have hm_eq : m = k - 2 := le_antisymm hm_le (Nat.le_of_not_lt h)
        have hTlast_lt : T (k - 2) < L := hm_eq ▸ hmP
        rw [hT_last] at hTlast_lt
        linarith [hjP2, hLdef, hUdef]
      have hmP1 : ¬ T (m + 1) < L :=
        Nat.findGreatest_is_greatest (P := fun m => T m < L) (by omega : m < m + 1) (by omega : m + 1 ≤ k - 2)
      have hmL : L ≤ T (m + 1) := le_of_not_gt hmP1
      have hmU : U < T (m + 1) := by
        have h := hAbove_sum ((l2.take (m + 1)).toFinset) (by rw [hT_sum]; exact hmL)
        rwa [hT_sum] at h
      have hc_M_gt : 1 / 6 + 2 * η < c (m + 2) := by
        have hsucc := hT_succ m hm_lt
        linarith [hsucc, hmU, hmP, hLdef, hUdef]
      have hm_two : m ≤ 2 := by
        have hterm : ∀ i, i ∈ Finset.range m → 1 / 6 + 2 * η ≤ c (2 + i) := by
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          have hle : 2 + i ≤ m + 2 := by omega
          have hlt : m + 2 < k := by omega
          have hanti : c (m + 2) ≤ c (2 + i) := hc_anti hle hlt
          linarith
        have hTm_ge : (m : ℝ) * (1 / 6 + 2 * η) ≤ T m := by
          rw [hT_eq_range m hm_le]
          calc
            (m : ℝ) * (1 / 6 + 2 * η) = ∑ _i ∈ Finset.range m, (1 / 6 + 2 * η) := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
            _ ≤ ∑ i ∈ Finset.range m, c (2 + i) := Finset.sum_le_sum hterm
        have hm_bound : (m : ℝ) * (1 / 6 + 2 * η) < L := lt_of_le_of_lt hTm_ge hmP
        by_contra h
        have hm3 : 3 ≤ m := by omega
        have h3le : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        have hthr_pos : 0 ≤ 1 / 6 + 2 * η := by linarith
        have hprod : (3 : ℝ) * (1 / 6 + 2 * η) ≤ (m : ℝ) * (1 / 6 + 2 * η) :=
          mul_le_mul_of_nonneg_right h3le hthr_pos
        have hcontr : (3 : ℝ) * (1 / 6 + 2 * η) < L := lt_of_le_of_lt hprod hm_bound
        rw [hLdef] at hcontr
        linarith
      have hm_ge_two : 2 ≤ m := Nat.le_findGreatest (by omega : 2 ≤ k - 2) hmP2
      have hm_eq : m = 2 := by omega
      have hT2_lt : T 2 < L := by simpa [hm_eq] using hmP
      have hT3_gt : U < T 3 := by simpa [hm_eq] using hmU
      have hT2_lt' : c 2 + c 3 < L := by simpa [hT2] using hT2_lt
      have hT3_gt' : U < c 2 + c 3 + c 4 := by simpa [hT3] using hT3_gt
      have hc4_gt : 1 / 6 + 2 * η < c 4 := by
        linarith [hT2_lt', hT3_gt', hLdef, hUdef]
      have hc4_le_half : c 4 ≤ (c 2 + c 3) / 2 := by
        have h24 : c 4 ≤ c 2 := hc_anti (by omega) (by omega)
        have h34 : c 4 ≤ c 3 := hc_anti (by omega) (by omega)
        nlinarith
      have hc23_ge : 7 / 18 + 2 * η / 3 < c 2 + c 3 := by
        nlinarith [hT3_gt', hc4_le_half, hUdef]
      have hS4_gt : 7 / 9 + 4 * η / 3 < c 0 + c 1 + c 2 + c 3 := by
        nlinarith [hc23_le, hc23_ge]
      let I3 : Finset (Fin k) := (l.drop 4).toFinset
      have hI3_sum : ∑ x ∈ I3, a x = 1 - S 4 := by
        have hnodup : (l.drop 4).Nodup := hl_nodup.drop
        have hsum : ∑ x ∈ I3, a x = ((l.drop 4).map a).sum := by
          dsimp [I3]
          rw [List.sum_toFinset a hnodup]
        rw [hsum]
        have hmap : ((l.drop 4).map a).sum = ((l.map a).drop 4).sum := by simp
        rw [hmap]
        have hsplit := List.sum_take_add_sum_drop (l.map a) 4
        have htakeS : S 4 = ((l.map a).take 4).sum := by
          change ((l.take 4).map a).sum = ((l.map a).take 4).sum
          simp
        linarith [hsplit, htakeS, hTotal]
      have hI3_lt : ∑ x ∈ I3, a x < 2 / 9 - 4 * η / 3 := by
        rw [hI3_sum, hS_four]
        linarith [hS4_gt]
      have hk_eq5 : k = 5 := by
        by_contra hkne
        have hk6 : 6 ≤ k := by omega
        let i5 : Fin k := ii 5 (by omega)
        have hc5 : c 5 = a i5 := by
          have h5len : 5 < l.length := by omega
          simp [c, i5, ii, h5len]
        have h45i : i4 ≠ i5 := by
          simpa [i4, i5] using hii_ne (m := 4) (n := 5) (by omega) (by omega) (by omega)
        have hi4_mem : i4 ∈ I3 := by
          dsimp [I3]
          rw [List.mem_toFinset]
          have hlen : 0 < (l.drop 4).length := by
            rw [List.length_drop]
            omega
          have hget : (l.drop 4)[0] = i4 := by
            rw [List.getElem_drop]
            simp [i4, ii, List.get_eq_getElem]
          exact hget ▸ List.getElem_mem hlen
        have hi5_mem : i5 ∈ I3 := by
          dsimp [I3]
          rw [List.mem_toFinset]
          have hlen : 1 < (l.drop 4).length := by
            rw [List.length_drop]
            omega
          have hget : (l.drop 4)[1] = i5 := by
            rw [List.getElem_drop]
            simp [i5, ii, List.get_eq_getElem]
          exact hget ▸ List.getElem_mem hlen
        have hpair45 : 2 / 9 - η ≤ a i4 + a i5 := hpair i4 i5 h45i
        have hsub : ({i4, i5} : Finset (Fin k)) ⊆ I3 := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hi4_mem
          · exact hi5_mem
        have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
          intro x _hx _hxnot
          exact ha0 x)
        rw [Finset.sum_pair h45i] at hle_sum
        have hlow : 2 / 9 - η ≤ ∑ x ∈ I3, a x := le_trans hpair45 hle_sum
        have hgt : 2 / 9 - 4 * η / 3 ≤ 2 / 9 - η := by linarith [hη0]
        linarith
      -- With `k = 5`, the partition is `{i0,i1}`, `{i2,i3}`, `{i4}`.
      let J1 : Finset (Fin k) := {i0, i1}
      let J2 : Finset (Fin k) := {i2, i3}
      let J3 : Finset (Fin k) := {i4}
      have hJ1_sum : ∑ x ∈ J1, a x = c 0 + c 1 := by
        dsimp [J1]
        rw [Finset.sum_pair h01, hc0, hc1]
      have hJ2_sum : ∑ x ∈ J2, a x = c 2 + c 3 := by
        dsimp [J2]
        rw [Finset.sum_pair h23, hc2, hc3]
      have hJ3_sum : ∑ x ∈ J3, a x = c 4 := by
        dsimp [J3]
        simp [hc4]
      have hdisj12 : Disjoint J1 J2 := by
        dsimp [J1, J2]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
        rcases hx with rfl | rfl
        · rcases hx' with h | h
          · exact h02 h
          · exact h03 h
        · rcases hx' with h | h
          · exact h12 h
          · exact h13 h
      have hdisj13 : Disjoint J1 J3 := by
        dsimp [J1, J3]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
        rcases hx with rfl | rfl
        · exact h04 hx'
        · exact h14 hx'
      have hdisj23 : Disjoint J2 J3 := by
        dsimp [J2, J3]
        rw [Finset.disjoint_left]
        intro x hx hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
        rcases hx with rfl | rfl
        · exact h24 hx'
        · exact h34 hx' 
      have hcard12 : #(J1 ∪ J2) = 4 := by
        rw [Finset.card_union_of_disjoint hdisj12]
        have hc1 : #J1 = 2 := by dsimp [J1]; exact Finset.card_pair h01
        have hc2 : #J2 = 2 := by dsimp [J2]; exact Finset.card_pair h23
        rw [hc1, hc2]
      have hdisj_union : Disjoint (J1 ∪ J2) J3 := by
        rw [Finset.disjoint_union_left]
        exact ⟨hdisj13, hdisj23⟩
      have hcard123 : #(J1 ∪ J2 ∪ J3) = 5 := by
        have hc3 : #J3 = 1 := by dsimp [J3]; simp
        rw [Finset.card_union_of_disjoint hdisj_union, hcard12, hc3]
      have hunion : J1 ∪ J2 ∪ J3 = univ := by
        apply Finset.eq_univ_of_card
        rw [hcard123, Fintype.card_fin, hk_eq5]
      have hL_le_512 : L ≤ 5 / 12 := by rw [hLdef]; linarith [hη0]
      have hJ1_lt_L : ∑ x ∈ J1, a x < L := by
        rw [hJ1_sum, ← hS_two]
        exact hjP2
      have hJ1_le : ∑ x ∈ J1, a x ≤ 5 / 12 := by linarith
      have hJ2_le_J1 : ∑ x ∈ J2, a x ≤ ∑ x ∈ J1, a x := by
        rw [hJ1_sum, hJ2_sum]
        exact hc23_le
      have hJ3_le_J2 : 2 * (∑ x ∈ J3, a x) ≤ ∑ x ∈ J2, a x := by
        rw [hJ2_sum, hJ3_sum]
        have h24 : c 4 ≤ c 2 := hc_anti (by omega) (by omega)
        have h34 : c 4 ≤ c 3 := hc_anti (by omega) (by omega)
        nlinarith
      have hJ3_ge : 1 / 3 ≤ 2 * (∑ x ∈ J3, a x) := by
        rw [hJ3_sum]
        nlinarith [hc4_gt, hη0]
      refine ⟨J1, J2, J3, hdisj12, hdisj13, hdisj23, hunion, hJ1_le, hJ2_le_J1, hJ3_le_J2, hJ3_ge⟩

end Conjectures.Goldbach
