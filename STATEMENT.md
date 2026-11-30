# Statement audit

## Paper statement

J. Maynard, A. Pandey, M. Radziwiłł,
*Exponential sums over primes*, arXiv:2608.14777 (2026), Theorem 1.1.

For `N >= 1`, `α = a/q + ε` with `(a,q)=1`, `q <= N^{1/2}`,
`|ε| <= 1/(q N^{1/2})`, and `B = max(q, q N |ε|)`:

```
|∑_{n<N} Λ(n) e(nα)| <= N^{o(1)} (N / B^{1/2} + N^{19/24}).
```

The Lean declaration `Conjectures.Goldbach.MPRMain` in
`MPR/ExponentialSumsOverPrimes.lean` is the explicit `∀ η > 0` form of this statement.

## Existing Lean statements used for cross-checking

1. **Guth–Maynard large-value input.**
   `ImperialCollegeLondon/AnnalsChallenge`,
   `AnnalsChallenge/AnnalsOfMathematics/2026-203-2-LargeValueEstimates.lean`,
   theorem `LargeValueEstimates.theorem_1_1`.
   This is a human-written statement of the Annals paper's main theorem, in the same
   `T^{o(1)}` style, and is the large-value estimate used by the MPR argument.

2. **MPR consequence form.**
   `sthubbar/goldbach-lean`,
   `entries/gallagher1975/LeanLab/Linnik/U1426ChainWire.lean`,
   definition `MinorSup1924`:
   `∀ ε > 0, ∃ C, ∀ᶠ N, ∀ α ∈ minorArcs (P N) N, ‖Sle N α‖ ≤ C * N^(19/24 + ε)`.
   This is the Maynard–Pandey–Radziwiłł bound in the form cited by Li–Liu.

## Caveat

No complete, human-verified Lean proof of MPR Theorem 1.1 was found in public repositories
as of 2026-11-30. The files above are statement-level cross-checks. This repository's
`MPRMain` is a direct transcription of the paper's displayed formula; `mprMain_of_dyadic`
proves the Section 4 reduction from the paper's Proposition 3.11 and Kumchev's lemma.
