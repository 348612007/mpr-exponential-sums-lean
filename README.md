# MPR exponential sums in Lean

Lean 4 formalization of the Section 4 reduction in
**J. Maynard, A. Pandey, and M. Radziwiłł, _Exponential sums over primes_, arXiv:2608.14777 (2026).**

The paper's Theorem 1.1 is:

```
sum_{n<N} Λ(n) e(n α)
  ≤ N^{o(1)} ( N / B^{1/2} + N^{19/24} ),
α = a/q + ε, (a,q)=1, q ≤ N^{1/2}, |ε| ≤ 1/(q N^{1/2}),
B = max(q, q N |ε|).
```

## What is proved here

`MPR/ExponentialSumsOverPrimes.lean` defines the paper's statement as `MPRMain` and proves
the Section 4 reduction:

```lean
theorem mprMain_of_dyadic
    (hD : MPRDyadic) (hK : KumchevSmallB) : MPRMain
```

where `MPRDyadic` is Proposition 3.11 and `KumchevSmallB` is Kumchev's Lemma 4.1 in the small-B
range. The proof is self-contained (`import Mathlib` only), contains no `sorry` or `axiom`, and
depends only on Lean's standard `propext`, `Classical.choice`, `Quot.sound`.

## Statement cross-check

The precise paper statement is quoted in the module docstring and in `MPRMain`. I searched
public Lean repositories for an existing formally verified statement of Theorem 1.1; the
closest references are:

- `ImperialCollegeLondon/AnnalsChallenge`,
  `AnnalsChallenge/AnnalsOfMathematics/2026-203-2-LargeValueEstimates.lean`,
  `LargeValueEstimates.theorem_1_1`: a human-written Lean **statement** of the Guth--Maynard
  large-value theorem (an input to the MPR paper), with `sorry`.
- `sthubbar/goldbach-lean`, `entries/gallagher1975/LeanLab/Linnik/U1426ChainWire.lean`,
  definition `MinorSup1924`: the MPR bound in the consequence form cited by Li--Liu. The
  repository itself states that its code is AI-written and that no human expert has reviewed
  the mathematics.

**No complete human-verified Lean proof or statement of MPR Theorem 1.1 was found publicly.**
`MPRMain` is a direct transcription of the paper's displayed formula; `STATEMENT.md` records the
cross-check and this caveat. A human reviewer or the paper authors should still confirm the
transcription before it is treated as authoritative.

## Build

```bash
lake exe cache get
lake build
```

The GitHub Actions workflow builds the main module and the auxiliary modules in one job, with
GitHub cache plus the Mathlib cache. Public repository, standard 4-core runner.