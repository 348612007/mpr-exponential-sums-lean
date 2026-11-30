# Research modules (work in progress)

These modules are part of the ongoing formalization of Section 3 of arXiv:2608.14777.
They are intentionally separate from the verified `MPR` library target and may contain
`sorry` at the current frontier. CI compiles them in parallel in one job to keep the
expensive Mathlib dependency warm.

| File | Paper item | Status |
|---|---|---|
| `Combinatorial.lean` | Lemma 3.2 | complete, no sorry |
| `MellinBounds.lean` | Lemma 3.1 infrastructure | 4 oscillatory-integral bounds are sorry |
| `LargeValues.lean` | Lemmas 3.4/3.5/3.6 | statements + partial proof; general Montgomery–Vaughan mean value and large-value inputs are sorry |
| `HeathBrown.lean` | Lemma 3.3 | K=5 convolution identity has one sorry |
| `Proposition311.lean` | Proposition 3.11 | statement and dependency skeleton; 7 sorries |

The verified Section 4 reduction is in `MPR/ExponentialSumsOverPrimes.lean`.
