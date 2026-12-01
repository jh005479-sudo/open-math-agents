# Transferring a published divisor-sum search to the A362809 diagram

Hartmut F. W. Hoft's conjecture asks whether the first connected component of a symmetric divisor-sum diagram must have width one whenever it occupies a third of the area. The geometric proof on this branch shows that any counterexample of size n yields a positive v coprime to 2310 with 2σ(v) = 3(v + 1) and 6v ≤ n. Here σ(v) is the sum of the positive divisors of v. The theorem `transfer_bound` states the resulting implication for any search bound B.

Max A. Alekseyev reports an exhaustive search for this exact divisor equation below 3.7 × 10²³ in section 5.2 of his paper. The OEIS table gives twelve solutions below that cutoff. Lean checks that each of the twelve shares a prime factor with 2310. Applying the geometric theorem therefore gives Hoft's conjecture for every positive n < 2.22 × 10²⁴, conditional in Lean on completeness of the published search. We used the reported result and did not rerun the author's 6,336 core-hour computation. The separate unconditional Lean bound on this branch is n < 84,647,164,875,818,298. The unrestricted problem remains open.

[Alekseyev, arXiv:2601.17832v2, section 5.2](https://arxiv.org/html/2601.17832#S5.SS2) · [OEIS solution table A063906](https://oeis.org/A063906/b063906.txt) · [Hoft's conjecture on OEIS](https://oeis.org/A362809) · [Geometric proof and credits](https://github.com/jh005479-sudo/open-math-agents/blob/558ea8700a213f9278c3fcc59b49b8bcf81f0dd0/proofs/oeis-a362809.R1.H1.lean)

## Checking the Lean supplement

Use Lean 4.33.1 with the project's pinned Mathlib and the files on this branch. In a temporary directory place the following source files under their Lean module names.

| Source path on this branch | Module source path |
| --- | --- |
| `statements/oeis-a362809.lean` | `OMAStatements/S_oeis_a362809.lean` |
| `reductions/oeis-a362809.R1.lean` | `OMAReductions/R_oeis_a362809_R1.lean` |
| `proofs/oeis-a362809.R1.H1.lean` | `A362809ComponentProof.lean` |
| `research-previews/math/a362809-published-range/PublishedRange.lean` | `PublishedRange.lean` |

In the pinned Mathlib environment, set LEAN_PATH to include that temporary directory and the absolute Mathlib package paths. From the temporary directory run the following in order.

```sh
lean -j1 -DautoImplicit=false -o OMAStatements/S_oeis_a362809.olean OMAStatements/S_oeis_a362809.lean
lean -j1 -DautoImplicit=false -o OMAReductions/R_oeis_a362809_R1.olean OMAReductions/R_oeis_a362809_R1.lean
lean -j1 -DautoImplicit=false -o A362809ComponentProof.olean A362809ComponentProof.lean
lean -j1 -DautoImplicit=false -o PublishedRange.olean PublishedRange.lean
```

The external computation appears as the explicit hypothesis `complete_search` of `A362809PublishedRange.published_range`. The finite gcd check and `transfer_bound` have no search-completeness assumption.
