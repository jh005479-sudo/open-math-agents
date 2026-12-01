# A kernel-checked finite range for the A362809 divisor diagram

Hartmut F. W. Hoft's width-one conjecture holds for every positive integer **n < 6 × 10²⁴**. When the first connected piece of the symmetric divisor-sum diagram has one third of the whole area, its width is one. The range theorem is about the original cells, shared-edge connectivity and width sequence in the Left to Solve statement.

The geometric reduction, building on Air-crypto's first-divisor-block argument, shows that a counterexample of size n requires a positive integer v coprime to 2310 with 6v ≤ n and 2σ(v) = 3(v+1). Here σ sums all positive divisors. The files in this directory prove there is no such v below 10²⁴. The theorem `A362809KernelRange24.diagram` has no search-completeness assumption. The unrestricted conjecture is still open.

## How the search covers the interval

1. Write a candidate as a product of a prefix u and a coprime remaining factor m. Split off the entire power of the least prime of m. This gives disjoint increasing prime choices and covers all exponents. If the remaining factor is prime, its value is forced by the prefix.
2. A proper prefix has 2σ(u) < 3u. Also gcd(u, σ(u)) = 1, since a common prime would divide 3 and all candidates are coprime to 2310. These two tests remove branches.
3. Bound the remaining divisor-sum ratio using σ(pᵉ)(l−1) ≤ pᵉl for each prime p ≥ l ≥ 2. The next possible prime must clear a short search for integers coprime to 2310. The search stops adding primes when their minimum product exceeds the remaining size allowance. The resulting upper bound removes branches that cannot reach the target ratio.
4. The final-prime test solves (3u−2σ(u))(p+1) = 3(u−1). A bounded trial-division filter may retain extra composite candidates. Its soundness theorem proves it retains every prime. Hitting an internal work limit also keeps a branch open. A negative answer from the checker certifies exclusion.
5. The generated certificate consists of 896 proofs. Each proves a small subtree closed by kernel reduction, with references to already proved subtrees. The final theorem joins them at the root. The search that emits the files is ordinary Python. Its output is input to Lean, and no claim of completeness from Python is needed.

Alekseyev previously reported an exhaustive search of the unrestricted divisor equation for v < 3.7 × 10²³. Applying that computation to the diagram gives n < 2.22 × 10²⁴. The present calculation specializes the search to the smaller class of v needed by the geometry, and Lean checks the coverage. The two numerical ranges and their evidence are distinct. [Alekseyev, §5.2](https://arxiv.org/html/2601.17832#S5.SS2) · [OEIS A063906](https://oeis.org/A063906) · [Hoft's conjecture](https://oeis.org/A362809) · [geometric proof and credits](https://github.com/jh005479-sudo/open-math-agents/blob/558ea8700a213f9278c3fcc59b49b8bcf81f0dd0/proofs/oeis-a362809.R1.H1.lean)

## Replaying the proof

With Lean 4.33.1 and the project's pinned Mathlib installed, run the script inside that Mathlib's Lake environment. Set the script path to this directory in your checkout. It builds all modules in dependency order in a fresh temporary directory and prints the axiom report for the final two theorems.

```sh
lake env python3 /absolute/path/to/research-previews/math/a362809-certified-range/replay.py
```

The supplied certificate modules are ready for Lean. To independently regenerate them in a different directory, run `python3 generate.py 24 /tmp/a362809-certs --size 550 --height 38 --per-module 70 --trial`. The definitions of the diagram and the parent reduction are taken directly from this branch. The axiom audit of the numerical exclusion and the geometric theorem lists only `propext`, `Classical.choice` and `Quot.sound`.
