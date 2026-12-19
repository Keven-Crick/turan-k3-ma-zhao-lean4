# A pure-core Lean 4 verification of Ma and Zhao's disproof of Turán's conjecture for complete 3-uniform hypergraphs, with explicit finite-n constants

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25386074.svg)](https://doi.org/10.5281/zenodo.25386074) · **Zenodo (PDF + archive):** [10.5281/zenodo.25386074](https://zenodo.org/records/25386074) (Concept DOI: [10.5281/zenodo.25386073](https://doi.org/10.5281/zenodo.25386073)) · **Writeup:** [kevencrick.com/p/turan-k3-ma-zhao-lean4/](https://kevencrick.com/p/turan-k3-ma-zhao-lean4/)

**Author:** Keven Crick (ORCID: 0009-0005-1705-5205)
**Version:** 1.0.0 (December 18, 2026) · **Manuscript:** `latex/main.pdf`
**License:** CC BY 4.0

## The result being verified

Turán conjectured that π(K_k^3) = 1 − 4/(k−1)² for every k ≥ 4, where K_k^3 is the complete 3-uniform hypergraph on k vertices and π is the Turán density [2]. Jie Ma and Ziyuan Zhao [1] disproved this for every k ≥ 5 by proving

  π(K_k^3) > 1 − 4/(k−1)²  for every k ≥ 5.

**The disproof, and the 13-class red/blue pair colouring it is built on, are due to Ma and Zhao [1].** This record contributes two things:
- an independent, machine-checked verification of their theorem in pure-core Lean 4 (only `Init`, no Mathlib);
- explicit rational constants that hold for every number of vertices n.

## What is proved in Lean

Two files of Lean 4.37.0, each importing only `Init`:

- **`repro/lean/Solution.lean`** (772 lines: a 764-line development, then a blank line and seven `#print axioms` commands for the audited declarations). For every k ≥ 5 and **every** n ≥ 0, `turan_triples` gives a Boolean function E on triples of natural numbers with the following properties:
  1. **Symmetric:** E is invariant under permuting its three arguments.
  2. **Supported on [n]:** E i j z = true only for distinct i, j, z < n.
  3. **K_k^3-free:** every list of k distinct vertices below n contains three vertices with E false.
  4. **Dense:** counting ordered triples of distinct vertices (each unordered edge counted six times), with N = n(n−1)(n−2) = 6·C(n,3),

     10¹⁸(k−1)²·N ≤ 10¹⁸(k−1)²·e + (4·10¹⁸ − 6)·N.

  In ordinary terms, this hypergraph on n vertices is K_k^3-free and has at least

  (1 − (4 − 6·10⁻¹⁸)/(k−1)²)·C(n,3)

  edges. The statement of `turan_triples` uses only `Nat`, `Bool` and `List`, and none of the file's own definitions. It can be read without trusting any auxiliary definition.

  Sharper forms for two small cases:
  - `turan_five` (k = 5): density ≥ 3/4 + 5.7314913076109582044759940151·10⁻¹⁸.
  - `turan_six` (k = 6): density ≥ 21/25 + 57314913076109582044759940151/(1.5625·10⁴⁷) ≈ 21/25 + 3.668·10⁻¹⁹.

- **`repro/lean/Ma_Zhao_Uniform.lean`** (1,486 lines). It formalizes Ma and Zhao's construction at a concrete parameter choice made in this formalization (ε = 10⁻⁸); Ma and Zhao's argument does not fix ε. Its statement definitions are:
  - `triples n`: every increasing triple i < j < l < n, each listed once;
  - `edges`: the number of such triples marked as edges;
  - `Free n k g`: every increasing list of k vertices below n contains a non-edge;
  - `StrictDensity k`: there is a single rational a/b > 1 − 4/(k−1)² such that, for every n, some `Free` graph has at least (a/b)·C(n,3) edges.

  Its theorems are:
  - `MZ.ma_zhao`: `StrictDensity k` for every k ≥ 5. This is the finite form of Ma and Zhao's Theorem 1.1.
  - `MZ.ma_zhao_explicit`: density ≥ 1 − (4 − 1/(8·10²¹))/(k−1)² for every k ≥ 5 and every n.

**Axioms.** Every audited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The finite clique checks `MZ.test5` and `MZ.test6`, which are proved by kernel evaluation (`decide +kernel`, not `native_decide`), depend on no axioms. Neither file contains `sorry`, `axiom` or `native_decide`.

### The step from these theorems to the Turán density (not formalized)

The Lean theorems are statements about every finite n. The Turán density is a limit, which pure-core Lean cannot express without real numbers, so the last step is the following textbook argument.

The ratio ex(n, F)/C(n,3) is non-increasing in n, so π(F) = lim ex(n, F)/C(n,3) exists. If every n has a K_k^3-free 3-graph with at least c_k·C(n,3) edges, then ex(n, K_k^3) ≥ c_k·C(n,3) for every n, and so π(K_k^3) ≥ c_k. Each c_k above is a fixed rational chosen before n and exceeds 1 − 4/(k−1)², so π(K_k^3) > 1 − 4/(k−1)². This step is **not** part of the Lean development.

### How the proof works (summary)

- Both files use Ma and Zhao's thirteen vertex classes and their four blocks of freely coloured pairs. Clique-freeness of the k = 5 construction and independence-freeness of the k = 6 construction ([1], §§2–3) are proved by a finite exhaustive check, evaluated in the Lean kernel, over sorted class patterns and all colourings of the free pairs.
- The edge density is obtained by exact integer averaging over class and colour assignments, followed by a derandomization that turns the average into one explicit hypergraph for every n.
- `Solution.lean` re-optimizes the class weights and free-pair probabilities inside Ma and Zhao's colouring. This is allowed, because their clique-freeness lemma holds for every choice of class sizes and free-pair colours. The result is a larger excess over the conjectured density than the one obtained at their stated parameters.
- For k ≥ 7, both files combine smaller constructions by a weighted join. If two models have normalized gains Δ_r, Δ_s (where density = 1 − (4 − Δ)/(clique bound)²), joining them with masses r/(r+s) and s/(r+s) gives Δ_{r+s} = (rΔ_r + sΔ_s)/(r+s). This makes the gain uniform in k. `Ma_Zhao_Uniform.lean` also contains the qualitative argument that adds one independent part (k → k+2), close to [1], §4.

### Disclosures about the formal statements

These observations come from the mutation test summarized in `mutant-triage/README.md`. None of them weakens the theorems.
1. **The "< n" premise in the clique clause of `turan_triples` is redundant.** The proof derives the clique bound for **every** list of k distinct natural numbers, so the clause holds without the premise. Combined with property 2 (E is supported on [n]), the two readings say the same thing.
2. **`Free` is equivalent to "every k-set of [n] contains a non-edge".** Variants of `Free` that allow vertex n or repeated vertices are *stronger* statements, and the proof establishes them as well.
3. **3 mutations timed out at 90 s and are recorded as undecided.** Each is argued to be a slow rejection, because the mutated statement is false:
   - `triples` replaced by the empty list: `MZ.triple_count` would read 0 = 6 at n = 3, and `MZ.ma_zhao_explicit` would also fail.
   - `turan_five`: the density inequality `≤` changed to `<`, which is false at n = 0, where both sides are 0.
   - `turan_six`: the same change, false at n = 0 for the same reason.

## Verification

- `repro/receipts/` holds records of official Lean 4.37.0 checks of both files on **x86_64** and **aarch64**.
  - Each check used `-j 1 -M 8192`.
  - Exit code 0, zero errors, zero warnings.
  - The two architectures report identical axiom tables.
- `transcripts/` holds the corresponding `#print axioms` lines.
- `repro/verify_all.py` is a standard-library verifier. It never reports a result for a check it did not run.

  ```
  python3 -IB repro/verify_all.py                      # static checks + recorded dual-ISA results
  python3 -IB repro/verify_all.py --lean /path/to/lean # also a live Lean 4.37.0 compile of both files
  ```

  Its built-in negative controls must all be rejected before it gives a verdict.
- `mutant-triage/README.md` summarizes a specification-mutation (anti-vacuity) test of the statement-bearing declarations. Every survivor is classified there.

The official Lean 4.37.0 binaries have SHA-256 `d42bdbe506509e88ecadfef183c0df6f55ddb4dd0c7a9933cb224000c0688490` (x86_64) and `0575085986a3f5e80231fe297f710449847b31248919325df4af334b8cd33735` (aarch64).

## Scope and priority

- No exact value of π(K_k^3) is claimed, and the case k = 4 (π(K_4^3) = 5/9) is not addressed.
- The constants above are explicit lower bounds that hold for all n. They are not claimed to be optimal.
- Searches of arXiv, Zenodo, GitHub, mathlib and formal-conjectures on 18 December 2026 found no other formalization of [1]. This is reported as a search result, not as a priority claim.

## References

[1] J. Ma and Z. Zhao, *Turán's conjecture for complete $3$-uniform hypergraphs is false*, arXiv:2612.29241 (2026).
[2] A. Sidorenko, *What we know and what we do not know about Turán numbers*, Graphs Combin. 11 (1995) 179–199, doi:10.1007/BF01929486.
