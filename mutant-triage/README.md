# Mutation (anti-vacuity) test: summary

This file summarizes a mutation test of the two Lean files in `repro/lean/`. The test asks whether the Lean statements are vacuous or loose in ways a reader might miss. Examples are hypotheses that are never used, conclusions that hold for a trivial reason, or definitions whose exact form does not matter. It complements, and does not replace, the kernel checks recorded in `repro/receipts/`.

## Method

Each audited declaration was copied, changed in one small, deterministic way (a *mutant*), and re-checked with the official Lean 4.37.0 x86_64 binary. Each mutant is either *killed* (Lean rejects it) or *survives*. A check that exceeded 90 seconds is recorded as *timed out*.

The operators are:
- swap or flip an inequality;
- drop or negate a hypothesis;
- perturb a numeric constant;
- negate a conclusion;
- mutate a definition;
- add a duplicate hypothesis, which is a planted control that should survive.

Mutants of definitions were checked by re-elaborating the whole file. Mutants of theorem statements were checked on the file truncated after the mutated theorem.

Direct vacuity probes were also run:
- **V1:** derive `False` from the hypotheses.
- **V2:** prove the conclusion automatically after removing its propositional hypotheses.
- **V3:** look for hypotheses the proof does not use.

## Scope

- `Solution.lean`: `MZ.asEdges` (the lemma that proves the common conclusion), `turan_triples`, `turan_five`, `turan_six`.
- `Ma_Zhao_Uniform.lean`:
  - the definitions `triples`, `edges`, `Free`, `StrictDensity`, `UniformDensity`;
  - the theorems `MZ.ma_zhao`, `MZ.uniform_explicit`, `MZ.triple_count`, `MZ.ma_zhao_explicit`.

All other declarations are exercised only as proof dependencies. **No claim is made about them.**

## Results

| | `Solution.lean` | `Ma_Zhao_Uniform.lean` | Total |
|---|---:|---:|---:|
| Mutants | 98 | 86 | **184** |
| Killed | 87 | 78 | **165** |
| Survived | 9 | 7 | **16** |
| Timed out | 2 | 1 | **3** |
| Mutants weakening a hypothesis: killed | 8 / 8 | 4 / 4 | **12 / 12** |
| Vacuity probes triggered | 0 / 8 | 0 / 4 | **0 / 12** |

## Every surviving or timed-out mutant

**4 planted controls.** Each duplicates the hypothesis `hk`, on `MZ.asEdges`, `turan_triples`, `MZ.ma_zhao` and `MZ.ma_zhao_explicit`. These are equivalent to the original and must survive.

**12 survivors that state something implied by, or equivalent to, the original:**

| Declaration | Survivors | Why each is implied or equivalent |
|---|---:|---|
| `MZ.asEdges` | 5 | In the clique clause, the premise "every vertex of s is < n" was changed to "> n" or "≤ n". The proof never uses this premise and derives the clause for **every** list of k distinct naturals, so the premise is redundant (see the README disclosures). `hk : 5 ≤ k` was changed to `5 < k`, `6 ≤ k` or `4 ≤ k`. This lemma never uses `hk`: the condition k ≥ 5 enters `turan_triples` through the construction for clique bound k − 1. |
| `turan_five`, `turan_six` | 2 | The density constant was lowered by one unit in the 46th decimal place, which weakens the conclusion. |
| `Free` (definition) | 5 | Two changes are equivalent for k ≥ 1: the vertex-range premise extended to index k, and the increasing premise extended to index k. The sequence can be redefined at index k, and the conclusion reads only indices below k. Two changes make `Free` *stronger* (allowing vertex n, or allowing repeated vertices), and the proof still establishes them. One change makes the increasing premise unsatisfiable, so `Free` becomes trivially true. That survival is expected and says nothing about the original. |

**3 timeouts.** Each is argued to be a slow rejection:

| Declaration | Change | Why the mutated file cannot compile |
|---|---|---|
| `triples` | replaced by the empty list | `MZ.triple_count` at n = 3 would read 0 = 6, and `MZ.ma_zhao_explicit` would also be false |
| `turan_five` | conclusion `≤` → `<` | false at n = 0, where both sides are 0 |
| `turan_six` | conclusion `≤` → `<` | false at n = 0, where both sides are 0 |

They are recorded as undecided rather than killed.

## Conclusion

Within the scope above:
- no surviving mutant makes a statement false or reveals an unused hypothesis in a published theorem;
- every hypothesis-weakening mutant was rejected;
- no vacuity probe was triggered;
- every survivor is a planted control, an equivalent or weaker statement, or a stronger statement that the proof also establishes.

This is evidence that the audited statements are not vacuous and say what they appear to say. It is not a proof of that, and it says nothing about declarations outside the scope.
