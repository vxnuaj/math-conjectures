# Computational evidence

[Requirement levels](README.md#requirement-levels) · [Certification checklist](research-policy.md#4-certification-decision)

## Exploring

A quick calculation, a rough solver run, or a hand-built example can be
enough to change direction. Label tentative observations as such. A direct
mathematical argument needs no separate search program.

Before scaling up, consider what the larger run could distinguish. If a
search tests only listed paths, adding more graphs may miss the same
failure. Trying one graph where switching paths creates a new route
could expose it immediately.

Long-running searches MUST have a wall-clock budget and monitoring.
A budget stop leaves unfinished cases undecided.

## Reporting evidence

For a result cited as computational evidence, the author MUST meet the
following conditions.

- **Scope.** Identify the tested claim, input domain, permitted choices,
  failure condition, and any differences from the original problem.
- **Controls.** Before trusting a checker and after changes to its logic,
  parser, or model, test a known violation, a valid witness, and malformed
  data where applicable. Derive expected answers independently. If no
  violation is known, exercise the same detection logic on a deliberately
  altered bound and disclose the change. A failed control invalidates
  affected reports until corrected and replayed.
- **Precision.** Treat solver output as a candidate. To call a result
  exact, reconstruct the original input, independently check the hypotheses,
  and settle each comparison by exact arithmetic or rigorous bounds.
  An interval crossing the threshold is inconclusive.
- **Coverage.** Label search summaries **Computational evidence; not a proof.**
  Separate completed, skipped, invalid, and inconclusive cases. An
  infeasibility report under an objective cutoff concerns the restricted
  model. A run without violations covers only the cases actually checked.
- **Replay.** Retain inputs or deterministic generators, program revision,
  commands, versions, settings, resource limits, and expected outcomes.
  For random replay include seeds, generator details, ordering, and shuffle
  steps. Report missing inputs as gaps in coverage.

Preserve concrete counterexamples, hard cases, failed controls, and logs
needed as inputs. If reducing a witness, keep the original and check which
hypotheses survive. When search and verification share code, a replay
SHOULD use an independent checker.

## When a computation enters a proof

The written and Lean proofs MUST establish each implication they use.

| Argument | Required proof |
| --- | --- |
| Explicit witness | The input satisfies every hypothesis and has the claimed property. Refuting existence excludes every allowed choice. |
| Exhaustion | The enumeration covers the domain, restrictions and pruning preserve coverage, and the checker decides the intended property. |
| Solver certificate | The certificate is valid and the encoded conclusion implies the original claim. |
| Finite reduction | Every original instance is covered by the checked cases. |

A direct [Lean proof](formal-verification.md) of a discovered witness can
bypass the discovery program. Only a separate claim about the search itself
depends on the search record in that case.
