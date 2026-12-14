# Choosing research directions and checking results

[Requirement levels](README.md#requirement-levels)

## 1. Choose the next question

The aim is to find out what is true. These are prompts for when they
help. You can follow a hunch without first defending a research plan.

**What would change if this worked?** Try assuming a proposed lemma and
carrying the argument all the way to the target. This can reveal that a
weaker statement suffices, that two steps require incompatible witnesses,
or that the hard part lies elsewhere. You can explore a whole chain of
conditional implications this way.

**Where might it break?** Try to refute the original claim as well as the
proposed method. Study a smallest possible failure, a tight example, or
a boundary case that defeated an earlier argument. Remove a hypothesis
and see where it first matters.

> Suppose a proof needs a common witness in two sets. Showing that each
> set is nonempty leaves open whether they intersect. Try building disjoint
> sets under the original hypotheses. A failed attempt may reveal a hidden
> constraint that forces overlap.

**What else could explain the pattern?** Work backwards from equality,
look for a quantity preserved by local changes, or ask what a dual
obstruction would look like. Compare a solved special case with the first
case where its proof fails. Sometimes a more general formulation exposes
a simpler invariant. An [independent derivation](independent-review.md#independent-discovery)
or an analogy from another field may suggest an entirely different question.

**Would we choose this route today?** Return to the original problem if
the same gap survives repeated repairs, the machinery grows faster than
the conclusions, or the next experiment just repeats a previous one at
larger scale. Has the difficulty actually decreased? Consider the best
alternative without counting time already spent. Give speculative ideas
room to develop even when their immediate payoff is unclear.

Preserve discoveries that would change another researcher's next move.
A small counterexample, the precise step that fails, or an unexpected
connection may be worth more than a long activity log. Keep the original
hypotheses attached. A method can fail while the conjecture survives.

## 2. Write a checkable argument

Exploration MAY include sketches, untested examples, and conditional
arguments. An author MUST identify unproved assumptions and gaps when
sharing or reusing them. See [when to start Lean](formal-verification.md#1-when-to-start-lean).

For certification, the human-readable proof MUST meet these conditions.

- State the precise claim, domains, quantifier order, hypotheses, boundary
  conventions, and conclusion. Identify the source or origin and any
  difference from the original question.
- Justify each inference by derivation, definition, or an applicable cited
  result. Compress checked arithmetic and substitutions when the inputs
  and operation are clear. Make witness choices, sign conditions, and
  strict inequalities explicit.
- Cover all cases, justify symmetry reductions, and check induction bases
  and boundaries. Verify that the final construction satisfies every
  requirement simultaneously.
- Prove each claimed direction. For a refutation, establish the precise
  negation. A counterexample to an existence claim must exclude every
  allowed witness for the exhibited input.

## 3. Keep verdict and progress separate

Each claim under review MUST have one current internal verdict per version.

| Verdict | Meaning |
| --- | --- |
| Open | Neither side has passed certification here. |
| Certified | The exact statement has passed. |
| Refuted | Its negation has passed. |

Describe progress separately as a conjecture, sketch, checked subcase,
computational evidence, paper proof, Lean verification, or pending review.
Identify the exact scope and remaining gap. A certified implication can
have an open premise. A changed hypothesis or conclusion gets a distinct
version so the original question remains visible.

## 4. Certification decision

For **Certified** or **Refuted**, all applicable criteria below MUST pass.
The record MUST give the claim, verdict, revision, date, and links to
the evidence. One record can cover multiple results if each is traceable.
Existing proofs, reports, and review notes can supply the evidence directly.

- [ ] **Scope.** The original question, statement under review, and its
  negation are clear. Any change of scope or representation is justified.
- [ ] **Written proof.** The argument meets section 2 with no unresolved step.
- [ ] **Dependencies.** All premises are explicit hypotheses or checked
  results under the [trust boundary](trust-boundary.md). Citations and
  dependencies are current and free of circular reasoning.
- [ ] **Lean.** The [formal checks](formal-verification.md) pass for the
  final theorem, including all required compositions.
- [ ] **Computation.** If the proof relies on an external computation,
  the [computational proof requirements](computational-evidence.md#when-a-computation-enters-a-proof)
  pass. Otherwise this criterion does not apply.
- [ ] **Review.** An [independent review](independent-review.md) supports
  the verdict. All correctness objections are resolved.

Missing or disputed required evidence leaves the claim **Open**. If both
sides appear to pass, both verdicts MUST be suspended pending investigation.

### Public claims

Internal certification and permission to claim a breakthrough are separate.
The following conditions MUST hold before making these claims.

- **Novelty.** Certify the result and perform a fresh literature search.
  Limit priority claims to the evidence. Withhold them while potentially
  overlapping results remain unchecked.
- **Resolution of a named open problem or targeted open special case.**
  Certify the exact original claim or its negation, perform a fresh search,
  and obtain [external specialist review](independent-review.md#external-specialist-review)
  of the full argument, including any transfer to the original formulation.

A fresh search MUST cover a scholarly index and a preprint archive after
the statement is fixed. It MUST include alternate formulations, citations
to the original source, close matches, and corrections. Record the date,
queries, sources, overlaps, and access gaps. A scope change or later
public release requires a fresh search.

## 5. When something changes

For changes affecting proof evidence, maintainers MUST suspend affected
verdicts and public claims, update the dependencies of both proofs, and
check direct and indirect dependents in both the old and new graphs.
Restoring a verdict MUST meet the applicable conditions below.

| Change | What to recheck |
| --- | --- |
| Mathematical statement, definition, argument, or essential certificate | Recheck the affected arguments and obtain fresh review in dependency order. |
| Code refactor or toolchain update | Repeat affected builds, audits, controls, and replays. Carry forward mathematical review only if a reviewer confirms unchanged meaning, premises, and argument. |

Verdicts within an uncertain scope MUST stay suspended until the impact
is known. Editorial changes and exploratory logs with no effect on
proof evidence need no recertification.
