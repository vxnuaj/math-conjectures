# Independent review

[Requirement levels](README.md#requirement-levels) · [Certification checklist](research-policy.md#4-certification-decision)

## Independent discovery

Where parallel work is authorized, give researchers the same original
question and room to pursue different ideas. One might seek a proof,
another a counterexample, and another a connection to a different field.
A fresh derivation can help before sharing previous attempts.

When comparing findings, look for the assumption on which the approaches
diverge. A single example that distinguishes them can be more useful
than another round of agreement. A researcher who helped develop a result
is an author for review purposes.

## Internal review

Certification MUST include an assessment by someone who did not construct
the argument, formalization, or certificate under review. A reviewer who
writes a repair becomes an author of that repair. Another eligible reviewer
MUST check it.

A human or a fresh-context AI agent MAY review internally. A run of the
same model qualifies only if it starts without the author's conversation,
reasoning, or verdict. An AI reviewer MUST reconstruct the intended target
and potential failure cases from the original question and exact claim
before seeing the submitted evidence.

The review MUST cover the following questions. Reviewers can divide the
work if someone checks the final composition.

- **Is this the intended theorem?** Compare the source, written proof,
  and Lean type. Check quantifier order, domain restrictions, implicit
  assumptions, and whether one witness satisfies all requirements.
- **What could break the proof?** Try to refute the conclusion and
  independently derive the most vulnerable step. Inspect boundary cases.
  When authors and reviewers share a model, method, or verification code,
  challenge the shared premise by a different argument or test.
- **Are the premises available?** Trace the [dependencies](trust-boundary.md)
  for circularity, stale verdicts, and undisclosed conditions.
- **Can the evidence be reproduced?** Repeat the [Lean checks](formal-verification.md)
  from a clean checkout and replay any [computational evidence](computational-evidence.md)
  used in the proof.

One review note can cover multiple results. It MUST identify the scope,
revision, date, reviewer roles, any AI model and initial brief, checks
performed, strongest challenge, and decision with reasons. Each correctness
objection MUST have a checkable resolution addressing the affected step
before certification. A later objection reopens affected verdicts under the
[change rules](research-policy.md#5-when-something-changes).

## External specialist review

For a [public resolution claim](research-policy.md#public-claims), a
qualified human outside the project who did not contribute to the proof
MUST explicitly support the exact conclusion after assessing the full
mathematical argument. The record MUST include their expertise, the
revision, scope, date, written assessment, and disposition of objections.
A partial review covers only the part examined. A request, silence, or
AI agreement cannot discharge this requirement.
