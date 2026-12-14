# What a verified result may rely on

[Requirement levels](README.md#requirement-levels) · [Certification checklist](research-policy.md#4-certification-decision)

## Foundational assumptions

We trust Lean's kernel and type theory. Kernel checking MUST remain enabled.
The full transitive axiom set of each certified result MUST be a subset
of the following three principles, as described in the
[Lean reference](https://lean-lang.org/doc/reference/latest/Axioms/).

| Declaration | Principle |
| --- | --- |
| `propext` | Propositional extensionality |
| `Classical.choice` | Classical choice |
| `Quot.sound` | Soundness of quotient identification |

Certified proofs MUST NOT use `sorry`, `admit`, `sorryAx`, custom axioms,
`native_decide`, or other axioms introduced by native evaluation. Programs
can generate proof terms for the kernel to check within this boundary.

## Outside mathematics

In exploration you can ask what would follow from a borrowed idea or an
unverified theorem. Credit the source and keep the assumption explicit.

For certification, each mathematical dependency MUST meet the corresponding
condition below. A statement described as standard still counts if the
argument relies on it.

| Source | Evidence |
| --- | --- |
| Local result | Link the current certified conclusion and match its hypotheses. A refutation supplies the negation only. |
| Existing Lean library proof | Pin the revision, inspect the declaration and relevant definitions, match the hypotheses, and include its transitive axioms in the final audit. |
| Needed theorem without a suitable Lean proof | Begin [formalization](formal-verification.md#1-when-to-start-lean) immediately. Give a written proof and apply these rules recursively to its premises. |
| Context or comparison only | Check the primary source and cite the exact claim. Reclassify it if a proof later uses it. |

Manual inspection can stop at a checked library declaration once its
meaning and applicability are clear. There is no need to rewrite Mathlib's
internal proofs or cite each tactic-generated step. A proof of a
specialization suffices if its scope covers every use. Only that
specialization can be credited as verified here.

A theorem `P → Q` can use no axioms while leaving `P` entirely open.
Certification of `Q` MUST include a checked proof of `P` under the intended
hypotheses and the composed theorem. Check for assumptions hidden inside
structure fields, supplied witnesses, and implicit parameters.

## Citations

Each use MUST identify the result and explain why it applies. The record
MUST include the relevant source details, directly or by reference.

- **Publication.** Authors, title, version, theorem or page, stable link
  or identifier, and relevant corrections.
- **Formal library.** Package, revision, module, and fully qualified
  declaration. Credit published formulations and proof ideas as well.
- **Local result.** Statement, written proof, Lean declaration, and
  verdict for the version used.

If a primary source is unavailable, identify what was actually inspected.
An independent proof can proceed on its own terms. The project MUST NOT
claim to have checked the source's wording, scope, or priority.
