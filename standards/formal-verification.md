# Verifying a proof in Lean

[Requirement levels](README.md#requirement-levels) · [Certification checklist](research-policy.md#4-certification-decision)

## 1. When to start Lean

During exploration you MAY test assumptions, develop a conditional proof
strategy, or use Lean whenever it helps. No formal record of discarded
ideas is needed.

Once a result is selected for certification, brought in for migration
review, or needed as an established premise, the author MUST begin its
Lean formalization immediately. State the proposition, starting with any
missing definitions, and develop the written proof alongside it. If a
prerequisite is missing, record the precise gap. Conditional work can
continue with that assumption explicit.

An open question MAY be a `def` returning `Prop`. It MUST NOT be an axiom.
A declaration proving an implication establishes only that implication
until its premises have been discharged.

## 2. What Lean verification requires

For **Lean-verified**, the verifier MUST establish and retain evidence
for each item below. One reproducible report can cover many declarations.

- **Statement.** Compare the original question, the written theorem, and
  the fully elaborated Lean type. Inspect quantifiers, witness order,
  definitions, implicit arguments, type classes, and structure fields.
  Check for vacuous hypotheses and prove any necessary conversions.
- **Build.** Reproduce the proof from a clean checkout. Record revision,
  working directory, commands, pinned toolchain, Lake configuration,
  manifest, and resolved dependency versions. Include generated inputs
  or their generators. Confirm coverage of every claimed module and
  resolve any mismatch or warning affecting validity.
- **Declarations.** Import the actual proof modules in the audit.
  Record the fully qualified names, types, and transitive axiom sets for
  each claimed result and the final composition. Compare the output with
  the [trust boundary](trust-boundary.md). A successful build alone cannot
  detect an extra hypothesis or reject an axiom printed in a report.
- **Integrity.** If imported code or the build could bypass checking or
  alter the inspected statement, suspend verification until independent
  replay and comparison with a separately specified statement succeed.

## Examples

A project with a default [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
target and a separate audit file might use

```sh
lake env lean --version
lake build
lake env lean Audit.lean
```

The following example illustrates the two declaration checks. A Boolean
value is either false or true. In each case one required equality fails.

```lean
theorem noCommonBit : ¬ ∃ b : Bool, b = false ∧ b = true := by
  decide

#check noCommonBit
#print axioms noCommonBit
```

For a project audit, run these checks on the imported declarations
themselves. See the [Lean validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
for replay options and the [change rules](research-policy.md#5-when-something-changes)
for revalidation.
