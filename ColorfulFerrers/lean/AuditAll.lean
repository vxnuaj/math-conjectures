import Ferrers
import Extension
import Repair
import Compression
import Pivot
import Signed
import Enumeration
import Bipartite
import Completion
import Lean

/-! Inspect imported kernel declarations, including generated proof terms.
The audit does not add any declaration to the proof libraries. -/
open Lean Elab.Command
set_option pp.fullNames true
set_option maxHeartbeats 0 in
run_cmd do
  let head := (← getEnv).header
  let roots := #[`Ferrers,`Extension,`Repair,`Compression,`Pivot,`Signed,`Enumeration,`Bipartite,`Completion]
  for m in head.moduleNames, data in head.moduleData do
    if roots.contains m.getRoot then
      IO.println s!"module {m}"
      for c in data.constants do
        if c.isUnsafe || c.isAxiom then throwError "Unsafe declaration or axiom {c.name}"
        let axioms ← liftCoreM (collectAxioms c.name)
        for a in axioms do
          if !#[`propext,`Classical.choice,`Quot.sound].contains a then
            throwError "Unexpected axiom {a} in {c.name}"
        let tag := if c.isTheorem then "theorem" else "constant"
        let internal := c.name.isInternal || c.name.isImplementationDetail
        let status := if internal then "internal" else "public"
        let deps := String.intercalate "," (axioms.toList.map toString |>.mergeSort)
        IO.println s!"{tag} {m} {c.name} {status} [{deps}]"
        if c.isTheorem && !internal then
          let ty ← liftTermElabM <| Meta.ppExpr c.type
          IO.println (toString ty).trimAscii.toString
