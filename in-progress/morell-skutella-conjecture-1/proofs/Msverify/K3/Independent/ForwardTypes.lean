import Msverify.Shared.SSUF

namespace Msverify.K3.Forward

variable {Ω : Type*} [DecidableEq Ω]

/-- A path history can change its reference path on an event it uses. -/
def Exchange (E : Finset Ω) (i i' : Ω) : Prop := i = i' ∨ i ∈ E ∧ i' ∈ E

noncomputable def load (D b : ℝ) (E : Finset Ω) (i j k : Ω) : ℝ :=
  (if i ∈ E then D else 0) + (if j ∈ E then D else 0) + (if k ∈ E then b else 0)

end Msverify.K3.Forward
