import Compression.Upper

/-! Functions of a sampled line. The input has precisely one bit per
    member of the sample support. The original full-line formulation
    descends uniquely to these bits, including on an empty support. -/

noncomputable section
open Finset Function
namespace Ferrers.Stab.Interpolation
variable {I : Type} {V : I → Type} (i : I) (U : Finset (V i))

def inflate (f : V i → (U → Prop) → Prop) : V i → (V i → Prop) → Prop :=
  fun a v => f a (fun b => v b.val)

def zeros (u : U → Prop) (b : V i) : Prop := ∃ h : b ∈ U, u ⟨b,h⟩

theorem zeros_on (u : U → Prop) (b : V i) (h : b ∈ U) :
    zeros i U u b ↔ u ⟨b,h⟩ := by simp [zeros,h]

theorem zeros_mono : Monotone (zeros i U) := by
  intro x y h b
  rintro ⟨hb,hx⟩
  exact ⟨hb,h _ hx⟩

theorem inflate_uses {f : V i → (U → Prop) → Prop} (hf : ∀ a, Monotone (f a)) :
    Compression.uses i U (inflate i U f) := by
  constructor
  · exact fun a _ _ h => hf a (fun b => h b.val)
  · intro a x y he
    have h : (fun b : U => x b.val) = fun b : U => y b.val :=
      funext fun b => propext (he b.val b.property)
    simp only [inflate,h]

theorem uses_iff (F : V i → (V i → Prop) → Prop) :
    Compression.uses i U F ↔
      ∃! f : V i → (U → Prop) → Prop, (∀ a, Monotone (f a)) ∧ F = inflate i U f := by
  constructor
  · rintro ⟨mono,hs⟩
    refine ⟨fun a => F a ∘ zeros i U,⟨fun a => (mono a).comp (zeros_mono i U),?_⟩,?_⟩
    · funext a v
      apply propext
      apply hs
      exact fun b hb => (zeros_on i U (fun c => v c.val) b hb).symm
    · rintro f ⟨_,rfl⟩
      funext a u
      have h : (fun b : U => zeros i U u b.val) = u :=
        funext fun b => propext (zeros_on i U u _ b.property)
      simp only [inflate,Function.comp_apply,h]
  · rintro ⟨f,⟨hf,rfl⟩,_⟩
    exact inflate_uses i U hf

variable [DecidableEq I]

/-- At axis `i` membership is exactly membership in `U`. Elsewhere every
    original label belongs to the smaller alphabet. -/
def permitted : ∀ j, V j → Prop := update (fun _ _ => True) i (fun a => a ∈ U)

abbrev Sample (j : I) := {a : V j // permitted i U j a}

theorem permitted_on (a : V i) : permitted i U i a ↔ a ∈ U := by
  simp [permitted]

theorem permitted_off {j : I} (hj : j ≠ i) (a : V j) : permitted i U j a := by
  simp [permitted,hj]

def sampledPoint (x : Point V) (b : U) : Point (Sample i U) :=
  fun j => ⟨update x i b.val j, by
    by_cases hj : j = i
    · subst j
      rw [update_self,permitted_on]
      exact b.property
    · exact permitted_off i U hj _⟩

def restrict (P : Rel V) : Rel (Sample i U) := pull (fun _ => Subtype.val) P

/-- Monotone functions are applied to a line of the restricted array. -/
def reconstruct (f : V i → (U → Prop) → Prop) (Q : Rel (Sample i U)) : Rel V :=
  fun x => f (x i) (fun b => Q (sampledPoint i U x b))

theorem reconstruct_restrict (f : V i → (U → Prop) → Prop) (P : Rel V) :
    reconstruct i U f (restrict i U P) = extend i (inflate i U f) P := rfl

theorem retract_exists (hu : U.Nonempty) :
    ∃ g : ∀ j, V j → Sample i U j, ∀ j (a : Sample i U j), g j a.val = a := by
  classical
  obtain ⟨b,hb⟩ := hu
  have alt (j : I) (a : V j) (hn : ¬permitted i U j a) : Nonempty (Sample i U j) := by
    by_cases hj : j = i
    · subst j
      exact ⟨⟨b,(permitted_on i U b).mpr hb⟩⟩
    · exact (hn (permitted_off i U hj a)).elim
  refine ⟨fun j a => if h : permitted i U j a then ⟨a,h⟩ else Classical.choice (alt j a h), ?_⟩
  intro j a
  simp only [dif_pos a.property]

theorem reconstruct_empty (hu : U = ∅) (f : V i → (U → Prop) → Prop)
    (Q : Rel (Sample i U)) :
    reconstruct i U f Q = fun x => f (x i) (fun _ => False) := by
  funext x
  unfold reconstruct
  exact congrArg (f (x i)) (funext fun b => False.elim (notMem_empty b.val (hu ▸ b.property)))

variable [Fintype I]

theorem restrict_ample {P : Rel V} (h : Ample univ P) : Ample univ (restrict i U P) :=
  ample_reindex (fun _ => Subtype.val) h

/-- Lemma 8.2. The hypothesis concerns only the sampled product. -/
theorem reconstruct_ample (hu : U.Nonempty) (f : V i → (U → Prop) → Prop)
    (hf : ∀ a, Monotone (f a)) (Q : Rel (Sample i U)) (hQ : Ample univ Q) :
    Ample univ (reconstruct i U f Q) := by
  obtain ⟨g,hg⟩ := retract_exists i U hu
  have he : restrict i U (pull g Q) = Q := by
    funext x
    change Q (fun j => g j (x j).val) = _
    rw [show (fun j => g j (x j).val) = x from funext fun j => hg j (x j)]
  rw [← he, reconstruct_restrict]
  exact extend_ample i _ (inflate_uses i U hf).1 (ample_reindex g hQ)

end Ferrers.Stab.Interpolation
