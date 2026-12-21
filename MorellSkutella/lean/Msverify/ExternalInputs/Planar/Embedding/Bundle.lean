/- Source order, stops and local noncrossing on the resulting partition. -/
import Msverify.ExternalInputs.Planar.Embedding.Threads
import Mathlib.Order.Basic
namespace Msverify.Planar
open Finset Color Relation
variable {S V : Type*} {s : V} {l : S → V} {o : S → ℕ} {m : S → S}
namespace Wiring
variable (W : Wiring l o m s)
variable {a b c : S} {w : V}

variable [Fintype S] {j : Roots l s}

noncomputable def last (j : Roots l s) := (W.finish j.property).choose
noncomputable def dest (j : Roots l s) := l (W.last j)

theorem ends (j : Roots l s) : W.Follows j.val (W.last j) ∧ m (W.last j) = W.last j :=
  (W.finish j.property).choose_spec

theorem dest_ne (j : Roots l s) : W.dest j ≠ s := W.final _ (W.ends j).2

theorem to_end (h : W.Follows j.val a) : W.Follows a (W.last j) := by
  rcases W.comparable h (W.ends j).1 with hr|hr
  · exact hr
  exact (W.terminal hr (W.ends j).2) ▸ (ReflTransGen.refl : W.Follows (W.last j) (W.last j))

theorem last_dep (j : Roots l s) : W.dep (W.dest j) j = W.last j :=
  W.at_dep (W.ends j).1 rfl

theorem dep_stop (h : W.Visit w j) (e : m (W.dep w j) = W.dep w j) : w = W.dest j := by
  rw [← (W.depart h).2, W.finish_unique (W.depart h).1 (W.ends j).1 e (W.ends j).2]
  rfl

theorem stops_eq (v : V) (x : S) :
    (∃ j, W.dest j = v ∧ W.dep v j = x) ↔ l x = v ∧ m x = x := by
  constructor
  · rintro ⟨j,rfl,h⟩
    rw [W.last_dep] at h
    subst x
    exact ⟨rfl,(W.ends j).2⟩
  rintro ⟨rfl,h⟩
  have he := W.tracked (W.stopRight x h)
  have hv : W.Visit (l x) (W.owner x) := ⟨x,he,rfl⟩
  have hd := W.at_dep he rfl
  exact ⟨_,(W.dep_stop hv (by rw [hd,h])).symm,hd⟩

theorem dep_next (h : W.Visit w j) (hne : w ≠ W.dest j) :
    let z := l (m (W.dep w j))
    W.rank w < W.rank z ∧ W.Visit z j ∧ z ≠ s ∧ m (W.dep w j) = W.arr z j := by
  let x := W.dep w j
  let z := l (m x)
  obtain ⟨hr,he⟩ := W.depart h
  have hi : W.input (m x) :=
    (W.opposite x (fun e => hne (W.dep_stop h e))).mpr (W.walk_out j.property hr)
  have hn := W.away _ hi
  have hw : W.Follows j.val (W.pair (m x)) := hr.tail ⟨hi,rfl⟩
  have hv : W.Visit z j := ⟨_,hw,W.same _ hi⟩
  have hh := W.advances (show W.Hop x (W.pair (m x)) from ⟨hi,rfl⟩)
  rw [W.same _ hi,show l x = w from he] at hh
  exact ⟨hh,hv,hn,W.inject _ _ hi (W.arrival hv hn).1
    ((W.at_dep hw (W.same _ hi)).symm.trans (W.arrival hv hn).2.symm)⟩

theorem dep_prev (h : W.Visit w j) (hn : w ≠ s) :
    ∃ v, W.Visit v j ∧ v ≠ W.dest j ∧ m (W.dep v j) = W.arr w j := by
  obtain ⟨hr,he⟩ := W.depart h
  rcases hr.cases_tail with h1|⟨b,hb,hh⟩
  · exact (hn (he.symm.trans ((congrArg l h1).trans j.property))).elim
  have hd := W.at_dep hb rfl
  refine ⟨l b,⟨b,hb,rfl⟩,fun eq => ?_,?_⟩
  · rw [eq,W.last_dep] at hd
    have hm := (W.ends j).2
    rw [hd] at hm
    exact W.stopRight b hm (hm ▸ hh.1)
  rw [hd]
  exact W.inject _ _ hh.1 (W.arrival h hn).1 (hh.2.trans (W.arrival h hn).2.symm)

omit [Fintype S] in
theorem cover (z : S) : W.Visit (l z) (W.owner z) ∧
    (z = W.dep (l z) (W.owner z) ∨ (l z ≠ s ∧ z = W.arr (l z) (W.owner z))) := by
  by_cases h : W.input z
  · have he := ((W.owner_spec z).choose_spec.resolve_left fun he =>
      W.walk_out (W.owner z).property he h).2
    have hv : W.Visit (l z) (W.owner z) := ⟨_,he,W.same _ h⟩
    obtain ⟨hi,hp⟩ := W.arrival hv (W.away _ h)
    exact ⟨hv,Or.inr ⟨W.away _ h,W.inject _ _ h hi ((W.at_dep he (W.same _ h)).symm.trans hp.symm)⟩⟩
  exact ⟨⟨_,W.tracked h,rfl⟩,Or.inl (W.at_dep (W.tracked h) rfl).symm⟩

omit [Fintype S] in
theorem start_dep (j : Roots l s) : W.dep s j = j.val := W.at_dep .refl j.property

noncomputable def bundle [LinearOrder (Roots l s)]
    (mono : StrictMono fun j : Roots l s => o j.val) : Paths l o m s W.dest where
  rank := W.rank
  tag := W.owner
  vis := W.Visit
  inn := W.arr
  out := W.dep
  distinct := W.distinct
  invol := W.invol
  src j := ⟨_,.refl,j.property⟩
  dst j := ⟨_,(W.ends j).1,rfl⟩
  ne := W.dest_ne
  outLoc {w j} h := (W.depart h).2
  outTag {w j} h := W.owned (W.depart h).1
  inLoc {w j} h hn := (W.arrived h hn).1
  inTag {w j} h hn := (W.arrived h hn).2
  different {w j} h hn he := W.walk_out j.property (W.depart h).1 (he ▸ (W.arrival h hn).1)
  cover := W.cover
  stop j := by rw [W.last_dep]; exact (W.ends j).2
  next := fun {_ _} h hn => W.dep_next h hn
  prev := fun {_ _} h hn => W.dep_prev h hn
  mono := by simpa only [W.start_dep] using mono
  noncross {v i j} hn hi hj _ := by
    obtain ⟨hi1,hi2⟩ := W.arrival hi hn
    obtain ⟨hj1,hj2⟩ := W.arrival hj hn
    rw [← hi2,← hj2]
    exact W.localOrder _ _ hi1 hj1 ((W.arrived hi hn).1.trans (W.arrived hj hn).1.symm)
  stops v := by simp_rw [W.stops_eq]; exact W.stops v

noncomputable abbrev rootOrder : LinearOrder (Roots l s) :=
  LinearOrder.lift' (fun j => o j.val) (fun i j he =>
    Subtype.ext (W.distinct (i.property.trans j.property.symm) he))


end Wiring
end Msverify.Planar

