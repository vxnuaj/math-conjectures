/- Read a source-ordered family as paths on the original arc identities. -/
import Msverify.ExternalInputs.Planar.Embedding.Bundle
import Msverify.EstablishedBounds.SpliceEquivalence

namespace Msverify.Planar
open Finset Color Relation EstablishedBounds.Splice Wiring
variable {S V A : Type*} {s : V} {l : S → V} {o : S → ℕ} {m : S → S}
  {u v : A → V} {W : Wiring l o m s}

structure Copies (W : Wiring l o m s) (u v : A → V) where
  arc : S → Option A
  inc : ∀ e, W.rank (u e) < W.rank (v e)
  data : ∀ z e, arc z = some e → ¬ W.input z ∧ m z ≠ z ∧ l z = u e ∧ l (m z) = v e
  total : ∀ z, ¬W.input z → m z ≠ z → ∃ e, arc z = some e
  block : ∀ e, Block l o (u e) (fun z => arc z = some e)

namespace Copies
variable (C : Copies W u v)
variable {a b : S} {e : A} {j : Roots l s}

theorem read (h : W.Follows a b) (hb : m b = b) :
    ∃ path, ArcWalk u v (l a) (l b) path ∧
      ∀ e, e ∈ path ↔ ∃ z, W.Follows a z ∧ C.arc z = some e := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨[],rfl,fun e => iff_of_false (by simp) ?_⟩
    rintro ⟨z,hz,he⟩
    have hz' := W.terminal hz hb
    subst z
    exact (C.data _ _ he).2.1 hb
  | @head a x ha _ ih =>
    obtain ⟨path,hp,hm⟩ := ih
    have hn := W.other ha.1
    rw [W.invol] at hn
    obtain ⟨e,he⟩ := C.total a hn (fun h0 => hn (h0 ▸ ha.1))
    obtain ⟨_,_,hu,hv⟩ := C.data _ _ he
    refine ⟨e :: path,⟨hu.symm,?_⟩,fun f => ?_⟩
    · rwa [← hv, ← W.arrives ha]
    rw [List.mem_cons,hm]
    constructor
    · rintro (rfl|⟨z,hz,hz'⟩)
      · exact ⟨a,.refl,he⟩
      exact ⟨z,hz.head ha,hz'⟩
    rintro ⟨z,hz,hz'⟩
    rcases hz.cases_head with h1|⟨c,hc,hr⟩
    · subst z
      exact Or.inl (Option.some.inj (hz'.symm.trans he))
    have hxc := ha.2.symm.trans hc.2
    subst c
    exact Or.inr ⟨z,hr,hz'⟩

variable [Fintype S]

theorem path (j : Roots l s) :
    ∃ p : DirectedPath u v s (W.dest j),
      ∀ e, e ∈ p.arcs ↔ ∃ z, W.Follows j.val z ∧ C.arc z = some e := by
  obtain ⟨path,hp,h⟩ := C.read (W.ends j).1 (W.ends j).2
  rw [j.property] at hp
  have hn : path ≠ [] := by
    rintro rfl
    exact W.dest_ne j (Eq.symm hp)
  exact ⟨directedPathOfArcWalk u v W.rank C.inc path hn hp,h⟩

theorem label {I : Type*} {t : I → V} (hd : ∀ z, m z = z → ∃ i, t i = l z) :
    ∃ L : Roots l s → I, ∀ j, t (L j) = W.dest j := by
  choose L h using fun j => hd _ (W.ends j).2
  exact ⟨L,h⟩

theorem routes {I : Type*} {t : I → V} (L : Roots l s → I) (hL : ∀ j, t (L j) = W.dest j) :
    ∃ p : ∀ j, DirectedPath u v s (t (L j)),
      ∀ j e, e ∈ (p j).arcs ↔ ∃ z, W.Follows j.val z ∧ C.arc z = some e := by
  suffices h : ∀ j, ∃ p : DirectedPath u v s (t (L j)),
      ∀ e, e ∈ p.arcs ↔ ∃ z, W.Follows j.val z ∧ C.arc z = some e by
    choose p hp using h
    exact ⟨p,hp⟩
  intro j
  rw [hL j]
  exact C.path j

variable {I : Type*} {t : I → V} {L : Roots l s → I}

theorem labels [DecidableEq I] [DecidableEq V] [DecidableEq S]
    (ht : Function.Injective t) (hL : ∀ j, t (L j) = W.dest j) (i) :
    (univ.filter fun z => l z = t i ∧ m z = z).card =
      (univ.filter fun j => L j = i).card := by
  apply card_bij (fun z _ => W.owner z)
  · intro z hz
    obtain ⟨_,he,hm⟩ := mem_filter.mp hz
    have hr := W.tracked (W.stopRight z hm)
    have hu := W.finish_unique hr (W.ends _).1 hm (W.ends _).2
    exact mem_filter.mpr ⟨mem_univ _,ht ((hL _).trans ((congrArg l hu).symm.trans he))⟩
  · intro z hz y hy he
    have hz' := (mem_filter.mp hz).2.2
    have hy' := (mem_filter.mp hy).2.2
    have h := W.tracked (W.stopRight z hz')
    rw [he] at h
    exact W.finish_unique h (W.tracked (W.stopRight y hy')) hz' hy'
  · intro j hj
    have he := (mem_filter.mp hj).2
    obtain ⟨hr,hm⟩ := W.ends j
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,(hL j).symm.trans (congrArg t he),hm⟩,W.owned hr⟩

def Occurs (e : A) (j : Roots l s) := ∃ z, W.Follows j.val z ∧ C.arc z = some e

omit [Fintype S] in
theorem occurs_iff : C.Occurs e j ↔ W.Visit (u e) j ∧ C.arc (W.dep (u e) j) = some e := by
  constructor
  · rintro ⟨z,hz,he⟩
    have hu := (C.data _ _ he).2.2.1
    exact ⟨⟨z,hz,hu⟩,by rw [W.at_dep hz hu,he]⟩
  rintro ⟨hv,ha⟩
  exact ⟨_,(W.depart hv).1,ha⟩

theorem counts [DecidableEq A] (e) (U : Finset (Roots l s))
    (hu : ∀ j, j ∈ U ↔ C.Occurs e j) :
    (univ.filter fun z => C.arc z = some e).card = U.card := by
  apply card_bij (fun z _ => W.owner z)
  · intro z hz
    have h := (mem_filter.mp hz).2
    exact (hu _).mpr ⟨z,W.tracked (C.data z e h).1,h⟩
  · intro z hz y hy he
    obtain ⟨hn,_,hl,_⟩ := C.data z e (mem_filter.mp hz).2
    obtain ⟨hn',_,hl',_⟩ := C.data y e (mem_filter.mp hy).2
    have hr := W.tracked hn
    rw [he] at hr
    exact W.unique_at hr (W.tracked hn') (hl.trans hl'.symm)
  · intro j hj
    obtain ⟨z,hz,he⟩ := (hu _).mp hj
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,he⟩,W.owned hz⟩

theorem group [LinearOrder (Roots l s)] (mono : StrictMono fun j : Roots l s => o j.val)
    (e) (U : Finset (Roots l s)) (hu : ∀ j, j ∈ U ↔ C.Occurs e j) :
    ArcBlock (W.bundle mono) (u e) (v e) U := by
  constructor
  · intro j hj
    obtain ⟨hv,ha⟩ := C.occurs_iff.mp ((hu j).mp hj)
    obtain ⟨_,hn,_,he⟩ := C.data _ _ ha
    refine ⟨hv,fun h => hn ?_,he⟩
    rw [h,W.last_dep]
    exact (W.ends j).2
  · have eq (z) : (∃ j ∈ U, (W.bundle mono).out (u e) j = z) ↔ C.arc z = some e := by
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact (C.occurs_iff.mp ((hu _).mp hj)).2
      intro h
      obtain ⟨hn,_,hl,_⟩ := C.data _ _ h
      have hr := W.tracked hn
      exact ⟨_,(hu _).mpr ⟨z,hr,h⟩,W.at_dep hr hl⟩
    simp_rw [eq]
    exact C.block e


end Copies
end Msverify.Planar

