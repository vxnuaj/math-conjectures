/- Turn local count equalities into the full set of pairing obligations. -/
import Msverify.ExternalInputs.Planar.Embedding.Threads
namespace Msverify.Planar
open Finset Color Relation
variable {S V : Type*} {s : V} {l : S → V} {o : S → ℕ} {m : S → S}

variable [DecidableEq V] [Fintype S]

def Incoming (l : S → V) (I : S → Prop) [DecidablePred I] (w : V) :=
  univ.filter fun z => l z = w ∧ I z

def Departing (l : S → V) (I : S → Prop) [DecidablePred I] (w : V) :=
  univ.filter fun z => l z = w ∧ ¬ I z

structure Layout (l : S → V) (o : S → ℕ) (m : S → S) (s : V) (r : V → ℕ)
    (I : S → Prop) [DecidablePred I] : Prop where
  distinct : ∀ ⦃x y⦄, l x = l y → o x = o y → x = y
  invol : Function.Involutive m
  away : ∀ z, I z → l z ≠ s
  final : ∀ z, m z = z → l z ≠ s
  stopRight : ∀ z, m z = z → ¬I z
  opposite : ∀ z, m z ≠ z → (I (m z) ↔ ¬ I z)
  inc : ∀ z, ¬I z → m z ≠ z → r (l z) < r (l (m z))
  stops : ∀ v, Block l o v (fun z => l z = v ∧ m z = z)
  bal : ∀ v, v ≠ s → (Incoming l I v).card = (Departing l I v).card

theorem Layout.wire {r : V → ℕ} {I : S → Prop} [DecidablePred I] (H : Layout l o m s r I) :
    ∃ W : Wiring l o m s, W.rank = r ∧ W.input = I := by
  have hall (v) : ∃ f, v ≠ s → Pairs (Incoming l I v) (Departing l I v) o f := by
    by_cases h : v = s
    · exact ⟨id,fun hn => (hn h).elim⟩
    obtain ⟨f,hf⟩ := pair (o := o) (H.bal v h) (by
      intro a ha b hb he
      obtain ⟨_,ha,hi⟩ := mem_filter.mp ha
      obtain ⟨_,hb,hj⟩ := mem_filter.mp hb
      exact hj (H.distinct (ha.trans hb.symm) he ▸ hi))
      (fun _ ha _ hb => H.distinct ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm))
      (fun _ ha _ hb => H.distinct ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm))
    exact ⟨f,fun _ => hf⟩
  choose p hp using hall
  have mem (z) (hz : I z) : z ∈ Incoming l I (l z) :=
    mem_filter.mpr ⟨mem_univ _,rfl,hz⟩
  have data (z) (hz : I z) : l (p (l z) z) = l z ∧ ¬ I (p (l z) z) :=
    (mem_filter.mp ((hp _ (H.away _ hz)).maps _ (mem _ hz))).2
  refine ⟨⟨r,I,fun z => p (l z) z,H.distinct,H.invol,H.away,H.final,H.stopRight,H.opposite,
    H.inc,fun z hz => (data _ hz).1,fun z hz => (data _ hz).2,?_,?_,?_,H.stops⟩,rfl,rfl⟩
  · intro x y hx hy he
    have he' := (data x hx).1.symm.trans ((congrArg l he).trans (data y hy).1)
    rw [← he'] at he
    exact (hp _ (H.away _ hx)).inj _ (mem _ hx) _ (he'.symm ▸ mem _ hy) he
  · intro z hz hn
    obtain ⟨x,hx,h⟩ := (hp _ hn).onto z (mem_filter.mpr ⟨mem_univ _,rfl,hz⟩)
    obtain ⟨_,hl,hi⟩ := mem_filter.mp hx
    exact ⟨x,hi,by rw [hl,h]⟩
  · intro x y hx hy he
    rw [← he]
    exact (hp _ (H.away _ hx)).nested _ (mem _ hx) _ (he.symm ▸ mem _ hy)

end Msverify.Planar

