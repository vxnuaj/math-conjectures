/- From one-step incidence updates to rules for all short suffixes. -/
import Msverify.K3.Independent.RankGeoTrace
import Msverify.K3.Independent.RankGeoTerminal

namespace Msverify.K3.LastEvent.Geo
open Finset Game Ratio Forward
variable {D b n : ℕ} {S : Events n} {T : Pos n → Prop}
  {E B B' L L' : Finset (Fin n)} {x y z w : Fin n} {r r' : Rank n} {F : Frame n}


theorem Rank.Good.start (g : r.Good D) (h : D+b < E.card) :
    (∃ x ∈ E, ∃ y ∈ E, ∃ z ∈ E, r.U x y z) ∨
    ∃ L, E ⊆ L ∧ r.Line D b L ∧ ∀ z ∈ L, ∀ w ∉ L, ∃ x ∈ E, r.U x z w := by
  have big : D < E.card := by omega
  obtain ⟨x,hx,y,hy,q⟩ := g.two big
  by_cases sub : E ⊆ r.ln x y
  · refine .inr ⟨_,sub,⟨h.trans_le (card_le_card sub),x,y,q,rfl⟩,?_⟩
    intro z hz w hw
    obtain ⟨i,hi,iz⟩ := g.exists_Q big z
    refine ⟨i,hi,?_⟩
    rw [← g.ln_eq q (sub hi) hz (g.sym iz)] at hw
    exact of_not_not (mt Rank.mem_ln.mpr hw)
  obtain ⟨z,hz,out⟩ := not_subset.mp sub
  exact .inl ⟨x,hx,y,hy,z,hz,of_not_not (mt Rank.mem_ln.mpr out)⟩

private structure Valid (D b : ℕ) (T : Pos n → Prop) (F : Frame n)
    (S : Events n) (r : Rank n) : Prop where
  good : r.Good D
  label : r.Label D b T S
  point : ∀ {B}, r.Point b B → PointCase D b T F B S
  line : ∀ {L}, r.Line D b L → LineCase D b T F L S

/-- Fold from the terminal partition to earlier times. The update may be
arbitrary outside the short alphabet, where the rules impose no condition. -/
theorem frame (hd : b < D) (init : Init D b T r)
    (next : ∀ a : Rank n, a.Good D → ∀ E : Finset (Fin n), E.card ≤ D+b →
      ∃ a', Next D b E a a') : ∃ F, Rules D b T F := by
  classical
  have opt (a : Rank n) (E : Finset (Fin n)) :
      ∃ a', a.Good D → E.card ≤ D+b → Next D b E a a' := by
    by_cases h : a.Good D ∧ E.card ≤ D+b
    · obtain ⟨a',ha⟩ := next a h.1 E h.2
      exact ⟨a',fun _ _ => ha⟩
    exact ⟨a,fun p q => (h ⟨p,q⟩).elim⟩
  choose update ok using opt
  let R (S : Events n) := S.foldl update r
  let F : Frame n := ⟨fun S => (R S).U,fun S => (R S).Point b,fun S => (R S).Line D b⟩
  have atF (S : Events n) : (R S).At F D b S := ⟨rfl,rfl,rfl⟩
  have all (S : Events n) : Short D b S → Valid D b T F S (R S) := by
    induction S using List.reverseRecOn with
    | nil =>
      exact fun _ => ⟨init.good,init.label,init.point (atF []),init.line (atF [])⟩
    | append_singleton S E ih =>
      intro sh
      have prev := ih (fun A ha => sh A (List.mem_append_left _ ha))
      have hi := sh E (by simp)
      have step : Next D b E (R S) (R (S ++ [E])) := by
        simpa only [R,List.foldl_append,List.foldl_cons,List.foldl_nil] using
          ok (R S) E prev.good hi
      exact ⟨step.good,Rank.Advances.label step.advances prev.label hd hi,
        step.point (atF S) (atF _),step.line (atF S) (atF _)⟩
  refine ⟨F,⟨⟨?_,?_,?_⟩,?_,?_,?_⟩⟩
  · intro S sh
    exact (all S sh).label
  · intro S sh B pt
    rw [(atF S).2.1] at pt
    obtain ⟨lo,x,rfl⟩ := pt
    exact ⟨lo,(all S sh).good.pcap x⟩
  · intro S sh
    exact (all S sh).point
  · intro S sh H h
    exact (all S sh).good.start h
  · intro S sh L ln
    rw [(atF S).2.2] at ln
    exact ⟨ln.1,(all S sh).good.line_cap ln⟩
  intro S sh
  exact (all S sh).line

end Msverify.K3.LastEvent.Geo
