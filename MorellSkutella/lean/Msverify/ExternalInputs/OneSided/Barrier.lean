/- Lower-bound preserving changes. Recover safety on an occupied prefix. -/
import Msverify.ExternalInputs.OneSided.Moves
import Msverify.K3.Core.ChainLemma

namespace Msverify.OneSided
open EstablishedBounds.Splice Relation

variable {V A I : Type*} {tail head : A → V} {s t v : V} {b : I → V}

variable {ρ : V → ℕ}

theorem ranks (hr : ∀ a, ρ (tail a) < ρ (head a))
    {l : List A} (h : ArcWalk tail head s t l) :
    ρ s ≤ ρ t ∧ ∀ a ∈ l, ρ s < ρ (head a) ∧ ρ (head a) ≤ ρ t := by
  induction l generalizing s with
  | nil =>
    have ht : s = t := h
    subst t
    exact ⟨le_rfl,by simp⟩
  | cons e l ih =>
    obtain ⟨he,hh⟩ := ih h.2
    have hx : ρ s < ρ (head e) := (show tail e = s from h.1) ▸ hr e
    refine ⟨hx.le.trans he,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨hx,he⟩
    exact ⟨hx.trans (hh a ha).1,(hh a ha).2⟩

theorem Prefix.at_rank (hr : ∀ a, ρ (tail a) < ρ (head a))
    {p : DirectedPath tail head s t} {l : List A}
    (h : Prefix p v l) {a} (ha : a ∈ p.arcs) (hu : ρ (head a) ≤ ρ v) : a ∈ l := by
  obtain ⟨r,he⟩ := h.2
  have hw := directedPath_to_arcWalk _ _ p
  rw [he] at hw ha
  obtain ⟨w,h1,h2⟩ := arcWalk_split _ _ l r hw
  have hv : v = w := by
    by_cases h0 : l = []
    · subst l
      exact (show s = v from h.1).symm.trans h1
    exact (arcWalk_end _ _ h0 h.1).symm.trans (arcWalk_end _ _ h0 h1)
  subst w
  exact (List.mem_append.mp ha).resolve_right fun h3 => hu.not_gt ((ranks hr h2).2 a h3).1

theorem same_rank [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] (hr : ∀ a, ρ (tail a) < ρ (head a))
    (p : DirectedPath tail head s t) {a e} (ha : a ∈ p.arcs) (he : e ∈ p.arcs)
    (h : ρ (head a) = ρ (head e)) : a = e := by
  by_contra hn
  rcases p.arcPrecedes_comparable ha he hn with h'|h'
  · exact ((rank_le_of_canReach _ hr h').trans_lt (hr e)).ne h
  exact ((rank_le_of_canReach _ hr h').trans_lt (hr a)).ne h.symm

variable [Fintype I] [DecidableEq A] (d : I → ℝ) (x : A → ℝ)

def Down (P Q : Routing tail head s b) : Prop :=
  ∃ i l r, Replace P Q i l r ∧ ∀ a ∈ l, x a ≤ routingLoad tail head d P a

def Paid (P : Routing tail head s b) (v : V) : Prop :=
  ∃ i l, Prefix (P i) v l ∧ ∀ a ∈ l, x a ≤ routingLoad tail head d P a

namespace Down
variable {d x} {P Q : Routing tail head s b}
  (C : Sink (Down d x (tail := tail) (head := head) (s := s) (b := b)))

def Inside (v : V) : Prop := ∃ P ∈ C.members, Paid d x P v

theorem prefix_paid {i : I} {l : List A} (hp : Prefix (P i) v l)
    (hf : ∀ a ∈ l, x a ≤ routingLoad tail head d P a) {a : A} (ha : a ∈ l) :
    Paid d x P (head a) := by
  obtain ⟨u,w,he,_,hh⟩ := hp.split ha
  refine ⟨i,_,hh,fun e h => hf e ?_⟩
  rw [he]
  simp at h ⊢
  tauto

variable (ρ : V → ℕ) (i : I) (v : V)

/-- An unpaid arc on the given path up to rank v with all later arcs paid. -/
def Barrier (d : I → ℝ) (x : A → ℝ) (P : Routing tail head s b) (a : A) : Prop :=
  a ∈ (P i).arcs ∧ ρ (head a) ≤ ρ v ∧ routingLoad tail head d P a < x a ∧
    ∀ e ∈ (P i).arcs, ρ (head a) < ρ (head e) → ρ (head e) ≤ ρ v →
      x e ≤ routingLoad tail head d P e

/-- If a paid prefix touches the segment of the path from the barrier head
to v, change that prefix to follow the path. -/
def Contact (d : I → ℝ) (x : A → ℝ) (P : Routing tail head s b) (a : A) : Prop :=
  ∃ w l, Prefix (P i) w l ∧ ρ (head a) ≤ ρ w ∧ ρ w ≤ ρ v ∧ Paid d x P w

theorem improve (hr : ∀ a, ρ (tail a) < ρ (head a)) (ht : ∀ j, b j ≠ s)
    (hd : ∀ j, 0 < d j) (hp : P ∈ C.members) {a : A}
    (h : Barrier ρ i v d x P a) (hc : Contact ρ i v d x P a) :
    ∃ Q ∈ C.members, Q i = P i ∧ routingLoad tail head d P a < routingLoad tail head d Q a ∧
      ∀ e ∈ (P i).arcs, routingLoad tail head d P e ≤ routingLoad tail head d Q e := by
  obtain ⟨w,r,hp',ha,_,j,l,hl,hf⟩ := hc
  have hay := hp'.at_rank hr h.1 ha
  have han : a ∉ l := fun hmem => h.2.2.1.not_ge (hf _ hmem)
  have hne : i ≠ j := by
    rintro rfl
    exact han (hl.at_rank hr h.1 ha)
  obtain ⟨Q,hq⟩ := replace ⟨ρ,hr⟩ ht hl hp'.1
  refine ⟨Q,C.closed hp ⟨j,_,_,hq,hf⟩,hq.other _ hne,?_,?_⟩
  · have H := hq.change d a
    rw [if_pos hay,if_neg han] at H
    linarith [hd j]
  intro e he
  have H := hq.change d e
  by_cases hem : e ∈ l
  · have he' := hp'.at_rank hr he ((ranks hr hl.1).2 _ hem).2
    rw [if_pos hem,if_pos he'] at H
    linarith
  rw [if_neg hem] at H
  split at H <;> linarith [hd j]

variable [Fintype V] [Fintype A] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem last_bad (hr : ∀ a, ρ (tail a) < ρ (head a))
    {l} (h : Prefix (P i) v l) (hf : ¬∀ e ∈ l, x e ≤ routingLoad tail head d P e) :
    ∃ a, Barrier ρ i v d x P a := by
  classical
  push Not at hf
  obtain ⟨a,ha,hf⟩ := hf
  let S := Finset.univ.filter (fun e => e ∈ l ∧ routingLoad tail head d P e < x e)
  obtain ⟨c,hc,hm⟩ := Finset.exists_max_image S (ρ ∘ head)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hf⟩⟩
  obtain ⟨_,hl,hx⟩ := Finset.mem_filter.mp hc
  refine ⟨c,h.sub hl,((ranks hr h.1).2 c hl).2,hx,fun e he ht hu => ?_⟩
  by_contra! hn
  exact ht.not_ge (hm e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.at_rank hr he hu,hn⟩))

theorem pay (hr : ∀ a, ρ (tail a) < ρ (head a)) (ht : ∀ j, b j ≠ s)
    (hd : ∀ j, 0 < d j)
    (hthrough : ∀ P ∈ C.members, ∃ l, Prefix (P i) v l)
    (hv : Inside C v) :
    ∃ P ∈ C.members, ∃ l, Prefix (P i) v l ∧ ∀ a ∈ l, x a ≤ routingLoad tail head d P a := by
  classical
  by_contra hn
  have hb (R) (hm : R ∈ C.members) : ∃ a, Barrier ρ i v d x R a := by
    obtain ⟨l,hl⟩ := hthrough R hm
    exact last_bad ρ i v hr hl fun hf => hn ⟨R,hm,l,hl,hf⟩
  let S := Finset.univ.filter fun e => ∃ P ∈ C.members, Barrier ρ i v d x P e
  obtain ⟨R,hR⟩ := C.inhabited
  obtain ⟨e,he⟩ := hb R hR
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image S (ρ ∘ head)
    ⟨e,Finset.mem_filter.mpr ⟨Finset.mem_univ _,R,hR,he⟩⟩
  obtain ⟨_,W,hW,hbW⟩ := Finset.mem_filter.mp ha
  let B := fun P : Routing tail head s b => Barrier ρ i v d x P a
  let f := fun P : Routing tail head s b => routingLoad tail head d P a
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image (C.members.filter B) f
    ⟨W,Finset.mem_filter.mpr ⟨hW,hbW⟩⟩
  obtain ⟨hT,hbT⟩ := Finset.mem_filter.mp hT
  have hhigh (P) (hp : P ∈ C.members) (ha : a ∈ (P i).arcs)
      (hs : ∀ e ∈ (P i).arcs, ρ (head a) < ρ (head e) → ρ (head e) ≤ ρ v →
        x e ≤ routingLoad tail head d P e) : B P := by
    obtain ⟨j,hj⟩ := hb P hp
    have hle : ρ (head a) ≤ ρ (head j) :=
      hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,P,hp,hj⟩)
    have heq := hle.eq_of_not_lt fun hlt =>
      hj.2.2.1.not_ge (hs j hj.1 hlt hj.2.1)
    have he := same_rank hr (P i) ha hj.1 heq
    subst j
    exact hj
  let best := fun P => B P ∧ f T ≤ f P
  have no (P) (hp : P ∈ C.members) (hbest : best P) : ¬Contact ρ i v d x P a := by
    intro hc
    obtain ⟨Q,hq,he,hg,hu⟩ := improve C ρ i v hr ht hd hp hbest.1 hc
    have hq' : B Q := by
      apply hhigh Q hq
      · rw [he]
        exact hbest.1.1
      rw [he]
      exact fun j hj h1 h2 => (hbest.1.2.2.2 j hj h1 h2).trans (hu j hj)
    exact hg.not_ge ((hmax Q (Finset.mem_filter.mpr ⟨hq,hq'⟩)).trans hbest.2)
  have all (P) (hp : P ∈ C.members) : best P := by
    apply C.invariant hT (F := best) ⟨hbT,le_rfl⟩ _ P hp
    rintro U Y hu hbest ⟨j,l,r,hh,hf⟩
    have hy := C.closed hu (show Down d x U Y from ⟨j,l,r,hh,hf⟩)
    obtain ⟨z,hl,hw⟩ := hh.old
    have hfree (e) (he : e ∈ (U i).arcs) (h1 : ρ (head a) ≤ ρ (head e))
        (h2 : ρ (head e) ≤ ρ v) : e ∉ l := by
      intro hem
      obtain ⟨u,w,_,_,hp'⟩ := (full (U i)).split he
      exact no U hu hbest ⟨head e,_,hp',h1,h2,prefix_paid hl hf hem⟩
    have grow (e) (he : e ∉ l) : routingLoad tail head d U e ≤ routingLoad tail head d Y e := by
      have H := hh.change d e
      rw [if_neg he] at H
      split at H <;> linarith [hd j]
    have ha' := hbest.1.1
    have hna := hfree a ha' le_rfl hbest.1.2.1
    refine ⟨hhigh Y hy (hh.kept i ha' hna) ?_,hbest.2.trans (grow a hna)⟩
    intro e hey h1 h2
    have he : e ∈ (U i).arcs := by
      by_cases hi : i = j
      · subst j
        have hz : ρ z < ρ (head a) := lt_of_not_ge fun hge => hna (hl.at_rank hr ha' hge)
        have hne : e ∉ r := fun her => (hz.trans h1).not_ge ((ranks hr hw).2 _ her).2
        obtain ⟨w,hu',hy'⟩ := hh.common
        rw [hy',List.mem_append] at hey
        rw [hu']
        exact List.mem_append_right _ (hey.resolve_left hne)
      rwa [hh.other i hi] at hey
    exact (hbest.1.2.2.2 e he h1 h2).trans (grow e (hfree e he h1.le h2))
  obtain ⟨P,hp,hpaid⟩ := hv
  obtain ⟨l,hl⟩ := hthrough P hp
  exact no P hp (all P hp) ⟨v,l,hl,(all P hp).1.2.1,le_rfl,hpaid⟩


end Down

end Msverify.OneSided
