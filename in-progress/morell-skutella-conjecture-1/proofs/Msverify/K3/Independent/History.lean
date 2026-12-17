/- Switching the unprocessed portions of path choices at a shared arc. -/
import Msverify.K3.Independent.Packets
import Msverify.K3.Independent.ForwardTypes

namespace Msverify.K3.Forward

open Finset Packets Detour

variable {Ω V A : Type*} [DecidableEq Ω] [Fintype V] [Fintype A]
  [DecidableEq V] [DecidableEq A] {tail head : A → V}
  {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

/-- Lists are stored newest event first. Equal indices are allowed. -/
inductive History (p : Ω → ℝ) (D b : ℝ) : List (Finset Ω) → Ω → Ω → Ω → Prop where
  | free (i j k : Ω) : History p D b [] i j k
  | step {L : List (Finset Ω)} {E : Finset Ω} {i j k i' j' k' : Ω}
      (prior : History p D b L i j k)
      (fit : |load D b E i j k - ∑ a ∈ E, p a| ≤ D)
      (left : Exchange E i i') (right : Exchange E j j') (light : Exchange E k k') :
      History p D b (E :: L) i' j' k'

variable [Fintype Ω] (W : Data X Ω)

abbrev Route (i : Ω) := DirectedPath tail head I.source (I.terminal (W.label i))

def Matches {i : Ω} (B : Finset A) (q : Route W i) : Prop :=
  ∀ a, a ∉ B → q.flow a = (W.path i).flow a

def Achieved (B : Finset A) (i j k : Ω) : Prop :=
  ∃ (l : Route W i) (r : Route W j) (z : Route W k),
    Matches W B l ∧ Matches W B r ∧ Matches W B z ∧
    ∀ a ∈ B, |I.d2 * (l.flow a : ℝ) + I.d2 * (r.flow a : ℝ) +
      I.d3 * (z.flow a : ℝ) - X.aggregate a| ≤ I.d2

variable {W} {B : Finset A} {ρ : V → ℕ} {e : A} {i j k i' j' k' : Ω}

omit [DecidableEq Ω] in
theorem switch (hr : ∀ a, ρ (tail a) < ρ (head a))
    (hbefore : ∀ a ∈ B, ρ (tail a) ≤ ρ (tail e))
    (hafter : ∀ a ∉ B, ρ (tail e) ≤ ρ (tail a))
    (hne : e ∉ B) (hx : Exchange (W.event e) i i') {q : Route W i} (h : Matches W B q) :
    ∃ r : Route W i', Matches W (insert e B) r ∧ ∀ a ∈ insert e B, r.flow a = q.flow a := by
  rcases hx with rfl|⟨hi,hi'⟩
  · exact ⟨q,fun a ha => h a (fun hm => ha (mem_insert_of_mem hm)),fun _ _ => rfl⟩
  have hq : q.flow e = 1 := (h e hne).trans (mem_filter.mp hi).2
  have hw : (W.path i').flow e = 1 := (mem_filter.mp hi').2
  obtain ⟨r,he⟩ := change hr (W.path i') q hw hq (I.terminal_ne_source _)
  refine ⟨r,fun a ha => ?_,fun a ha => ?_⟩
  · rw [he]
    split
    · rename_i hl
      have hne' : e ≠ a := fun hn => ha (mem_insert.mpr (Or.inl hn.symm))
      have hz {t} (p : DirectedPath tail head I.source t) (hp : p.flow e = 1) :
          p.flow a = 0 := by
        refine (p.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
        rcases arranged hr p hp h1 hne' with h'|h'
        · exact hl.not_ge h'
        exact ((hafter a (fun hm => ha (mem_insert_of_mem hm))).trans_lt (hr a)).not_ge h'
      rw [hz q hq,hz (W.path i') hw]
    rfl
  · have hh : ρ (tail a) ≤ ρ (tail e) := by
      rcases mem_insert.mp ha with rfl|hm
      · exact le_rfl
      exact hbefore _ hm
    rw [he,if_pos (hh.trans_lt (hr e))]

theorem extend (hr : ∀ a, ρ (tail a) < ρ (head a))
    (hbefore : ∀ a ∈ B, ρ (tail a) ≤ ρ (tail e))
    (hafter : ∀ a ∉ B, ρ (tail e) ≤ ρ (tail a))
    (hne : e ∉ B) (h : Achieved W B i j k)
    (hf : |load I.d2 I.d3 (W.event e) i j k - ∑ a ∈ W.event e, W.value a| ≤ I.d2)
    (hl : Exchange (W.event e) i i') (hm : Exchange (W.event e) j j')
    (hn : Exchange (W.event e) k k') : Achieved W (insert e B) i' j' k' := by
  obtain ⟨p,q,r,hp,hq,hr',hb⟩ := h
  obtain ⟨p',hp',he₁⟩ := switch hr hbefore hafter hne hl hp
  obtain ⟨q',hq',he₂⟩ := switch hr hbefore hafter hne hm hq
  obtain ⟨r',hr'',he₃⟩ := switch hr hbefore hafter hne hn hr'
  refine ⟨p',q',r',hp',hq',hr'',fun a ha => ?_⟩
  rw [he₁ _ ha,he₂ _ ha,he₃ _ ha]
  rcases mem_insert.mp ha with rfl|ha'
  · rw [hp _ hne,hq _ hne,hr' _ hne]
    have ind (i : Ω) (d : ℝ) :
        (if i ∈ W.event a then d else 0) = d * ((W.path i).flow a : ℝ) := by
      rcases (W.path i).flow_eq_zero_or_one a with hh|hh <;> simp [Data.event,hh]
    rw [load,ind,ind,ind,Data.event_sum] at hf
    exact hf
  exact hb a ha'

theorem sequences (W : Data X Ω) (hr : ∀ a, ρ (tail a) < ρ (head a))
    {allow : ℝ → Prop} (hs : ∀ a, allow (X.aggregate a)) (B : Finset A)
    (hpast : ∀ a ∈ B, ∀ e ∉ B, ρ (tail a) ≤ ρ (tail e)) :
    ∃ L : List (Finset Ω), (∀ E ∈ L, allow (∑ a ∈ E, W.value a)) ∧
      ∀ i j k, History W.value I.d2 I.d3 L i j k → Achieved W B i j k := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.Nonempty
    · obtain ⟨e,he,hmax⟩ := exists_max_image B (fun a => ρ (tail a)) h
      have hb (a) (ha : a ∈ B.erase e) : ρ (tail a) ≤ ρ (tail e) :=
        hmax a (mem_erase.mp ha).2
      have ha (a) (ha : a ∉ B.erase e) : ρ (tail e) ≤ ρ (tail a) := by
        by_cases heq : a = e
        · rw [heq]
        exact hpast e he a (fun hm => ha (mem_erase.mpr ⟨heq,hm⟩))
      obtain ⟨L,hl,hs'⟩ := ih (B.erase e) (erase_ssubset he) fun a h1 b h2 =>
        (hb a h1).trans (ha b h2)
      refine ⟨W.event e :: L,?_,?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl|hE
        · rw [W.event_sum]
          exact hs e
        exact hl E hE
      intro i j k hist
      cases hist with
      | step past fit left right light =>
        have hh := extend hr hb ha (notMem_erase e B) (hs' _ _ _ past) fit left right light
        rwa [insert_erase he] at hh
    rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨[],by simp,fun i j k _ => ⟨W.path i,W.path j,W.path k,
      fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,by simp⟩⟩

omit [DecidableEq Ω] [Fintype V] in
theorem finish (he : I.d1 = I.d2) (hi : i ∈ W.target 0) (hj : j ∈ W.target 1)
    (hk : k ∈ W.target 2) (ha : Achieved W univ i j k) : ∃ p, FinalGood tail head X p := by
  obtain ⟨p,q,r,m0,m1,m2,hf⟩ := ha
  clear m0 m1 m2
  unfold Route at p q r
  have h0 := (mem_filter.mp hi).2
  have h1 := (mem_filter.mp hj).2
  have h2 := (mem_filter.mp hk).2
  generalize W.label i = a at h0 p hf
  generalize W.label j = b at h1 q hf
  generalize W.label k = c at h2 r hf
  subst a b c
  refine ⟨Q2.JointFractional.triple (t := I.terminal) p q r,fun e => ?_⟩
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1*(p.flow e : ℝ) + I.d2*(q.flow e : ℝ) + I.d3*(r.flow e : ℝ) - _| ≤ _
  rw [he]
  exact hf e (mem_univ e)

/-- Any solution of the selection problem on the weighted path indices
gives an actual graph routing under the corresponding arc restriction. -/
theorem of_history (W : Data X Ω) (he : I.d1 = I.d2) {allow : ℝ → Prop}
    (hs : ∀ a, allow (X.aggregate a))
    (solve : ∀ L : List (Finset Ω), (∀ E ∈ L, allow (∑ a ∈ E, W.value a)) →
      ∃ i ∈ W.target 0, ∃ j ∈ W.target 1, ∃ k ∈ W.target 2,
        History W.value I.d2 I.d3 L i j k) :
    ∃ p, FinalGood tail head X p := by
  obtain ⟨r,hr⟩ := I.dag
  obtain ⟨L,hl,hg⟩ := sequences W hr hs univ (by simp)
  obtain ⟨i,hi,j,hj,k,hk,h⟩ := solve L hl
  exact finish he hi hj hk (hg i j k h)

end Msverify.K3.Forward
