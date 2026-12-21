import Covering.Model

/-! A finite implication between tests on two fixed templates gives
a comparison of limiting densities for ordinary injective copies. -/
noncomputable section
open Finset Classical
namespace Covers.Transfer
open Lower Law
variable {W V : Type} {A : Finset (Finset W)} {B : Finset (Finset V)}
    {r t u : ℕ}

def into (A : Finset (Finset W)) (B : Finset (Finset V)) (f : W → V) :=
  ∀ a ∈ A, ∃ b ∈ B, a.val.map f = b.val

def forces (A : Finset (Finset W)) (t : ℕ) (B : Finset (Finset V)) (u : ℕ) :=
  ∀ P : Multiset V → Prop, (∀ f, into A B f → accepted A t f P) →
    u ≤ (B.filter fun b => P b.val).card

lemma pullback {C : Type} (h : forces A t B u) (P : Multiset C → Prop)
    (hp : ∀ g : W → C, (∀ a ∈ A, (a.val.map g).Nodup) → accepted A t g P)
    (g : V → C) (hg : ∀ b ∈ B, (b.val.map g).Nodup) : accepted B u g P := by
  apply h (fun x => P (x.map g))
  intro f hf
  have hr : ∀ a ∈ A, (a.val.map (g ∘ f)).Nodup := by
    intro a ha
    obtain ⟨b,hb,he⟩ := hf a ha
    rw [← Multiset.map_map,he]
    exact hg b hb
  simpa only [accepted,Multiset.map_map] using hp _ hr

variable [Fintype W]

lemma all_tests (hA : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card)
    (n : ℕ) (hw : Fintype.card W ≤ n) (hn : r ≤ n) :
    ∃ P : Multiset (Fin n) → Prop, (∀ g : W → Fin n,
      (∀ a ∈ A, (a.val.map g).Nodup) → accepted A t g P) ∧
      (((complete (Fin n) r).filter P).card:ℝ) / n.choose r ≤ density A r t := by
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α:=W) (β:=Fin n) (by simpa)
  let Y := {g : W → Fin n // ∀ a ∈ A, (a.val.map g).Nodup}
  haveI : Nonempty Y := ⟨⟨i,fun a _ => Multiset.Nodup.map i.injective a.nodup⟩⟩
  let T := complete (Fin n) r
  haveI : Nonempty ↥T := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,complete_card,Fintype.card_fin]; exact Nat.choose_pos hn)
  obtain ⟨P,hp,hc⟩ := model A (fun y : Y => y.val) (fun e : ↥T => e.val)
    i (fun y => y.property) hA ht
  rw [avg_filter T P,complete_card,Fintype.card_fin] at hc
  exact ⟨P,fun g hg => hp ⟨g,hg⟩,hc⟩

theorem compare (hA : ∀ a ∈ A, a.card = r) (ht : t ≤ A.card)
    (hB : ∀ b ∈ B, b.card = r) (hu : u ≤ B.card)
    (h : forces A t B u) : density B r u ≤ density A r t := by
  apply ciSup_le
  intro n
  let m := n + r + Fintype.card W
  obtain ⟨P,hp,hc⟩ := all_tests hA ht m (by unfold m; omega) (by unfold m; omega)
  apply (ratio_mono B r u hB hu (show n ≤ m by unfold m; omega)).trans
  apply le_trans _ hc
  rw [ratio]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply min_opt B r u _ (filter_subset _ _)
  intro g
  apply (pullback h P hp g (fun b _ => Multiset.Nodup.map g.injective b.nodup)).trans
  apply card_le_card
  intro b hb
  obtain ⟨hb,hp'⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨hb,mem_filter.mpr ⟨in_complete.mpr
    ⟨Multiset.Nodup.map g.injective b.nodup,by rw [Multiset.card_map]; exact hB b hb⟩, hp'⟩⟩

end Covers.Transfer
