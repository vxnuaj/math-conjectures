import Covering.Score
import Covering.Cube
import Covering.Host

open Finset
namespace Covers
noncomputable section
open Classical

variable {I W V : Type} [DecidableEq I] [Fintype I] [Fintype W] [DecidableEq W]
  [Fintype V] [DecidableEq V]
  {E : I → Type} [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]

def edge (A : ∀ i, E i → Multiset W) (e : ∀ i, E i) := ∑ i, A i (e i)

def imageBound {J : Type} [Fintype J] (A : J → Multiset W) (h : ℕ) : Prop :=
  ∀ (C : Type) [DecidableEq C] (f : W → C), (∀ j, ((A j).map f).Nodup) →
    h ≤ (univ.image fun j => (A j).map f).card

/-- Uniform over finite hosts, including non-complete hosts. -/
theorem mixed (A : ∀ i, E i → Multiset W) (h : I → ℕ)
    (hh : ∀ i, 0 < h i) (proper : ∀ i, imageBound (A i) (h i))
    (T : Finset (Multiset V)) (B m k : ℕ) (hb : 1 ≤ B)
    (hs : ∀ i, h i ≤ B) (hp : ∀ i j, i ≠ j → h i * h j ≤ B)
    (hT : ∀ a ∈ T, a.Nodup ∧ B * a.card ^ 2 ≤ m)
    (hm : 0 < m) (hk : m ^ Fintype.card W ≤ 2 ^ k) :
    ∃ S ⊆ T, (∏ i, h i) * S.card ≤ (k+1)*2*T.card ∧
      ∀ g : W → V, (∀ e, (edge A e).map g ∈ T) → ∃ e, (edge A e).map g ∈ S := by
  let D := fun f : W → Fin m => images (E := E) (fun i x => (A i x).map f) univ
  have bound : ∀ f, (∏ i, h i) ≤ ∑ x ∈ D f, weight B x := fun f =>
    collision (E := E) (fun i x => (A i x).map f) h B hb hs hp
      (fun i => proper i _ f) univ
  have pos : 0 < ∏ i, h i := by
    suffices ∀ s : Finset I, 0 < ∏ i ∈ s, h i from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi]; exact Nat.mul_pos (hh i) ih
  obtain ⟨f,P,hit,cost⟩ := transfer B _ k T (by simpa using hT)
    (by simpa using hm) pos D bound (by simpa [Fintype.card_fun] using hk)
  refine ⟨_, filter_subset _ _, cost, ?_⟩
  intro g hg
  obtain ⟨a,ha,he⟩ := hit (f ∘ g)
  obtain ⟨e,_,rfl⟩ := mem_image.mp he
  refine ⟨e,mem_filter.mpr ⟨hg e,?_⟩⟩
  rw [Multiset.map_map]
  change Multiset.mapAddMonoidHom (f ∘ g) (∑ i, A i (e i)) ∈ P
  rw [map_sum]
  exact ha

variable {J : Type} [Fintype J] [Nonempty J]

def powerEdge (A : J → Multiset W) (d : ℕ) (e : Fin d → J) :=
  ∑ i, (A (e i)).map (Prod.mk i)

theorem powers (A : J → Multiset W) (d h m k : ℕ)
    (hh : 0 < h) (proper : imageBound A h)
    (T : Finset (Multiset V))
    (hT : ∀ a ∈ T, a.Nodup ∧ (h*h) * a.card ^ 2 ≤ m)
    (hm : 0 < m) (hk : m ^ (d * Fintype.card W) ≤ 2 ^ k) :
    ∃ S ⊆ T, h ^ d * S.card ≤ (k+1)*2*T.card ∧
      ∀ g : Fin d × W → V, (∀ e, (powerEdge A d e).map g ∈ T) →
        ∃ e, (powerEdge A d e).map g ∈ S := by
  let F : Fin d → J → Multiset (Fin d × W) := fun i j => (A j).map (Prod.mk i)
  have p : ∀ i, imageBound (F i) h := by
    intro i C _ f hf
    simp only [F,Multiset.map_map] at hf ⊢
    exact proper C (f ∘ Prod.mk i) hf
  have r := mixed (E := fun _ => J) F (fun _ => h) (fun _ => hh) p T (h*h) m k
    (Nat.mul_pos hh hh) (fun _ => Nat.le_mul_of_pos_left h hh)
    (fun _ _ _ => le_rfl) hT hm (by simpa [Fintype.card_prod] using hk)
  simpa [edge,F,powerEdge] using r

section Complete
variable (G : J → Finset W)

def realized (a : ℕ) : Prop :=
  ∃ (C : Type) (_ : DecidableEq C) (f : W → C),
    (∀ j, ((G j).val.map f).Nodup) ∧
    (univ.image (fun j => (G j).val.map f)).card = a

omit [Fintype W] [Nonempty J] in
lemma attainable : ∃ a, realized G a :=
  ⟨_,W,inferInstance,id,fun j => Multiset.Nodup.map Function.injective_id (G j).nodup,rfl⟩

def homNumber := Nat.find (attainable G)

omit [Fintype W] in
lemma hom_pos : 0 < homNumber G := by
  obtain ⟨C,dc,f,_,h⟩ := Nat.find_spec (attainable G)
  unfold homNumber
  rw [← h]
  exact card_pos.mpr (univ_nonempty.image _)

omit [Fintype W] [Nonempty J] in
lemma hom_bound : imageBound (fun j => (G j).val) (homNumber G) := by
  intro C dc f hf
  exact Nat.find_min' (attainable G) ⟨C,dc,f,hf,rfl⟩

omit [Fintype W] [DecidableEq W] [Fintype J] [Nonempty J] in
lemma simplePower (d : ℕ) (e : Fin d → J) :
    (powerEdge (fun j => (G j).val) d e).Nodup := by
  let a := fun i : Fin d => (G (e i)).val.map (Prod.mk i)
  suffices ∀ s : Finset (Fin d), (∑ i ∈ s, a i).Nodup from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,Multiset.nodup_add]
    refine ⟨Multiset.Nodup.map (fun _ _ h => congrArg Prod.snd h) (G (e i)).nodup,
      ih, Multiset.disjoint_left.mpr ?_⟩
    intro z hz ht
    obtain ⟨u,_,rfl⟩ := Multiset.mem_map.mp hz
    obtain ⟨j,hj,hz⟩ := Multiset.mem_sum.mp ht
    obtain ⟨w,_,he⟩ := Multiset.mem_map.mp hz
    exact hi ((show j = i from congrArg Prod.fst he) ▸ hj)

/-- The complete-host deficit, with the denominator cleared. -/
theorem completePower (n d r : ℕ) (hr : 0 < r) (hd : 0 < d)
    (uniform : ∀ j, (G j).card = r) :
    let h := homNumber G
    let m := (h*h) * (d*r)^2
    ∃ S : Finset (Multiset (Fin n)),
      (∀ a ∈ S, a.Nodup ∧ a.card = d*r) ∧
      h^d * S.card ≤ ((m^(d * Fintype.card W)).log2 + 2)*2*n.choose (d*r) ∧
      ∀ g : (Fin d × W) ↪ Fin n, ∃ e : Fin d → J,
        (powerEdge (fun j => (G j).val) d e).map g ∈ S := by
  intro h m
  let T := (univ.powersetCard (d*r) : Finset (Finset (Fin n))).image Finset.val
  have spec (a) (ha : a ∈ T) : a.Nodup ∧ a.card = d*r := by
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    exact ⟨s.nodup,(mem_powersetCard.mp hs).2⟩
  have size : T.card = n.choose (d*r) := by
    unfold T
    rw [card_image_of_injective _ val_injective,card_powersetCard,card_univ,Fintype.card_fin]
  have pos : 0 < m := Nat.mul_pos (Nat.mul_pos (hom_pos G) (hom_pos G))
    (Nat.pow_pos (Nat.mul_pos hd hr))
  obtain ⟨S,sub,cost,hit⟩ := powers (fun j => (G j).val) d h m _ (hom_pos G) (hom_bound G)
    T (fun a ha => ⟨(spec a ha).1, by rw [(spec a ha).2]⟩)
    pos Nat.lt_log2_self.le
  rw [size] at cost
  refine ⟨S,fun a ha => spec a (sub ha),cost,fun g => hit g ?_⟩
  intro e
  let a := (powerEdge (fun j => (G j).val) d e).map g
  have nod : a.Nodup := Multiset.Nodup.map g.injective (simplePower G d e)
  have card : a.card = d*r := by
    simp [a,powerEdge,Multiset.card_sum,uniform]
  exact mem_image.mpr ⟨⟨a,nod⟩,mem_powersetCard.mpr ⟨subset_univ _,card⟩,rfl⟩
end Complete

section Sandwich
open Lower
variable (G : J → Finset W)

omit [Fintype W] [Nonempty J] in
lemma realizedOnVertices :
    ∃ f : W → W, (∀ j, ((G j).val.map f).Nodup) ∧
      (univ.image (fun j => (G j).val.map f)).card ≤ homNumber G := by
  obtain ⟨C,dc,f,hf,h⟩ := Nat.find_spec (attainable G)
  let g : W → W := fun x => Classical.choose (show ∃ y, f y = f x from ⟨x,rfl⟩)
  have lift (x) : f (g x) = f x := Classical.choose_spec
    (show ∃ y, f y = f x from ⟨x,rfl⟩)
  refine ⟨g,fun j => ?_,?_⟩
  · have eq : f ∘ g = f := funext lift
    apply Multiset.Nodup.of_map f
    rw [Multiset.map_map,eq]
    exact hf j
  · unfold homNumber
    rw [← h]
    let b : C → Option W := fun c => if he : ∃ x, f x = c then some (Classical.choose he) else none
    have bg (x) : b (f x) = some (g x) := by
      unfold b
      rw [dif_pos (show ∃ y, f y = f x from ⟨x,rfl⟩)]
    rw [← card_image_of_injective _ (Multiset.map_injective (Option.some_injective W)),image_image]
    apply le_trans _ (card_image_le (f := Multiset.map b))
    rw [image_image]
    apply le_of_eq
    congr 2
    funext j
    simp only [Function.comp_apply,Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => (bg x).symm

def powerFamily (d : ℕ) : Finset (Finset (Fin d × W)) :=
  univ.image fun e => ⟨powerEdge (fun j => (G j).val) d e, simplePower G d e⟩

omit [Fintype W] [Nonempty J] in
lemma powerLabels (d : ℕ) :
    ∃ f : Fin d × W → Fin d × W,
      (∀ a ∈ powerFamily G d, (a.val.map f).Nodup) ∧
      numerator (powerFamily G d) f 1 ≤ homNumber G ^ d := by
  obtain ⟨g,hg,h⟩ := realizedOnVertices G
  let L := univ.image fun j => (G j).val.map g
  let f : Fin d × W → Fin d × W := fun p => (p.1,g p.2)
  let G' : J → Finset W := fun j => ⟨(G j).val.map g,hg j⟩
  have eq (e : Fin d → J) :
      (powerEdge (fun j => (G j).val) d e).map f = powerEdge (fun j => (G' j).val) d e := by
    change Multiset.mapAddMonoidHom f _ = _
    unfold powerEdge
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    change (((G (e i)).val.map (Prod.mk i)).map f) = (((G (e i)).val.map g).map (Prod.mk i))
    rw [Multiset.map_map,Multiset.map_map]
    rfl
  refine ⟨f,?_,?_⟩
  · intro a ha
    obtain ⟨e,_,rfl⟩ := mem_image.mp ha
    rw [eq]
    exact simplePower G' d e
  · let F := fun p : Fin d → L => ∑ i, (p i).val.map (Prod.mk i)
    have sub : labels (powerFamily G d) f ⊆ univ.image F := by
      intro a ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      obtain ⟨e,_,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨fun i => ⟨_,mem_image_of_mem _ (mem_univ (e i))⟩,mem_univ _,(eq e).symm⟩
    have b := (card_le_card sub).trans card_image_le
    have c : (labels (powerFamily G d) f).card ≤ homNumber G ^ d := by
      rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at b
      exact b.trans (Nat.pow_le_pow_left h d)
    apply le_trans _ c
    simpa [numerator] using sum_le_sum (s := labels (powerFamily G d) f)
      (fun e _ => show cap (powerFamily G d) f 1 e ≤ 1 from min_le_left _ _)

/-- Finite form of the two-sided deficit estimate. -/
theorem powerSandwich (d r : ℕ) (hr : 0 < r) (hd : 0 < d)
    (uniform : ∀ j, (G j).card = r) (k n : ℕ)
    (big : threshold (powerFamily G d) k < n) :
    let h := homNumber G
    let m := (h*h) * (d*r)^2
    let T := complete (Fin n) (d*r)
    let A := powerFamily G d
    (∀ S ⊆ T, covers A 1 S → (k-1)*n.choose (d*r) ≤ k*h^d*S.card) ∧
    ∃ S ⊆ T, covers A 1 S ∧
      h^d * S.card ≤ ((m^(d * Fintype.card W)).log2 + 2)*2*n.choose (d*r) := by
  intro h m T A
  constructor
  · intro S sub hit
    obtain ⟨f,hf,b⟩ := powerLabels G d
    have le := cappedLower A f 1 S sub k hf hit (by simpa [A] using big)
    rw [Fintype.card_fin,mul_one] at le
    exact le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k b))
  · obtain ⟨S,hs,cost,hit⟩ := completePower G n d r hr hd uniform
    refine ⟨S,?_,?_,cost⟩
    · intro a ha
      exact mem_image.mpr ⟨⟨a,(hs a ha).1⟩,mem_powersetCard.mpr
        ⟨subset_univ _,(hs a ha).2⟩,rfl⟩
    · intro g
      obtain ⟨e,he⟩ := hit g
      exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ e),he⟩⟩
end Sandwich
