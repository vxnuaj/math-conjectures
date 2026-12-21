module
public import PlanarCover.Voltage
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)
variable (sym : ∀ u v, v ∈ G u ↔ u ∈ G v)
def cut (b : V) (u : V) := if u = b then ∅ else (G u).erase b

include sym in
lemma restore (b : V) (f : V → ℚ) (hf : f b = 0) :
    E G f = E (cut G b) f + 2 * ∑ u ∈ G b, (f u)^2 := by
  let S := ∑ u ∈ G b, (f u)^2
  have e (u) : ∑ v ∈ G u, (f u - f v)^2 =
      (∑ v ∈ cut G b u, (f u - f v)^2) + (if u = b then S else 0) +
      (if u ∈ G b then (f u)^2 else 0) := by
    by_cases h : u = b
    · subst u; simp [cut,S,hf]
    · by_cases hv : u ∈ G b
      · have h' := (sym b u).mp hv
        simp [cut,h,hv,sum_erase_eq_sub h',hf]
      · have h' := mt (sym u b).mp hv
        simp [cut,h,hv,erase_eq_of_notMem h']
  unfold E
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_filter,
    filter_mem_eq_inter,univ_inter]
  unfold S
  ring

lemma cut_le (b : V) (f : V → ℚ) : E (cut G b) f ≤ E G f := by
  refine sum_le_sum fun u _ => sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  unfold cut
  split
  · exact empty_subset _
  · exact erase_subset _ _

def Front (b : V) (A F : Finset V) := F ⊆ A ∧
  ∀ u ∈ A, ∀ v ∈ G u, v ∉ A → v ≠ b → u ∈ F

def layer (A C : Finset V) (f g : V → ℚ) (u : V) :=
  g u + if u ∈ A then 1 else if u ∈ C then f u else 0

include sym in
lemma glue {b : V} {A C F T : Finset V} (fr : Front G b A F)
    (sub : A ⊆ C) (bc : b ∉ C) (outside : ∀ u ∈ C, ∀ v ∈ G u, v ∉ C → v ≠ b → v ∈ T)
    {j : ℕ} {f g : V → ℚ} (h1 : ∀ x ∈ F, f x = 1) (h0 : ∀ x ∈ T, f x = 0)
    (flat : ∀ x ∈ C ∪ T, g x = (j:ℚ)) :
    E (cut G b) (layer A C f g) ≤ E (cut G b) f + E (cut G b) g := by
  have aux (u v) (hu : u ∈ C) (he : v ∈ G u) (hv : v ≠ b) :
      (layer A C f g u - layer A C f g v)^2 ≤
      (f u - f v)^2 + (g u - g v)^2 := by
    have gu := flat u (mem_union_left _ hu)
    have gv : g v = j := by
      by_cases h : v ∈ C
      · exact flat v (mem_union_left _ h)
      · exact flat v (mem_union_right _ (outside u hu v he h hv))
    unfold layer
    rw [gu,gv]
    by_cases ha : u ∈ A
    · by_cases h : v ∈ A
      · simp [ha,h,sq_nonneg]
      rw [if_pos ha,if_neg h,h1 u (fr.2 u ha v he h hv)]
      split
      · linarith
      next hc => rw [h0 v (outside u hu v he hc hv)]; linarith
    rw [if_neg ha,if_pos hu]
    by_cases h : v ∈ A
    · have hne : u ≠ b := by
        intro e
        subst u
        exact False.elim (bc hu)
      rw [if_pos h,h1 v (fr.2 v h u ((sym _ _).mp he) ha hne)]
      linarith
    rw [if_neg h]
    split
    · linarith
    next hc => rw [h0 v (outside u hu v he hc hv)]; linarith
  unfold E
  rw [← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  by_cases ub : u = b
  · simp [cut,ub] at hv
  rw [cut,if_neg ub] at hv
  obtain ⟨vb,he⟩ := mem_erase.mp hv
  by_cases hu : u ∈ C
  · exact aux u v hu he vb
  by_cases h : v ∈ C
  · linarith only [aux v u h ((sym _ _).mp he) ub]
  have ha := mt (@sub u) hu
  have ha' := mt (@sub v) h
  simp only [layer,if_neg hu,if_neg h,if_neg ha,if_neg ha',add_zero]
  exact le_add_of_nonneg_left (sq_nonneg _)

omit [Fintype V] in
lemma charge (b : V) {A C T : Finset V} (sub : A ⊆ C)
    (marked : ∀ u ∈ C, u ∈ G b → u ∈ A) (f g : V → ℚ)
    {w : ℚ} (hw : 0 ≤ w)
    (small : ∀ u ∈ T, u ∈ G b → (g u)^2 ≤ w) :
    ∑ u ∈ G b \ A, (layer A C f g u)^2 ≤
      (∑ u ∈ G b \ (C ∪ T), (g u)^2) + T.card*w := by
  let P := G b \ A
  have eq (u) (h : u ∈ P) : layer A C f g u = g u := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp h
    have hc : u ∉ C := fun e => hn (marked u e hu)
    simp [layer,hn,hc]
  have es : P \ T = G b \ (C ∪ T) := by
    ext u
    simp only [P,mem_sdiff,mem_union]
    constructor
    · rintro ⟨⟨hu,hn⟩,ht⟩
      exact ⟨hu,fun h => h.elim (fun hc => hn (marked u hc hu)) ht⟩
    · rintro ⟨hu,hn⟩
      exact ⟨⟨hu,fun h => hn (.inl (sub h))⟩,fun h => hn (.inr h)⟩
  change ∑ u ∈ P, _ ≤ _
  rw [sum_congr rfl (fun u hu => congrArg (fun z : ℚ => z^2) (eq u hu)),
      ← sum_sdiff (show P ∩ T ⊆ P from inter_subset_left), sdiff_inter_self_left, es]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _u ∈ P ∩ T, w := sum_le_sum fun u h =>
      small u (mem_inter.mp h).2 (mem_sdiff.mp (mem_inter.mp h).1).1
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) hw
end Cover.Voltage
