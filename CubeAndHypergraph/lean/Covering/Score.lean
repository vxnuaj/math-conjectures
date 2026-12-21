import Covering.Lower

open Finset
namespace Covers.Lower
noncomputable section
open Classical
variable {W V : Type} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]

lemma count_eq {X : Type} [Fintype X] (P : X → Prop) [d : DecidablePred P] :
    count P = (univ.filter P).card := by
  rw [card_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma permute (a b : Finset V) (h : a.card = b.card) :
    ∃ σ : Equiv.Perm V, a.val.map σ = b.val := by
  let e : a ≃ b := Fintype.equivOfCardEq (by simpa using h)
  let e' : {x // x ∉ a} ≃ {x // x ∉ b} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (· ∈ a),Fintype.card_subtype_compl (· ∈ b)]
      simp [h])
  let σ := (Equiv.sumCompl (· ∈ a)).symm.trans
    ((Equiv.sumCongr e e').trans (Equiv.sumCompl (· ∈ b)))
  have sub : a.map σ.toEmbedding ⊆ b := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change σ x ∈ b
    have eq : (Equiv.sumCompl (· ∈ a)).symm x = Sum.inl (⟨x,hx⟩ : a) := by
      apply (Equiv.sumCompl (· ∈ a)).injective
      rw [Equiv.apply_symm_apply]
      rfl
    unfold σ
    rw [Equiv.trans_apply,eq]
    exact (e ⟨x,hx⟩).property
  have eq := eq_of_subset_of_card_le sub (by rw [card_map,h])
  exact ⟨σ,congrArg Finset.val eq⟩

def complete (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) :=
  (univ.powersetCard r : Finset (Finset V)).image Finset.val

lemma prob (e : Multiset W) (S : Finset (Multiset V)) {r : ℕ}
    (sub : S ⊆ complete V r) :
    (Fintype.card V).choose r * count (fun g : W → V => e.map g ∈ S) ≤
    S.card * Fintype.card (W → V) := by
  let T := complete V r
  let c := fun a : Multiset V => count (fun g : W → V => e.map g = a)
  have same : ∀ a ∈ T, ∀ b ∈ T, c a = c b := by
    intro a ha b hb
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨σ,hσ⟩ := permute s t ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp ht).2.symm)
    unfold c
    rw [count_eq,count_eq,card_filter,card_filter]
    refine Fintype.sum_equiv ((Equiv.refl W).arrowCongr σ) _ _ ?_
    intro g
    change (if e.map g = s.val then 1 else (0:ℕ)) =
      (if e.map (σ ∘ g) = t.val then 1 else 0)
    simp only [← Multiset.map_map, ← hσ, (Multiset.map_injective σ.injective).eq_iff]
  have split (P : Finset (Multiset V)) :
      count (fun g : W → V => e.map g ∈ P) = ∑ a ∈ P, c a := by
    unfold c
    simp_rw [count_eq,card_filter]
    rw [sum_comm (s := P)]
    exact sum_congr rfl fun g _ => (sum_ite_eq P (e.map g) (fun _ => (1:ℕ))).symm
  have size : (Fintype.card V).choose r = T.card := by
    unfold T complete
    rw [card_image_of_injective _ val_injective,card_powersetCard,card_univ]
  have sm : ∀ u v : ℕ, u • v = u*v := by intros; rfl
  rw [size,split,mul_sum,← sm S.card,← sum_const]
  refine sum_le_sum fun a ha => ?_
  rw [← sum_const_nat (s := T) (f := c) (fun b hb => same b hb a (sub ha)),← split]
  rw [count_eq]
  exact (card_filter_le _ _).trans_eq card_univ

variable (A : Finset (Finset W)) (f : W → W) (t : ℕ)

def fiber (e : Multiset W) := A.filter (fun a => a.val.map f = e)
def labels := A.image (fun a => a.val.map f)
def cap (e : Multiset W) := min t (fiber A f e).card
def numerator := ∑ e ∈ labels A f, cap A f t e

def score (S : Finset (Multiset V)) (g : W → V) :=
  ∑ e ∈ labels A f with e.map g ∈ S, cap A f t e

def marked (S : Finset (Multiset V)) (g : W → V) :=
  A.filter (fun a => a.val.map (g ∘ f) ∈ S)

omit [Fintype W] [Fintype V] in
lemma lowScore (S : Finset (Multiset V)) (g : W → V)
    (h : score A f t S g < t) : (marked A f S g).card < t := by
  let B := (labels A f).filter fun e => e.map g ∈ S
  let p := fun a : Finset W => a.val.map f
  have maps : ∀ a ∈ marked A f S g, p a ∈ B := by
    intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ ha, by unfold p; rw [Multiset.map_map]; exact hb⟩
  have eq := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  simp at eq
  apply lt_of_le_of_lt _ h
  rw [← eq]
  apply sum_le_sum
  intro e he
  have le : cap A f t e ≤ score A f t S g :=
    single_le_sum (f := cap A f t) (fun _ _ => Nat.zero_le _) he
  have lt := le.trans_lt h
  unfold cap at *
  rw [min_eq_right (by omega : (fiber A f e).card ≤ t)]
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

lemma meanScore (S : Finset (Multiset V)) {r : ℕ} (sub : S ⊆ complete V r) :
    (Fintype.card V).choose r * ∑ g : W → V, score A f t S g ≤
    numerator A f t * (S.card * Fintype.card (W → V)) := by
  unfold score numerator
  simp_rw [sum_filter]
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_le_sum
  intro e _
  have b := Nat.mul_le_mul_left (cap A f t e) (prob e S sub)
  rw [mul_left_comm] at b
  rw [count_eq] at b
  rw [← sum_filter,sum_const_nat (m := cap A f t e) (by intros; rfl),mul_comm _ (cap A f t e)]
  exact b

def covers (S : Finset (Multiset V)) :=
  ∀ g : W ↪ V, t ≤ (A.filter fun a => a.val.map g ∈ S).card

def threshold (k : ℕ) :=
  (k * A.powerset.card) ^ (2 ^ Fintype.card W) * (Fintype.card W * Fintype.card W)

lemma fewBad (S : Finset (Multiset V)) (k : ℕ)
    (proper : ∀ a ∈ A, (a.val.map f).Nodup)
    (hit : covers A t S) (big : threshold A k < Fintype.card V) :
    k * count (fun g => score A f t S g < t) < Fintype.card (W → V) := by
  by_contra! bad
  let D := univ.filter (fun g => score A f t S g < t)
  have dense : Fintype.card (W → V) ≤ k * D.card := by
    rw [count_eq] at bad
    exact bad
  let T := fun B => D.filter (fun g => marked A f S g = B)
  have maps : ∀ g ∈ D, marked A f S g ∈ A.powerset :=
    fun g _ => mem_powerset.mpr (filter_subset _ _)
  have eq : ∑ B ∈ A.powerset, (T B).card = D.card := by
    simpa [T] using sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  obtain ⟨B,hB,hden⟩ : ∃ B ∈ A.powerset,
      Fintype.card (W → V) ≤ (k*A.powerset.card) * (T B).card := by
    by_contra! no
    have contra := sum_lt_sum_of_nonempty (s := A.powerset) (powerset_nonempty A) no
    rw [← mul_sum,eq,sum_const_nat (m := Fintype.card (W → V)) (by intros; rfl)] at contra
    rw [mul_comm k,mul_assoc] at contra
    exact contra.not_ge (Nat.mul_le_mul_left _ dense)
  have hv := Nat.zero_lt_of_lt big
  have pos : 0 < Fintype.card (W → V) := by
    simpa [Fintype.card_fun] using Nat.pow_pos (n := Fintype.card W) hv
  obtain ⟨u,hu⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le hden))
  obtain ⟨ud,um⟩ := mem_filter.mp hu
  have small : B.card < t := by
    rw [← um]
    exact lowScore A f t S u (mem_filter.mp ud).2
  have den : (T B).card ≤ count (fun g : W → V => avoids (A \ B) S (g ∘ f)) := by
    rw [count_eq]
    apply card_le_card
    intro g hg
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha hs
    obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
    apply hb
    rw [← (mem_filter.mp hg).2]
    exact mem_filter.mpr ⟨ha,hs⟩
  obtain ⟨g,hg⟩ := blowup (A \ B) S (Fintype.card W) (k*A.powerset.card) f (by omega)
    (fun a ha => proper a (mem_sdiff.mp ha).1)
    (hden.trans (Nat.mul_le_mul_left _ den)) big
  apply small.not_ge
  apply (hit g).trans
  apply card_le_card
  intro a ha
  obtain ⟨ha,hs⟩ := mem_filter.mp ha
  exact by_contra fun hb => hg a (mem_sdiff.mpr ⟨ha,hb⟩) hs

/-- Capped-multiplicity lower bound with explicit finite error and threshold. -/
theorem cappedLower (S : Finset (Multiset V)) {r : ℕ} (sub : S ⊆ complete V r)
    (k : ℕ) (proper : ∀ a ∈ A, (a.val.map f).Nodup)
    (hit : covers A t S) (big : threshold A k < Fintype.card V) :
    (k-1)*t*(Fintype.card V).choose r ≤ k * numerator A f t * S.card := by
  let N := Fintype.card (W → V)
  let s := score A f t S
  have b := fewBad A f t S k proper hit big
  let good := univ.filter (fun g => ¬s g < t)
  have gd : (k-1)*N ≤ k*good.card := by
    have e := card_filter_add_card_filter_not (s := univ) (fun g => s g < t)
    rw [card_univ] at e
    rw [count_eq] at b
    change _ + good.card = N at e
    change k * (univ.filter (fun g => s g < t)).card < N at b
    rw [Nat.sub_mul,one_mul]
    have aux := congrArg (k * ·) e
    rw [mul_add] at aux
    omega
  have le : good.card*t ≤ ∑ g, s g := by
    rw [← sum_const_nat (s := good) (f := fun _ => t) (by intros; rfl)]
    exact (sum_le_sum (fun g hg => le_of_not_gt (mem_filter.mp hg).2)).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  have p : 0 < N := by
    simpa [N,Fintype.card_fun] using Nat.pow_pos (n := Fintype.card W) (Nat.zero_lt_of_lt big)
  apply Nat.le_of_mul_le_mul_right _ p
  have h1 : (k-1)*N*t ≤ k*(∑ g, s g) := (Nat.mul_le_mul_right t gd).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left k le)
  have h2 := (Nat.mul_le_mul_left ((Fintype.card V).choose r) h1)
  rw [mul_left_comm _ k] at h2
  apply le_trans _ (le_trans (h2.trans (Nat.mul_le_mul_left k (meanScore A f t S sub))) _)
  · exact le_of_eq (by ac_rfl)
  · simp only [N, mul_assoc,le_refl]
