import Covering.EdgeTensor

/-! Test two hypergraphs at the same real proportion of their edges.
Each side rounds the requirement upwards exactly once. -/
noncomputable section
open Finset Classical
namespace Covers.Transfer
open Lower Product

def demand (p : ℝ) (m : ℕ) := ⌈p*(m:ℝ)⌉₊

lemma demand_le {p : ℝ} (hp : p ≤ 1) (m : ℕ) : demand p m ≤ m :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) hp)

lemma demand_transfer {p : ℝ} {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : (demand p a:ℝ) ≤ (a:ℝ)/b*k) : demand p b ≤ k := by
  have hh := (Nat.le_ceil (p*(a:ℝ))).trans h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hh
  apply Nat.ceil_le.mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < a)
  linarith only [hh]

variable {W V X E J : Type} [Fintype W] [DecidableEq W] [DecidableEq V]
    [Fintype X] [Fintype E] [Fintype J]
    {A : E → Finset W} {B : J → Finset V} {r : ℕ}

theorem from_load (D : EdgeLaw X A B)
    (ia : Function.Injective A) (ib : Function.Injective B)
    (ha : ∀ a, (A a).card = r) (hb : ∀ b, (B b).card = r)
    {t u : ℕ} {c : ℝ} (ht : t ≤ Fintype.card E) (hu : u ≤ Fintype.card J)
    (hc : ∀ j, D.load j ≤ c) (h : ∀ k : ℕ, (t:ℝ) ≤ c*k → u ≤ k) :
    density (univ.image B) r u ≤ density (univ.image A) r t := by
  apply compare _ _ _ _ (D.force ia ib hc h)
  · intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ha i
  · rwa [card_image_of_injective _ ia,card_univ]
  · intro a h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hb i
  rwa [card_image_of_injective _ ib,card_univ]

theorem from_balance [Nonempty E] [Nonempty J]
    (ia : Function.Injective A) (ib : Function.Injective B)
    (ha : ∀ a, (A a).card = r) (hb : ∀ b, (B b).card = r)
    {D : EdgeLaw X A B} (h : D.balanced) {p : ℝ} (hp : p ≤ 1) :
    density (univ.image B) r (demand p (Fintype.card J)) ≤
      density (univ.image A) r (demand p (Fintype.card E)) :=
  from_load D ia ib ha hb (demand_le hp _) (demand_le hp _) (fun j => (h j).le)
    (fun _ => demand_transfer Fintype.card_pos Fintype.card_pos)

section Tensor
variable {I : Type} [Fintype I] [DecidableEq I]
    {X Y E J : I → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (E i)] [∀ i, Fintype (J i)] [∀ i, Nonempty (E i)] [∀ i, Nonempty (J i)]
    {A : ∀ i, E i → Finset W} {B : ∀ i, J i → Finset V}
    {D : ∀ i, EdgeLaw (X i) (A i) (B i)} {D' : ∀ i, EdgeLaw (Y i) (B i) (A i)}

omit [∀ i, Fintype (Y i)] in
theorem mixed (ia : ∀ i, Function.Injective (A i)) (ib : ∀ i, Function.Injective (B i))
    (ha : uniform A r) (hb : uniform B r)
    (h : ∀ i, (D i).balanced) {p : ℝ} (hp : p ≤ 1) :
    delta B r (demand p (Fintype.card (∀ i, J i))) ≤
      delta A r (demand p (Fintype.card (∀ i, E i))) :=
  from_balance (fun _ _ e => tag_inj A ia (congrArg Finset.val e))
    (fun _ _ e => tag_inj B ib (congrArg Finset.val e))
    ha hb (EdgeLaw.tensor_balanced D h) hp

theorem exact_mixed [Fintype V]
    (ia : ∀ i, Function.Injective (A i)) (ib : ∀ i, Function.Injective (B i))
    (ha : uniform A r) (hb : uniform B r)
    (h : ∀ i, (D i).balanced) (h' : ∀ i, (D' i).balanced) {p : ℝ} (hp : p ≤ 1) :
    delta A r (demand p (Fintype.card (∀ i, E i))) =
      delta B r (demand p (Fintype.card (∀ i, J i))) :=
  le_antisymm (mixed ib ia hb ha h' hp) (mixed ia ib ha hb h hp)

end Tensor
end Covers.Transfer
