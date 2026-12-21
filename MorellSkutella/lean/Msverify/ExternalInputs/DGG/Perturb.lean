/- How far a circulation can change the aggregate before the next event. -/
import Msverify.ExternalInputs.DGG.Protected
import Msverify.Shared.DAGPathExtraction

namespace Msverify.DGG
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {U : V → Prop}
variable {I : Type*} [Fintype I] [DecidableEq I] {s : V} {t : I → V} {d : I → ℝ} {D : ℝ}
  {ρ : V → ℕ}

variable {g : A → ℤ} {δ : ℝ}

theorem has_forward (hr : ∀ a, ρ (u a) < ρ (v a)) (hg : Legal v f U g)
    (hb : ∀ w, div u v g w = 0) (hne : ∃ a, g a ≠ 0) : ∃ a, g a = 1 := by
  by_contra! hn
  have h0 := nonnegative_zero_div_eq_zero u v (flow := -g) ⟨ρ,hr⟩ (by
    intro a
    simp only [Pi.neg_apply]
    rcases hg a with he|he|he
    · omega
    · exact (hn a he.1).elim
    rw [he.1]
    omega) (by
      intro w
      have := hb w
      simp only [div,Pi.neg_apply,Finset.sum_neg_distrib] at this ⊢
      omega)
  obtain ⟨a,ha⟩ := hne
  exact ha (by simpa using congrFun h0 a)

def Step (v : A → V) (t : I → V) (d : I → ℝ) (f : A → ℝ)
    (g : A → ℤ) (δ : ℝ) :=
  0 < δ ∧ (∀ a, g a = 1 → δ ≤ f a) ∧
    (∀ i a, g a = -1 → v a = t i → f a < d i → δ ≤ d i - f a) ∧
    ((∃ a, g a = 1 ∧ δ = f a) ∨ (∃ i a, g a = -1 ∧ v a = t i ∧ δ = d i - f a))

omit [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq A] in
theorem step_exists (hg : Legal v f U g) (hne : ∃ a, g a = 1) (t : I → V) (d : I → ℝ) :
    ∃ δ, Step v t d f g δ := by
  classical
  let F := (Finset.univ.filter fun a => g a = 1).image f
  let B := (Finset.univ.filter fun p : I × A =>
    g p.2 = -1 ∧ v p.2 = t p.1 ∧ f p.2 < d p.1).image (fun p => d p.1 - f p.2)
  have mem (a) (ha : g a = 1) : f a ∈ F ∪ B :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))
  obtain ⟨a,ha⟩ := hne
  obtain ⟨δ,hδ,hmin⟩ := Finset.exists_min_image _ id ⟨_,mem _ ha⟩
  refine ⟨δ,?_,fun b hb => hmin _ (mem b hb),?_,?_⟩
  · rcases Finset.mem_union.mp hδ with h1|h1
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h1
      have := (Finset.mem_filter.mp hb).2
      rcases hg b with he|he|he
      · omega
      · exact he.2
      have := he.1
      omega
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := Finset.mem_image.mp h1
    exact sub_pos.mpr (Finset.mem_filter.mp hb).2.2.2
  · intro i b h1 h2 h3
    apply hmin _
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2,h3⟩,rfl⟩)
  · rcases Finset.mem_union.mp hδ with h1|h1
    · obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨b,(Finset.mem_filter.mp hb).2,rfl⟩
    obtain ⟨⟨i,b⟩,hb,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_,h2,h3,_⟩ := Finset.mem_filter.mp hb
    exact Or.inr ⟨i,b,h2,h3,rfl⟩

noncomputable def edit (f : A → ℝ) (g : A → ℤ) (δ : ℝ) (a : A) :=
  f a - δ * g a

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem edit_balance (hb : ∀ w, div u v g w = 0) (f : A → ℝ) (δ : ℝ) (w) :
    div u v (edit f g δ) w = div u v f w := by
  have hz : div u v (fun a => (g a : ℝ)) w = 0 := by rw [div_intCast, hb, Int.cast_zero]
  unfold div at hz
  simp only [div,edit,Finset.sum_sub_distrib,← Finset.mul_sum,sub_eq_zero.mp hz]
  ring

omit [Fintype V] [DecidableEq A] [DecidableEq I] [Fintype I] [Fintype A] [DecidableEq V] in
theorem positive_edit (hg : Legal v f U g) (a) (hp : 0 < edit f g δ a) : 0 < f a := by
  rcases hg a with h|h|h
  · simpa [edit,h] using hp
  · exact h.2
  exact h.2.1

omit [Fintype V] [DecidableEq A] [DecidableEq I] [Fintype I] [Fintype A] [DecidableEq V] in
theorem no_new (hg : Legal v f U g) (no : Stuck v t d f U) (hs : Step v t d f g δ)
    (i) (he : Excess v (edit f g δ) (t i) (d i)) : Excess v f (t i) (d i) := by
  obtain ⟨a,ha,hp⟩ := he
  refine ⟨a,ha,?_⟩
  rcases hg a with h|⟨h,_⟩|⟨h,_⟩
  · simpa [edit,h] using hp
  · simp [edit,h] at hp
    linarith [hs.1]
  rcases lt_trichotomy (f a) (d i) with hlt|heq|hgt
  · have hu := hs.2.2.1 i a h ha hlt
    simp [edit,h] at hp
    linarith
  · exact (no i a ⟨ha,heq.ge,fun _ => heq⟩).elim
  exact hgt

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem edit_valid (h : Valid u v s t d f U) (hg : Legal v f U g)
    (hb : ∀ w, div u v g w = 0) (no : Stuck v t d f U) (hs : Step v t d f g δ) :
    Valid u v s t d (edit f g δ) U := by
  have hn (a) : 0 ≤ edit f g δ a := by
    rcases hg a with he|⟨he,_⟩|⟨he,_⟩
    · simpa [edit,he] using h.flow.1 a
    · simp [edit,he,hs.2.1 _ he]
    simp [edit,he]
    linarith [h.flow.1 a,hs.1]
  refine ⟨⟨hn,fun w => (edit_balance hb f δ w).trans (h.flow.2 w)⟩,
    fun a hp => h.down a (positive_edit hg a hp),fun w hw a b ha hb hp hq =>
      h.unary w hw a b ha hb (positive_edit hg a hp) (positive_edit hg b hq),?_,?_⟩
  · intro i hu he a ha
    have hz := h.sink i hu (no_new hg no hs i he) a ha
    exact le_antisymm (le_of_not_gt fun hp => (positive_edit hg a hp).ne' hz) (hn a)
  intro w hw i j hi hj he he'
  apply h.unique w hw i j hi hj
  · subst w
    exact no_new hg no hs i he
  rw [← hj] at he' ⊢
  exact no_new hg no hs j he'

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem return_edit {P : V → Prop} (sub : ∀ w, P w → U w)
    (hg : Legal v f U g) (hs : Step v t d f g δ)
    (r : Rounded u v s t d D (edit f g δ) U) : Rounded u v s t d D f P := by
  obtain ⟨G,hn,hb,h0,hl,hu⟩ := r
  refine ⟨G,hn,hb,fun a ha => h0 a ?_,fun a => ?_,fun a ha => hu a (sub _ ha)⟩
  · rcases hg a with h|h|h
    · simp [edit,ha,h]
    · exact (h.2.ne' ha).elim
    exact (h.2.1.ne' ha).elim
  have h := hl a
  rcases hg a with he|⟨he,_⟩|⟨_,hp,hm⟩
  · simpa [edit,he] using h
  · simp [edit,he] at h
    linarith [hs.1]
  exact (hu a hm).trans_lt (lt_add_of_pos_left D hp)


omit [Fintype V] [DecidableEq A] [DecidableEq I] [DecidableEq V] in
theorem progress (hg : Legal v f U g) (hs : Step v t d f g δ) (ρ : V → ℕ) :
    size ρ t (edit f g δ) < size ρ t f ∨
    (size ρ t (edit f g δ) ≤ size ρ t f ∧ ∃ i a, Slide v t d (edit f g δ) U i a) := by
  have sub : (Finset.univ.filter fun a => 0 < edit f g δ a) ⊆
      (Finset.univ.filter fun a => 0 < f a) := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,positive_edit hg _ (Finset.mem_filter.mp ha).2⟩
  rcases hs.2.2.2 with ⟨a,ha,hδ⟩|⟨i,a,ha,hv,hδ⟩
  · left
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine ⟨sub,fun hn => ?_⟩
    have hp := (Finset.mem_filter.mp (hn (Finset.mem_filter.mpr
      ⟨Finset.mem_univ a,show 0 < f a from hδ ▸ hs.1⟩))).2
    simp [edit,ha,← hδ] at hp
  · have he : edit f g δ a = d i := by
      simp [edit,ha,hδ]
    exact Or.inr ⟨Nat.add_le_add_left (Finset.card_le_card sub) _,i,a,hv,he.ge,fun _ => he⟩


end Msverify.DGG
