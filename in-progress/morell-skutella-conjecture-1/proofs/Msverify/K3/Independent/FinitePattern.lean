import Msverify.K3.Independent.FiniteSigns

namespace Msverify.Signs

open Finset C1

variable {I : Type} {x y : I → ℝ}

def Paired (x y : I → ℝ) (a b : ℝ) : Prop :=
  ∃ S : Finset I, (∑ i ∈ S, x i) = a ∧ (∑ i ∈ S, y i) = b

def Matches (x y : I → ℝ) : Prop :=
  ∀ ⦃a a' b b' c c' d d'⦄, Paired x y a a' → Paired x y b b' →
    Paired x y c c' → Paired x y d d' → (a+b < c+d ↔ a'+b' < c'+d')

theorem pairZero (x y : I → ℝ) : Paired x y 0 0 := ⟨∅,by simp⟩

theorem pairOne (x y : I → ℝ) (i : I) : Paired x y (x i) (y i) := ⟨{i},by simp⟩

theorem image_pair {J : Type} (f : J → I) (hf : Function.Injective f) (S : Finset J) :
    Paired x y (∑ j ∈ S, x (f j)) (∑ j ∈ S, y (f j)) := by
  classical
  exact ⟨S.image f,sum_image hf.injOn,sum_image hf.injOn⟩

theorem realize {I : Type} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∃ z : I → ℕ, (∀ i, z i ≤ bound (Fintype.card I)) ∧ Matches x (lift z) := by
  obtain ⟨z,hz,h⟩ := replace x hx
  refine ⟨z,hz,?_⟩
  rintro _ _ _ _ _ _ _ _ ⟨A,rfl,rfl⟩ ⟨B,rfl,rfl⟩ ⟨C,rfl,rfl⟩ ⟨D,rfl,rfl⟩
  exact h A B C D

variable {a a' b b' c c' d d' : ℝ}

theorem Matches.lt (h : Matches x y) (ha : Paired x y a a') (hb : Paired x y b b') :
    a < b ↔ a' < b' := by simpa using h ha (pairZero ..) hb (pairZero ..)

theorem Matches.eq (h : Matches x y) (ha : Paired x y a a') (hb : Paired x y b b')
    (hc : Paired x y c c') (hd : Paired x y d d') :
    a+b = c+d ↔ a'+b' = c'+d' := by
  simp only [le_antisymm_iff,← not_lt,h ha hb hc hd,h hc hd ha hb]

theorem Matches.discrepancy (h : Matches x y) (ha : Paired x y a a') (hb : Paired x y b b')
    (hc : Paired x y c c') :
    (|a-b| < c ↔ |a'-b'| < c') ∧ (|a-b| ≤ c ↔ |a'-b'| ≤ c') := by
  have h0 := h ha (pairZero ..) hb hc
  have h1 := h hb (pairZero ..) ha hc
  have h2 := h hb hc ha (pairZero ..)
  have h3 := h ha hc hb (pairZero ..)
  simp only [add_zero] at h0 h1 h2 h3
  simp only [abs_sub_lt_iff,abs_sub_le_iff,sub_lt_iff_lt_add',sub_le_iff_le_add']
  simp only [← not_lt,h0,h1,h2,h3,true_and]

variable {V A : Type} {k : ℕ} [NeZero k]

theorem largest_pair (h : Matches x y) {r r' : Fin k → ℝ}
    (hr : ∀ i, Paired x y (r i) (r' i)) : Paired x y (largest r) (largest r') := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty r
  have eq : largest r' = r' i := by
    apply le_antisymm _ (le_sup' r' (mem_univ i))
    apply sup'_le
    intro j hj
    exact le_of_not_gt fun gt => (not_lt.mpr ((le_sup' r hj).trans_eq hi))
      ((h.lt (hr i) (hr j)).mpr gt)
  rw [eq,show largest r = _ from hi]
  exact hr i


variable [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {s : V} {t : Fin k → V}

omit [NeZero k] [DecidableEq V] [Fintype A] in
theorem load_eq (p : Routing u v s t) (a : A) (r : Fin k → ℝ) :
    routingLoad u v r p a = ∑ i ∈ univ.filter (fun i => (p i).flow a = 1), r i := by
  rw [routingLoad,sum_filter]
  apply sum_congr rfl
  intro i _
  rcases (p i).flow_eq_zero_or_one a with h|h <;> simp [h]

omit [NeZero k] [DecidableEq A] in
theorem balance {r r' : Fin k → ℝ} {f f' : A → ℝ} (h : Matches x y)
    (hr : ∀ S : Finset (Fin k), Paired x y (∑ i ∈ S, r i) (∑ i ∈ S, r' i))
    (hf : ∀ S : Finset A, Paired x y (∑ i ∈ S, f i) (∑ i ∈ S, f' i))
    (hn : ∀ a, 0 ≤ f' a) (hx : FractionalMultiflow u v s t r f) :
    FractionalMultiflow u v s t r' f' := by
  refine ⟨hn,fun w => ?_⟩
  have e := h.eq (hf (univ.filter fun a => u a = w))
    (hr (univ.filter fun i => w = t i))
    (hf (univ.filter fun a => v a = w)) (hr (univ.filter fun _ => w = s))
  have hi := hx.2 w
  simp only [div,multiflowBalance,realEndpointBalance,sum_sub_distrib,sum_filter] at e hi ⊢
  linarith [e.mp (by linarith)]

/-- A bounded integer realization of an entire input, preserving exactly
the sets of paths satisfying either discrepancy test on each arc. -/
theorem pattern {d : Fin k → ℝ} {f : A → ℝ}
    (hd : ∀ i, 0 < d i) (hx : FractionalMultiflow u v s t d f) :
    ∃ (e : Fin k → ℕ) (g : A → ℕ),
      (∀ i, 0 < e i ∧ e i ≤ bound (k + Fintype.card A)) ∧
      (∀ a, g a ≤ bound (k + Fintype.card A) ∧ (0 < g a ↔ 0 < f a)) ∧
      FractionalMultiflow u v s t (lift e) (lift g) ∧
      ∀ (p : Routing u v s t) (a : A),
        (|routingLoad u v d p a - f a| < largest d ↔
          |routingLoad u v (lift e) p a - lift g a| < largest (lift e)) ∧
        (|routingLoad u v d p a - f a| ≤ largest d ↔
          |routingLoad u v (lift e) p a - lift g a| ≤ largest (lift e)) := by
  let w : Fin k ⊕ A → ℝ := Sum.elim d f
  obtain ⟨z,hz,h⟩ := realize w (by rintro (i|a); exact (hd i).le; exact hx.1 a)
  simp only [Fintype.card_sum,Fintype.card_fin] at hz
  let e := fun i => z (.inl i)
  let g := fun a => z (.inr a)
  have hr (S : Finset (Fin k)) : Paired w (lift z) (∑ i ∈ S, d i) (∑ i ∈ S, lift e i) :=
    image_pair Sum.inl Sum.inl_injective S
  have hf (S : Finset A) : Paired w (lift z) (∑ i ∈ S, f i) (∑ i ∈ S, lift g i) :=
    image_pair Sum.inr Sum.inr_injective S
  have hp (j : Fin k ⊕ A) : 0 < z j ↔ 0 < w j := by
    simpa [lift] using (h.lt (pairZero ..) (pairOne w (lift z) j)).symm
  refine ⟨e,g,fun i => ⟨(hp (.inl i)).mpr (hd i),hz _⟩,fun a => ⟨hz _,hp (.inr a)⟩,
    balance h hr hf (fun a => Nat.cast_nonneg _) hx,fun p a => ?_⟩
  rw [load_eq,load_eq]
  exact h.discrepancy (hr _) (pairOne w (lift z) (.inr a))
    (largest_pair (r := d) (r' := lift e) h (fun i => pairOne w (lift z) (.inl i)))

end Msverify.Signs
