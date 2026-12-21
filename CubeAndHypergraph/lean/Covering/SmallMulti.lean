import Covering.PolarBias

/-! Two, three and four hits. The lower bounds allow repetitions. -/
noncomputable section
open Finset
namespace Polar

variable {X : Type} {d t k : ℕ}

def Multi (U : Finset X) (f : X → V d) (t : ℕ) :=
  (∀ i ∈ U, f i ∈ points d) ∧
  ∀ A : Finset (V d), Flat A → t ≤ (U.filter (fun i => f i ∈ A)).card

def Need (X : Type) (d t k : ℕ) :=
  ∀ (U : Finset X) (f : X → V d), Multi U f t → k ≤ U.card

lemma Need.as_set (h : Need (V d) d t k) {S : Finset (V d)} (hs : Cover S t) :
    k ≤ S.card := by
  refine h S id ⟨fun _ hi => hs.1 hi,fun A ha => ?_⟩
  rw [show S.filter (fun i => id i ∈ A) = S ∩ A by ext; simp]
  exact hs.2 _ ha

lemma Need.zero (X : Type) (t) : Need X 0 t t := by
  intro U f hs
  have hf : Flat ({0} : Finset (V 0)) := by
    exact ⟨by simp,singleton_subset_iff.mpr in_points,by simp [Closed]⟩
  exact (hs.2 _ hf).trans (card_filter_le ..)

lemma Multi.cut {U : Finset X} {f : X → V (d+1)}
    (hs : Multi U f t) (h : Need X d t k) {u : V (d+1)} (hu : u ≠ 0) :
    k ≤ (part U f u).card := by
  obtain ⟨F,hF,hq,he,hA,_⟩ := carry (axis_ne d) hu
  let G := Equiv.ofBijective F hF
  have iff (x : V (d+1)) : y x = 0 ↔ q u = B (F x) u := by
    rw [comp_iff,← he,hq,hq,axis_q,add_eq_right]
  refine h _ (fun i => drop (G.symm (f i))) ⟨?_,?_⟩
  · intro i hi
    obtain ⟨hi,hv⟩ := mem_filter.mp hi
    have h1 : F (G.symm (f i)) = f i := G.apply_symm_apply _
    have h2 := iff (G.symm (f i))
    rw [h1] at h2
    have hh := hq (G.symm (f i))
    rw [h1,point.mp (hs.1 i hi),q_parts,h2.mpr hv,mul_zero,zero_add] at hh
    exact point.mpr hh.symm
  intro A ha
  refine (hs.2 _ (hA _ ha.lift)).trans (card_le_card ?_)
  intro i hi
  obtain ⟨hi,hi'⟩ := mem_filter.mp hi
  obtain ⟨x,hx,hx'⟩ := mem_image.mp hi'
  obtain ⟨hy,hz⟩ := mem_lift.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,by rw [← hx']; exact (iff _).mp hy⟩,
    by change drop (G.symm (f i)) ∈ A; rw [← hx']; change drop (G.symm (G x)) ∈ A; simpa using hz⟩

lemma Multi.reduce {U : Finset X} {f : X → V (d+1)}
    (hs : Multi U f t) (h : Need X d t k) (u : V (d+1)) : k ≤ (part U f u).card := by
  by_cases hu : u = 0
  · have he : part U f 0 = U := by ext; simp [part,B]
    rw [hu,he]
    exact (hs.cut h (axis_ne d)).trans (card_filter_le ..)
  exact hs.cut h hu

theorem Multi.alternative {U : Finset X} {f : X → V (d+1)}
    (hs : Multi U f t) (h : Need X d t k) :
    2*k ≤ U.card ∨ 3*2^(d+1) ≤ U.card + 4 := by
  by_cases hh : 2*k ≤ U.card
  · exact Or.inl hh
  exact Or.inr (positive U f hs.1 fun u => by rw [g_eq]; have := hs.reduce h u; omega)

theorem Multi.low {U : Finset X} {f : X → V (d+1)}
    (hs : Multi U f t) (h : Need X d t k) :
    (2:ℤ)^(d+1)*U.card ≥ U.card +
      (((2:ℤ)^(d+1))^2-1)*(2*(k:ℤ)-U.card) := by
  have h0 : (0 : V (d+1)) ∈ univ := mem_univ _
  have h1 : ∑ u ∈ univ.erase (0 : V (d+1)), (2*(k:ℤ)-U.card) ≤ ∑ u ∈ univ.erase (0 : V (d+1)), g U f u := by
    refine sum_le_sum fun u _ => ?_
    rw [g_eq]; have := hs.reduce h u; omega
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem h0,card_univ,size_V,
    Nat.cast_sub (show 1 ≤ 2^(d+1)*2^(d+1) from Nat.succ_le_of_lt (by positivity))] at h1
  have he := g_total U f hs.1
  rw [← add_sum_erase _ _ h0,g_zero] at he
  push_cast at h1
  rw [pow_two,mul_comm ((2:ℤ)^(d+1)),← he]
  exact add_le_add_right h1 _

lemma Need.twice (h : Need X d t k) (hh : 2*k+4 ≤ 3*2^(d+1)) :
    Need X (d+1) t (2*k) := by
  intro U f hs
  rcases hs.alternative h with ht|ht <;> omega

theorem two (X : Type) (d : ℕ) : Need X (d+1) 2 (3*2^d) := by
  induction d with
  | zero =>
    intro U f hs
    have h := hs.low (Need.zero X 2)
    norm_num at h ⊢
    omega
  | succ d ih =>
    rw [pow_succ',← mul_assoc,mul_comm 3 2,mul_assoc]
    exact ih.twice (by rw [pow_succ,pow_succ]; have := (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide)); omega)

theorem three (X : Type) (d : ℕ) : Need X (d+2) 3 (9*2^d) := by
  induction d with
  | zero =>
    have h1 : Need X 1 3 5 := by
      intro U f hs
      have h := hs.low (Need.zero X 3)
      norm_num at h
      omega
    intro U f hs
    have h := hs.low h1
    norm_num at h ⊢
    omega
  | succ d ih =>
    rw [pow_succ',← mul_assoc,mul_comm 9 2,mul_assoc]
    exact ih.twice (by rw [pow_succ,pow_succ,pow_succ]; have := (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide)); omega)

theorem four (X : Type) (d : ℕ) : Need X (d+2) 4 (10*2^d) := by
  induction d with
  | zero =>
    have h1 : Need X 1 4 6 := by
      intro U f hs
      have h := hs.low (Need.zero X 4)
      norm_num at h
      omega
    intro U f hs
    have h := hs.low h1
    norm_num at h ⊢
    omega
  | succ d ih =>
    rw [pow_succ',← mul_assoc,mul_comm 10 2,mul_assoc]
    exact ih.twice (by rw [pow_succ,pow_succ,pow_succ]; have := (show 1 ≤ 2^d from Nat.one_le_pow _ _ (by decide)); omega)

end Polar
