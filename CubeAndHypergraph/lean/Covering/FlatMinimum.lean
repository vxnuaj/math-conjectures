import Covering.Orbit

/-! Integral lower bound for meeting every affine singular flat. -/
open Finset
noncomputable section
namespace Polar
variable {d t k : ℕ}

lemma hit_one {X : Type} [DecidableEq X] {A S : Finset X} :
    1 ≤ (S ∩ A).card ↔ ∃ x ∈ S, x ∈ A := by
  change 0 < (S ∩ A).card ↔ _
  simp [card_pos,Finset.Nonempty]

theorem Cover.down {S : Finset (V (d+1))} (hs : Cover S 1) : Cover (proj S 0) 1 := by
  constructor
  · intro x hx
    rw [← proj_points]
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hy⟩ := mem_slice.mp hz
    exact mem_image_of_mem _ (mem_slice.mpr ⟨hs.1 ha,hy⟩)
  intro A ha
  obtain ⟨x,hx,h⟩ := hit_one.mp (hs.2 _ ha.lift)
  obtain ⟨hy,hz⟩ := mem_lift.mp h
  exact hit_one.mpr ⟨_,mem_image_of_mem _ (mem_slice.mpr ⟨hx,hy⟩),hz⟩

lemma down_cost {S : Finset (V (d+1))} (h : Cover S 1) :
    ∃ T : Finset (V d), Cover T 1 ∧ (2^(d+1)+1)*T.card ≤ (2^d+1)*S.card := by
  let U := slice (points (d+1)) 0
  obtain ⟨C,hc,_,hm⟩ := average U id (fun _ h => (mem_slice.mp h).1) h
  have hh : selected U id C = slice C 0 := by
    ext x
    simp only [selected,U,mem_filter,id_eq,mem_slice]
    exact ⟨fun ⟨⟨_,hy⟩,hx⟩ => ⟨hx,hy⟩,fun ⟨hx,hy⟩ => ⟨⟨hc.1 hx,hy⟩,hx⟩⟩
  rw [hh,show U = _ from slice_zero d,lift_card] at hm
  refine ⟨_,hc.down,(Nat.mul_le_mul_left _ card_image_le).trans ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(d+1) by positivity)
  rw [← mul_assoc,← size]
  have h2 := Nat.mul_le_mul_left 2 hm
  rw [← mul_assoc] at h2
  refine h2.trans (le_of_eq ?_)
  rw [size,pow_succ]
  ring

theorem one_lower {n : ℕ} {S : Finset (V n)} (h : Cover S 1) : 2^n ≤ S.card := by
  induction n with
  | zero =>
    have hf : Flat ({0} : Finset (V 0)) := by
      refine ⟨by simp,singleton_subset_iff.mpr in_points,?_⟩
      simp [Closed]
    rw [pow_zero]
    exact (h.2 _ hf).trans (card_le_card inter_subset_left)
  | succ d ih =>
    obtain ⟨T,ht,hc⟩ := down_cost h
    have he := (Nat.mul_le_mul_left _ (ih ht)).trans hc
    rw [pow_succ] at he ⊢
    by_contra! hh
    have h' := Nat.mul_le_mul_left (2^d+1) (show S.card+1 ≤ 2^d*2 from hh)
    nlinarith

theorem expand {S : Finset (V k)} (hs : Cover S t) (hd : k ≤ d) :
    ∃ T : Finset (V d), Cover T t ∧ T.card * 2^k = S.card * 2^d := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨S,hs,rfl⟩
  | succ d _ ih =>
    obtain ⟨T,ht,hc⟩ := ih
    exact ⟨_,ht.up,by rw [lift_card,mul_assoc,hc,pow_succ]; ring⟩

theorem all (d : ℕ) (ht : t ≤ 2^d) : Cover (points d) t :=
  ⟨Subset.rfl,fun A ha => by rw [inter_eq_right.mpr ha.singular,ha.card]; exact ht⟩

theorem dyadic (hd : k ≤ d) :
    ∃ T : Finset (V d), Cover T (2^k) ∧ 2*T.card = 2^d*(2^k+1) := by
  obtain ⟨T,ht,he⟩ := expand (all k le_rfl) hd
  refine ⟨T,ht,Nat.eq_of_mul_eq_mul_right (show 0 < 2^k by positivity) ?_⟩
  rw [mul_assoc,he,← mul_assoc,size]
  ring

theorem exact_one (d : ℕ) :
    ∃ S : Finset (V d), Cover S 1 ∧ S.card = 2^d ∧
      ∀ T : Finset (V d), Cover T 1 → S.card ≤ T.card := by
  obtain ⟨T,ht,he⟩ := dyadic (Nat.zero_le d)
  rw [pow_zero] at ht he
  have h : T.card = 2^d := by omega
  exact ⟨T,ht,h,fun _ hs => h ▸ one_lower hs⟩

end Polar
