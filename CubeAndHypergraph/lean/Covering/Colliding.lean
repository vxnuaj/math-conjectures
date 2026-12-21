import Covering.FixedStars

/-! A palette with few monochromatic pairs and a cover of all rows
having such a pair. -/
open Finset Classical
noncomputable section
namespace Cube.Compress

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def collisions (f : I → J) :=
  ((univ : Finset I).powersetCard 2).filter fun (A : Finset I) => ¬Set.InjOn f ↑A

lemma pair_mean (J : Type) [Fintype J] [DecidableEq J] {i j : I} (he : i ≠ j) :
    (Fintype.card J)*(∑ f : I → J, if f i = f j then 1 else 0) = Fintype.card (I → J) := by
  let flip : ((I → J) × J) → ((I → J) × J) :=
    fun p => (Function.update p.1 i p.2,p.1 i)
  have inv : Function.Involutive flip := by rintro ⟨f,c⟩; simp [flip]
  let g := fun p : ((I → J) × J) => if p.1 i = p.1 j then 1 else 0
  let h := fun p : ((I → J) × J) => if p.2 = p.1 j then 1 else 0
  have eq : ∑ p, g p = ∑ p, h p := by
    refine Fintype.sum_bijective flip inv.bijective _ _ ?_
    rintro ⟨f,c⟩
    simp [g,h,flip,Function.update_of_ne he.symm]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  have hh (f : I → J) : ∑ c, h (f,c) = 1 := by simp [h]
  have hg (f : I → J) : ∑ c, g (f,c) = Fintype.card J * (if f i = f j then 1 else 0) := by
    change (∑ _ : J, if f i = f j then 1 else 0) = _
    rw [sum_const,card_univ,smul_eq_mul]
  simp only [hh,hg,sum_const,card_univ,smul_eq_mul,mul_one,← mul_sum] at eq
  exact eq

lemma coloring (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty J] :
    ∃ f : I → J, Fintype.card J*(collisions f).card ≤ (Fintype.card I).choose 2 := by
  have he : (∑ f : I → J, Fintype.card J*(collisions f).card) =
      ∑ _ : I → J, (Fintype.card I).choose 2 := by
    simp only [collisions,card_filter,mul_sum]
    rw [sum_comm,sum_const,card_univ,smul_eq_mul,mul_comm,← card_univ (α := I),
      ← card_powersetCard,← smul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro A ha
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ha).2
    rw [← mul_sum,← pair_mean J hij]
    congr 1
    apply sum_congr rfl
    intro f _
    have e : ¬Set.InjOn f ↑({i,j} : Finset I) ↔ f i = f j := by
      constructor
      · intro h
        by_contra hn
        apply h
        intro x hx y hy
        simp only [mem_coe,mem_insert,mem_singleton] at hx hy
        grind
      exact fun h hi => hij (hi (by simp) (by simp) h)
    simp only [e]
  obtain ⟨f,_,hf⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨f,hf⟩

omit [Fintype J] in
lemma has_pair {f : I → J} {D : Finset I} (hf : ¬ Set.InjOn f ↑D) :
    ∃ A ∈ collisions f, A ⊆ D := by
  unfold Set.InjOn at hf
  push Not at hf
  obtain ⟨i,hi,j,hj,he,hij⟩ := hf
  refine ⟨{i,j},mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,card_eq_two.mpr ⟨i,j,hij,rfl⟩⟩,?_⟩,?_⟩
  · intro h
    exact hij (h (by simp) (by simp) he)
  intro x hx
  rcases mem_insert.mp hx with rfl|h
  · exact hi
  rwa [mem_singleton.mp h]

end Cube.Compress
