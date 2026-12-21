import ForkMeans
/-! A fork has at most three possible states. Its two means determine
the joint law, even on the boundary. -/
noncomputable section
open Finset Real
namespace Mass.Hierarchy
open Info

theorem affineOnThree {c : ℤ} (h : c ∈ two) (φ : ℤ × ℤ → ℝ) :
    ∃ a b d : ℝ, ∀ p ∈ choices c, φ p = a + b * p.1 + d * p.2 := by
  rcases binary.mp h with rfl|rfl
  · refine ⟨φ (0,0),φ (1,0)-φ (0,0),φ (0,1)-φ (0,0),?_⟩
    rintro ⟨x,y⟩ hp
    simp only [mem_choices,bounds,into] at hp
    rcases (show x = 0 ∧ y = 0 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega)
      with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> push_cast <;> ring
  refine ⟨φ (1,0)+φ (0,1)-φ (1,1),φ (1,1)-φ (0,1),φ (1,1)-φ (1,0),?_⟩
  rintro ⟨x,y⟩ hp
  simp only [mem_choices,bounds,into] at hp
  rcases (show x = 1 ∧ y = 1 ∨ x = 1 ∧ y = 0 ∨ x = 0 ∧ y = 1 by omega)
    with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> dsimp <;> push_cast <;> ring

variable {α β : Type} {B : Finset α} {p : α → ℝ} {T : Finset β} {q : β → ℝ}
  {f : α → ℤ × ℤ} {g : β → ℤ × ℤ} {c : ℤ}

theorem expectedPair (hp : OnSet B p) (d : ∀ i ∈ B, f i ∈ choices c)
    {φ : ℤ × ℤ → ℝ} {a b k : ℝ}
    (h : ∀ x ∈ choices c, φ x = a + b * x.1 + k * x.2) :
    ∑ i ∈ B, p i * φ (f i) =
      a + b * (∑ i ∈ B, p i * ((f i).1:ℝ)) + k * (∑ i ∈ B, p i * ((f i).2:ℝ)) := by
  rw [sum_congr rfl (fun i hi => congrArg (p i * ·) (h _ (d i hi)))]
  simp only [mul_add,sum_add_distrib,← sum_mul,hp.norm,one_mul]
  simp_rw [mul_left_comm _ b,mul_left_comm _ k,← mul_sum]

theorem sameThree (hc : c ∈ two) (hp : OnSet B p) (hq : OnSet T q)
    (d : ∀ i ∈ B, f i ∈ choices c) (e : ∀ j ∈ T, g j ∈ choices c)
    (m : ∑ i ∈ B, p i * ((f i).1:ℝ) = ∑ j ∈ T, q j * ((g j).1:ℝ))
    (n : ∑ i ∈ B, p i * ((f i).2:ℝ) = ∑ j ∈ T, q j * ((g j).2:ℝ)) :
    push B p f = push T q g := by
  apply pushTest
  intro φ
  obtain ⟨a,b,k,h⟩ := affineOnThree hc φ
  rw [expectedPair hp d h,expectedPair hq e h,m,n]

theorem recover (hp : OnSet B p) (u v : ℝ)
    (e : push B p (pairBits u v ∘ f) = push T q (pairBits u v ∘ g)) : push B p f = push T q g := by
  let r := Function.invFun (pairBits u v)
  have h := pushSame hp e r
  have a (y) : r (pairBits u v y) = y := Function.leftInverse_invFun (pairBits_inj u v) y
  simpa only [Function.comp_def,a] using h

end Mass.Hierarchy
