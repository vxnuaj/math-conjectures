module
public import PlanarCover.Harmonic
/-! Finite threshold integration for rational voltages. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five

def step (t a : ℚ) := if t ≤ a then (1:ℚ) else 0

lemma weights (D : Finset ℚ) (p : ∀ t ∈ D, 0 < t) :
    ∃ w : ℚ → ℚ, (∀ t ∈ D, 0 ≤ w t) ∧ ∀ a ∈ D, ∑ t ∈ D, w t * step t a = a := by
  induction D using induction_on_max with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | insert a D h ih =>
    have na : a ∉ D := fun e => lt_irrefl a (h a e)
    have l := p a (mem_insert_self ..)
    obtain ⟨w,u,v⟩ := ih (fun _ e => p _ (mem_insert_of_mem e))
    have lt : ∑ t ∈ D, w t < a := by
      rcases D.eq_empty_or_nonempty with rfl|e
      · simpa using l
      obtain ⟨b,hb,m⟩ := exists_max_image D id e
      have e' : ∑ t ∈ D, w t = b := by
        rw [← v b hb] -- substitute only the right hand side
        refine sum_congr rfl fun t i => ?_
        rw [step,if_pos (show t ≤ b from m t i),mul_one]
      exact e'.trans_lt (h b hb)
    let g := fun t => if t = a then a - ∑ s ∈ D, w s else w t
    have eq (t) (i : t ∈ D) : g t = w t := if_neg (h t i).ne
    refine ⟨g,?_,?_⟩
    · intro t i
      rcases mem_insert.mp i with rfl|j
      · simp [g,lt.le]
      rw [eq _ j]
      exact u _ j
    · intro t i
      rw [sum_insert na,sum_congr (s₁ := D) (s₂ := D) rfl
        (fun s j => congrArg (· * step s t) (eq s j))]
      rcases mem_insert.mp i with rfl|j
      · rw [sum_congr (s₁ := D) (s₂ := D) (g := w) rfl
          (fun s j => by rw [step,if_pos (h s j).le,mul_one])]
        simp [g,step]
      rw [v t j,step,if_neg (h t j).not_ge,mul_zero,zero_add]

variable {V : Type} {f : V → ℚ}

structure Levels (f : V → ℚ) where
  D : Finset ℚ
  w : ℚ → ℚ
  bound : ∀ t ∈ D, 0 < t ∧ t ≤ 1
  nn : ∀ t ∈ D, 0 ≤ w t
  mass : ∑ t ∈ D, w t = 1
  recover : ∀ x, ∑ t ∈ D, w t * step t (f x) = f x

lemma levels [Fintype V] (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Nonempty (Levels f) := by
  let D := insert 1 ((univ.image f).filter fun t => 0 < t)
  have b (t) (e : t ∈ D) : 0 < t ∧ t ≤ 1 := by
    rcases mem_insert.mp e with rfl|i
    · norm_num
    obtain ⟨j,l⟩ := mem_filter.mp i
    obtain ⟨x,_,rfl⟩ := mem_image.mp j
    exact ⟨l,(h x).2⟩
  obtain ⟨w,nn,z⟩ := weights D (fun t e => (b t e).1)
  refine ⟨D,w,b,nn,?_,?_⟩
  · exact Eq.trans (sum_congr rfl (fun t e => by rw [step,if_pos (b t e).2,mul_one]))
      (z 1 (mem_insert_self ..))
  intro x
  rcases (h x).1.eq_or_lt with e|e
  · rw [← e]
    exact sum_eq_zero fun t i => by rw [step,if_neg (b t i).1.not_ge,mul_zero]
  exact z _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_image_of_mem f (mem_univ x),e⟩))

namespace Levels
variable (d : Levels f) {u v : ℚ → ℚ}

def avg (u : ℚ → ℚ) := ∑ t ∈ d.D, d.w t * u t

lemma const (a : ℚ) : d.avg (fun _ => a) = a := by
  rw [avg,← sum_mul,d.mass,one_mul]

lemma mono (h : ∀ t ∈ d.D, u t ≤ v t) : d.avg u ≤ d.avg v :=
  sum_le_sum fun t e => mul_le_mul_of_nonneg_left (h t e) (d.nn t e)

lemma agree (h : ∀ t ∈ d.D, u t = v t) : d.avg u = d.avg v :=
  sum_congr rfl fun t e => by rw [h t e]

lemma add (u v : ℚ → ℚ) : d.avg (fun t => u t + v t) = d.avg u + d.avg v := by
  simp only [avg,mul_add,sum_add_distrib]

lemma sub (u v : ℚ → ℚ) : d.avg (fun t => u t - v t) = d.avg u - d.avg v := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma scale (a : ℚ) (u : ℚ → ℚ) : d.avg (fun t => a * u t) = a * d.avg u := by
  simp only [avg,mul_sum,mul_left_comm (d.w _) a]

lemma exchange {ι : Type} (S : Finset ι) (r : ι → ℚ → ℚ) :
    d.avg (fun t => ∑ x ∈ S, r x t) = ∑ x ∈ S, d.avg (r x) := by
  simp only [avg,mul_sum]
  rw [sum_comm]

lemma convex (u : ℚ → ℚ) : d.avg u ^ 2 ≤ d.avg (fun t => u t ^ 2) := by
  have e := d.mono (u := fun t => 2*d.avg u * u t - d.avg u ^ 2) (v := fun t => u t ^ 2)
    (fun t _ => by linarith only [sq_nonneg (d.avg u - u t)])
  rw [d.sub (fun t => 2*d.avg u * u t) (fun _ => d.avg u ^ 2),d.scale,d.const] at e
  linarith only [e]

lemma descend (x y : V) :
    d.avg (fun t => if t ≤ f x ∧ f y < t then 1 else 0) = max (f x - f y) 0 := by
  rcases le_total (f x) (f y) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    exact (d.agree (v := fun _ => 0) (fun _ _ => by split <;> grind)).trans (d.const 0)
  rw [max_eq_left (sub_nonneg.mpr h)]
  have e : ∀ t ∈ d.D, (if t ≤ f x ∧ f y < t then (1:ℚ) else 0) =
      step t (f x) - step t (f y) := by
    intro t _
    unfold step
    split_ifs <;> first | norm_num1; done | grind
  rw [d.agree e,d.sub (fun t => step t (f x)) (fun t => step t (f y))]
  exact congrArg₂ (· - ·) (d.recover x) (d.recover y)

end Levels
end Cover.Voltage.Slabs
end

