import SmallCaps.VoteExamples

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

/-! The directed edge from a vote j to j+2 has weight 1-eX_i.
The directed orientation e is either +1 or -1. -/

def slab (s : Finset (Fin n)) (e j : ℝ) (g : Cube n → ℝ) :=
  E fun x => if e*plain s x = j then g x else 0

def prob (s : Finset (Fin n)) (e j : ℝ) := slab s e j (fun _ => 1)

theorem prob_nn (s : Finset (Fin n)) (e j : ℝ) : 0 ≤ prob s e j := by
  unfold prob slab E
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => by split <;> norm_num

theorem sum_edges (s : Finset (Fin n)) (e : ℝ) (x : Cube n) :
    (∑ i ∈ s, (1-e*X x i)) = s.card-e*plain s x := by
  simp [sum_sub_distrib,← mul_sum,plain]

theorem reverse_edge (he : |e|=1) {i : Fin n} (hi : i ∈ s) (q : ℝ) (x : Cube n)
    (f : Cube n → ℝ) :
    (if e*plain s x = q then (1-e*X x i)*f (flip i x) else 0) =
    (if e*plain s (flip i x) = q+2 then
      (1+e*X (flip i x) i)*f (flip i x) else 0) := by
  have h : plain s x - plain s (flip i x) = 2*X x i := by
    simpa only [plain_eq,part,if_pos hi,mul_one] using
      flip_lin (part s (fun _ => 1)) i x
  rw [X_flip,mul_neg,← sub_eq_add_neg]
  have h₁ : |e*X x i| = 1 := by
    rw [abs_mul,he,one_mul]; unfold X; split <;> simp
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h₁ with hx|hx
  · simp [hx]
  have hh : e*plain s (flip i x)=e*plain s x+2 := by
    linarith only [hx,congrArg (fun z => e*z) h]
  simp only [hh,add_left_inj]

theorem edge_sum (he : |e|=1) (s : Finset (Fin n)) (q : ℝ) (f : Cube n → ℝ) :
    slab s e q (fun x => ∑ i ∈ s, (1-e*X x i)*f (flip i x)) =
      (s.card+(q+2))*slab s e (q+2) f := by
  have h₁ (i : Fin n) (hi : i ∈ s) :
      (∑ x, if e*plain s x = q then (1-e*X x i)*f (flip i x) else 0) =
      ∑ x, if e*plain s x = q+2 then (1+e*X x i)*f x else 0 := by
    simp_rw [reverse_edge he hi q _ f]
    exact Equiv.sum_comp (flip i) (fun x => if e*plain s x = q+2 then (1+e*X x i)*f x else 0)
  have h₂ (x : Cube n) :
      (∑ i ∈ s, if e*plain s x = q+2 then (1+e*X x i)*f x else 0) =
      (s.card+(q+2))*(if e*plain s x = q+2 then f x else 0) := by
    by_cases hx : e*plain s x = q+2
    · simp only [if_pos hx,← sum_mul,sum_add_distrib,← mul_sum]
      rw [← hx]; simp [plain]
    simp [hx]
  unfold slab E
  rw [← mul_div_assoc,mul_sum]
  simp_rw [← h₂]
  have h₃ (x : Cube n) :
      (if e*plain s x = q then ∑ i ∈ s, (1-e*X x i)*f (flip i x) else 0) =
      ∑ i ∈ s, if e*plain s x = q then (1-e*X x i)*f (flip i x) else 0 := by
    by_cases h : e*plain s x = q <;> simp [h]
  simp_rw [h₃]
  rw [sum_comm,sum_congr rfl h₁,sum_comm]

theorem slab_mono {g : Cube n → ℝ}
    (h : ∀ x, e*plain s x=q → f x ≤ g x) : slab s e q f ≤ slab s e q g := by
  apply E_le
  intro x
  split
  · exact h x ‹_›
  exact le_rfl

theorem slab_smul (s : Finset (Fin n)) (e q c : ℝ) (f : Cube n → ℝ) :
    slab s e q (fun x => c*f x) = c*slab s e q f := by
  simp only [slab,← E_mul,mul_ite,mul_zero]

theorem prob_next (he : |e|=1) (s : Finset (Fin n)) (q : ℝ) :
    ((s.card:ℝ)-q)*prob s e q = (s.card+(q+2))*prob s e (q+2) := by
  rw [prob,prob,← slab_smul,← edge_sum he]
  unfold slab
  congr 1
  funext x
  split
  · next h => simp only [mul_one,sum_edges,h]
  rfl

end SmallCaps.Slice

