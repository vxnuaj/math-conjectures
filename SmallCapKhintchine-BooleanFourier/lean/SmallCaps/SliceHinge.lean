import SmallCaps.FlipAverage

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

def hinge (p a t : ℝ) := max (max (2*(p-t)) (p-t+|a|)) 0

theorem hinge_eq (p a t : ℝ) :
    hinge p a t = max (p+a-t) 0 + max (p-a-t) 0 := by
  unfold hinge
  rw [abs_eq_max_neg]
  grind

theorem hinge_support (p a t : ℝ) (_hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ r : ℝ, ∀ z, c*hinge p a t + r*(z-c*p) ≤ hinge z a (c*t) := by
  unfold hinge
  rcases le_total (max (2*(p-t)) (p-t+|a|)) 0 with h|h
  · rw [max_eq_right h]
    exact ⟨0,fun z => by rw [mul_zero,zero_mul,add_zero]; exact le_max_right _ _⟩
  rw [max_eq_left h]
  rcases le_total (2*(p-t)) (p-t+|a|) with h'|h'
  · rw [max_eq_right h']
    refine ⟨1,fun z => le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))⟩
    linarith only [mul_le_of_le_one_left (abs_nonneg a) hc']
  rw [max_eq_left h']
  exact ⟨2,fun z => le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))⟩

def head (s : Finset (Fin n)) (d : Vec n) := lin (part s d)
def tail (s : Finset (Fin n)) (d : Vec n) (x : Cube n) := lin d x-head s d x
def test (s : Finset (Fin n)) (d : Vec n) (t : ℝ) (x : Cube n) :=
  hinge (head s d x) (tail s d x) t

theorem head_flip {i : Fin n} (hi : i ∈ s) (d : Vec n) (x : Cube n) :
    head s d (flip i x) = head s d x-2*d i*X x i := by
  have h := flip_lin (part s d) i x
  rw [show part s d i = d i from if_pos hi] at h
  unfold head
  linarith only [h]

theorem tail_flip {i : Fin n} (hi : i ∈ s) (d : Vec n) (x : Cube n) :
    tail s d (flip i x) = tail s d x := by
  rw [tail,tail,head_flip hi]
  linarith only [flip_lin d i x]

theorem head_average (hd : ∑ i ∈ s, d i = 0) (_he : |e|=1) (x : Cube n) :
    (∑ i ∈ s, (1-e*X x i)*head s d (flip i x)) =
      (s.card-e*plain s x-2)*head s d x := by
  have h₁ (i) (hi : i ∈ s) :
      (1-e*X x i)*head s d (flip i x) =
      (1-e*X x i)*head s d x - 2*(d i*X x i-e*d i) := by
    rw [head_flip hi]
    unfold X
    split <;> ring
  rw [sum_congr rfl h₁,sum_sub_distrib,← sum_mul,sum_edges,← mul_sum,sum_sub_distrib,← mul_sum,
    hd,head,lin_part]
  ring

theorem test_average (hd : ∑ i ∈ s, d i = 0) (he : |e|=1) (x : Cube n)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hw : (s.card-e*plain s x)*c = s.card-e*plain s x-2) (t : ℝ) :
    (s.card-e*plain s x-2)*test s d t x ≤
      ∑ i ∈ s, (1-e*X x i)*test s d (c*t) (flip i x) := by
  obtain ⟨r,hr⟩ := hinge_support (head s d x) (tail s d x) t hc hc'
  have h₁ (i) (hi : i ∈ s) :
      (1-e*X x i)*(c*test s d t x) +
        r*((1-e*X x i)*head s d (flip i x)-(1-e*X x i)*(c*head s d x)) ≤
        (1-e*X x i)*test s d (c*t) (flip i x) := by
    have h₀ : 0 ≤ 1-e*X x i := by
      apply sub_nonneg.mpr
      apply (le_abs_self _).trans
      rw [abs_mul,he,one_mul]
      unfold X; split <;> norm_num
    unfold test
    rw [tail_flip hi]
    linarith only [mul_le_mul_of_nonneg_left (hr (head s d (flip i x))) h₀]
  have h₂ := sum_le_sum h₁
  rw [sum_add_distrib,← sum_mul,sum_edges,← mul_sum,sum_sub_distrib,head_average hd he x,
      ← sum_mul,sum_edges] at h₂
  rw [← hw] at h₂ ⊢
  linarith only [h₂]

end SmallCaps.Slice

