import SmallCaps.SliceSpill

noncomputable section
namespace SmallCaps.Slice
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

variable {p q e c L w : ℝ} {l : ℕ}

open Switch

def toll (k : ℕ) (t : ℝ) :=
  4*u (k+2)*φ (contraction t*(contraction t*t))/(contraction t^6*t^2) +
    2*exp (-4*t^2)

theorem toll_pos (k : ℕ) (t : ℝ) : 0 < toll k t := by
  have := u_pos (show 0 < k+2 by omega)
  have := φ_pos (contraction t*(contraction t*t))
  unfold toll
  positivity

theorem spill_bound (ho : Odd s.card) (ht : 8 ≤ t) (hk : t^12 ≤ (s.card:ℝ))
    (hu : normSq d = 1) :
    E (fun x => spill t (plain s x) (lin d x)) ≤ toll s.card t := by
  apply (spill_sum ho hu (by linarith)).trans
  apply add_le_add_left
  let c := contraction t
  have hc : 0 < c := (by norm_num : (0:ℝ)<3/4).trans_le (contraction_pos ht)
  have hp : 0 < t := by linarith
  have hz : 0 < c*(c*t) := by positivity
  have hh : premium (c*(c*t)) ≤ 2*φ (c*(c*t))/(c*(c*t))^2 := by
    have := φ_pos (c*(c*t))
    apply (premium_squeeze hz.le).2.trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  have h := (near_center ho ht hk hu.le).trans
    (mul_le_mul_of_nonneg_left hh (u_pos (by omega)).le)
  change _ ≤ 4*u _*φ (c*(c*t))/(c^6*t^2)
  unfold c at *
  field_simp at h ⊢
  linarith only [h]

theorem spill_signed (ho : Odd s.card) (ht : 8 ≤ t) (hk : t^12 ≤ (s.card:ℝ))
    (d w : Vec n) (hu : normSq w = 1) :
    E (fun x => spill t (block s d x) (lin w x)) ≤ toll s.card t := by
  let v := fun i => w i*sg (d i)
  have hv : normSq v = 1 := by
    simp only [normSq,v,mul_pow,show ∀ i, sg (d i)^2=1 by
      intro i; unfold sg; split <;> norm_num,mul_one]
    exact hu
  have h (x : Cube n) : lin w (reflect d x) = lin v x := by
    simp only [v,lin,X_reflect,mul_assoc]
  unfold E
  rw [← Equiv.sum_comp (reflect d)]
  simp only [block_reflect,h]
  exact spill_bound ho ht hk hv

theorem level_one (ho : Odd s.card) (ht : 8 ≤ t) (hk : t^12 ≤ (s.card:ℝ))
    (hf : bounded f) (d : Vec n) :
    W (fun x => f x-sg (block s d x)) ≤ (t*voteCost f s d+toll s.card t)^2 := by
  let F := fun x => sg (block s d x) - f x
  have he : W (fun x => f x-sg (block s d x)) = W F := by
    have hi (i : Fin n) : coeff (fun x => f x-sg (block s d x)) i = -coeff F i := by
      unfold F coeff
      simp only [sub_mul,E_sub,neg_sub]
    simp only [W,normSq,hi,neg_sq]
  rw [he]
  by_cases hw : 0 < W F
  · obtain ⟨hu,hm⟩ := normalize hw
    have h := (E_le fun x => spill_majorize (hf x) t (block s d x)
      (lin (direction F) x)).trans (spill_signed ho ht hk d _ hu)
    rw [E_sub,E_mul] at h
    change E (fun x => F x*lin (direction F) x)-t*voteCost f s d ≤ _ at h
    rw [hm] at h
    exact (sq_sqrt hw.le).ge.trans (pow_le_pow_left₀ (sqrt_nonneg _)
      (by linarith only [h] : √(W F) ≤ t*voteCost f s d + toll s.card t) 2)
  exact (le_of_not_gt hw).trans (sq_nonneg _)

end SmallCaps.Slice

