import SmallCaps.SliceTransfer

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

def forward (d : Vec n) (t : ℝ) (x : Cube n) := max (lin d x-t) 0

theorem gaussian_bound (hd : normSq d ≤ 1) (ht : 263/60 ≤ t) :
    2*E (forward d t) ≤ premium t := by
  have ht' : 0 ≤ t := by linarith
  by_cases he : normSq d = 0
  · have hz : d = 0 := by
      funext i
      have hi : d i^2 ≤ 0 := by
        rw [← he]; exact single_le_sum (f:=fun j => d j^2)
          (fun j _ => sq_nonneg (d j)) (mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))
    have h : forward d t = (fun _ => 0) := by
      ext x
      simp [forward,hz,lin,max_eq_right (neg_nonpos.mpr ht')]
    rw [h,E_const,mul_zero]
    exact (premium_pos ht').le
  have hp : 0 < normSq d := (show 0 ≤ normSq d by unfold normSq; positivity).lt_of_ne (Ne.symm he)
  let r := √(normSq d)
  let w : Vec n := fun i => d i / r
  have hr : 0 < r := sqrt_pos_of_pos hp
  have hr' : r ≤ 1 := sqrt_le_one.mpr hd
  have hw : normSq w = 1 := by
    simp only [w,normSq,div_pow,← sum_div]
    exact (div_eq_one_iff_eq (sq_pos_of_pos hr).ne').mpr (sq_sqrt hp.le).symm
  have h := Tilt.strict_call hw ht
  rw [normal_call ht'] at h
  have hm : E (forward d t) ≤ E (forward w t) := by
    apply E_le
    intro x
    have hx : lin w x = lin d x/r := by simp [lin,w,div_mul_eq_mul_div,sum_div]
    unfold forward
    rw [hx]
    by_cases hz : lin d x ≤ t
    · rw [max_eq_right (sub_nonpos.mpr hz)]; exact le_max_right _ _
    gcongr
    exact le_div_iff₀ hr |>.mpr (mul_le_of_le_one_right (by linarith) hr')
  unfold forward at hm ⊢
  unfold premium
  linarith only [h,hm]

def reverseTail (s : Finset (Fin n)) : Equiv.Perm (Cube n) :=
  reflect (fun i => if i ∈ s then 1 else -1)

theorem reverse_X (s : Finset (Fin n)) (x : Cube n) (i : Fin n) :
    X (reverseTail s x) i = if i ∈ s then X x i else -X x i := by
  by_cases hi : i ∈ s <;> simp [reverseTail,X_reflect,hi,sg]

theorem reverse_plain (s : Finset (Fin n)) (x : Cube n) :
    plain s (reverseTail s x) = plain s x :=
  sum_congr rfl (fun _ hi => (reverse_X _ _ _).trans (if_pos hi))

theorem reverse_lin (s : Finset (Fin n)) (d : Vec n) (x : Cube n) :
    lin d (reverseTail s x) = head s d x-tail s d x := by
  rw [tail,head,lin_part,lin,lin]
  have h (i : Fin n) : d i * X (reverseTail s x) i =
      2*(if i ∈ s then d i*X x i else 0)-d i*X x i := by
    rw [reverse_X]; split <;> ring
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,sum_ite_mem,univ_inter]
  ring

theorem test_pair (s : Finset (Fin n)) (d : Vec n) (t : ℝ) (x : Cube n) :
    test s d t x = forward d t x + forward d t (reverseTail s x) := by
  rw [test,hinge_eq,forward,forward,reverse_lin,tail,add_sub_cancel]

theorem test_call (s : Finset (Fin n)) (d : Vec n) (t : ℝ) :
    E (test s d t) = 2*E (forward d t) := by
  simp only [E,test_pair,sum_add_distrib,Equiv.sum_comp]
  ring

theorem slab_pair (s : Finset (Fin n)) (d : Vec n) (t : ℝ) :
    slab s 1 1 (test s d t) = 2*slab s 1 1 (forward d t) := by
  let g := fun x => if 1*plain s x = 1 then forward d t x else 0
  have h (x : Cube n) : (if 1*plain s x = 1 then test s d t x else 0) =
      g x + g (reverseTail s x) := by
    simp only [g,reverse_plain,test_pair]
    split <;> simp
  unfold slab
  simp_rw [h]
  rw [E_add,E, E, Equiv.sum_comp]
  change E g + E g = 2*E g
  ring

theorem central_call (hd : ∑ i ∈ s, d i = 0) (ho : Odd s.card) (ht : 0 ≤ t)
    (hs : 1 < s.card) (hL : L ≤ s.card) (hL' : 0 < L)
    (hc : 0 ≤ c) (hc' : c*(s.card+1) ≤ s.card-L) (ht' : 263/60 ≤ c*t)
    (hu : normSq d ≤ 1) :
    c*(1-s.card/L^2)*(2*slab s 1 1 (forward d t)) ≤ u (s.card+2)*premium (c*t) := by
  rw [← slab_pair]
  apply (transfer hd ho ht hs hL hL' hc hc').trans
  rw [test_call]
  exact mul_le_mul_of_nonneg_left (gaussian_bound hu ht') (u_pos (by omega)).le

end SmallCaps.Slice

