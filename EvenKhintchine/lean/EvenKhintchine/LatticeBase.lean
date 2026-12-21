import EvenKhintchine.Strip
import EvenKhintchine.Binomial

/-! Exchangeability and summation by parts on the even sign lattice. -/
noncomputable section
namespace EK.Lattice
open Real Set Finset Cube
variable {m : ℕ} {f g : ℝ → ℝ}

def walk (s : Signs m) := ∑ i, sign (s i)

def atZero (m : ℕ) := avg (fun s : Signs m => if walk s = 0 then (1:ℝ) else 0)
def off (m : ℕ) (f : ℝ → ℝ) :=
  avg (fun s : Signs m => if walk s = 0 then 0 else f |walk s|)

theorem walk_step (s : Signs m) (b : Bool) :
    walk (Fin.cons b s) = sign b + walk s := by simp [walk,Fin.sum_univ_succ]

theorem walk_gap (he : Even m) (s : Signs m) (h : walk s ≠ 0) : 2 ≤ |walk s| := by
  obtain ⟨t,rfl⟩ := (signs m).surjective s
  have hh (i : Fin m) : sign (signs m t i) = 1-2*(if i ∈ t then (1:ℝ) else 0) := by
    by_cases h : i ∈ t <;> norm_num [sign, signs,h]
  have ht : walk (signs m t) = (m:ℝ)-2*#t := by
    simp only [walk,hh,sum_sub_distrib,← mul_sum,sum_boole,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,filter_mem_eq_inter,Finset.univ_inter]
  rw [ht] at h ⊢
  obtain ⟨j,hj⟩ := he
  have hh : (m:ℝ)=↑j+↑j := by exact_mod_cast hj
  rcases lt_trichotomy j #t with hl|hl|hl
  · have hx : (j:ℝ)+1 ≤ #t := by exact_mod_cast hl
    exact le_trans (by linarith) (neg_le_abs _)
  · rw [hl] at hh;exfalso;apply h;linarith
  · have hx : (#t:ℝ)+1 ≤ j := by exact_mod_cast hl
    exact le_trans (by linarith) (le_abs_self _)

theorem off_add (m : ℕ) (f g : ℝ → ℝ) :
    off m (fun k => f k+g k) = off m f+off m g := by
  rw [off,off,off,← avg_add];apply avg_congr;intro s;split <;> simp

theorem off_sub (m : ℕ) (f g : ℝ → ℝ) :
    off m (fun k => f k-g k) = off m f-off m g := by
  rw [off,off,off,← avg_sub];apply avg_congr;intro s;split <;> simp

theorem off_mul (m : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    off m (fun k => c*f k) = c*off m f := by
  rw [off,off,← avg_mul];apply avg_congr;intro s;split <;> simp

theorem off_mono (he : Even m) (h : ∀ k, 2 ≤ k → f k ≤ g k) : off m f ≤ off m g := by
  apply avg_mono
  intro s
  split
  · exact le_rfl
  · next hs => exact h _ (walk_gap he s hs)

theorem off_congr (he : Even m) (h : ∀ k, 2 ≤ k → f k = g k) : off m f = off m g :=
  le_antisymm (off_mono he fun k hk => (h k hk).le) (off_mono he fun k hk => (h k hk).ge)

theorem off_nn (he : Even m) (h : ∀ k, 2 ≤ k → 0 ≤ f k) : 0 ≤ off m f := by
  apply avg_nn
  intro s
  split
  · exact le_rfl
  · next hs => exact h _ (walk_gap he s hs)

theorem split_avg (he : Even m) (f g : ℝ → ℝ) (z : ℝ) (hz : f 0 = z)
    (hh : ∀ x, 2 ≤ |x| → f x = g |x|) :
    avg (fun s : Signs m => f (walk s)) = atZero m*z + off m g := by
  rw [atZero,off,← avg_mul',← avg_add]
  apply avg_congr
  intro s
  split
  · next hs => simp [hs,hz]
  · next hs => simp [hh _ (walk_gap he s hs)]

theorem avg_exchange (g : ℝ → ℝ) (i j : Fin m) :
    avg (fun s : Signs m => sign (s i) * g (walk s)) =
      avg (fun s : Signs m => sign (s j) * g (walk s)) := by
  rw [avg,avg]
  congr 1
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl Bool))
  intro s
  have h : walk (s ∘ Equiv.swap i j) = walk s :=
    Equiv.sum_comp (Equiv.swap i j) (fun k => sign (s k))
  change _ = sign (s (Equiv.swap i j j))*g (walk (s ∘ Equiv.swap i j))
  rw [h,Equiv.swap_apply_right]

theorem exchange (g : ℝ → ℝ) (m : ℕ) :
    avg (fun s : Signs (m+1) => walk s * g (walk s)) =
      ((m:ℝ)+1)*avg (fun s : Signs m => (g (1+walk s)-g (-1+walk s))/2) := by
  have h (s : Signs (m+1)) : walk s * g (walk s) = ∑ i, sign (s i) * g (walk s) := by
    simp only [← sum_mul];rfl
  have hh (i : Fin (m+1)) := avg_exchange g i 0
  simp only [h,avg_sum,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [avg_step]
  simp [walk_step,sign,sub_eq_add_neg]

def oddify (g : ℝ → ℝ) (x : ℝ) := if x < 0 then -g (-x) else g x

theorem exchange_off (he : Even m) (g : ℝ → ℝ) :
    ((m:ℝ)+1)*off m (fun k => g (k+1)-g (k-1)) + 2*m*atZero m*g 1 =
      off m (fun k => (k+1)*g (k+1)+(k-1)*g (k-1)) := by
  let h := oddify g
  let f := fun x => (1+x)*h (1+x)+(-1+x)*h (-1+x)
  let d := fun x => h (1+x)-h (-1+x)
  have hf := split_avg he f (fun k => (k+1)*g (k+1)+(k-1)*g (k-1)) (2*g 1)
    (by norm_num [f,h,oddify];ring) (by
      intro x hx
      rcases le_or_gt 0 x with hx'|hx'
      · rw [abs_of_nonneg hx'] at hx ⊢
        simp only [f,h,oddify,if_neg (by linarith : ¬ 1+x<0),if_neg (by linarith : ¬ -1+x<0)]
        ring_nf
      rw [abs_of_neg hx'] at hx ⊢
      simp only [f,h,oddify,if_pos (by linarith : 1+x<0),if_pos (by linarith : -1+x<0)]
      ring_nf)
  have hd := split_avg he d (fun k => g (k+1)-g (k-1)) (2*g 1)
    (by norm_num [d,h,oddify];ring) (by
      intro x hx
      rcases le_or_gt 0 x with hx'|hx'
      · rw [abs_of_nonneg hx'] at hx ⊢
        simp only [d,h,oddify,if_neg (by linarith : ¬ 1+x<0),if_neg (by linarith : ¬ -1+x<0)]
        ring_nf
      rw [abs_of_neg hx'] at hx ⊢
      simp only [d,h,oddify,if_pos (by linarith : 1+x<0),if_pos (by linarith : -1+x<0)]
      ring_nf)
  have hh := exchange h m
  rw [avg_step] at hh
  simp only [walk_step,sign,if_true,Bool.false_eq_true,if_false,div_eq_mul_inv,avg_mul'] at hh
  change avg (fun s : Signs m => f (walk s))*2⁻¹ =
    ((m:ℝ)+1)*(avg (fun s : Signs m => d (walk s))*2⁻¹) at hh
  rw [hf,hd] at hh
  linarith only [hh]


theorem off_first (he : Even m) :
    off m (fun k => k) = m*atZero m := by
  have hh := exchange_off he (fun _ => 1)
  have h0 : off m (fun _ => 1-1) = 0 := by simp [off,avg]
  have h1 : off m (fun k => (k+1)*1+(k-1)*1) = 2*off m (fun k => k) := by
    rw [← off_mul];apply off_congr he;intro _ _;ring
  rw [h0,h1] at hh
  linarith

theorem zero_pos (hm : 2 ≤ m) (he : Even m) : 0 < atZero m := by
  have h1 : 0 < off m (fun k => k) := by
    have h0 : walk (fun _ : Fin m => true) = (m:ℝ) := by simp [walk,sign]
    rw [off,avg]
    apply div_pos _ (by positivity)
    refine sum_pos' (fun i _ => by split <;> positivity) ⟨fun _ => true,mem_univ _,?_⟩
    rw [h0,if_neg (by positivity)];positivity
  rw [off_first he] at h1
  exact pos_of_mul_pos_right h1 (by positivity)

theorem off_bound (he : Even m) (hh : ∀ x, 1 ≤ x → 0 ≤ f x) :
    off m (fun k => f (k-1)-f (k+1)) ≤ 2*atZero m*f 1 := by
  have h1 := exchange_off he f
  have h2 := off_nn he (f:=fun k => (k+1)*f (k+1)+(k-1)*f (k-1)) (by
    intro k hk
    exact add_nonneg (mul_nonneg (by linarith) (hh _ (by linarith)))
      (mul_nonneg (by linarith) (hh _ (by linarith))))
  have h3 : 0 ≤ atZero m := avg_nn fun s => by split <;> norm_num
  rw [off_sub] at h1 ⊢
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)+1)
  linarith only [h1,h2,mul_nonneg h3 (hh 1 le_rfl)]
end EK.Lattice
