import SmallCaps.MassSparse

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}
variable {jₙ lₙ mₙ : ι → ℕ} {δₙ νₙ : ι → ℝ}

theorem odd_eval : 2/3*(1*oddRoot^4)+
    2*((|-1/(4*oddRoot^2*oddRoot)| / 1)/1)^2 = oddCost := by
  have he := oddRoot_pos
  rw [oddCost,div_one,div_one,sq_abs]
  field_simp
  linarith only [oddRoot_pow]

theorem odd_offer [F.IsCountablyGenerated] (ha : Anchor true xₙ yₙ sₙ kₙ F)
    (hc : 0 < c) :
    ∀ᶠ i in F, Offers true (xₙ i) ((1+c)*(oddCost*sₙ i^4)) := by
  obtain ⟨l,r,d,hs,hl,hd⟩ := sparse_samples ha (show 0 < (1:ℕ) by decide) oddRoot_pos
    (r:=1) (fun _ h => ha.oddR (toll_lim ha.grow h 1))
  have ht := ((toll_lim ha.grow hl 1).const_mul (2/3)).add
    (((hd.div hs.project one_ne_zero).pow 2).const_mul 2)
  rw [Nat.cast_one,odd_eval] at ht
  apply hs.offer (ha.grow.eventually (eventually_gt_atTop 0) |>.mono
    (fun i hi => show 0 < sₙ i^4 by positivity)) ht oddCost_pos _ hc
  filter_upwards [hs.fits,hs.project.eventually_const_lt zero_lt_one,
    ha.width,ha.grow.eventually (eventually_gt_atTop 0),ha.equation]
    with i hi hp hw hg he
  have hx := hi.pos
  have hy := hw.1
  have hm := hi.move_sq hp
  rw [Nat.cast_one,one_mul] at hm
  simp only [total,if_true,walk_toll,add_div]
  apply add_le_add (by exact le_of_eq (mul_div_assoc _ _ _)) _
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*xₙ i by positivity)) (by positivity)).trans
  change xₙ i*yₙ i^2=sₙ i^10 at he
  have hq : xₙ i=sₙ i^10/yₙ i^2 := (eq_div_iff (by positivity)).mpr he
  rw [Pi.div_apply,hq,div_pow,div_pow,mul_pow,sq_abs]
  apply le_of_eq
  field_simp

theorem even_eval : 4/3*0+
    4*((|-(1+(2*evenRoot^4)^2)/(4*evenRoot^2*evenRoot)| / 2)*(1+2*0)/1)=evenCost := by
  have he := evenRoot_pos
  rw [evenCost,abs_div,abs_neg,abs_of_pos (by positivity),abs_of_pos (by positivity)]
  field_simp
  linarith only [evenRoot_pow]

theorem center_scale (hs : Samples o xₙ kₙ jₙ lₙ rₙ δₙ F)
    (ht : Tendsto (fun i => sₙ i^2/xₙ i) F (𝓝 0))
    (hg : Tendsto sₙ F atTop) (hl : Tendsto (fun i => (lₙ i:ℝ)/sₙ i) F (𝓝 b)) :
    Tendsto (fun i => (lₙ i:ℝ)/√(center (kₙ i) (jₙ i) (lₙ i))) F (𝓝 0) := by
  have hh := hl.mul (ht.div hs.ratio one_ne_zero).sqrt
  rw [zero_div,sqrt_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [hs.fits,hg.eventually (eventually_gt_atTop 0)] with i hi hu
  rw [Pi.div_apply,div_div_div_cancel_right₀ hi.pos.ne',sqrt_div (sq_nonneg _),sqrt_sq hu.le,
    div_mul_div_cancel₀ hu.ne']

theorem back_offer [F.IsCountablyGenerated] (ha : Anchor false xₙ yₙ sₙ kₙ F)
    (hu : ∀ᶠ i in F, xₙ i-kₙ i= -yₙ i)
    (hc : 0 < c) :
    ∀ᶠ i in F, Offers false (xₙ i) ((1+c)*(evenCost*sₙ i^5)) := by
  obtain ⟨l,r,d,hs,hl,hd⟩ := sparse_samples ha (show 0 < (2:ℕ) by decide) evenRoot_pos
    (r:=1+((2:ℕ)*evenRoot^4)^2) (fun _ h => ha.backR (toll_lim ha.grow h 2) hu)
  have he := center_scale hs (ha.small (by decide : 2<8)) ha.grow hl
  have ht := (((toll_lim ha.grow hl 2).div_atTop ha.grow).const_mul (4/3)).add
    (((hd.mul ((he.const_mul 2).const_add 1)).div hs.project one_ne_zero).const_mul 4)
  rw [Nat.cast_ofNat,even_eval] at ht
  apply hs.offer (ha.grow.eventually (eventually_gt_atTop 0) |>.mono
    (fun i hi => show 0 < sₙ i^5 by positivity)) ht evenCost_pos _ hc
  filter_upwards [hs.fits,hs.project.eventually_const_lt zero_lt_one,
    ha.width,ha.grow.eventually (eventually_gt_atTop 0),ha.equation]
    with i hi hp hw hg he
  have hx := hi.pos
  have hy := hw.1
  simp only [total,Bool.false_eq_true,if_false,walk_toll,add_div]
  apply add_le_add (by apply le_of_eq; ring) _
  rw [mul_assoc (4*xₙ i)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hi.directed hp)
    (show 0 ≤ 4*xₙ i by positivity)) (by positivity)).trans
  change xₙ i*yₙ i=sₙ i^8 at he
  have hq : xₙ i=sₙ i^8/yₙ i := (eq_div_iff hy.ne').mpr he
  rw [Pi.div_apply,hq,mul_div_assoc (2:ℝ)]
  apply le_of_eq
  field_simp

end SmallCaps.Grid

