import SmallCaps.MassOffers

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

def twos (s : ℝ) := ⌊1/12*s^4⌋₊

theorem twos_count (ht : Tendsto sₙ F atTop) :
    Tendsto (fun i => (twos (sₙ i):ℝ)/sₙ i^4) F (𝓝 (1/12)) :=
  round_floor ((tendsto_pow_atTop (by decide : 4≠0)).comp ht) (by norm_num)

theorem twos_toll (ht : Tendsto sₙ F atTop) :
    Tendsto (fun i => toll (twos (sₙ i)) 2/sₙ i^4) F (𝓝 1) := by
  have hh := (twos_count ht).mul_const (charge 2)
  rw [show 1/12*charge 2=1 by norm_num [charge]] at hh
  apply hh.congr'
  filter_upwards with i
  rw [toll,div_mul_eq_mul_div]

theorem twos_err (s : ℝ) : 0 ≤ s^4-toll (twos s) 2 ∧ s^4-toll (twos s) 2 ≤ 12 := by
  rw [toll,show charge 2=12 by norm_num [charge],twos]
  constructor
  · linarith only [Nat.floor_le (show 0 ≤ 1/12*s^4 by positivity)]
  linarith only [Nat.lt_floor_add_one (1/12*s^4)]

theorem Anchor.frontR (ha : Anchor false xₙ yₙ sₙ kₙ F)
    (hu : ∀ᶠ i in F, xₙ i-kₙ i=yₙ i) :
    Tendsto (fun i => shiftR (xₙ i) (kₙ i) (twos (sₙ i)) 2/
      (1^2*adjustT (xₙ i) (kₙ i) (sₙ i))) F (𝓝 0) := by
  have he : ∀ᶠ i in F, |sₙ i^4-(toll (twos (sₙ i)) 2-(xₙ i-kₙ i))| ≤ 14 := by
    filter_upwards [ha.err] with i hi
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hi.1,twos_err (sₙ i)])
  have hh := (bounded_over ((tendsto_pow_atTop (by decide : 2≠0)).comp ha.grow) he).mul
    ((ha.lag (twos_toll ha.grow)).const_add 1)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0),ha.width,ha.equation,
    hu,ha.top.eventually (eventually_gt_atTop 0)] with i hi hd he hf hx
  change xₙ i*yₙ i=sₙ i^8 at he
  have hy := hd.1
  simp only [adjustT,shiftR,hf,Function.comp_apply,one_pow,one_mul]
  rw [show xₙ i=sₙ i^8/yₙ i from (eq_div_iff hy.ne').mpr he]
  field_simp
  ring

theorem front_samples (ha : Anchor false xₙ yₙ sₙ kₙ F)
    (hu : ∀ᶠ i in F, xₙ i-kₙ i=yₙ i) :
    ∃ rₙ δₙ : ι → ℝ, Samples false xₙ kₙ (fun i => twos (sₙ i)) (fun _ => 2) rₙ δₙ F ∧
      Tendsto (fun i => xₙ i*√(twos (sₙ i):ℝ)*|δₙ i| / sₙ i^4) F (𝓝 0) := by
  have hm := ha.center (twos_toll ha.grow)
  have hj : ∀ᶠ i in F, 0 < twos (sₙ i) :=
    floor_large ((tendsto_pow_atTop (by decide : 4≠0)).comp ha.grow) (by norm_num) 1
  have hs := ((hm.const_sub (((2:ℕ):ℝ)^2)).div_const (1^2))
  obtain ⟨U,V,hU,hV,hp⟩ := design ha.top hj
    (Eventually.of_forall fun _ => (le_rfl : 2 ≤ (2:ℕ))) (Eventually.of_forall fun _ => le_rfl)
    ha.nonzero ha.shift_lim (tendsto_const_nhds (x := ((2:ℕ):ℝ)/1)) (by norm_num)
    hs (by norm_num) (ha.frontR hu)
  refine ⟨_,_,build_samples ha.top ha.parity ha.shift_lim hU hV hm hp,?_⟩
  rw [neg_zero,zero_div] at hV
  have hh := hV.abs.div (twos_count ha.grow).sqrt (by positivity)
  rw [abs_zero,zero_div] at hh
  apply hh.congr'
  filter_upwards [ha.grow.eventually (eventually_gt_atTop 0),ha.width,ha.equation,
    hu,hj] with i hi hd he hf hl
  change xₙ i*yₙ i=sₙ i^8 at he
  have hy := hd.1
  have ht : 0 < (twos (sₙ i):ℝ) := by positivity
  have hr := sqrt_pos.mpr ht
  simp only [Pi.div_apply,adjustT,hf,mul_one,abs_div,abs_mul,abs_of_pos ht,abs_of_pos hy,
    abs_of_nonneg (sq_nonneg (sₙ i))]
  rw [sqrt_div ht.le,show √(sₙ i^4)=sₙ i^2 by rw [show 4=2*2 by rfl,pow_mul,
    sqrt_sq (sq_nonneg _)],show xₙ i=sₙ i^8/yₙ i from (eq_div_iff hy.ne').mpr he]
  field_simp
  rw [sq_sqrt ht.le]


theorem front_offer [F.IsCountablyGenerated] (ha : Anchor false xₙ yₙ sₙ kₙ F)
    (hu : ∀ᶠ i in F, xₙ i-kₙ i=yₙ i) (hc : 0 < c) :
    ∀ᶠ i in F, Offers false (xₙ i) ((1+c)*(4/3*sₙ i^4)) := by
  obtain ⟨r,d,hs,hd⟩ := front_samples ha hu
  have ht := ((twos_toll ha.grow).const_mul (4/3)).add
    ((hd.div hs.project one_ne_zero).const_mul 4)
  rw [mul_one,zero_div,mul_zero,add_zero] at ht
  apply hs.offer (ha.grow.eventually (eventually_gt_atTop 0) |>.mono
    (fun i hi => show 0 < sₙ i^4 by positivity)) ht (by norm_num) _ hc
  filter_upwards [hs.fits,hs.project.eventually_const_lt zero_lt_one,
    ha.grow.eventually (eventually_gt_atTop 0)] with i hi hp hg
  have hx := hi.pos
  have hm := moment_hi (dir_full (trial (kₙ i) (twos (sₙ i)) 2 (d i))
    (walkVec (kₙ i) (twos (sₙ i)) 2)).1
  have hs' : 0 ≤ motion (kₙ i) (twos (sₙ i)) 2 (d i) := sigma_nn _ _
  simp only [total,Bool.false_eq_true,if_false,walk_toll,add_div,Pi.div_apply]
  apply add_le_add (by exact le_of_eq (mul_div_assoc _ _ _)) _
  rw [mul_assoc (4*xₙ i)]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right hs' hm).trans (hi.move hp))
    (show 0 ≤ 4*xₙ i by positivity)) (by positivity)).trans
  exact le_of_eq (by ring)

end SmallCaps.Grid

