import SmallCaps.Override

noncomputable section
namespace SmallCaps.Large
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

open Switch
variable {i : Fin n} {p q c L ρ : ℝ} {w : Vec n}

theorem cap_one (hf : bounded f) (i : Fin n) : |coeff f i| ≤ 1 :=
  sub_nonneg.mp ((sq_nonneg _).trans (square_probe hf i))

theorem strict_ratio (hf : bounded f) (hb : 3/4 < |coeff f i|)
    (hu : |coeff f i| < 1) :
    normSq (rem f i) < 3*(1-|coeff f i|)/4 := by
  by_contra! h
  have hl := cost_bound hf i
  have hx : lossY (rem f i) < 1/16 := by linarith only [h,hb,hl]
  have H : Tight (rem f i) (1-|coeff f i|) :=
    ⟨sub_pos.mpr hu,fun j => (rem_cap hf i hu.le j).trans (by linarith),
      hl,h,hx.le⟩
  exact hx.ne H.rigid.2.2

theorem high_projection (hf : bounded f) (hw : 3/4 < W f) :
    ∃ i, 3/4 < |coeff f i| ∧ W f ≤ |coeff f i| := by
  obtain ⟨i,hi,h⟩ := high_weight hf hw
  exact ⟨i,hi,by linarith only [h,mul_nonneg (sub_nonneg.mpr hi.le) (sub_nonneg.mpr (cap_one hf i))]⟩

theorem equal_projection (hd : normSq d=1) (hs : E (fun x => f x*lin d x)=z)
    (hw : W f=z^2) (i : Fin n) : coeff f i=z*d i := by
  have he : (∑ j, (coeff f j-z*d j)^2)=0 := by
    have h (j) : (coeff f j-z*d j)^2 =
        coeff f j^2+z^2*d j^2-2*z*(d j*coeff f j) := by ring
    simp_rw [h]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← support_identity,hs]
    unfold W normSq at *
    linarith only [hw,congrArg (fun y => z^2*y) hd]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp he i (mem_univ _)))

theorem three_mass : M 3^2 = 3/4 := threeV
theorem three_pos : 0 < M 3 := M_pos (by decide)

theorem low_projection (hd : unitCap d b) (hf : bounded f)
    (hv : E (fun x => f x*lin d x)=moment d)
    (hz : M 3 ≤ moment d) (hb : b < moment d) (hw : W f ≤ 3/4) :
    flat 3 d := by
  have hu := support_sq hd.1 f
  rw [hv] at hu
  have he : moment d=M 3 := (le_of_sq_le_sq ((hu.trans hw).trans_eq three_mass.symm) three_pos.le).antisymm hz
  rw [he,three_mass] at hu
  rw [he] at hb hv
  have hi := equal_projection hd.1 hv ((hw.antisymm hu).trans three_mass.symm)
  have hc : cap (coeff f) (M 3*b) := fun i => by
    rw [hi,abs_mul,abs_of_pos three_pos]
    exact mul_le_mul_of_nonneg_left (hd.2 i) three_pos.le
  have ht : M 3*b < 3/4 := by
    linarith only [three_mass,mul_lt_mul_of_pos_left hb three_pos]
  obtain ⟨a,⟨s,hs,ha⟩,hg⟩ := (plateau_interior hf hc ht).mp (hw.antisymm hu)
  have hl := (flat_stats (by decide : Odd 3) hs ha hg).2.2
  have hcap : unitCap d (1/√(↑(3:ℕ):ℝ)) := by
    refine ⟨hd.1,fun i => ?_⟩
    have hh := hl i
    rw [hi,abs_mul,abs_of_pos three_pos] at hh
    apply le_of_mul_le_mul_left _ three_pos
    exact hh.trans_eq (by rw [M];field_simp)
  exact ((odd_block_upper (by decide) hcap).2 hz).1

theorem projection_angle (hb : 0 < b) (ht : 0 < t)
    (hw : b^2+t^2 = 1) (hp : b^2 < c^2+ρ^2)
    (hu : c^2+ρ^2 ≤ c) (hr : 0 ≤ ρ) :
    b*ρ < t*c := by
  have hv : 0 < c^2+ρ^2 := (sq_pos_of_pos hb).trans hp
  have hx := hv.trans_le hu
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  linarith only [mul_lt_mul_of_pos_right hp hv,pow_le_pow_left₀ hv.le hu 2,
    congrArg (fun y => y*c^2) hw]

theorem up_circle (ha : a ≤ b) (hr : 0 ≤ ρ) (ht : 0 < t)
    (hc : a^2+v^2=1) (hw : b^2+t^2=1) (hh : b*ρ < t*c) :
    a*c+v*ρ ≤ b*c+t*ρ ∧ (a*c+v*ρ=b*c+t*ρ → a=b) := by
  have he : a*b+v*t ≤ 1 := by
    linarith only [sq_nonneg (a-b),sq_nonneg (v-t),hc,hw]
  have hy := mul_le_mul_of_nonneg_right he hr
  have hx := congrArg (fun y => y*ρ) hw
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [hy,hx,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hh.le)]
  intro h
  exact ha.eq_of_not_lt fun hlt => by
    linarith only [hy,hx,mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hh),congrArg (fun y => t*y) h]


def envelope (b t : ℝ) (w : Vec n) := E fun x => max b (t* |lin w x|)

theorem tail_support (hf : bounded f) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hr : 0 < tail (coeff f) {i}) :
    ∃ w : Vec n, normSq w=1 ∧
      b* |coeff f i| +t*tail (coeff f) {i} ≤ envelope b t w := by
  let r := tail (coeff f) {i}
  let w : Vec n := fun j => rem f i j/r
  have hn : normSq (rem f i)=r^2 := tail_sq _ _
  have hw : normSq w=1 := by
    simp only [normSq,w,div_pow,← sum_div]
    rw [← normSq,hn,div_self (sq_pos_of_pos hr).ne']
  have h := test_bound hf i hb (div_nonneg ht hr.le)
  have he (x : Cube n) : t* |lin w x| =(t/r)* |lin (rem f i) x| := by
    have he' : lin w x=lin (rem f i) x/r := by simp [lin,w,div_mul_eq_mul_div,← sum_div]
    rw [he',abs_div,abs_of_pos hr]
    ring
  refine ⟨w,hw,?_⟩
  simp only [envelope,he]
  rw [hn,show t/r*r^2=t*r by have : 0 < r := hr;field_simp] at h
  exact h

theorem surface (hd : unitCap d b) (hb : 0 < b) (ht : 0 < t) (hw : b^2+t^2=1)
    (hz : M 3 ≤ moment d) (hy : b < moment d) (hne : ¬flat 3 d) :
    16*b*moment d < 13*b^2+3 ∧
    ∃ w : Vec n, normSq w=1 ∧ moment d ≤ envelope b t w ∧
      (moment d=envelope b t w → ∃ i, |d i| =b) := by
  let f := fun x => sg (lin d x)
  have hf : bounded f := fun _ => sg_bound _
  have hv : E (fun x => f x*lin d x)=moment d := by simp only [f,sg_mul,moment]
  have hl : 3/4 < W f := lt_of_not_ge fun h => hne (low_projection hd hf hv hz hy h)
  obtain ⟨i,hi,he⟩ := high_projection hf hl
  let ρ := tail (coeff f) {i}
  let c := |coeff f i|
  have hr : 0 ≤ ρ := by unfold ρ tail;positivity
  have ht' : W f=c^2+ρ^2 := outside_identity _ i
  have hh := support_sq hd.1 f
  rw [hv] at hh
  have hs := support_cap d i f
  rw [hv] at hs
  have hex : b*ρ < t*c := projection_angle hb ht hw
    ((pow_lt_pow_left₀ hy hb.le (by decide : 2 ≠ 0)).trans_le (hh.trans_eq ht'))
    (ht'.symm.le.trans he) hr
  have hxy := up_circle (hd.2 i) hr ht ((outside_identity d i).symm.trans hd.1) hw hex
  have hbound : moment d ≤ b*c+t*ρ := hs.trans hxy.1
  have hc : c ≤ 1 := cap_one hf i
  have hr' : 0 < ρ := hr.lt_of_ne fun heq => by
    linarith only [hy,hbound,mul_le_mul_of_nonneg_left hc hb.le,
      congrArg (fun z => t*z) heq]
  have hc' : c < 1 := hc.lt_of_ne fun hc' => by
    have hp : ρ^2 ≤ 1-c := square_probe hf i
    linarith only [hp,hc',sq_pos_of_pos hr']
  constructor
  · have hx : ρ^2 < 3*(1-c)/4 := by
      have h := strict_ratio hf hi hc'
      rw [rem,tail_sq] at h
      exact h
    linarith only [mul_le_mul_of_nonneg_left hbound hb.le,hw,sq_nonneg (8*b*ρ-3*t),
      mul_lt_mul_of_pos_left hx (sq_pos_of_pos hb)]
  obtain ⟨w,hn,hc⟩ := tail_support hf hb.le ht.le hr'
  exact ⟨w,hn,hbound.trans hc,fun h =>
    ⟨i,hxy.2 (hxy.1.antisymm (hc.trans (h.ge.trans hs)))⟩⟩

end SmallCaps.Large

