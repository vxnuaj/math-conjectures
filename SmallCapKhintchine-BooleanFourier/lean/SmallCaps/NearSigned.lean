import SmallCaps.NearCap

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

theorem signed_gain (hb : 0 < b) (hu : b < 1) : b < G 1 b := by
  obtain ⟨t,ht,rfl⟩ := beta_covers (by decide : Odd 1) hb (by simpa)
  rw [G_beta _ ht]
  exact Kval_one ht

theorem signed_order (hb : 0 < b) (hu : a < 1) (he : b ≤ a) : G 1 b ≤ G 1 a :=
  (G_strict (by decide : Odd 1)).monotoneOn
    ⟨hb,by simpa using he.trans_lt hu⟩ ⟨hb.trans_le he,by simpa⟩ he

theorem angle_projection (ha : a^2+v^2=1) (hb : a ≤ signedStart)
    (hr : 0 ≤ ρ) (hc : slope₀*ρ ≤ c) :
    a*c+v*ρ ≤ (slope₀*c+ρ)/den 1 slope₀ := by
  have hp := den_pos 1 slope₀
  have hl := den_sq 1 slope₀
  rw [Nat.cast_one,one_mul] at hl
  have hu : (slope₀*a+v)*den 1 slope₀ ≤ (den 1 slope₀)^2 := by
    have hx : slope₀*a+v ≤ den 1 slope₀ := by
      apply le_of_sq_le_sq _ hp.le
      rw [hl]
      linarith only [sq_nonneg (a-slope₀*v),ha,congrArg (fun z => z*slope₀^2) ha]
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx hp.le
  rw [signedStart,beta,le_div_iff₀ hp] at hb
  rw [le_div_iff₀ hp]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hc),
    mul_le_mul_of_nonneg_right hu hr,congrArg (fun z => ρ*z) hl]

theorem circle_upper (hd : normSq d=1) (hf : bounded f) (i : Fin n)
    (hb : |d i| ≤ signedStart) (hc : slope₀*tail (coeff f) {i} ≤ |coeff f i|) :
    E (fun x => f x*lin d x) < G 1 signedStart := by
  have hh := (outside_identity d i).symm.trans hd
  have hr : 0 ≤ tail (coeff f) {i} := by unfold tail; positivity
  have hx : 0 < slope₀ := by norm_num [slope₀]
  have hp := den_pos 1 slope₀
  have h := (support_cap d i f).trans (angle_projection hh hb hr hc)
  apply h.trans_lt
  rw [signedStart,G_beta _ hx,Kval]
  apply (div_lt_div_iff_of_pos_right hp).mpr
  rcases hr.eq_or_lt with hr|hr
  · have ha : |coeff f i| ≤ 1 := by linarith only [square_probe hf i,sq_nonneg (tail (coeff f) {i})]
    have hg := gain_pos (by decide : Odd 1) hx.le
    simp only [gain,oneU,Nat.cast_one,one_mul] at hg
    linarith only [hr,hg,mul_le_mul_of_nonneg_left ha hx.le]
  exact probe_one hf i hr le_rfl

theorem large_row (hd : normSq d=1) (i : Fin n)
    (hb : signedStart ≤ |d i|) (hu : |d i| < 1) : moment d < G 1 |d i| := by
  have hh := (outside_identity d i).symm.trans hd
  have he : tail d {i} = √(1-(1:ℕ)*|d i|^2) := by
    rw [Nat.cast_one,one_mul,show 1-|d i|^2=tail d {i}^2 by linarith only [hh]]
    exact (sqrt_sq (by unfold tail; positivity)).symm
  have hp := at_signed.2.1.trans_le hb
  have hv : 0 < tail d {i} := by
    rw [he,Nat.cast_one,one_mul]
    exact sqrt_pos_of_pos (by nlinarith)
  have ht : slope₀ ≤ |d i| /tail d {i} := by
    obtain ⟨t,ht,ht'⟩ := beta_covers (by decide : Odd 1) hp (by simpa)
    have ha := (beta_mono 1).le_iff_le.mp (hb.trans ht'.ge)
    have hh' := den_pos 1 t
    rw [he,← ht',beta_noise,← one_pow 2 (M:=ℝ),← div_pow,sqrt_sq (by positivity),
      beta,div_div_div_cancel_right₀ hh'.ne',div_one]
    exact ha
  have h := compare_block (by norm_num) stopSaddle (by decide : Odd 1)
    (card_singleton i) (a:=d) (b:=|d i|) (by simp) hv rfl
    (by simpa [mass,slope₀] using ht)
  rw [G_eval hp.le (by rwa [← he])]
  rw [← he]
  simp only [excess,Nat.cast_one,one_mul,mass,sum_singleton,sub_self,sub_zero,oneU,
    mul_one] at h
  linarith only [h]

theorem strict_K (hβ : signedStart ≤ b) (hu : b < 1) (hc : unitCap d b) :
    moment d < G 1 b := by
  have hp := at_signed.2.1.trans_le hβ
  rcases lt_or_ge (moment d) b with h|h
  · exact h.trans (signed_gain hp hu)
  let g := fun x => sg (lin d x)
  have hf : bounded g := fun _ => sg_bound _
  have he : E (fun x => g x*lin d x)=moment d := by simp only [g,sg_mul,moment]
  have hw : 19/20 ≤ W g := by
    apply le_trans _ (support_sq hc.1 g)
    rw [he]
    exact at_signed.1.trans (pow_le_pow_left₀ at_signed.2.1.le (hβ.trans h) _)
  obtain ⟨i,_,hi⟩ := locate hf hw
  rcases le_total |d i| signedStart with hb|hb
  · rw [← he]
    exact (circle_upper hc.1 hf i hb hi).trans_le (signed_order at_signed.2.1 hu hβ)
  exact (large_row hc.1 i hb ((hc.2 i).trans_lt hu)).trans_le
    (signed_order (at_signed.2.1.trans_le hb) hu (hc.2 i))

theorem dictator_K (hβ : signedStart ≤ b) (hu : b < 1) :
    IsLUB (Kset b) (G 1 b) ∧ G 1 b ∉ Kset b := by
  refine isSup _ ?_ (fun _ hv => lower_K (by decide) ?_ hv)
  · rintro _ ⟨n,d,hc,rfl⟩
    exact strict_K hβ hu hc
  refine ⟨?_,by simpa⟩
  apply le_trans _ hβ
  apply le_of_sq_le_sq _ at_signed.2.1.le
  rw [div_pow,sq_sqrt (by positivity)]
  exact le_trans (by norm_num) at_signed.1

end SmallCaps.Large

