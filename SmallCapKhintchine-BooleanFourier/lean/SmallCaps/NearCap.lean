import SmallCaps.OneProbe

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

def slope₀ : ℝ := 263/60

def signedStart := beta 1 slope₀

def voteStart := corr 1 slope₀

theorem at_vote : 49/50 ≤ voteStart ∧ voteStart < 1 ∧ R 1 slope₀ ≤ 1/50 := by
  have h := R_small (by decide : Odd 1) (show large ≤ slope₀ by norm_num [large,slope₀])
  have hg := gain_pos (by decide : Odd 1) (show 0 ≤ slope₀ by norm_num [slope₀])
  have hx := loss_pos (by decide : Odd 1) slope₀
  simp only [gain,loss,oneU,Nat.cast_one,one_mul] at h hg hx
  unfold voteStart
  unfold slope₀ at *
  exact ⟨by linarith,by linarith,by linarith⟩

theorem at_signed : 19/20 ≤ signedStart^2 ∧ 0 < signedStart ∧ signedStart < 1 := by
  have hp : 0 < slope₀ := by norm_num [slope₀]
  have hh := den_pos 1 slope₀
  have hx := den_sq 1 slope₀
  simp only [Nat.cast_one,one_mul] at hx
  refine ⟨?_,beta_pos _ hp,by simpa [signedStart] using beta_high (by decide : Odd 1) hp⟩
  rw [signedStart,beta,div_pow,le_div_iff₀ (by positivity),hx]
  norm_num [slope₀]

theorem Kval_one (ht : 0 < t) : beta 1 t < Kval 1 t := by
  rw [beta,Kval]
  apply (div_lt_div_iff_of_pos_right (den_pos _ _)).mpr
  have h := gain_pos (by decide : Odd 1) ht.le
  simp only [gain,oneU,Nat.cast_one,one_mul] at h
  linarith

theorem probe_one (hf : bounded f) (i : Fin n) (hr : 0 < tail (coeff f) {i})
    (ht : slope₀ ≤ t) :
    t*|coeff f i| +tail (coeff f) {i} < t*corr 1 t+R 1 t := by
  have hp := (probe_le {i} t hf).trans_lt
    (probe_at (by norm_num) stopSaddle (by decide : Odd 1) (card_singleton i) hr ht)
  rw [mass,sum_singleton] at hp
  linarith only [hp]

theorem isSup (S : Set ℝ) (hx : ∀ y ∈ S, y < x) (hl : Approx S x) :
    IsLUB S x ∧ x ∉ S := by
  refine ⟨⟨fun y hy => (hx y hy).le,fun b hb => ?_⟩,fun h => (hx _ h).false⟩
  by_contra! h
  obtain ⟨y,hy,he⟩ := hl _ h
  exact he.not_ge (hb hy)

theorem start_weight (hf : bounded f) (i : Fin n)
    (hb : 47/50 < |coeff f i|) (hu : |coeff f i| ≤ voteStart) :
    W f < J 1 voteStart slope₀ := by
  let r := tail (coeff f) {i}
  have hr : 0 ≤ r := by unfold r tail; positivity
  have hρ := R_positive 1 slope₀
  obtain ⟨hm,_,hR⟩ := at_vote
  rw [W,outside_identity _ i,J,Nat.cast_one,one_mul]
  change _ + r^2 < _
  have he : r < R 1 slope₀ + slope₀*(voteStart-|coeff f i|) := by
    rcases hr.eq_or_lt with h|h
    · have hl : 0 < slope₀ := by norm_num [slope₀]
      rw [← h]
      exact add_pos_of_pos_of_nonneg hρ (mul_nonneg hl.le (sub_nonneg.mpr hu))
    change r < _ + slope₀*(corr 1 slope₀-_)
    linarith only [show slope₀*|coeff f i| +r < _ from probe_one hf i h le_rfl]
  have hs : slope₀*(r+R 1 slope₀) ≤ voteStart + |coeff f i| := by
    have h := square_probe hf i
    have h₁ : r ≤ 1/4 := le_of_sq_le_sq
      (by change r^2 ≤ _ at h;linarith only [h,hb]) (by norm_num)
    rw [show slope₀=263/60 by rfl]
    change 263/60*(r+R 1 slope₀) ≤ _
    linarith only [h₁,hm,hb,hR]
  linarith only [mul_lt_mul_of_pos_right he (add_pos_of_nonneg_of_pos hr hρ),
    mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hu)]

theorem vote_weight (hf : bounded f) (i : Fin n)
    (hb : voteStart ≤ |coeff f i|) (hu : |coeff f i| < 1) :
    ∃ t, slope 1 |coeff f i| t ∧ W f < J 1 |coeff f i| t := by
  have hp := (show 0 < voteStart by linarith only [at_vote.1]).trans_le hb
  obtain ⟨t,ht,_⟩ := solve_slope (by decide : Odd 1) hp (by rwa [oneU])
  have he := ht.2
  rw [Nat.cast_one,one_mul] at he
  have h₀ : slope₀ ≤ t := (corr_increasing (by decide : Odd 1)).le_iff_le.mp (hb.trans he.ge)
  refine ⟨t,ht,?_⟩
  rw [W,outside_identity _ i,J,Nat.cast_one,one_mul]
  have hr : 0 ≤ tail (coeff f) {i} := by unfold tail; positivity
  apply add_lt_add_right
  apply pow_lt_pow_left₀ _ hr (by decide)
  rcases hr.eq_or_lt with h|h
  · exact h.symm.trans_lt (R_positive _ _)
  have h₁ := probe_one hf i h h₀
  rw [he] at h₁
  linarith

theorem strict_F (hf : bounded f) (hc : cap (coeff f) θ)
    (hθ : voteStart ≤ θ) (hu : θ < 1) (ht : slope 1 θ t) :
    W f < J 1 θ t := by
  have hθ' := at_vote.1.trans hθ
  have hj : 19/20 < J 1 θ t := by
    rw [J,Nat.cast_one,one_mul]
    nlinarith [sq_nonneg (R 1 t)]
  rcases lt_or_ge (W f) (19/20) with hw|hw
  · exact hw.trans hj
  obtain ⟨i,hi,_⟩ := locate hf hw
  have step {b z : ℝ} (hb : b ≤ θ) (hz : slope 1 b z) (h : W f < J 1 b z) :
      W f < J 1 θ t := by
    rcases hb.eq_or_lt with e|e
    · subst b
      have := (corr_increasing (by decide : Odd 1)).injective (hz.2.trans ht.2.symm)
      rwa [← this]
    exact h.trans (J_strict (by decide) hz ht e)
  rcases le_total |coeff f i| voteStart with h|h
  · exact step hθ ⟨by norm_num [slope₀],by simp [voteStart]⟩ (start_weight hf i hi h)
  obtain ⟨z,hz,hl⟩ := vote_weight hf i h ((hc i).trans_lt hu)
  exact step (hc i) hz hl

theorem dictator_F (hθ : voteStart ≤ θ) (hu : θ < 1) :
    (∃! t, slope 1 θ t) ∧ ∀ t, slope 1 θ t →
      ∀ S : Set ℝ, GoodSet θ ⊆ S → S ⊆ RelaxSet θ → IsLUB S (J 1 θ t) ∧ J 1 θ t ∉ S := by
  refine ⟨solve_slope (by decide) (by linarith only [at_vote.1,hθ]) (by rwa [oneU]),
    fun t ht S hG hS => isSup _ ?_ ?_⟩
  · intro y hy
    obtain ⟨n,f,hf,hc,rfl⟩ := hS hy
    exact strict_F hf hc hθ hu ht
  intro y hy
  obtain ⟨w,hw,he⟩ := good_lower (by decide) ht hy
  exact ⟨_,hG hw,he⟩

end SmallCaps.Large

