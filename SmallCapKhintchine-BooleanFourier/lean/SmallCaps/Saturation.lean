import SmallCaps.Specification

noncomputable section
namespace SmallCaps
open Finset Real Filter Topology Asymptotics
variable {n m k j r : ℕ} {δ ε B θ a b x y h z t v : ℝ}
    {d : Vec n} {f : Cube n → ℝ} {s : Finset (Fin n)}
variable {ι : Type*} {F : Filter ι} {N Mₙ : ι → ℕ}
    {A : (i : ι) → Vec (N i)} {fₙ : (i : ι) → Cube (N i) → ℝ}
    {Bₙ θₙ tₙ yₙ zₙ δₙ : ι → ℝ}

/-- Quantitative form of the cap localization step. The test function
and the row can vary independently. -/
def capBlock (d : Vec n) (B : ℝ) := phaseSet (capScale d B)
def capMean (d : Vec n) (B : ℝ) := mass (capBlock d B) d / (capBlock d B).card
def capVote (d : Vec n) (B : ℝ) := fun w => sg (block (capBlock d B) d w)

structure Saturated (d : Vec n) (B δ : ℝ) : Prop where
  unit : normSq d=1
  bounded : cap d B
  sq : B^2 ≤ δ
  small : δ ≤ 1/14000
  price : (1-δ)*B^2 ≤ normalizedError (moment d)

theorem Saturated.pos (hp : Saturated d B δ) : 0 < B :=
  cap_positive hp.unit hp.bounded

theorem Saturated.close (hp : Saturated d B δ) :
    Near d (capBlock d B) (capMean d B) ∧
      normSq (remainder d (capBlock d B) (capMean d B)) ≤ 68*δ*capMean d B^2 := by
  obtain ⟨ho,hp',he,hr⟩ := cap_stability_wide hp.unit hp.bounded hp.sq hp.small hp.price
  refine ⟨⟨ho,hp',he,?_⟩,hr⟩
  have hl := mul_le_mul_of_nonneg_right hp.small (sq_nonneg (capMean d B))
  change normSq (remainder d (capBlock d B) (capMean d B)) ≤ 68*δ*capMean d B^2 at hr
  linarith only [hl,hr,sq_nonneg (capMean d B)]

theorem Near.capMean_le (hn : Near d s h) (hc : cap d B) : h ≤ B := by
  have ht : mass s d ≤ s.card*B := active_cap s hc
  rw [hn.mean] at ht
  exact le_of_mul_le_mul_left ht (Nat.cast_pos.mpr hn.odd.pos)

theorem Near.moment_le (hn : Near d s h) (ha : normSq d=1) : moment d ≤ M s.card := by
  obtain ⟨h1,h2⟩ := finite_stability ha hn (f:=fun w => sg (lin d w)) (fun _ => sg_bound _)
  simp only [sg_mul] at h1
  have hm := M_pos hn.odd.pos
  have hd : 0 ≤ E (fun w => |sg (lin d w)-sg (block s d w)|) := by unfold E; positivity
  have he : 0 ≤ normSq (remainder d s h) := by unfold normSq; positivity
  unfold moment
  linarith only [h1,h2,mul_nonneg (div_nonneg hn.pos.le (by norm_num : (0:ℝ) ≤ 2)) hd,
    mul_nonneg (show 0 ≤ M s.card/4 by positivity) he]

theorem normalized_mono {a b : ℝ} (h : a ≤ b) : normalizedError a ≤ normalizedError b := by
  unfold normalizedError
  gcongr

theorem normalized_walk (hk : Odd k) :
    normalizedError (M k)*(k:ℝ) ≤ 1+1/(4*(k:ℝ)) := by
  have hb : 0 < (k:ℝ) := Nat.cast_pos.mpr hk.pos
  apply (mul_le_mul_of_nonneg_right (normalized_mono (walk_enclosure hk).2) hb.le).trans
  rw [normalizedError,mul_div_cancel_left₀ _ (show √(2/π) ≠ 0 by positivity),highWalk]
  exact le_of_eq (by field_simp; ring)

theorem Saturated.width (hp : Saturated d B δ) :
    1-δ ≤ (capBlock d B).card*B^2 ∧ (capBlock d B).card*B^2 ≤ 1+3*δ := by
  let s := capBlock d B
  let h := capMean d B
  have hn : Near d s h := hp.close.1
  have hd := hp.small
  have hl := hp.sq
  have ht : 0 ≤ δ := (sq_nonneg _).trans hl
  have hk : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hn.odd.pos
  have he := pow_le_pow_left₀ hn.pos.le (hn.capMean_le hp.bounded) 2
  have hg : 1-δ ≤ s.card*B^2 := by
    linarith only [residual_energy hp.unit hn,hn.small,he,hl,ht,
      mul_le_mul_of_nonneg_left he hk.le]
  refine ⟨hg,?_⟩
  have hr : 1/(4*(s.card:ℝ)) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hg,mul_le_mul_of_nonneg_left hl hk.le,hd]
  have hw := hp.price.trans ((normalized_mono (hn.moment_le hp.unit)).trans le_rfl)
  apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith only [hd])
  change (1-δ)*(s.card*B^2) ≤ _
  linarith only [mul_le_mul_of_nonneg_right hw hk.le,normalized_walk hn.odd,hr,
    mul_le_mul_of_nonneg_left hd ht,ht]


theorem Saturated.mass_bound (hp : Saturated d B δ) :
    1-δ ≤ (capBlock d B).card*capMean d B*B := by
  have hn := hp.close.1
  have hs := hn.capMean_le hp.bounded
  have ht := pow_le_pow_left₀ hn.pos.le hs 2
  have hh := hp.sq
  have hi := mul_le_mul_of_nonneg_left hs
    (mul_nonneg (Nat.cast_nonneg (capBlock d B).card) hn.pos.le)
  linarith only [residual_energy hp.unit hn,hn.small,ht,hh,hi,sq_nonneg B]

theorem Saturated.average (hp : Saturated d B δ) :
    (1-4*δ)*B ≤ capMean d B ∧ capMean d B ≤ B := by
  have hn := hp.close.1
  have hi := hp.pos
  have hk : 0 < ((capBlock d B).card:ℝ) := Nat.cast_pos.mpr hn.odd.pos
  refine ⟨?_,hn.capMean_le hp.bounded⟩
  apply le_of_mul_le_mul_right _ (mul_pos hk hi)
  linarith only [hp.mass_bound,sq_nonneg δ,mul_le_mul_of_nonneg_left hp.width.2
    (show 0 ≤ 1-4*δ by linarith only [hp.small])]

theorem Saturated.strict (hp : Saturated d B δ) (i : Fin n) :
    i ∈ capBlock d B ↔ B/2 < |d i| := by
  have hb := hp.pos
  constructor
  · intro hi
    have h := hp.close.1
    have hv : remainder d (capBlock d B) (capMean d B) i ^ 2 ≤
        normSq (remainder d (capBlock d B) (capMean d B)) :=
      single_le_sum (fun j _ => sq_nonneg _) (mem_univ i)
    rw [remainder,if_pos hi] at hv
    have hh : (3/4)*B ≤ capMean d B := le_trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp.small] : 3/4 ≤ 1-4*δ) hb.le)
      hp.average.1
    by_contra! he
    have hr := pow_le_pow_left₀ (show 0 ≤ B/4 by positivity)
      (show B/4 ≤ capMean d B-|d i| by linarith only [hh,he]) 2
    linarith only [hr,hv,h.small,pow_le_pow_left₀ h.pos.le hp.average.2 2,sq_pos_of_pos hb]
  intro hi
  simp only [capBlock,phaseSet,mem_filter,mem_univ,true_and,capScale,abs_div,
    abs_of_pos hb]
  rw [le_div_iff₀ hb]
  linarith only [hi]

theorem Saturated.top (hp : Saturated d B δ) :
    normalizedError (M (capBlock d B).card) ≤ (1+4*δ)*B^2 := by
  have hd := hp.small
  have hl := hp.sq
  have ht : 0 ≤ δ := (sq_nonneg _).trans hl
  have hk : 0 < ((capBlock d B).card:ℝ) := Nat.cast_pos.mpr hp.close.1.odd.pos
  have hr : 1/(4*((capBlock d B).card:ℝ)) ≤ δ/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp.width.1,mul_le_mul_of_nonneg_left hl hk.le,hd]
  apply le_of_mul_le_mul_right _ hk
  linarith only [normalized_walk hp.close.1.odd,hr,
    mul_le_mul_of_nonneg_left hp.width.1 (show 0 ≤ 1+4*δ by positivity),
    mul_le_mul_of_nonneg_left hd ht,ht]

theorem cap_test_disagreement (ha : normSq d=1) (hc : cap d B) (hf : bounded f)
    (hb : B^2 ≤ δ) (hu : δ ≤ 1/14000)
    (hv : (1-δ)*B^2 ≤ normalizedError (E fun x => f x*lin d x)) :
    E (fun x => |f x-capVote d B x|) ≤ 4*δ*B := by
  have hp : Saturated d B δ := ⟨ha,hc,hb,hu,hv.trans (normalized_mono (by
    rw [support_identity]; exact support_le d hf))⟩
  have hn := hp.close.1
  obtain ⟨h1,h2⟩ := finite_stability ha hn hf
  have he : 0 ≤ M (capBlock d B).card/4 * normSq (remainder d (capBlock d B) (capMean d B)) :=
    mul_nonneg (div_nonneg (M_pos hn.odd.pos).le (by norm_num)) (by unfold normSq; positivity)
  have ht := hp.top
  have hz : 0 < √(2/π) := c_bounds.2.2
  have hg : √(2/π) ≤ 1 := c_bounds.2.1
  have hd := hp.pos
  have hl : 0 ≤ δ := (sq_nonneg B).trans hb
  rw [normalizedError] at hv ht
  field_simp at hv ht
  have hs : 0 ≤ E (fun x => |f x-sg (block (capBlock d B) d x)|) := by unfold E; positivity
  unfold capVote
  apply le_of_mul_le_mul_left _ hd
  linarith only [hv,ht,h1,h2,he,mul_le_mul_of_nonneg_right hg
    (show 0 ≤ δ*B^2 by positivity),mul_le_mul_of_nonneg_right hp.average.1 hs,
    mul_le_mul_of_nonneg_right hu (mul_nonneg hd.le hs),mul_nonneg hd.le hs,
    mul_nonneg hl (sq_nonneg B)]

end SmallCaps

