import SmallCaps.RoundRigidity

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

theorem pair_contact (hx : 1/2 ≤ |x-y|) (hy : |x-y| ≤ 2*p) (hp : 1/4 < p)
    (hq : p < 1/2) (he : price x+price y ≤ 2*(1/2-p)^2) :
    2*(1/4+p^2) ≤ x^2+y^2 := by
  obtain ⟨u,hu,h₁⟩ := rounded x
  obtain ⟨w,hw,h₂⟩ := rounded y
  rw [h₁,h₂] at he
  have hs : |(x-u)-(y-w)| ≤ 1-2*p := by
    apply le_of_sq_le_sq _ (by linarith only [hq])
    rw [sq_abs]
    linarith only [he,sq_nonneg ((x-u)+(y-w))]
  have hv : u ≠ w := by
    rintro rfl
    rw [sub_sub_sub_cancel_right] at hs
    linarith only [hs,hp,hx]
  have ht := abs_sub (x-y) ((x-u)-(y-w))
  rw [show x-y-((x-u)-(y-w))=u-w by ring] at ht
  have hl : |u-w| ≤ 1 := by linarith only [ht,hs,hy]
  have hg : |u-w| = 1 ∧ (u+w)^2 = 1 := by
    rcases hu with hu|hu|hu <;> rcases hw with hw|hw|hw <;> rw [hu,hw] at hl hv ⊢ <;>
      first | exact (hv rfl).elim | norm_num at hl <;> norm_num
  have h₃ : (x-y)^2=(2*p)^2 := by
    rw [← sq_abs,show |x-y| =2*p by linarith only [ht,hs,hy,hg.1]]
  have h₄ : ((x-u)-(y-w))^2=(1-2*p)^2 := by
    rw [← sq_abs,show |(x-u)-(y-w)| =1-2*p by linarith only [ht,hs,hy,hg.1]]
  have h₅ : x+y=u+w := by
    have hz : (x+y-(u+w))^2=0 := by
      linarith only [sq_nonneg (x+y-(u+w)),he,h₄]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)
  linarith only [h₃,(congrArg (fun t : ℝ => t^2) h₅).trans hg.2]

theorem no_large (hp : 1/4 < p) (hq : p < 1/2)
    (hc : cap d p) (he : lossY d ≤ p-normSq d)
    (ha : p-(1/2-p)^2 ≤ normSq d) : cap d (1/4) := by
  intro i
  by_contra! hi
  have hl : (1/2-p)^2 ≤ lossY d := price_floor hi.le (hc i) hq.le
  have hd (x : Cube n) : |lin d x-lin d (flip i x)| = 2* |d i| := by
    rw [flip_lin,abs_mul,abs_mul,show |X x i| = 1 by unfold X;split <;> norm_num,
      mul_one,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hn (x : Cube n) : 0 ≤ price (lin d x)+price (lin d (flip i x))-2*(1/2-p)^2 :=
    sub_nonneg.mpr (price_pair (by rw [hd];linarith only [hi])
      (by rw [hd];linarith only [hc i]) hq.le)
  have hz := E_zero hn (by
    rw [E_sub,← E_pair i (fun x => price (lin d x)),E_const,← lossY]
    linarith only [hl,he,ha])
  have hs : 2*(1/4+p^2) ≤ 2*normSq d := by
    rw [← Grid.mean_square,E_pair i,← E_const n (2*(1/4+p^2))]
    refine E_le fun x => pair_contact ?_ ?_ hp hq (sub_nonpos.mp (hz x).le)
    · rw [hd];linarith only [hi]
    rw [hd];linarith only [hc i]
  linarith only [hs,hl,he,sq_pos_of_ne_zero (sub_ne_zero.mpr hq.ne)]

theorem vote_interior (hf : bounded f) (hb : 1/2 < |coeff f i|)
    (hu : |coeff f i| < 3/4) : W f < 3/4 := by
  let p := 1-|coeff f i|
  let d := rem f i
  have hp : 1/4 < p := by unfold p;linarith
  have hq : p < 1/2 := by unfold p;linarith
  have hc : cap d p := rem_cap hf i (by linarith)
  have he : lossY d ≤ p-normSq d := cost_bound hf i
  by_contra! h
  have ha : p-(1/2-p)^2 ≤ normSq d := by
    unfold p d
    linarith only [h,rem_mass f i]
  have hv : 3*p/4 ≤ normSq d := by
    linarith only [ha,mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr
      (show p ≤ 1 by linarith))]
  have hl : lossY d < 1/16 := by
    linarith only [he,ha,mul_pos (sub_pos.mpr hp) (show 0 < 3/4-p by linarith)]
  have ht : Tight d p := ⟨by linarith,no_large hp hq hc he ha,he,hv,hl.le⟩
  exact hl.ne ht.rigid.2.2

theorem high_weight (hf : bounded f) (hw : 3/4 < W f) :
    ∃ i, 3/4 < |coeff f i| ∧
    W f ≤ |coeff f i|^2+3*(1-|coeff f i|)/4 := by
  by_cases hc : cap (coeff f) (1/2)
  · rw [← threeU] at hc
    have h := (odd_weight (by decide : Odd 3) hf hc).1
    rw [threeV] at h
    exact False.elim (hw.not_ge h)
  unfold cap at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  have hu := le_of_not_gt (fun hh => hw.not_ge (vote_interior hf hi hh).le)
  have h := (rem_mass f i).le.trans (add_le_add le_rfl (ratio_bound hf hu))
  exact ⟨i,hu.lt_of_ne (by intro he;rw [← he] at h;linarith),h⟩

theorem three_quarter (hf : bounded f) (hc : cap (coeff f) (3/4)) : W f ≤ 3/4 := by
  by_contra! h
  obtain ⟨i,hi,_⟩ := high_weight hf h
  exact hi.not_ge (hc i)

theorem plateau_F (hθ : 1/2 ≤ θ) (hu : θ ≤ 3/4)
    (S : Set ℝ) (hG : GoodSet θ ⊆ S) (hS : S ⊆ RelaxSet θ) : IsGreatest S (3/4) := by
  refine ⟨hG (by rw [← threeV];exact good_flat (by decide) (threeU.le.trans hθ)),?_⟩
  intro y hy
  obtain ⟨n,f,hf,hc,rfl⟩ := hS hy
  exact three_quarter hf fun i => (hc i).trans hu

theorem plateau_interior (hf : bounded f) (hc : cap (coeff f) θ) (hu : θ < 3/4) :
    W f=3/4 ↔ majority 3 f := by
  by_cases hh : cap (coeff f) (1/2)
  · rw [← threeU] at hh
    rw [← threeV]
    exact (odd_weight (by decide : Odd 3) hf hh).2
  unfold cap at hh
  push Not at hh
  obtain ⟨i,hi⟩ := hh
  have hz := (vote_interior hf hi ((hc i).trans_lt hu)).ne
  exact ⟨fun h => (hz h).elim,fun h => (majorValue (by decide) _ h).trans threeV⟩

end SmallCaps.Large

