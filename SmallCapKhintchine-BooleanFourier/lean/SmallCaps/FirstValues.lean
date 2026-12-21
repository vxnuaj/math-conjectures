import SmallCaps.FirstCases
import SmallCaps.DensityHamming

/-! Supremum and finite membership for each of the first intervals. -/
noncomputable section
namespace SmallCaps
open Finset Real
variable {n : ℕ} {b θ p r : ℝ}

namespace Large

def residualSet (b : ℝ) : Set ℝ :=
  {v | ∃ (n : ℕ) (w : Vec n), normSq w = 1 ∧ v = envelope b (side b) w}

theorem envelope_call (hb : 0 ≤ b) (hr : 0 < r) (w : Vec n) :
    envelope b r w = b + 2*r*E (fun x => max (lin w x-b/r) 0) := by
  let P := reflect (fun _ : Fin n => (-1:ℝ))
  have hp (x : Cube n) : lin w (P x) = -lin w x := by
    simp [P,lin,X_reflect,sg]
  let h := fun x => max (lin w x-b/r) 0
  have he : E (fun x => h (P x)) = E h := by simp only [E,Equiv.sum_comp]
  have hx (x : Cube n) : max b (r*|lin w x|) = b+r*(h x+h (P x)) := by
    unfold h
    rw [hp,abs_eq_max_neg,mul_max_of_nonneg _ _ hr.le,mul_add,
      mul_max_of_nonneg _ _ hr.le,mul_max_of_nonneg _ _ hr.le,
      mul_sub,mul_sub,mul_div_cancel₀ _ hr.ne']
    simp only [max_def]
    split_ifs <;> linarith
  simp only [envelope,hx,E_add,E_mul,E_const,he]
  unfold h
  ring

theorem residual_strict (hb : Kinterval 1 b) : ∃ z ∈ residualSet b, b < z := by
  have hs := side_pos hb
  have hp : 0 < b := by linarith only [start_lo hb]
  obtain ⟨n,hn⟩ := exists_nat_gt ((b/side b)^2)
  have h₀ : 0 < (n:ℝ) := (sq_nonneg _).trans_lt hn
  let w : Vec n := fun _ => 1/√(n:ℝ)
  let x : Cube n := fun _ => true
  have hw : normSq w = 1 := by
    simp only [normSq,w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,one_pow,
      sq_sqrt h₀.le]
    field_simp
  have he : lin w x = √(n:ℝ) := by
    simp [lin,w,x,X]
    field_simp
    nlinarith only [sq_sqrt h₀.le]
  refine ⟨_,⟨n,w,hw,rfl⟩,?_⟩
  rw [envelope_call hp.le hs]
  apply lt_add_of_pos_right
  apply mul_pos (by positivity)
  by_contra! h
  have hh (y : Cube n) : 0 ≤ max (lin w y-b/side b) 0 := le_max_right _ _
  have ha := E_zero hh (le_antisymm h (by unfold E; positivity)) x
  have hl : b/side b < √(n:ℝ) :=
    (lt_sqrt (by positivity)).mpr hn
  exact (sub_pos.mpr (show b/side b < lin w x by rwa [he])).not_ge
    ((le_max_left _ _).trans ha.le)

theorem first_value (hb : Kinterval 1 b) (hl : 1/√2 ≤ b) :
    let z := sSup (residualSet b)
    b < z ∧ IsLUB (residualSet b) z ∧ IsLUB (Kset b) (max (M 3) z) ∧
    (IsGreatest (Kset b) (max (M 3) z) ↔ z ≤ M 3 ∨ (M 3 ≤ z ∧ z ∈ residualSet b)) := by
  intro z
  obtain ⟨x,hx,hbx⟩ := residual_strict hb
  have h₁ : BddAbove (residualSet b) := by
    refine ⟨1,fun v hv => ?_⟩
    obtain ⟨n,d,hd,rfl⟩ := first_subset hb hl (Or.inr hv)
    have h : 2*moment d ≤ 1+normSq d := by
      rw [moment,← Grid.mean_square d,← E_const n 1,← E_mul,← E_add]
      apply E_le
      intro y
      linarith only [sq_nonneg (|lin d y|-1),sq_abs (lin d y)]
    linarith only [h,hd.1]
  have hz : IsLUB (residualSet b) z := isLUB_csSup ⟨x,hx⟩ h₁
  have hf : IsLUB (firstSet b) (max (M 3) z) := by
    refine ⟨?_,fun y hy => max_le (hy (Or.inl rfl)) (hz.2 (fun _ h => hy (Or.inr h)))⟩
    rintro _ (rfl|hv)
    · exact le_max_left _ _
    exact (hz.1 hv).trans (le_max_right _ _)
  refine ⟨hbx.trans_le (hz.1 hx),hz,((first_signed hb hl _).1.mpr hf),?_⟩
  rw [(first_signed hb hl _).2]
  rcases le_or_gt z (M 3) with h|h
  · rw [max_eq_left h] at hf ⊢
    exact iff_of_true ⟨Or.inl rfl,hf.1⟩ (Or.inl h)
  rw [max_eq_right h.le] at hf ⊢
  constructor
  · exact fun H => Or.inr ⟨h.le,Or.resolve_left H.1 h.ne'⟩
  rintro (he|⟨-,he⟩)
  · exact (h.not_ge he).elim
  exact ⟨Or.inr he,hf.1⟩

end Large

namespace Density

theorem level_lub (hp : p ∈ Set.Icc (0:ℝ) 1) : IsLUB (level p) (sSup (level p)) := by
  obtain ⟨z,hz⟩ := Chow.all_lub (θ:=1) one_pos
  have hi := good_inclusions 1
  have ha := hz _ (hi.1.trans hi.2.1) (Set.Subset.refl _)
  apply isLUB_csSup
  · exact ⟨_,0,fun _ => p,fun _ => hp,E_const _ _,rfl⟩
  refine ⟨z,?_⟩
  rintro _ ⟨n,f,hf,_,rfl⟩
  have hb : bounded f := fun x => by rw [abs_of_nonneg (hf x).1]; exact (hf x).2
  exact ha.1 ⟨n,f,hb,Large.cap_one hb,rfl⟩

theorem first_value (hl : 3/4 ≤ θ) (hu : θ ≤ 1)
    {S : Set ℝ} (h₁ : GoodSet θ ⊆ S) (h₂ : S ⊆ RelaxSet θ) :
    let P := level ((1-θ)/2)
    IsLUB S (θ^2+4*sSup P) ∧ ((θ^2+4*sSup P) ∈ S ↔ sSup P ∈ P) := by
  intro P
  have hz : IsLUB P (sSup P) := level_lub ⟨by linarith,by linarith⟩
  have h := first_vote hl hu h₁ h₂ (sSup P)
  have hS := h.1.mpr hz
  exact ⟨hS,fun hm => (h.2.mp ⟨hm,hS.1⟩).1,fun hm => (h.2.mpr ⟨hm,hz.1⟩).1⟩

theorem seven_lub {S : Set ℝ} (h₁ : GoodSet (7/8) ⊆ S) (h₂ : S ⊆ RelaxSet (7/8)) :
    IsLUB S (53/64) ↔ Sixteenth := by
  rw [← seven_distance h₁ h₂]
  exact ⟨fun h => ⟨h₁ (Large.good_five le_rfl),h.1⟩,fun h => h.isLUB⟩

theorem subcube_four : (1:ℝ)/64 ∈ indicatorLevel (1/16) := by
  let y := fun _ : Fin 4 => true
  have hc (i : Fin 4) : coeff (event {y}) i = 1/16 := by
    simp only [coeff,E,event,mem_singleton,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true]
    norm_num [y,X]
  refine ⟨4,{y},by rw [event_E,card_singleton]; norm_num,?_⟩
  simp only [W,normSq,hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

end Density
end SmallCaps
