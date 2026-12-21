import Covering.BandMass
import Covering.Precision

/-! Normalize costs by the number of subfaces in a row. -/
noncomputable section
open Real
namespace Cube.Focus

def entropy (d R e : ℕ) (C : ℝ) := (((R*d+e:ℕ):ℝ)*log 2)*C
def offer (d t R e : ℕ) (C u : ℝ) :=
  (1+u)*(((t-1:ℕ):ℝ) + entropy d R e C/u)

variable {r q d R e t h l b c z L : ℕ} {C u p Q : ℝ}

lemma entropy_nn (d R e : ℕ) (hc : 0 ≤ C) : 0 ≤ entropy d R e C :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))) hc

lemma offer_nn (d t R e : ℕ) (hc : 0 ≤ C) (hu : 0 ≤ u) : 0 ≤ offer d t R e C u := by
  have := entropy_nn d R e hc
  unfold offer; positivity

lemma quote (hc : 0 < C) (hu : 0 < u) (hp : 0 < p)
    (hb : h ≤ b) (hw : ∀ j, weight q d h b j ≤ C)
    (hQ : ((t-1:ℕ):ℝ) ≤ Q) (hm : ((t-1:ℕ):ℝ)*C < size q d l h)
    (hbnd : (size q d l h:ℝ)*offer d t R e C u ≤
      ((size q d l h:ℝ) - ((t-1:ℕ):ℝ)*C)*p*Q) :
    quota q d l t h b R e p Q := by
  refine ⟨hQ,Or.inr ⟨u,C,entropy d R e C/u,hp,hu,hc,
    div_nonneg (entropy_nn _ _ _ hc.le) hu.le,hb,hw,?_,hm,?_⟩⟩
  · rw [mul_div_cancel₀ _ hu.ne']
    unfold entropy
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    gcongr
    exact Nat.sub_le .. 
  unfold offer at hbnd
  rw [slope,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith

lemma offer_change (hc : 0 ≤ C) (hu : 0 < u) (d t e : ℕ) (hr : 0 < R) :
    offer d t (R+d+e) e C u ≤ (d+1:ℝ)*offer d t R e C u := by
  have he : entropy d (R+d+e) e C ≤ (d+1:ℝ)*entropy d R e C := by
    have h : (R+d+e)*d + e ≤ (d+1)*(R*d+e) := by
      nlinarith [Nat.mul_le_mul_right (d*d) hr]
    have := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    unfold entropy
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h) this) hc
  unfold offer
  rw [mul_left_comm ((d:ℝ)+1),mul_add ((d:ℝ)+1),← mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by simp))
    (div_le_div_of_nonneg_right he hu.le)) (by positivity)

def firstRate (r : ℕ) (D N : ℝ) := (1+10*err r)*D/N
def secondRate (r d : ℕ) (D N : ℝ) := 2*r*(d+1:ℝ)^2*D/N
def firstTarget (r : ℕ) (N : ℝ) := (1-4*err r)*N
def secondTarget (r d : ℕ) (N : ℝ) := err r*N/(d+1:ℝ)

variable {X N H D : ℝ}

lemma target_bounds (hr : 64 ≤ r) (hN : 0 < N) (hx : 0 ≤ X)
    (hn : X*(d+1:ℝ)^2 ≤ err r*N) (l : ℕ) :
    X ≤ firstTarget r N ∧ X ≤ secondTarget r d N ∧
      firstTarget r N + (secondTarget r d N + X*(d-l+1:ℕ))*(d-l+1:ℕ) <
        (1-err r)*N := by
  have h := err_low hr
  have e := err_pos hr
  have hd := Nat.cast_nonneg (α := ℝ) d
  have hd' : (d-l+1:ℕ) ≤ (d:ℝ)+1 := by exact_mod_cast (Nat.add_le_add_right (Nat.sub_le d l) 1)
  have h₂ : X ≤ secondTarget r d N := by
    unfold secondTarget
    rw [le_div_iff₀ (by positivity)]
    apply le_trans _ hn
    exact mul_le_mul_of_nonneg_left (by nlinarith) hx
  refine ⟨h₂.trans ?_,h₂,?_⟩
  · unfold firstTarget secondTarget
    apply (div_le_self (by positivity) (by linarith : 1 ≤ (d:ℝ)+1)).trans
    exact mul_le_mul_of_nonneg_right (by linarith) hN.le
  have h₃ : (secondTarget r d N + X*(d-l+1:ℕ))*(d-l+1:ℕ) ≤
      (secondTarget r d N + X*((d:ℝ)+1))*((d:ℝ)+1) := by
    have := hx.trans h₂
    gcongr
  conv_rhs at h₃ =>
    rw [add_mul,secondTarget,div_mul_cancel₀ _ (by positivity)]
  unfold firstTarget
  nlinarith [mul_pos e hN]

lemma reserve_part (hr : 64 ≤ r) (hH : 0 < H)
    (cx : C*X ≤ err r*H) :
    C*X < H ∧ H ≤ (H-X*C)*(1+10*err r)*(1-4*err r) ∧ H ≤ (H-X*C)*2 := by
  have es := err_low hr
  have en := err_pos hr
  have a := mul_le_mul_of_nonneg_right es hH.le
  refine ⟨by linarith,?_,by linarith⟩
  have b : 1 ≤ (1-err r)*(1+10*err r)*(1-4*err r) := by
    nlinarith [mul_le_mul_of_nonneg_right es en.le,pow_pos en 3]
  have c := mul_le_mul_of_nonneg_right
    (show H*(1-err r) ≤ H-X*C by linarith)
    (show 0 ≤ (1+10*err r)*(1-4*err r) from mul_nonneg (by positivity) (by linarith))
  linarith [mul_le_mul_of_nonneg_left b hH.le]

lemma first_enough (hr : 64 ≤ r) (hN : 0 < N) (hH : 0 < H) (hd : 0 ≤ D)
    (cx : C*X ≤ err r*H) :
    H*D ≤ (H-X*C)*firstRate r D N*firstTarget r N := by
  have b := mul_le_mul_of_nonneg_right (reserve_part hr hH cx).2.1 hd
  unfold firstRate firstTarget
  apply b.trans
  field_simp
  exact le_of_eq (by ring)

lemma second_enough (hr : 64 ≤ r) (hN : 0 < N) (hH : 0 < H) (hd : 0 ≤ D)
    (cx : C*X ≤ err r*H) (d : ℕ) :
    H*((d+1:ℝ)*D) ≤ (H-X*C)*secondRate r d D N*secondTarget r d N := by
  have b := mul_le_mul_of_nonneg_right (reserve_part hr hH cx).2.2
    (show 0 ≤ (d+1:ℝ)*D by positivity)
  unfold secondRate secondTarget err
  have : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  apply b.trans
  field_simp
  exact le_of_eq (by ring)

lemma offer_pos (hc : 0 < C) (hu : 0 < u) (t R : ℕ) (he : 0 < e) (d : ℕ) :
    0 < offer d t R e C u := by
  unfold offer entropy
  have : 0 < log 2 := log_pos (by norm_num)
  positivity

lemma sufficient (hr : 64 ≤ r) (hc : 0 < C) (hu : 0 < u)
    (hb : h ≤ b) (hw : ∀ j, weight q d h b j ≤ C)
    (hq : 2 ≤ q) (bc : b ≤ c) (he : 0 < e)
    (hN : 0 < (number q d l:ℝ)) (hH : 0 < (size q d l h:ℝ))
    (hm : (1-err r)*(number q d l:ℝ) ≤ middle q d l b c)
    (hn : ((t-1:ℕ):ℝ)*(d+1:ℝ)^2 ≤ err r*number q d l)
    (cx : C*((t-1:ℕ):ℝ) ≤ err r*size q d l h)
    (L z : ℕ) :
    let D := offer d t (width q l c L z) e C u
    let N := (number q d l:ℝ)
    enough q d l t h h b c L z e (firstRate r D N) (secondRate r d D N)
      (firstTarget r N) (secondTarget r d N) := by
  intro D N
  have d0 : 0 < D := offer_pos hc hu t _ he d
  obtain ⟨a,b',k⟩ := target_bounds hr hN (Nat.cast_nonneg _) hn l
  have co := (reserve_part hr hH cx).1
  rw [mul_comm C] at co
  have nr := err_pos hr
  have rp : 0 < r := by omega
  have hN' : 0 < N := hN
  refine ⟨hq,bc,quote hc hu (by unfold firstRate; positivity) hb hw a co
    (first_enough hr hN hH d0.le cx),quote hc hu (by unfold secondRate; positivity)
       hb hw b' co ?_,k.trans_le hm⟩
  exact (mul_le_mul_of_nonneg_left
    (offer_change hc.le hu d t e (R := width q l c L z) (by unfold width; omega))
    hH.le).trans (second_enough hr hN hH d0.le cx d)

end Cube.Focus
