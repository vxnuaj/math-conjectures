import Covering.IdleSplit

/-! All alphabet sizes above 15, with no upper cutoff, in the range
where the idle anchor construction can pay for all demands. -/
noncomputable section
namespace Cube.Idle
variable {n q d l t r m u v k : ℕ}

lemma factors (hr : 64 ≤ r) :
    (1+8*err r)*((1+err r)*(1+2*err r))*(1+2*err r) ≤ 1+16*err r := by
  have he := err_pos hr
  have hu := err_low hr
  have h1 : (1+err r)*(1+2*err r) ≤ 1+4*err r := by nlinarith
  have h2 : (1+8*err r)*(1+4*err r) ≤ 1+13*err r := by nlinarith
  apply (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans h2) (by positivity)).trans
  nlinarith

lemma price_transfer (hr : 64 ≤ r) (hd : 16*r ≤ d) (hm : 3 ≤ d-l)
    (hk : 0 < k)
    (hh : (number q d l:ℝ) ≤ (1+2*err r)*((number (d^4) d l:ℝ)*k^(d-l)))
    (hs : u=t ∧ v=1 ∨ cap (d^4) d l ≤ 2*u ∧
      (u*v)*cap (d^4) d l ≤ t*(cap (d^4) d l+2))
    (hn : 0 < number q d l) :
    ((1+8*err r)*target r d u / number (d^4) d l)*v/(k:ℝ)^(d-l) ≤
      (1+16*err r)*target r d t / number q d l := by
  have hd' : 0 < d := by omega
  haveI : NeZero (d^4) := ⟨by positivity⟩
  have hp : (0:ℝ) < number (d^4) d l := Nat.cast_pos.mpr (number_pos (by omega))
  have he := err_pos hr
  have hX : 0 ≤ target r d t := by unfold target; positivity
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn)]
  apply (mul_le_mul_of_nonneg_left hh (by unfold target; positivity)).trans
  calc
    _ = (1+8*err r)*(target r d u*v)*(1+2*err r) := by field_simp
    _ ≤ (1+8*err r)*((1+err r)*(1+2*err r)*target r d t)*(1+2*err r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (target_scale hr hd hm hs) (by positivity)) (by positivity)
    _ ≤ _ := (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right (factors hr) hX)

theorem lifted [NeZero q] (hr : 64 ≤ r) (hd : 16*r ≤ d) (hD : 2^100 ≤ d)
    (hq : 16 ≤ q) (hz : d < digits q) (hm : 3 ≤ d-l) (hn : d ≤ n)
    (ht : 0 < t) (hu : 16^(d-l)*t ≤ number q d l) :
    affordable (Fin n) q d l t ((1+16*err r)*target r d t / number q d l) := by
  have hd' : 0 < d := by omega
  haveI : NeZero (d^4) := ⟨by positivity⟩
  obtain ⟨L,b,hL,hb,hs,hk,he⟩ := Code.parameters_short hr (by omega) hD hz
    (by omega) (Nat.sub_le d l)
  have hK : 0 < b^L := by positivity
  haveI : NeZero (b^L) := ⟨hK.ne'⟩
  have hc := Code.capacity_ratio (d:=d) (l:=l) (q:=q) (R:=r) hK
    (by rw [Nat.cast_pow]; exact he) hd'
  obtain ⟨u,v,_,hu',hv,hg,hp⟩ := Code.divide ht (split_demand hr (by omega) (by omega) hu hc)
  have h4 : 16 ≤ d^4 := (show 16 ≤ d by omega).trans (Nat.le_self_pow (by decide) _)
  have hi : r*d^2 ≤ d^4 := by
    apply (Nat.mul_le_mul_right _ (show r ≤ d by omega)).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd' (by decide)
  have ha := sparse (Fin n) hr (by omega) h4 (Code.base_digits hD) (by omega)
    (g:=true) (fun _ => hi) hu'
  exact (Code.adaptive (by omega) hk ha (fun f => Code.power hL hs f _ b hb) hv).mono
    hg (price_transfer hr hd hm hK hc hp (number_pos (by omega)))

theorem all_sparse [NeZero q] (hr : 64 ≤ r) (hd : 16*r ≤ d) (hD : 2^100 ≤ d)
    (hq : 16 ≤ q) (hm : 3 ≤ d-l) (hn : d ≤ n)
    (ht : 0 < t) (hu : 16^(d-l)*t ≤ number q d l) :
    affordable (Fin n) q d l t ((1+16*err r)*target r d t / number q d l) := by
  by_cases hz : digits q ≤ d
  · have he := err_pos hr
    apply (sparse (Fin n) hr (by omega) hq hz (by omega) (g:=false) (by simp)
      (small_demand hq hu)).forget.mono le_rfl
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by unfold target; positivity)) (by positivity)
  exact lifted hr hd hD hq (by omega) hm hn ht hu

end Cube.Idle
