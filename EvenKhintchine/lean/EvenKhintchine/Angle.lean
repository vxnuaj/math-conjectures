import EvenKhintchine.Directed
import EvenKhintchine.Laplace

noncomputable section
namespace EK.Cert
open Real Finset

def hole (t x : ℝ) := 2*t*x/(t^2-x^2)^2
def loss (x : ℝ) (N : ℕ) := 13/100000 + ∑ k ∈ range N, hole ((k+1:ℝ)*π) x

private theorem hole_le {t u x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) (ht : y < t) (hu : t ≤ u) :
    hole u x ≤ hole t y := by
  have hy0 := hx.trans hy
  have ht0 := hy0.trans_lt ht
  have hu0 := ht0.trans_le hu
  have he (a b : ℝ) (ha : 0 < a) :
      hole a b = 2*b/(a^3*(1-(b/a)^2)^2) := by
    unfold hole
    rw [div_pow,← div_self (pow_ne_zero 2 ha.ne'),← sub_div,div_pow]
    field_simp
  have hz : x/u ≤ y/t := by gcongr
  have hl : 0 < 1-(y/t)^2 := by
    have ha : y/t < 1 := (div_lt_one ht0).mpr ht
    nlinarith [div_nonneg hy0 ht0.le]
  rw [he _ _ hu0,he _ _ ht0]
  gcongr

theorem tail_bound {x : ℝ} {y : ℕ} (hx : 0 ≤ x) (hy : x ≤ sc y) (hy' : sc y < 2)
    (n : ℕ) : loss x n ≤ sc (tail y n) := by
  induction n with
  | zero => norm_num [loss,tail,sc,W]
  | succ n ih =>
    let t := (n+1)*3141590000
    have he : sc t = ((n:ℝ)+1)*(314159/100000) := by unfold t sc W; push_cast;ring
    have ht : sc y < sc t := by rw [he]; linarith [Nat.cast_nonneg (α:=ℝ) n]
    have ht' : y < t := by
      unfold sc W at ht
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)< ↑(1000000000:ℕ))).mp ht
    have hu : sc t ≤ ((n:ℝ)+1)*π := by rw [he]; gcongr;linarith [pi_gt_d6]
    rw [loss,sum_range_succ,← add_assoc,tail,sc_add]
    apply add_le_add ih
    apply le_trans (hole_le hx hy ht hu)
    have hs : 0 < t^2-y^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left ht' (by decide))
    apply le_trans _ (up (2*t*y*W^3) _ (pow_pos hs 2))
    rw [Nat.cast_pow,Nat.cast_sub (Nat.le_of_lt (Nat.pow_lt_pow_left ht' (by decide)))]
    unfold hole sc W
    push_cast
    have he' : ((t:ℝ)/1000000000)^2 - ((y:ℝ)/1000000000)^2 =
        ((t:ℝ)^2-(y:ℝ)^2)/1000000000^2 := by ring
    rw [he',div_pow,div_div_eq_mul_div]
    exact le_of_eq (by ring)

private theorem low_cos {a : ℝ} {x y r p : ℕ} (ha : 0 < a) (hx : sc x ≤ a)
    (hy : a ≤ sc y) (hy' : sc y < 2) (hr : r = rad x y)
    (hp : p = low y r) (h : 0 < p) :
    a^2*(1/2-a^2*sc r) ≤ 1-cos a ∧ sc p ≤ 1/2-a^2*sc r := by
  subst p r
  have hl := rad_bound x y
  have hn := sc_nn x
  have ht : 1/24-a^2/720+a^4/40320 ≤ sc (rad x y) := by
    apply le_trans _ hl; gcongr
  constructor
  · linarith only [cos8 (by nlinarith : a^2 ≤ 36),
      mul_le_mul_of_nonneg_left ht (sq_nonneg (a^2))]
  · apply le_trans (low_bound _ _ h) _
    have := sc_nn (rad x y)
    gcongr

theorem center {a v : ℝ} {x y r p z u : ℕ} (ha : 0 < a) (_hv : 0 < v) (he : cos a = exp (-v))
    (hx : sc x ≤ a) (hy : a ≤ sc y) (hy' : sc y < 2) (hr : r = rad x y)
    (hp : p = low y r) (hz : z = zed x p) (hu : u = curv p z r)
    (hp0 : 0 < p) (hu0 : 0 < u) :
    sc (central y u) ≤ 1/(2*a^2)-1/(4*v) ∧ sc z ≤ 1-cos a := by
  obtain ⟨h1,h2⟩ := low_cos ha hx hy hy' hr hp hp0
  have h3 : a^2*sc p ≤ 1-cos a := (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans h1
  have h4 : sc z ≤ 1-cos a := by
    rw [hz]
    apply le_trans (zed_bound _ _) _
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sc_nn x) hx 2) (sc_nn p)) h3
  refine ⟨?_,h4⟩
  have hc : 0 < cos a := he.symm ▸ exp_pos _
  have hh := logbound (sub_nonneg.mpr (cos_le_one a)) (by linarith) 34
  rw [sub_sub_cancel,he,log_exp,neg_neg,← he] at hh
  have h5 : 0 ≤ logs (sc z) 34 := le_trans (sc_nn _) (logN_bound _ _)
  have h6 : logs (sc z) 34 ≤ logs (1-cos a) 34 := by
    unfold logs
    have := sc_nn z
    gcongr
  have h7 : (a^2*sc p)^2*logs (sc z) 34 ≤ (1-cos a)^2*logs (1-cos a) 34 := by
    have := sc_nn p
    gcongr
  have hh' : a^2/2+a^4*sc u ≤ v := by
    have hb : sc u ≤ sc p^2*logs (sc z) 34 - sc r := by rw [hu];exact curv_bound _ _ _ (hu ▸ hu0)
    linarith only [hh,h1,h7,mul_le_mul_of_nonneg_left hb (show 0 ≤ a^4 by positivity)]
  apply le_trans (central_bound _ _) _
  have hu' := sc_pos hu0
  apply le_trans (b:=sc u/(1+2*a^2*sc u)) (by gcongr) _
  have hb : 0 < a^2/2 + a^4*sc u := by positivity
  apply le_trans (b:=1/(2*a^2)-1/(4*(a^2/2+a^4*sc u))) _ (by gcongr)
  apply le_of_eq
  field_simp
  ring


theorem angle {a v : ℝ} (ha : 0 < a) (hb : a < π/2) (hv : 0 < v) (he : cos a = exp (-v)) :
    Minor.B v + 1/3600 ≤ 1/(2*a^2) - 1/(4*v) - loss a 20 := by
  let i := ⌊a * 2000⌋₊
  have hi : i < 3142 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith [pi_lt_d6])
  let x := i*500000
  let y := (i+1)*500000
  let r := rad x y
  let p := low y r
  let z := zed x p
  let u := curv p z r
  have hx : sc x ≤ a := by
    have h : (i:ℝ) ≤ a*2000 := Nat.floor_le (by positivity)
    unfold sc x W; push_cast; linarith
  have hy : a ≤ sc y := by
    have h : a*2000 < (i:ℝ)+1 := Nat.lt_floor_add_one _
    unfold sc y W; push_cast; linarith
  have hy' : sc y < 2 := by
    have h : (i:ℝ) < 3142 := by exact_mod_cast hi
    unfold sc y W; push_cast; linarith
  have hh := grid i hi
  unfold checkCell checkAt at hh
  dsimp only at hh
  obtain ⟨hp,hu,hz,hcert⟩ := of_decide_eq_true hh
  obtain ⟨hc,hd⟩ := center (u:=u) (z:=z) (p:=p) (r:=r) ha hv he hx hy hy' rfl rfl rfl rfl hp hu
  have hT := tail_bound ha.le hy hy' 20
  let c := W-z
  have h0 : 0 < cos a := he.symm ▸ exp_pos _
  have h1 : cos a ≤ sc c := by
    unfold c
    rw [sc_sub hz.le,show sc W = 1 by norm_num [sc,W]]
    linarith
  have h2 := (pow_le_pow_left₀ h0.le h1 15).trans (pow15_bound c)
  have h3 : (10000:ℝ)*sc (tail y 20)+1253*sc c+165*sc (c^15/W^14+1)+25/9 ≤
      10000*sc (central y u)+681 := by
    have h : (10000:ℝ)*(tail y 20:ℝ)+1253*(c:ℝ)+165*(((c^15/W^14+1:ℕ)):ℝ)+848644441 ≤
        10000*(central y u:ℝ)+679*(W:ℝ) := by exact_mod_cast hcert
    unfold sc
    unfold W at h ⊢
    norm_num only [Nat.cast_ofNat] at h ⊢
    linarith only [h]
  unfold Minor.B Minor.poly
  rw [← he]
  linarith only [hc,hT,h1,h2,h3]
end EK.Cert
