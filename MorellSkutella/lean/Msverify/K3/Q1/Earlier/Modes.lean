/-
Q1-03 and Q1-06e refinements. Weights form corners of the
parameter box. No extremality of an LP optimizer is assumed.
-/
import Msverify.K3.Q1.Earlier.Window
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


theorem coordinate (p : Parameters) (h : Bool) {a b r : ℝ}
    (ha : 1 ≤ a ∧ a ≤ d p) (hb : 1 ≤ b ∧ b ≤ d p)
    (hr : 0 < r) (hr' : r < 1) (he : wt p h = r*a + (1-r)*b) :
    a = wt p h ∧ b = wt p h := by
  have hs : 0 < 1-r := by linarith
  cases h
  · change (1 : ℝ) = _ at he
    change a = 1 ∧ b = 1
    constructor
    · by_contra hn
      have hu := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha.1 (Ne.symm hn)) hr
      linarith [mul_le_mul_of_nonneg_left hb.1 hs.le]
    by_contra hn
    have hu := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb.1 (Ne.symm hn)) hs
    linarith [mul_le_mul_of_nonneg_left ha.1 hr.le]
  change d p = _ at he
  change a = d p ∧ b = d p
  constructor
  · by_contra hn
    have hu := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha.2 hn) hr
    linarith [mul_le_mul_of_nonneg_left hb.2 hs.le]
  by_contra hn
  have hu := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb.2 hn) hs
  linarith [mul_le_mul_of_nonneg_left ha.2 hr.le]

theorem corner {ι : Type*} (p : Parameters) (h : ι → Bool) {a b : ι → ℝ} {r : ℝ}
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ d p) (hb : ∀ i, 1 ≤ b i ∧ b i ≤ d p)
    (hr : 0 < r) (hr' : r < 1) (he : ∀ i, wt p (h i) = r*a i + (1-r)*b i) :
    a = wt p ∘ h ∧ b = wt p ∘ h := by
  have hc i := coordinate p (h i) (ha i) (hb i) hr hr' (he i)
  exact ⟨funext fun i => (hc i).1,funext fun i => (hc i).2⟩

theorem perturbation (p : Parameters) : G p < d p := by
  unfold G d
  nlinarith [p.beta_le_alpha,p.beta_pos,p.beta_lt_one]

theorem high_difference {x : Letter} (ha : A x = true) :
    price p x true true - price p x true false = p.beta*(2+p.beta-(t x : ℝ)) := by
  simp [price,ha,wt,D,d,max_eq_left p.beta_nonneg,max_eq_right (neg_nonpos.mpr p.beta_nonneg)]
  ring

theorem low_base (s : Finset (Fin n)) :
    window p w s false (fun _ => false) = base p w s s := by
  have he (x : Letter) : (repairs p x false false).cell p x = plain.cell p x := by
    cases x <;> simp [repairs,wt,Buy.cell,plain,A,out,localRow,B]
  simp [window,base,slots,he,wt]

theorem two_anchor {s : Finset (Fin n)} (hs : Span w s) (hn : cnt w s na = 2)
    (hm : cnt w s km = 1) (hv : bal w s = 4) : (base p w s s).pass := by
  rw [(windowed_iff hs).2,R0,hn,hm,hv]
  linarith [p.beta_lt_one,p.beta_le_alpha]

theorem anchored_no_mid {l : Fin n} (hl : LastEntry w l) (hv : 4 ≤ bal w univ)
    (hn : 1 ≤ cnt w univ na) (hm : cnt w univ km = 0) : (t0 p w l).pass := by
  rw [t0_iff hl,hm]
  linarith [p.beta_lt_one,mul_nonneg p.alpha_nonneg (sub_nonneg.mpr hn)]

/-- Exact residual coefficients, including the null entry. -/
theorem repairs_exact (p : Parameters) (x : Letter) (h m : Bool) :
    let c := (repairs p x h m).cell p x
    c.u + sign x = (if x = z then 1 else if B x then 1-wt p m/d p else 0) ∧
    c.v + sign x * wt p h =
      (if x = z then wt p h else if out x then 0 else max (wt p h-wt p m) 0) := by
  have hd : 1 ≤ d p := by unfold d; linarith [p.beta_pos]
  have hz := (d_pos p).ne'
  cases x <;> cases h <;> cases m <;>
    simp [repairs,wt,Buy.cell,localRow,sign,A,B,out,
      max_eq_left (sub_nonneg.mpr hd),max_eq_right (sub_nonpos.mpr hd),hz] <;>
    try constructor
  all_goals first | ring1 | (field_simp; ring)

/-- The implementation of T2′ may keep trailing zeros in its
suffix. This affects their columns but never the price. -/
theorem more_zeros {s r : Finset (Fin n)} (hs : s ⊆ r)
    (hz : ∀ i ∈ r, i ∉ s → w i = z) (h : Bool) (m : Fin n → Bool) :
    (window p w s h m).rhs = (window p w r h m).rhs := by
  rw [window_rhs,window_rhs]
  congr 1
  apply sum_subset hs
  intro i hi hni
  simp [hz i hi hni,price,A,B,out]

theorem pure_scaled (p : Parameters) (hb : ∀ i, B (w i) = true) (hv : 4 ≤ cnt w univ t) :
    d p*(t3 p w).rhs = (allHigh p w univ).rhs ∧
    ∀ i, ((allHigh p w univ).atSlot i).u = 0 ∧ ((allHigh p w univ).atSlot i).v = 0 := by
  obtain ⟨_,_,hr,_⟩ := pure_B p hb hv
  have hn : cnt w univ na = 0 := by
    apply sum_eq_zero
    intro i _
    have h := hb i
    cases hx : w i <;> simp [hx,na,bit,A,B] at h ⊢
  have he : cnt w univ ex = 0 ∧ cnt w univ km = 0 := by
    constructor <;> apply sum_eq_zero <;> intro i _ <;> have h := hb i <;>
      cases hx : w i <;> simp [hx,ex,km,out,bit,B] at h ⊢
  have hd := d_pos p
  constructor
  · rw [hr,high_rhs,hn,bal,he.1,he.2,target_eq]
    field_simp
    ring
  intro i
  have h := hb i
  have hh := repairs_exact p (w i) true true
  have ho : out (w i) = false := by cases hx : w i <;> simp [hx,B,out] at h ⊢
  have hz : w i ≠ z := fun heq => by simp [heq,B] at h
  simpa [allHigh,window,plus,slots,frame,h,ho,hz,wt,hd.ne'] using hh

end
end Msverify.K3.Q1.Earlier
