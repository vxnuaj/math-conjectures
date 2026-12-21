module
public import PlanarCover.Five
public import PlanarCover.Steps
import Mathlib.Algebra.Order.Archimedean.Basic
/-! Sharpness of the multiplier five in the rational Dirichlet formulation. -/
@[expose] public section
namespace Cover.Voltage
open Finset Five
namespace Strip

lemma at_start (r : ℕ) (a x y : ℚ) :
    4*(mass r*a - mix r x y) ≤ 2*(x-a)^2 + 2*(y-a)^2 + 2*(mass r)^2 := by
  unfold mass mix
  linarith only [sq_nonneg (a-x-(1+c r)),sq_nonneg (a-y-c r),c_pos r,sq_nonneg (c r)]

lemma at_end (r : ℕ) (b x y : ℚ) :
    4*(mix r x y - mass r*b) ≤ 2*(x-b)^2 + 2*(y-b)^2 + 2*(mass r)^2 := by
  unfold mass mix
  linarith only [sq_nonneg (x-b-(1+c r)),sq_nonneg (y-b-c r),c_pos r,sq_nonneg (c r)]

abbrev order (q r : ℕ) := 3 + q * width r + 1

/-- A potential inequality for every strip, including the two end triangles. -/
lemma certificate (q r : ℕ) :
    ∃ (G : Fin (order q r) → Finset (Fin (order q r))) (a b : Fin (order q r)),
      SimpleConnected G ∧ Excludes G 3 ∧ a ∉ ball G b (q+1) ∧
      ∀ f : Fin (order q r) → ℚ,
        4*mass r*(f a-f b) ≤ E G f + 2*mass r*((q:ℚ)+2*mass r) := by
  let V := Fin (order q r)
  have size : Fintype.card V = order q r := Fintype.card_fin _
  obtain ⟨d,a,x,y,c0,ad,la,lx,ly,s,h⟩ := start (V := V) (by rw [size]; unfold order; omega)
  obtain ⟨e,u,v,i,t,lu,lv,k⟩ := chain q r s lx ly (by rw [c0,size]; unfold order; omega)
  obtain ⟨g,b,j,_,lb,o,hg⟩ := add_tip t (by rw [i.count,c0,size]; unfold order; omega) (q+2)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨sc,ex⟩ := full o (by rw [j.count,i.count,c0,size])
  refine ⟨g.G,a,b,sc,ex,?_,fun f => ?_⟩
  · intro ha
    have z := distant (d := g) b a (q+1) ha
    rw [lb,(i.trans j).fix _ ad,la] at z
    omega
  · linarith only [h f,k f,hg f,at_start r (f a) (f x) (f y),at_end r (f b) (f u) (f v)]

variable {V : Type} [DecidableEq V] [Fintype V] {G : V → Finset V}

omit [DecidableEq V] in
lemma scale_E (G : V → Finset V) (f : V → ℚ) (t : ℚ) :
    E G (fun x => t*f x) = t^2 * E G f := by
  simp only [E,← mul_sub,mul_pow,mul_sum]

omit [DecidableEq V] in
lemma unit_bound (m : ℚ) (q : ℕ) (hm : 0 < m) (a b : V)
    (h : ∀ f : V → ℚ, 4*m*(f a-f b) ≤ E G f + 2*m*((q:ℚ)+2*m))
    (f : V → ℚ) (ha : f a = 1) (hb : f b = 0) :
    2*m ≤ ((q:ℚ)+2*m)*E G f := by
  have t := h (fun x => ((q:ℚ)+2*m)*f x)
  rw [ha,hb,scale_E] at t
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < (q:ℚ)+2*m by positivity)
  linarith only [t]

lemma approach {C : ℚ} (h : C < 5) : ∃ q r : ℕ,
    C*((q:ℚ)+2*mass r) < ((q:ℚ)+2)*mass r := by
  obtain ⟨r,hr⟩ := exists_nat_gt (2 / (5-C))
  have h' : 2 < (r:ℚ)*(5-C) := (div_lt_iff₀ (by linarith : (0:ℚ) < 5-C)).mp hr
  have le : C < mass r := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (r:ℚ)+1 by positivity)
    unfold mass
    linarith only [h',(c_bounds r).2.2,h]
  obtain ⟨q,hq⟩ := exists_nat_gt ((2*C*mass r-2*mass r)/(mass r-C))
  refine ⟨q,r,?_⟩
  linarith only [(div_lt_iff₀ (sub_pos.mpr le)).mp hq]

end Strip
open Strip

theorem below_five {C : ℚ} (lt : C < 5) :
    ∃ (n : ℕ) (G : Fin n → Finset (Fin n)), SimpleConnected G ∧ Excludes G 3 ∧ ¬Ratio G C := by
  obtain ⟨q,r,h⟩ := approach lt
  obtain ⟨G,a,b,sc,ex,far,p⟩ := certificate q r
  refine ⟨_,G,sc,ex,?_⟩
  intro hC
  obtain ⟨f,ha,hb,e⟩ := hC a b (q+2) (by omega) far
  have t := unit_bound _ _ (mass_pos r) a b p f ha hb
  push_cast at e
  have mp := mass_pos r
  linarith only [h,mul_le_mul_of_nonneg_left t (show 0 ≤ (q:ℚ)+2 by positivity),
    mul_le_mul_of_nonneg_left e (show 0 ≤ (q:ℚ)+2*mass r by positivity)]

/-- The universal comparison constant for K₂,₃-minor-free graphs is five. -/
theorem sharp_five (C : ℚ) :
    (∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G 3 → Ratio G C) ↔ 5 ≤ C := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨n,G,sc,ex,no⟩ := below_five lt
    exact no (h G sc ex)
  · intro le V _ _ G sc ex a b n hn far
    obtain ⟨f,ha,hb,e⟩ := five sc ex a b n hn far
    exact ⟨f,ha,hb,by linarith only [e,le]⟩

end Cover.Voltage
