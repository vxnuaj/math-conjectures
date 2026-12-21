/- Project the exact discrepancy question at tied demands onto the third path.
No rounding box on the total is imposed. -/
import Msverify.K3.Live.EqualTop

namespace Msverify.K3.RedCuts
open Q2.JointFractional Finset

noncomputable def lo {R : Type*} [Ring R] (d b x : ℝ) (z : R) : R :=
  if x ≤ d then 0 else if x ≤ d+b then 1-z else if x ≤ 2*d then 1 else 2-z

noncomputable def hi {R : Type*} [Ring R] (d b x : ℝ) (z : R) : R :=
  if x < b then 1-z else if x < d then 1 else if x < d+b then 2-z else 2

variable {d b x : ℝ} {z n : ℤ}

theorem ordered (hd : b ≤ d) (hz : z = 0 ∨ z = 1) :
    0 ≤ lo d b x z ∧ lo d b x z ≤ hi d b x z := by
  unfold lo hi
  grind

theorem row (hb : 0 < b) (hd : b ≤ d) (hx : 0 ≤ x) (hu : x ≤ 2*d+b)
    (hz : z = 0 ∨ z = 1) (hn : 0 ≤ n ∧ n ≤ 2) :
    |d*(n : ℝ) + b*(z : ℝ) - x| ≤ d ↔ lo d b x z ≤ n ∧ n ≤ hi d b x z := by
  rw [abs_le]
  rcases hz with rfl | rfl <;> rcases show n = 0 ∨ n = 1 ∨ n = 2 by omega with rfl|rfl|rfl <;>
    norm_num [lo,hi] <;> grind

theorem fractional {g p : ℝ} (hb : 0 < b) (hd : b ≤ d)
    (hp : 0 ≤ p ∧ p ≤ 1) (hg : 0 ≤ g ∧ g ≤ 2) (h : x = d*g + b*p) :
    lo d b x p ≤ g ∧ g ≤ hi d b x p := by
  have h0 := mul_nonneg hb.le hp.1
  have h1 := mul_le_of_le_one_right hb.le hp.2
  have h2 := mul_nonneg (sub_nonneg.mpr hd) hp.1
  have h3 := mul_le_of_le_one_right (sub_nonneg.mpr hd) hp.2
  have h4 : 0 < d := hb.trans_le hd
  constructor
  · unfold lo
    split
    · exact hg.1
    split
    · apply le_of_mul_le_mul_left _ h4
      linarith
    split <;> apply le_of_mul_le_mul_left _ h4 <;> linarith
  · unfold hi
    split
    · apply le_of_mul_le_mul_left _ h4
      linarith
    split
    · apply le_of_mul_le_mul_left _ h4
      linarith
    split
    · apply le_of_mul_le_mul_left _ h4
      linarith
    · exact hg.2

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

def supply (I : K3Instance tail head) (v : V) :=
  endpointBalance I.source (I.terminal 0) 1 v + endpointBalance I.source (I.terminal 1) 1 v

def Pass (p : A → ℝ) (S : Finset V) : Prop :=
  (∑ v ∈ S, (supply I v : ℝ)) ≤
    (∑ e ∈ outCut tail head S, hi I.d2 I.d3 (X.aggregate e) (p e)) -
    ∑ e ∈ inCut tail head S, lo I.d2 I.d3 (X.aggregate e) (p e)

theorem original (he : I.d1 = I.d2) (S : Finset V) :
    Pass X (X.normalized 2) S := by
  let g := fun a => X.normalized 0 a + X.normalized 1 a
  have hr (a) := fractional (x := X.aggregate a) (g := g a) I.d3_pos I.d3_le_d2
    (X.windows.normalized_bounds 2 a)
    (by unfold g; constructor <;> linarith [(X.windows.normalized_bounds 0 a).1,
      (X.windows.normalized_bounds 1 a).1, (X.windows.normalized_bounds 0 a).2,
      (X.windows.normalized_bounds 1 a).2])
    (by rw [X.aggregate_eq_normalized_three,he]; unfold g; ring)
  have hv (v) : (supply I v : ℝ) = div tail head g v := by
    have hadd : div tail head g v = div tail head (X.normalized 0) v +
        div tail head (X.normalized 1) v := by
      simp [g,div,sum_add_distrib]; ring
    rw [hadd,X.div_normalized,X.div_normalized]
    simp [supply,endpointBalance,realEndpointBalance]
  unfold Pass
  simp_rw [hv]
  rw [crossing_identity]
  exact sub_le_sub (sum_le_sum fun a _ => (hr a).2) (sum_le_sum fun a _ => (hr a).1)

omit [Fintype V] [DecidableEq A] in
theorem int_iff (f : A → ℤ) (S : Finset V) :
    Pass X (fun a => (f a : ℝ)) S ↔
    ∑ v ∈ S, supply I v ≤
      (∑ e ∈ outCut tail head S, hi I.d2 I.d3 (X.aggregate e) (f e)) -
        ∑ e ∈ inCut tail head S, lo I.d2 I.d3 (X.aggregate e) (f e) := by
  rw [← Int.cast_le (R := ℝ),Int.cast_sub,Int.cast_sum,Int.cast_sum,Int.cast_sum]
  simp [Pass,lo,hi]

theorem good (he : I.d1 = I.d2) (q : Routing tail head I.source I.terminal) :
    FinalGood tail head X q ↔ ∀ a,
      lo I.d2 I.d3 (X.aggregate a) ((q 2).flow a) ≤ (q 0).flow a + (q 1).flow a ∧
      (q 0).flow a + (q 1).flow a ≤ hi I.d2 I.d3 (X.aggregate a) ((q 2).flow a) := by
  apply forall_congr'
  intro a
  have hh := Direct.total_bound X a
  have h := row I.d3_pos I.d3_le_d2 ((X.isFractional tail head).1 a)
    (by linarith : X.aggregate a ≤ 2*I.d2+I.d3) ((q 2).flow_eq_zero_or_one a)
    (n := (q 0).flow a + (q 1).flow a) (by
      have := (q 0).flow_eq_zero_or_one a
      have := (q 1).flow_eq_zero_or_one a
      omega)
  rw [← h,Int.cast_add,mul_add,routingLoad,Fin.sum_univ_three]
  change |I.d1 * _ + I.d2 * _ + I.d3 * _ - _| ≤ I.d1 ↔ _
  rw [he]

theorem fixed (he : I.d1 = I.d2)
    (P : DirectedPath tail head I.source (I.terminal 2)) :
    (∃ q : Routing tail head I.source I.terminal, q 2 = P ∧ FinalGood tail head X q) ↔
    ∀ S, Pass X (fun a => (P.flow a : ℝ)) S := by
  simp_rw [int_iff]
  constructor
  · rintro ⟨q,rfl,hq⟩ S
    have h := (good X he q).mp hq
    let g := fun e => (q 0).flow e + (q 1).flow e
    have hh (v) : supply I v = div tail head g v := by
      unfold g supply
      rw [div_pointwise_add,DirectedPath.div_flow,DirectedPath.div_flow]
    simp_rw [hh]
    rw [crossing_identity]
    exact sub_le_sub (sum_le_sum fun a _ => (h a).2) (sum_le_sum fun a _ => (h a).1)
  · intro h
    have bounds (a) := ordered (x := X.aggregate a) I.d3_le_d2 (P.flow_eq_zero_or_one a)
    have hb : ∑ v, supply I v = 0 := by simp [supply,sum_add_distrib,sum_endpointBalance]
    obtain ⟨g,hg,hd⟩ := boundedTransshipment_of_cut tail head (fun a => (bounds a).2) hb h
    obtain ⟨Q,R,hr⟩ := two_paths tail head I.dag (I.terminal_ne_source 0)
      (I.terminal_ne_source 1) (fun a => (bounds a).1.trans (hg a).1) hd
    refine ⟨triple (t := I.terminal) Q R P,rfl,(good X he _).mpr (fun a => ?_)⟩
    have hn := hg a
    rw [← hr a] at hn
    exact hn

theorem select (he : I.d1 = I.d2) :
    (∃ q : Routing tail head I.source I.terminal, FinalGood tail head X q) ↔
      ∃ P : DirectedPath tail head I.source (I.terminal 2),
        ∀ S, Pass X (fun a => (P.flow a : ℝ)) S := by
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q 2,(fixed X he (q 2)).mp ⟨q,rfl,hq⟩⟩
  · rintro ⟨P,hP⟩
    obtain ⟨q,_,hq⟩ := (fixed X he P).mpr hP
    exact ⟨q,hq⟩

def Selection : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (K : K3Instance tail head) (Y : K3FractionalFlow tail head K),
    Function.Injective K.terminal → K.OpenRegime → K.d1 = K.d2 →
    (∃ a, K.d2 + K.d3 < Y.aggregate a ∧ Y.aggregate a < 2*K.d2) →
    ∃ P : DirectedPath tail head K.source (K.terminal 2),
      ∀ S, Pass Y (fun a => (P.flow a : ℝ)) S

theorem exact_target : C1.ThreeDemands ↔ Selection := by
  rw [EqualTop.iff_band]
  constructor
  · intro h V A fv fa ev ea u v K Y hi ho he hb
    exact (select Y he).mp (h V A u v K Y hi ho he hb)
  · intro h V A fv fa ev ea u v K Y hi ho he hb
    exact (select Y he).mpr (h V A u v K Y hi ho he hb)


noncomputable def margin (p : A → ℝ) (S : Finset V) : ℝ :=
    ((∑ e ∈ outCut tail head S, hi I.d2 I.d3 (X.aggregate e) (p e)) -
    ∑ e ∈ inCut tail head S, lo I.d2 I.d3 (X.aggregate e) (p e)) -
    ∑ v ∈ S, (supply I v : ℝ)

omit [Fintype V] [DecidableEq A] in
theorem pass_iff (p : A → ℝ) (S : Finset V) :
    Pass X p S ↔ 0 ≤ margin X p S := sub_nonneg.symm

omit [Fintype V] in
theorem average {w : DirectedPath tail head I.source (I.terminal 2) → ℝ}
    (hs : ∑ P, w P = 1)
    (hl : ∀ a, X.normalized 2 a = ∑ P, w P * (P.flow a : ℝ)) (S : Finset V) :
    ∑ P, w P * margin X (fun a => (P.flow a : ℝ)) S = margin X (X.normalized 2) S := by
  have hh (e : A) : ∑ P, w P * hi I.d2 I.d3 (X.aggregate e) (P.flow e : ℝ) =
      hi I.d2 I.d3 (X.aggregate e) (X.normalized 2 e) := by
    unfold hi
    split_ifs <;> simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,hl,mul_one,one_mul]
  have hb (e : A) : ∑ P, w P * lo I.d2 I.d3 (X.aggregate e) (P.flow e : ℝ) =
      lo I.d2 I.d3 (X.aggregate e) (X.normalized 2 e) := by
    unfold lo
    split_ifs <;> simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,hl,mul_zero,sum_const_zero,mul_one,one_mul]
  unfold margin
  simp only [mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := inCut tail head S),
    sum_comm (s := univ) (t := S)]
  simp_rw [hh,hb,← sum_mul,hs,one_mul]

/-- No fixed nonnegative weighting of cuts can exclude every supported path.
The path may depend on the weights. -/
theorem prices (he : I.d1 = I.d2) (weight : Finset V → ℝ) (hweight : ∀ S, 0 ≤ weight S) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      (∀ a, P.flow a = 1 → 0 < X.normalized 2 a) ∧
      0 ≤ ∑ S, weight S * margin X (fun a => (P.flow a : ℝ)) S := by
  have hf : RealSTFlow tail head I.source (I.terminal 2) 1 (X.normalized 2) :=
    ⟨X.normalized_nonneg 2,X.div_normalized 2⟩
  obtain ⟨w,hw,hs,hl⟩ := hf.pathDecomposition tail head I.dag (I.terminal_ne_source 2) zero_le_one
  let cost := fun P : DirectedPath tail head I.source (I.terminal 2) =>
    ∑ S, weight S * margin X (fun a => (P.flow a : ℝ)) S
  have hmean : 0 ≤ ∑ P, w P * cost P := by
    unfold cost
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_nonneg fun S _ => ?_
    simp_rw [mul_left_comm (w _) (weight S), ← mul_sum, average X hs hl]
    exact mul_nonneg (hweight S) ((pass_iff X _ S).mp (original X he S))
  have ex : ∃ P, 0 < w P ∧ 0 ≤ cost P := by
    by_contra! no
    have hp : ∃ P, 0 < w P := by
      by_contra! hn
      have := sum_nonpos (s := univ) (fun P _ => hn P)
      linarith
    obtain ⟨P,hP⟩ := hp
    have hneg : ∑ Q, w Q * cost Q < ∑ _Q : DirectedPath tail head I.source (I.terminal 2), (0:ℝ) := by
      apply sum_lt_sum _ ⟨P,mem_univ _,mul_neg_of_pos_of_neg hP (no P hP)⟩
      intro Q _
      rcases (hw Q).eq_or_lt with h|h
      · rw [← h,zero_mul]
      · exact (mul_neg_of_pos_of_neg h (no Q h)).le
    rw [sum_const_zero] at hneg
    exact (not_lt_of_ge hmean) hneg
  obtain ⟨P,hP,hg⟩ := ex
  refine ⟨P,fun a ha => ?_,hg⟩
  rw [hl]
  apply lt_of_lt_of_le _ (single_le_sum
    (f := fun Q => w Q * (Q.flow a : ℝ))
    (fun Q _ => mul_nonneg (hw Q) (by exact_mod_cast Q.flow_nonneg a)) (mem_univ P))
  simpa [ha] using hP


theorem each_cut (he : I.d1 = I.d2) (S : Finset V) :
    ∃ P : DirectedPath tail head I.source (I.terminal 2),
      (∀ a, P.flow a = 1 → 0 < X.normalized 2 a) ∧
      Pass X (fun a => (P.flow a : ℝ)) S := by
  obtain ⟨P,hp,h⟩ := prices X he (fun T => if T = S then 1 else 0)
    (by intro T; split <;> norm_num)
  exact ⟨P,hp,(pass_iff X _ S).mpr (by simpa using h)⟩

theorem obstruction (he : I.d1 = I.d2) :
    (¬ ∃ q : Routing tail head I.source I.terminal, FinalGood tail head X q) ↔
    ∀ P : DirectedPath tail head I.source (I.terminal 2),
      ∃ S, margin X (fun a => (P.flow a : ℝ)) S < 0 := by
  rw [select X he]
  simp only [pass_iff,not_exists,not_forall,not_le]


end Msverify.K3.RedCuts
