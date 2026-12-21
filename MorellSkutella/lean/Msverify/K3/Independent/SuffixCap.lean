/- Reserve a single arc for the light path immediately after the
new terminal. Its extra upper charge on a cut is below b. -/
import Msverify.K3.Independent.BluePrefix
import Msverify.K3.Independent.Trim

namespace Msverify.K3.Independent.Suffix.Cap

open Finset RedPrefix BluePrefix Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ} {a : A}

/-- Reserve enough capacity on a for a later extension by b. -/
noncomputable def bound (D b y : ℝ) : ℤ := by
  classical
  exact if y < b then 0 else if y < D+b then 1 else 2

omit [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq V] in
theorem loss {y : ℝ} (hy : y < D+b) :
    y < (bound D b y : ℝ)*D+b := by
  unfold bound
  split_ifs <;> push_cast <;> linarith

/-- Q may be the zero flow if f=s. -/
theorem round (h : BluePrefix.Input tail head s u f x D b (D-b))
    (Q : A → ℤ) (hn : ∀ i, 0 ≤ Q i) (hd : ∀ v, div tail head Q v = endpointBalance s f 1 v)
    (ha : tail a = f) (hz : Q a = 0) {y : ℝ} (hy : x a ≤ y) (hy' : y < D+b) :
    ∃ N : A → ℤ, (∀ i, 0 ≤ N i ∧ ((N i : ℝ)-1)*D < x i + (D-b)*(Q i : ℝ) ∧
      x i + (D-b)*(Q i : ℝ) < ((N i : ℝ)+1)*D) ∧
      (∀ v, div tail head N v = B s u f v) ∧ N a ≤ bound D b y := by
  let z (i : A) := (x i + (D-b)*(Q i : ℝ))/D
  let c := bound D b y
  let U (i : A) := if i = a then min c ⌈z i⌉ else ⌈z i⌉
  have hpos := h.pos
  have hnz (i) : 0 ≤ z i := div_nonneg (add_nonneg (h.nn i)
    (mul_nonneg h.an (by exact_mod_cast hn i))) hpos.le
  have hcost : z a < (c : ℝ) + b / D := by
    unfold z
    rw [hz,Int.cast_zero,mul_zero,add_zero,add_div' _ _ _ hpos.ne',div_lt_div_iff_of_pos_right hpos]
    exact hy.trans_lt (loss hy')
  have hle (i) : ⌊z i⌋ ≤ U i := by
    unfold U
    split
    · subst i
      refine le_min ?_ (Int.floor_le_ceil _)
      apply Int.lt_add_one_iff.mp
      have he := (Int.floor_le (z a)).trans_lt (hcost.trans_le
        (add_le_add_right (div_le_one_of_le₀ (show b ≤ D by linarith [h.an]) hpos.le) _))
      exact_mod_cast he
    exact Int.floor_le_ceil _
  have hdiv (v) : div tail head z v =
      (div tail head x v + realEndpointBalance s f (D-b) v)/D := by
    have hcast : ((div tail head Q v : ℤ) : ℝ) = realEndpointBalance s f 1 v := by
      rw [hd]
      simp [endpointBalance,realEndpointBalance]
    have hq : (D-b)*((div tail head Q v : ℤ) : ℝ) = realEndpointBalance s f (D-b) v := by
      rw [hcast]
      unfold realEndpointBalance
      split_ifs <;> ring
    rw [← hq]
    simp only [div,z,← sum_div,sum_add_distrib,← sub_div,Int.cast_sub,Int.cast_sum,mul_sum,mul_sub]
    ring
  have cut : ∀ S : Finset V, (∑ v ∈ S, B s u f v) ≤
      (∑ i ∈ outCut tail head S, U i) - (∑ i ∈ inCut tail head S, ⌊z i⌋) := by
    intro S
    obtain ⟨m,hm,hD,hf,_,he⟩ := h.cut S
    have gap : (∑ v ∈ S, B s u f v : ℤ) < ∑ v ∈ S, div tail head z v +
        (1 - if f ∈ S then b / D else 0 : ℝ) ∨
        f ∈ S ∧ (∑ v ∈ S, B s u f v : ℤ) ≤ ∑ v ∈ S, div tail head z v + (1 - b / D : ℝ) := by
      simp only [hdiv,B,← sum_div,sum_add_distrib,sum_endpointBalance,he]
      rw [sum_realEndpointBalance]
      by_cases hh : f ∈ S
      · right
        refine ⟨hh,?_⟩
        rw [← sub_le_iff_le_add,sub_sub_eq_add_sub,add_sub_assoc]
        split_ifs <;> push_cast <;> field_simp <;> linarith [h.an]
      left
      rw [if_neg hh]
      split_ifs <;> push_cast <;> field_simp <;> linarith [hf hh,h.an]
    have hi : ∑ i ∈ inCut tail head S, (⌊z i⌋ : ℝ) ≤ ∑ i ∈ inCut tail head S, z i :=
      sum_le_sum fun i _ => Int.floor_le _
    have ho : ∑ i ∈ outCut tail head S, z i ≤ ∑ i ∈ outCut tail head S, (U i : ℝ) ∨
        f ∈ S ∧ ∑ i ∈ outCut tail head S, z i < (∑ i ∈ outCut tail head S, (U i : ℝ)) + b/D := by
      by_cases hh : a ∈ outCut tail head S
      · right
        refine ⟨ha ▸ (mem_filter.mp hh).2.1,?_⟩
        rw [← add_sum_erase _ _ hh,← add_sum_erase _ (fun i => (U i : ℝ)) hh]
        have hu : z a < (U a : ℝ) + b / D := by
          have hp := div_pos h.bp hpos
          simp only [U,if_pos rfl,Int.cast_min]
          rcases min_choice (c : ℝ) (⌈z a⌉ : ℝ) with he|he <;> rw [he]
          · exact hcost
          linarith [Int.le_ceil (z a)]
        have ht : ∑ i ∈ (outCut tail head S).erase a, z i ≤
            ∑ i ∈ (outCut tail head S).erase a, (U i : ℝ) := by
          refine sum_le_sum fun i hi => ?_
          simp only [U,if_neg (mem_erase.mp hi).1]
          exact Int.le_ceil _
        linarith
      left
      refine sum_le_sum fun i hi => ?_
      simp only [U,if_neg (show i ≠ a by rintro rfl; contradiction)]
      exact Int.le_ceil _
    apply Int.lt_add_one_iff.mp
    suffices (∑ v ∈ S, B s u f v : ℤ) < (∑ i ∈ outCut tail head S, (U i : ℝ)) -
        (∑ i ∈ inCut tail head S, (⌊z i⌋ : ℝ)) + (1:ℝ) by exact_mod_cast this
    rw [crossing_identity] at gap
    have := div_pos h.bp hpos
    rcases gap with hg|⟨hf,hg⟩ <;> rcases ho with ho|⟨hf',ho⟩ <;>
      split_ifs at * <;> first | contradiction | linarith
  obtain ⟨N,hN,hbal⟩ := boundedTransshipment_of_cut tail head hle
    (by simp [B,sum_add_distrib,sum_endpointBalance]) cut
  refine ⟨N,fun i => ?_,hbal,(hN a).2.trans (by simp [U,c])⟩
  have hu : N i ≤ ⌈z i⌉ := (hN i).2.trans (by unfold U; split; exact min_le_right _ _; exact le_rfl)
  have hi : (N i : ℝ) < z i + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hu) (Int.ceil_lt_add_one (z i))
  exact ⟨(Int.floor_nonneg.mpr (hnz i)).trans (hN i).1,
    (lt_div_iff₀ hpos).mp (sub_lt_iff_lt_add.mpr hi),
    (div_lt_iff₀ hpos).mp (Int.floor_le_iff.mp (hN i).1)⟩

variable {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {C : Finset V} {H g : A}

/-- Positive feeder of a light exit, with room to extend by one light unit. -/
structure Feed (X : K3FractionalFlow tail head I) (C : Finset V) (H g a : A) : Prop
    extends Obstruction X C H g where
  edge : head a = tail g
  pos : 0 < X.aggregate a
  small : X.aggregate a < I.d2 + I.d3

noncomputable def take (X : K3FractionalFlow tail head I) (g a : A) : ℝ :=
  min (X.aggregate g) (X.aggregate a)

noncomputable def cutback (X : K3FractionalFlow tail head I) (C : Finset V)
    (H g a i : A) : ℝ := trim X C H H i - if i = a then take X g a else 0

namespace Feed
variable (h : Feed X C H g a)
include h

omit [Fintype V] in
theorem vc : tail g ∈ C := (mem_filter.mp h.crossing).2.1

omit [Fintype V] in
theorem wc : tail a ∈ C := h.init a (h.edge.symm ▸ h.vc)

omit [Fintype V] in
theorem ag : a ≠ g := by
  rintro rfl
  exact (mem_filter.mp h.crossing).2.2 (h.edge.symm ▸ h.vc)

omit [Fintype V] in
theorem gH : g ≠ H := fun he => h.distinct (congrArg head he)

omit [Fintype V] in
theorem zero : cutback X C H g a g = 0 := by
  have hh := (mem_filter.mp h.crossing).2.2
  simp [cutback,trim,hh,h.gH,h.ag.symm]

omit [Fintype V] h in
theorem same (i : A) (ha : i ≠ a) (hg : i ≠ g) :
    cutback X C H g a i = trim X C H g i := by
  simp [cutback,ha,trim,hg]

omit [Fintype V] in
theorem le (i : A) :
    0 ≤ cutback X C H g a i ∧ cutback X C H g a i ≤ trim X C H g i := by
  by_cases hi : i = g
  · rw [hi,h.zero]
    exact ⟨le_rfl,(trim_le X C H g g).1⟩
  by_cases hia : i = a
  · rw [hia]
    have hv := h.vc
    simp only [cutback,trim,h.wc,h.edge,hv,true_or,and_self,if_pos,take]
    exact ⟨sub_nonneg.mpr (min_le_right ..),sub_le_self _ (le_min h.positive.le h.pos.le)⟩
  rw [same i hia hi]
  exact ⟨(trim_le X C H g i).1,le_rfl⟩

theorem input : BluePrefix.Input tail head I.source (head H) (tail a)
    (cutback X C H g a) I.d2 I.d3 (I.d2-I.d3) := by
  apply BluePrefix.full
  refine ⟨fun i => (h.le i).1,I.d3_pos,I.d3_le_d2,fun S => ?_⟩
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  let d := take X g a
  have hp : 0 < d := lt_min h.positive h.pos
  have hd : d ≤ X.aggregate g := min_le_left ..
  have hn (e : A) : 0 ≤ rem X H e := by
    unfold rem
    split
    · subst e
      exact (sub_pos.mpr h.high).le
    rw [sub_zero]
    exact (X.isFractional tail head).1 e
  have he : ∑ e ∈ outCut tail head C, rem X H e = I.d2 := by
    simp only [rem,sum_sub_distrib,sum_ite_eq',h.total,if_pos hH]
    ring
  let m (e : A) := (if receiver tail head H H e ∈ S then rem X H e else 0) +
    (if e = g then (if tail a ∈ S then d else 0) - (if tail g ∈ S then d else 0) else 0)
  have hm (e) : 0 ≤ m e ∧ m e ≤ rem X H e := by
    unfold m
    by_cases hh : e = g
    · subst e
      simp [receiver,h.gH,rem]
      split_ifs <;> constructor <;> linarith
    rw [if_neg hh,add_zero]
    split <;> exact ⟨by first | exact hn _ | exact le_rfl,by first | exact hn _ | exact le_rfl⟩
  refine ⟨∑ e ∈ outCut tail head C, m e,sum_nonneg (fun i _ => (hm i).1),
    (sum_le_sum (fun i _ => (hm i).2)).trans he.le,fun hne => ?_,?_⟩
  · rw [← he]
    refine sum_lt_sum (fun i _ => (hm i).2) ⟨g,h.crossing,?_⟩
    simp [m,receiver,h.gH,rem,hne]
    split_ifs <;> linarith [h.positive]
  have hh : ∑ v ∈ S, div tail head (cutback X C H g a) v =
      (∑ v ∈ S, div tail head (trim X C H H) v) -
        ((if tail a ∈ S then d else 0) - (if tail g ∈ S then d else 0)) := by
    have hv (v) : div tail head (cutback X C H g a) v =
        div tail head (trim X C H H) v - realEndpointBalance (tail a) (tail g) d v := by
      simp only [cutback,div,sum_sub_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,
        realEndpointBalance,d,h.edge]
      simp only [eq_comm]
      ring
    simp_rw [hv]
    rw [sum_sub_distrib,sum_realEndpointBalance]
  rw [hh,trim_sum X H H h.init,crossing_identity,X.aggregate_cut_identity]
  have ht (i) : I.terminal i ∉ S ∩ C := by simp [h.dest i]
  have hs : I.source ∈ S ∩ C ↔ I.source ∈ S := by simp [h.src]
  have hm' : ∑ e ∈ outCut tail head C, m e =
      (∑ e ∈ outCut tail head C, (if receiver tail head H H e ∈ S then X.aggregate e else 0)) -
        (if head H ∈ S then I.d2+I.d3 else 0) +
        ((if tail a ∈ S then d else 0) - (if tail g ∈ S then d else 0)) := by
    have eq (e) : (if receiver tail head H H e ∈ S then rem X H e else 0) =
        (if receiver tail head H H e ∈ S then X.aggregate e else 0) -
        (if e = H then (if head H ∈ S then I.d2 + I.d3 else 0) else 0) := by
      by_cases hh : e = H
      · subst e
        simp [receiver,rem]
        split <;> ring
      simp [rem,hh]
    simp only [m,eq,sum_add_distrib,sum_sub_distrib,sum_ite_eq',if_pos hH,if_pos h.crossing]
  rw [if_neg (ht 0),if_neg (ht 1),if_neg (ht 2),h.tied,hm',if_congr hs rfl rfl]
  split_ifs <;> ring

omit [Fintype V] in
theorem orig (i : A) :
    cutback X C H g a i ≤ X.aggregate i :=
  (h.le i).2.trans ((trim_le X C H g i).2.1.trans (trim_le X C H g i).2.2)

theorem gsmall : X.aggregate g < I.d2 := h.small_cross h.crossing h.gH

theorem excludes
    (P Q : DirectedPath tail head I.source (head H)) (R : A → ℤ)
    (sp : Supported (cutback X C H g a) P)
    (sq : Supported (cutback X C H g a) Q)
    (sr : ∀ i, R i = 1 → 0 < cutback X C H g a i)
    (rn : ∀ i, 0 ≤ R i)
    (rb : ∀ v, div tail head R v = endpointBalance I.source (tail a) 1 v)
    (ra : R a = 0)
    (cap : P.flow a + Q.flow a ≤ bound I.d2 I.d3 (X.aggregate a))
    (hb : ∀ i, |I.d2*(P.flow i : ℝ) + I.d2*(Q.flow i : ℝ) + I.d3*(R i : ℝ) -
      cutback X C H g a i| ≤ I.d2) : False := by
  let F (i : A) := R i + (if i = a then 1 else 0) + (if i = g then 1 else 0)
  have hd (v) : div tail head F v = endpointBalance I.source (head g) 1 v := by
    have he : div tail head F v = div tail head R v +
        endpointBalance (tail a) (head a) 1 v + endpointBalance (tail g) (head g) 1 v := by
      simp only [div,F,sum_add_distrib,sum_ite_eq',mem_filter,mem_univ,true_and,endpointBalance]
      simp only [eq_comm]
      ring
    rw [he,h.edge,rb]
    unfold endpointBalance
    ring
  obtain ⟨T,hT⟩ := exists_directedPath_eq_integerUnitFlow tail head (h.ne h.crossing)
    I.dag F (fun i => by have := rn i; unfold F; split_ifs <;> omega) hd
  have ht : Supported (trim X C H g) T := by
    intro i hi
    by_cases ha : i = a
    · subst i
      simpa [trim,h.wc,h.edge,h.vc] using h.pos
    by_cases hg : i = g
    · subst i
      simpa [trim,h.vc] using h.positive
    rw [← hT] at hi
    have hi' : R i = 1 := by simpa [F,ha,hg] using hi
    exact (sr i hi').trans_le (h.le i).2
  refine h.no_trim ⟨P,Q,T,fun i hi => (sp i hi).trans_le (h.le i).2,
    fun i hi => (sq i hi).trans_le (h.le i).2,ht,fun i => ?_⟩
  by_cases ha : i = a
  · subst i
    have he : T.flow a = 1 := by rw [← hT]; simp [F,ra,h.ag]
    rw [he,Int.cast_one,mul_one,abs_le]
    have hx : trim X C H g a = X.aggregate a := by simp [trim,h.wc,h.edge,h.vc]
    rw [hx]
    have hc : (P.flow a : ℝ) + (Q.flow a : ℝ) ≤
        (bound I.d2 I.d3 (X.aggregate a) : ℝ) := by exact_mod_cast cap
    have hs : (0:ℝ) ≤ (P.flow a : ℝ) + (Q.flow a : ℝ) := by
      exact_mod_cast add_nonneg (P.flow_nonneg a) (Q.flow_nonneg a)
    constructor
    · linarith [mul_nonneg I.d2_pos.le hs,h.small]
    have ht' := mul_le_mul_of_nonneg_left hc I.d2_pos.le
    unfold bound at ht'
    split_ifs at ht' <;> push_cast at ht' <;>
      linarith [h.pos,I.d3_le_d2,h.small]
  by_cases hg : i = g
  · subst i
    have pz := (P.flow_eq_zero_or_one g).resolve_right fun h1 => (sp g h1).ne h.zero.symm
    have qz := (Q.flow_eq_zero_or_one g).resolve_right fun h1 => (sq g h1).ne h.zero.symm
    have hx : trim X C H g g = X.aggregate g := by simp [trim,h.vc]
    rw [pz,qz,hx,abs_le]
    rcases T.flow_eq_zero_or_one g with h1|h1 <;> rw [h1] <;> push_cast <;>
      constructor <;> linarith [h.positive,h.gsmall,I.d3_le_d2,I.d3_pos]
  have hi : T.flow i = R i := by rw [← hT]; simp [F,ha,hg]
  rw [hi,← same i ha hg]
  exact hb i

/-- At the source the shortened light path is empty. -/
theorem nonsource : tail a ≠ I.source := by
  intro he
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hn := h.ne hH
  let q : A → ℤ := fun _ => 0
  have hd (v) : div tail head q v = endpointBalance I.source (tail a) 1 v := by
    simp [div,q,endpointBalance,he]
  obtain ⟨N,rows,hbal,hcap⟩ := round h.input q (fun _ => le_rfl) hd rfl rfl (h.orig a) h.small
  obtain ⟨P,Q,hw⟩ := Q2.JointFractional.two_paths tail head (g := N) I.dag hn hn
    (fun i => (rows i).1) (by
      intro v
      rw [hbal,B,he]
      simp [endpointBalance])
  have hpos (i) (hi : 1 ≤ N i) : 0 < cutback X C H g a i := by
    have hl := (rows i).2.1
    have hj : 0 ≤ (N i : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hi)
    simpa [q] using (mul_nonneg hj I.d2_pos.le).trans_lt hl
  refine h.excludes P Q q (fun i hi => hpos i ?_) (fun i hi => hpos i ?_)
    (fun _ hi => by simp [q] at hi) (fun _ => le_rfl) hd rfl ((hw a).le.trans hcap) ?_
  · rw [← hw,hi]
    exact le_add_of_nonneg_right (Q.flow_nonneg i)
  · rw [← hw,hi]
    exact le_add_of_nonneg_left (P.flow_nonneg i)
  intro i
  obtain ⟨_,hl,hu⟩ := rows i
  rw [← hw] at hl hu
  simp only [q,Int.cast_add,Int.cast_zero,mul_zero,add_zero] at hl hu ⊢
  rw [abs_le]
  constructor <;> linarith

end Feed
end Msverify.K3.Independent.Suffix.Cap
