/- Deliver all selected crossing masses to a common recipient before
rounding. They may arrive along different positive paths. -/
import Msverify.K3.Independent.SuffixRegion

namespace Msverify.K3.Independent.Suffix.Region

open Finset Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f t v w : V} {x : A → ℝ} {D b : ℝ} {C S : Finset V}

theorem To.used (hg : IsRankedDAG tail head)
    (p : DirectedPath tail head s t) (hp : Supported x p)
    {i : A} (hi : p.flow i = 1) : To tail head x s (tail i) := by
  intro S hs hm
  obtain ⟨r,hr⟩ := hg
  let T := S ∪ univ.filter (fun v => r (tail i) < r v)
  have ht : Shut tail head x T := by
    intro j hj hp
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hj
    rcases mem_union.mp hl with he|he
    · exact hs j (mem_filter.mpr ⟨mem_univ _,he,fun h' => hh (mem_union_left _ h')⟩) hp
    exact hh (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2.trans (hr j)⟩))
  by_contra hn
  have he : i ∈ inCut tail head T := by simp [inCut,T,hn,hr i]
  exact (closed_path p hp T ht i he hi).1 (mem_union_left _ hm)

def Good (tail head : A → V) (s u f t : V) (x : A → ℝ) (D b : ℝ) : Prop :=
  ∃ P : DirectedPath tail head s u, ∃ Q : DirectedPath tail head s f,
    ∃ R : DirectedPath tail head s t, Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ i, |D * (P.flow i : ℝ) + D * (Q.flow i : ℝ) + b * (R.flow i : ℝ) - x i| ≤ D

theorem append_path (hg : IsRankedDAG tail head) (ht : t ≠ s)
    (p : DirectedPath tail head s u) (q : DirectedPath tail head u t) :
    ∃ r : DirectedPath tail head s t, ∀ i, r.flow i = p.flow i + q.flow i := by
  let F (i : A) := p.flow i + q.flow i
  have hd (v) : div tail head F v = endpointBalance s t 1 v := by
    have he : div tail head F v = div tail head p.flow v + div tail head q.flow v := by
      simp only [div,F,sum_add_distrib]
      ring
    rw [he,p.div_flow,q.div_flow]
    unfold endpointBalance
    ring
  obtain ⟨r,hr⟩ := exists_directedPath_eq_integerUnitFlow tail head ht hg F
    (fun i => add_nonneg (p.flow_nonneg i) (q.flow_nonneg i)) hd
  exact ⟨r,fun i => (hr i).symm⟩

noncomputable def target (tail head : A → V) (x : A → ℝ) (f t : V) (i : A) : V :=
  if head i ∈ away tail head x t then f else head i

namespace Scene
variable (h : Scene tail head s u f t x D b C)
include h

omit [DecidableEq A] in
theorem safe_reach {i : A} (hi : i ∈ outCut tail head C)
    (hp : 0 < x i) (hf : head i ∈ away tail head x t) :
    To tail head (late tail C x) (head i) f := by
  intro S hs hm
  let T := S ∩ away tail head x t
  have ht : Shut tail head (late tail C x) T := by
    intro j hj hjp
    obtain ⟨_,hl,hh⟩ := mem_filter.mp hj
    obtain ⟨hs',ha'⟩ := mem_inter.mp hl
    have hj' : head j ∈ S := Classical.byContradiction fun hn =>
      hs j (mem_filter.mpr ⟨mem_univ _,hs',hn⟩) hjp
    exact h.safe_shut j (mem_filter.mpr ⟨mem_univ _,ha',fun hn => hh
      (mem_inter.mpr ⟨hj',hn⟩)⟩) hjp
  have hx : 0 < mass tail head x C T := by
    refine hp.trans_le ?_
    exact (show x i = if head i ∈ T then x i else 0 by
      rw [if_pos (show head i ∈ T from mem_inter.mpr ⟨hm,hf⟩)]).le.trans
      (single_le_sum (f := fun j => if head j ∈ T then x j else 0)
        (fun j _ => by split; exact h.nn j; exact le_rfl) hi)
  have he := h.post T
  by_contra hn
  rw [crossing_identity,ht.zero h.lnn,if_neg (show u ∉ T from fun he =>
    h.ua (mem_inter.mp he).2),if_neg (show f ∉ T from fun he => hn (mem_inter.mp he).1),
    if_neg (show t ∉ T from fun he => not_away (mem_inter.mp he).2)] at he
  linarith [sum_nonneg (s := inCut tail head T) (fun j _ => h.lnn j)]

theorem deliver (i : A) (hi : i ∈ outCut tail head C) :
    ∃ z : A → ℝ, (∀ j, 0 ≤ z j) ∧
      (∀ j, 0 < z j → 0 < late tail C x j ∧ tail j ∈ away tail head x t) ∧
      ∀ v, div tail head z v = realEndpointBalance (head i) (target tail head x f t i) (x i) v := by
  by_cases he : target tail head x f t i = head i ∨ x i = 0
  · refine ⟨fun _ => 0,fun _ => le_rfl,fun _ hp => (lt_irrefl _ hp).elim,fun v => ?_⟩
    rcases he with h'|h' <;> simp [div,realEndpointBalance,h']
  push Not at he
  have hp := (h.nn i).lt_of_ne he.2.symm
  have hf : head i ∈ away tail head x t := by
    by_contra hn
    exact he.1 (by simp [target,hn])
  have ht : target tail head x f t i = f := if_pos hf
  obtain ⟨p,hs⟩ := (h.safe_reach hi hp hf).path h.dag h.lnn (ht ▸ he.1)
  refine ⟨fun j => x i * (p.flow j : ℝ),fun j =>
    mul_nonneg hp.le (by exact_mod_cast p.flow_nonneg j),fun j hj => ?_,fun v => ?_⟩
  · have hj' := (p.flow_eq_zero_or_one j).resolve_left fun h0 => by simp [h0] at hj
    exact ⟨hs j hj',To.used h.dag p hs hj' _ h.safe_shut hf⟩
  rw [ht]
  exact p.real_div_smul tail head (x i) v

theorem pool : ∃ y : A → ℝ, (∀ i, 0 ≤ y i) ∧
    (∀ i, tail i ∈ C → y i = x i) ∧
    (∀ i, tail i ∉ C → 0 < y i → 0 < x i ∧ tail i ∈ away tail head x t) ∧
    ∀ S : Finset V, ∑ v ∈ S, div tail head y v =
      (if s ∈ S then 2*D+b else 0) -
        ∑ i ∈ outCut tail head C, if target tail head x f t i ∈ S then x i else 0 := by
  classical
  let E := outCut tail head C
  choose! z hn hs hd using h.deliver
  let y (i : A) := early tail C x i + ∑ j ∈ E, z j i
  refine ⟨y,fun i => add_nonneg (h.enn i) (sum_nonneg fun j hj => hn j hj i),?_,?_,?_⟩
  · intro i hi
    have hz : ∑ j ∈ E, z j i = 0 := by
      refine sum_eq_zero fun j hj => (not_lt.mp fun hp => ?_).antisymm (hn j hj i)
      have := (hs j hj i hp).1
      simp [late,hi] at this
    simp [y,hz,early,hi]
  · intro i hi hp
    have hz : ∃ j ∈ E, 0 < z j i := by
      by_contra! hn'
      have := sum_nonpos hn'
      simp [y,early,hi] at hp
      linarith
    obtain ⟨j,hj,hp⟩ := hz
    exact ⟨(hs j hj i hp).1.trans_le (h.lle i),(hs j hj i hp).2⟩
  intro S
  have he (v) : div tail head y v = div tail head (early tail C x) v +
      ∑ j ∈ E, div tail head (z j) v := by
    unfold div y
    rw [sum_add_distrib,sum_add_distrib,sum_comm (s := E) (t := univ.filter (fun i => tail i = v))
      (f := fun j i => z j i) |>.symm,
      sum_comm (s := E) (t := univ.filter (fun i => head i = v))
      (f := fun j i => z j i) |>.symm,sum_sub_distrib]
    ring
  simp_rw [he]
  rw [sum_add_distrib,sum_comm (s := S) (t := E),h.pre]
  have eq (j) (hj : j ∈ E) : ∑ v ∈ S, div tail head (z j) v =
      (if head j ∈ S then x j else 0) -
        (if target tail head x f t j ∈ S then x j else 0) := by
    simp_rw [hd j hj]
    rw [sum_realEndpointBalance]
  rw [sum_congr rfl eq,sum_sub_distrib]
  unfold mass E
  ring

omit [DecidableEq A] in
theorem pool_input (hm : D+b ≤ mass tail head x C {u} + mass tail head x C (away tail head x t))
    (hf : 0 < mass tail head x C (away tail head x t))
    {y : A → ℝ} (hn : ∀ i, 0 ≤ y i)
    (he : ∀ S : Finset V, ∑ v ∈ S, div tail head y v = (if s ∈ S then 2*D+b else 0) -
        ∑ i ∈ outCut tail head C, if target tail head x f t i ∈ S then x i else 0) :
    Flexible.Data tail head s u f y D b := by
  refine ⟨hn,h.bp,h.bu.le,fun S => ?_⟩
  let m (i) := if target tail head x f t i ∈ S then x i else 0
  let M := ∑ i ∈ outCut tail head C, m i
  have hh : M + (if u ∈ S then 0 else mass tail head x C {u}) +
      (if f ∈ S then 0 else mass tail head x C (away tail head x t)) ≤ 2*D+b := by
    rw [← h.total]
    have eq (w : V) (T : Finset V) :
        (if w ∈ S then 0 else mass tail head x C T) =
          ∑ i ∈ outCut tail head C,
            if w ∈ S then 0 else if head i ∈ T then x i else 0 := by
      by_cases hw : w ∈ S <;> simp [hw,mass]
    rw [eq,eq]
    unfold M mass
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    simp only [m,target,mem_univ,if_true,mem_singleton]
    by_cases hi : head i = u
    · simp only [hi,if_neg h.ua,if_true]
      split_ifs <;> linarith [h.nn i,h.ua]
    by_cases ha : head i ∈ away tail head x t
    · simp only [if_neg hi,if_pos ha]
      split_ifs <;> linarith [h.nn i]
    simp only [if_neg hi,if_neg ha,ite_self,add_zero]
    split <;> first | exact le_rfl | exact h.nn _
  have hu := h.at_least
  refine ⟨M,sum_nonneg (fun i _ => by unfold m; split; exact h.nn i; exact le_rfl),?_,?_,?_,?_,he S⟩
  · split_ifs at hh <;> linarith [h.pos]
  · intro hs
    rw [if_neg hs] at hh
    split at hh <;> linarith [h.bu]
  · intro hs
    rw [if_neg hs] at hh
    split at hh <;> linarith [h.pos]
  intro hs hs'
  rw [if_neg hs,if_neg hs'] at hh
  linarith

theorem pooled (hm : D+b ≤ mass tail head x C {u} + mass tail head x C (away tail head x t))
    (hf : 0 < mass tail head x C (away tail head x t)) :
    Good tail head s u f t x D b := by
  obtain ⟨y,hn,hpre,hpost,hd⟩ := h.pool
  obtain ⟨P,Q,R,hP,hQ,hR,hb⟩ := (h.pool_input hm hf hn hd).route h.dag h.us h.fs
  obtain ⟨L,hL,hfull,hzero⟩ := h.thread hm
  obtain ⟨W,hw⟩ := append_path h.dag h.ts P L
  have keep {z : V} {p : DirectedPath tail head s z} (hp : Supported y p) :
      Supported x p := by
    intro i hi
    by_cases hc : tail i ∈ C
    · rw [← hpre i hc]
      exact hp i hi
    exact (hpost i hc (hp i hi)).1
  have earlier {p : DirectedPath tail head s u} (hp : Supported y p)
      (i : A) (hi : tail i ∉ C) : p.flow i = 0 := by
    refine (p.flow_eq_zero_or_one i).resolve_right fun h1 => ?_
    have ha := (hpost i hi (hp i h1)).2
    have he : head i ∈ away tail head x t := Classical.byContradiction fun hh =>
      away_shut i (mem_filter.mpr ⟨mem_univ _,ha,hh⟩) (keep hp i h1)
    exact h.ua (Detour.closed_suffix h.dag p (keep hp)
      (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := head)
        ((p.flow_eq_one_iff_mem i).mp h1))) _ away_shut he)
  refine ⟨Q,R,W,keep hQ,keep hR,?_,fun i => ?_⟩
  · intro i hi
    rw [hw] at hi
    rcases P.flow_eq_zero_or_one i with h0|h1
    · rw [h0,zero_add] at hi
      exact (hL i hi).trans_le (h.lle i)
    exact keep hP i h1
  rw [hw]
  by_cases hc : tail i ∈ C
  · have hl := (L.flow_eq_zero_or_one i).resolve_right fun h1 => by
      have := hL i h1
      simp [late,hc] at this
    rw [hl,add_zero,add_comm (_+_),← hpre i hc,← add_assoc]
    exact hb i
  rw [earlier hP i hc,earlier hQ i hc,zero_add,Int.cast_zero,mul_zero,zero_add,abs_le]
  have he : late tail C x i = x i := if_neg hc
  rcases R.flow_eq_zero_or_one i with hr|hr
  · rw [hr,Int.cast_zero,mul_zero,zero_add]
    rcases L.flow_eq_zero_or_one i with hl|hl
    · have hu : x i ≤ D := by
        by_contra! hg
        have := hfull i (he.symm ▸ hg)
        omega
      rw [hl,Int.cast_zero,mul_zero]
      constructor <;> linarith [h.nn i,h.pos]
    rw [hl,Int.cast_one,mul_one]
    constructor <;> linarith [h.upper i,h.nn i,h.bu]
  have hs := (hpost i hc (hR i hr)).2
  rw [hr,hzero i hs,Int.cast_zero,Int.cast_one,mul_one,mul_zero]
  constructor <;> linarith [h.safe_bound i hs,h.nn i,h.pos]

end Scene
end Msverify.K3.Independent.Suffix.Region
