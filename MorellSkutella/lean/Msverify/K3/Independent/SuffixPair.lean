/- When enough mass reaches the first heavy terminal, route all
labels to it, then both remaining labels from it. -/
import Msverify.K3.Independent.SuffixPool

namespace Msverify.K3.Independent.Suffix.Region

open Finset Omit Frontier

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f t v w : V} {x : A → ℝ} {D b : ℝ} {C S : Finset V}

noncomputable def lo (D x : ℝ) : ℤ := if D < x then 1 else 0
noncomputable def hi (b x : ℝ) : ℤ := if 0 < x then if x < b then 1 else 2 else 0

theorem interval {y : ℝ} (hb : 0 < b) (hd : b ≤ D) (hy : 0 ≤ y) (hu : y ≤ D+b) :
    0 ≤ lo D y ∧ lo D y ≤ hi b y ∧ (lo D y : ℝ)*D ≤ y ∧
      y ≤ (hi b y : ℝ)*D ∧ (0 < y → y+(D-b) ≤ (hi b y : ℝ)*D) := by
  unfold lo hi
  split_ifs <;> norm_num <;> first | linarith | (repeat' constructor) <;> intros <;> linarith

def demand (u f t : V) (v : V) : ℤ :=
  endpointBalance u f 1 v + endpointBalance u t 1 v

namespace Scene
variable (h : Scene tail head s u f t x D b C)
include h

omit [DecidableEq A] in
theorem to_second (hm : D+b ≤ mass tail head x C {u})
    (hf0 : mass tail head x C (away tail head x t) = 0) :
    To tail head (late tail C x) u f := by
  intro S hs hu
  have ht := h.to_light S hs hu
  by_contra hf
  have he := h.post S
  rw [crossing_identity,hs.zero h.lnn,if_pos hu,if_pos ht,if_neg hf] at he
  have hw := hm.trans (h.mono (singleton_subset_iff.mpr hu))
  have hcomp : Shut tail head (late tail C x) Sᶜ := by
    intro i hi hp
    have hi' : i ∈ inCut tail head S := by
      simpa [inCut,outCut] using hi
    linarith [single_le_sum (f := late tail C x) (fun j _ => h.lnn j) hi']
  have hlt : 2*D+b ≤ mass tail head x C S + mass tail head x C (away tail head x t) := by
    rw [← h.total]
    unfold mass
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    by_cases hi' : head i ∈ S
    · simp only [mem_univ,if_true,if_pos hi']
      split <;> linarith [h.nn i]
    have ha : head i ∈ away tail head x t := mem_away.mpr fun hreach =>
      mem_compl.mp (h.downstream (mem_filter.mp hi).2.2 hreach Sᶜ hcomp (mem_compl.mpr hi')) ht
    simp [hi',ha]
  linarith [h.pos,sum_nonneg (s := inCut tail head S) (fun i _ => h.lnn i)]

/-- The relevant excess on a cut with u inside and t outside may be
as large as 2D-b. A single positive exit recovers D-b. -/
theorem count_pair (hm : D+b ≤ mass tail head x C {u})
    (hf0 : mass tail head x C (away tail head x t) = 0) :
    ∃ N : A → ℤ, (∀ i, lo D (late tail C x i) ≤ N i ∧ N i ≤ hi b (late tail C x i)) ∧
      ∀ v, div tail head N v = demand u f t v := by
  let z := late tail C x
  let U (i : A) := hi b (z i)
  let L (i : A) := lo D (z i)
  have hs (i) := interval h.bp h.bu.le (h.lnn i) (h.upper i)
  apply boundedTransshipment_of_cut tail head (fun i => (hs i).2.1)
    (by simp [demand,sum_add_distrib,sum_endpointBalance])
  intro S
  have exit : ∑ i ∈ outCut tail head S, z i ≤
      ∑ i ∈ outCut tail head S, (U i : ℝ)*D :=
    sum_le_sum (fun i _ => (hs i).2.2.2.1)
  have entry : ∑ i ∈ inCut tail head S, (L i : ℝ)*D ≤
      ∑ i ∈ inCut tail head S, z i :=
    sum_le_sum (fun i _ => (hs i).2.2.1)
  have eq := h.post S
  rw [crossing_identity] at eq
  have en (hz : ¬ ∃ i ∈ inCut tail head S, 0 < z i) :
      ∑ i ∈ inCut tail head S, L i = 0 := by
    refine sum_eq_zero fun i hi => if_neg fun hp => hz ⟨i,hi,h.pos.trans hp⟩
  have un (i) (_ : i ∈ outCut tail head S) : 0 ≤ U i := (hs i).1.trans (hs i).2.1
  change (∑ v ∈ S, demand u f t v) ≤
    (∑ i ∈ outCut tail head S, U i) - (∑ i ∈ inCut tail head S, L i)
  by_cases hpos : ∃ i ∈ inCut tail head S, 0 < z i
  · obtain ⟨i,hi,hp⟩ := hpos
    have entry' : ∑ i ∈ inCut tail head S, (L i : ℝ)*D <
        ∑ i ∈ inCut tail head S, z i := by
      refine sum_lt_sum (fun j _ => (hs j).2.2.1) ⟨i,hi,?_⟩
      unfold L lo
      split <;> push_cast <;> linarith
    clear entry
    have gap : (∑ v ∈ S, demand u f t v : ℤ) * D <
        (∑ i ∈ outCut tail head S, (U i : ℝ)*D) -
          (∑ i ∈ inCut tail head S, (L i : ℝ)*D) + D := by
      simp only [demand,sum_add_distrib,sum_endpointBalance]
      change (∑ i ∈ outCut tail head S, z i) - (∑ i ∈ inCut tail head S, z i) = _ at eq
      by_cases hu : u ∈ S
      · have hw := hm.trans (h.mono (singleton_subset_iff.mpr hu))
        by_cases ht : t ∈ S
        · rw [if_pos hu,if_pos ht] at eq ⊢
          split_ifs at eq ⊢ <;> push_cast <;> linarith
        have hp : ∃ i ∈ outCut tail head S, 0 < z i := by
          by_contra! hn
          exact ht (h.to_light S (fun i hi => not_lt.mpr (hn i hi)) hu)
        obtain ⟨i,hi,hz⟩ := hp
        have extra : (∑ j ∈ outCut tail head S, z j) + (D-b) ≤
            ∑ j ∈ outCut tail head S, (U j : ℝ)*D := by
          rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun j => (U j : ℝ)*D) hi]
          have he : ∑ j ∈ (outCut tail head S).erase i, z j ≤
              ∑ j ∈ (outCut tail head S).erase i, (U j : ℝ)*D :=
            sum_le_sum (fun j _ => (hs j).2.2.2.1)
          have hx : z i + (D-b) ≤ (U i : ℝ)*D := (hs i).2.2.2.2 hz
          linarith
        rw [if_pos hu,if_neg ht] at eq ⊢
        split_ifs at eq ⊢ <;> push_cast <;> linarith
      rw [if_neg hu] at eq ⊢
      split_ifs at eq ⊢ <;> push_cast <;> linarith [h.pos,h.bu,h.mnn S]
    rw [← sum_mul,← sum_mul,← sub_mul,← add_one_mul] at gap
    apply Int.lt_add_one_iff.mp
    exact_mod_cast (mul_lt_mul_iff_left₀ h.pos).mp gap

  rw [en hpos,sub_zero]
  by_cases hp : 0 < ∑ v ∈ S, demand u f t v
  · have hu : u ∈ S := by
      by_contra hn
      simp only [demand,sum_add_distrib,sum_endpointBalance,if_neg hn] at hp
      split_ifs at hp <;> omega
    have ex : ∃ i ∈ outCut tail head S, 0 < z i := by
      by_contra! hn
      have shut : Shut tail head (late tail C x) S := fun i hi => not_lt.mpr (hn i hi)
      simp only [demand,sum_add_distrib,sum_endpointBalance,if_pos hu,if_pos (h.to_light S shut hu),
        if_pos (h.to_second hm hf0 S shut hu)] at hp
      omega
    obtain ⟨i,hi,hz⟩ := ex
    have hl : 1 ≤ U i := by unfold U Region.hi; rw [if_pos hz]; split <;> omega
    have hle := hl.trans (single_le_sum un hi)
    have hd : ∑ v ∈ S, demand u f t v =
        2-(if f ∈ S then 1 else 0)-(if t ∈ S then 1 else 0) := by
      simp only [demand,sum_add_distrib,sum_endpointBalance,if_pos hu]
      omega
    rw [hd]
    by_cases hf : f ∈ S
    · rw [if_pos hf]
      split <;> omega
    by_cases ht : t ∈ S
    · rw [if_pos ht,if_neg hf]
      omega
    rw [if_neg hf,if_neg ht]
    by_contra! hh
    have hui : U i ≤ 1 := by have := single_le_sum un hi; omega
    have hilt : z i < b := by
      by_contra hn
      simp [U,Region.hi,hz,hn] at hui
    have ho : ∑ j ∈ (outCut tail head S).erase i, z j = 0 := by
      rw [← add_sum_erase _ _ hi] at hh
      refine sum_eq_zero fun j hj => (not_lt.mp fun hjp => ?_).antisymm (h.lnn j)
      have he := single_le_sum (f := U)
        (fun k hk => un k (mem_of_mem_erase hk)) hj
      have hk : 1 ≤ U j := by unfold U Region.hi; rw [if_pos hjp]; split <;> omega
      omega
    change (∑ i ∈ outCut tail head S, z i) - (∑ i ∈ inCut tail head S, z i) = _ at eq
    rw [if_pos hu,if_neg hf,if_neg ht,← add_sum_erase _ _ hi,ho] at eq
    linarith [hm.trans (h.mono (singleton_subset_iff.mpr hu)),
      sum_nonneg (s := inCut tail head S) (f := z) (fun j _ => h.lnn j)]
  exact (not_lt.mp hp).trans (sum_nonneg un)

theorem pair (hm : D+b ≤ mass tail head x C {u})
    (hf0 : mass tail head x C (away tail head x t) = 0) :
    ∃ Q : DirectedPath tail head u f, ∃ R : DirectedPath tail head u t,
      Supported (late tail C x) Q ∧ Supported (late tail C x) R ∧
      ∀ i, |D*(Q.flow i : ℝ) + b*(R.flow i : ℝ) - late tail C x i| ≤ D := by
  obtain ⟨N,hN,hd⟩ := h.count_pair hm hf0
  obtain ⟨Q,R,he⟩ := Q2.JointFractional.two_paths tail head (g := N) h.dag h.fu h.tu
    (fun i => (interval h.bp h.bu.le (h.lnn i) (h.upper i)).1.trans (hN i).1) hd
  have positive (i) (hp : 1 ≤ N i) : 0 < late tail C x i := by
    by_contra hn
    have := hp.trans (hN i).2
    simp [hi,hn] at this
  refine ⟨Q,R,fun i hi => positive i ?_,fun i hi => positive i ?_,fun i => ?_⟩
  · rw [← he,hi]
    exact le_add_of_nonneg_right (R.flow_nonneg i)
  · rw [← he,hi]
    exact le_add_of_nonneg_left (Q.flow_nonneg i)
  obtain ⟨hl,hu⟩ := hN i
  rw [← he] at hl hu
  rw [abs_le]
  have h1 : Q.flow i = 0 → R.flow i = 0 → late tail C x i ≤ D := by
    intro hq hr
    by_contra! hx
    simp [lo,hx,hq,hr] at hl
  have h2 : Q.flow i = 1 → R.flow i = 1 → b ≤ late tail C x i := by
    intro hq hr
    by_contra! hx
    rw [hq,hr] at hu
    unfold hi at hu
    split_ifs at hu <;> contradiction
  rcases Q.flow_eq_zero_or_one i with hq|hq <;> rcases R.flow_eq_zero_or_one i with hr|hr
  · rw [hq,hr,Int.cast_zero]
    constructor <;> linarith [h.lnn i,h.pos,h1 hq hr]
  · rw [hq,hr,Int.cast_zero,Int.cast_one]
    constructor <;> linarith [h.lnn i,h.bu,h.upper i]
  · rw [hq,hr,Int.cast_zero,Int.cast_one]
    constructor <;> linarith [h.lnn i,h.bu,h.upper i]
  rw [hq,hr,Int.cast_one]
  constructor <;> linarith [h2 hq hr,h.pos,h.upper i]

omit [DecidableEq A] in
theorem shared_input (hm : D+b ≤ mass tail head x C {u}) :
    Flexible.Data tail head s u u (early tail C x) D b := by
  refine ⟨h.enn,h.bp,h.bu.le,fun S => ?_⟩
  have hs (hu : u ∉ S) : mass tail head x C S ≤ D := by
    have hh : mass tail head x C S + mass tail head x C {u} ≤ 2*D+b := by
      rw [← h.total]
      unfold mass
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : head i = u
      · simp [hi,hu]
      simp only [mem_univ,if_true,mem_singleton,if_neg hi,add_zero]
      split <;> first | exact le_rfl | exact h.nn _
    linarith
  exact ⟨_,h.mnn S,h.mle S,fun hu => by linarith [hs hu,h.pos],
    fun hu => by linarith [hs hu,h.pos,h.bp],fun hu _ => hs hu,h.pre S⟩

theorem shared (hm : D+b ≤ mass tail head x C {u})
    (hf0 : mass tail head x C (away tail head x t) = 0) :
    Good tail head s u f t x D b := by
  obtain ⟨P,Q,R,hP,hQ,hR,hb⟩ := (h.shared_input hm).route h.dag h.us h.us
  obtain ⟨W,Z,hw,hz,hc⟩ := h.pair hm hf0
  obtain ⟨B,hB⟩ := append_path h.dag h.fs R W
  obtain ⟨T,hT⟩ := append_path h.dag h.ts P Z
  have zero {y : V} {p : DirectedPath tail head s y} (hp : Supported (early tail C x) p)
      (i) (hi : tail i ∉ C) : p.flow i = 0 :=
    (p.flow_eq_zero_or_one i).resolve_right fun h1 => by have := hp i h1; simp [early,hi] at this
  have late_zero {y : V} {p : DirectedPath tail head u y} (hp : Supported (late tail C x) p)
      (i) (hi : tail i ∈ C) : p.flow i = 0 :=
    (p.flow_eq_zero_or_one i).resolve_right fun h1 => by have := hp i h1; simp [late,hi] at this
  have early_pos {p : DirectedPath tail head s u} (hp : Supported (early tail C x) p)
      (i) (hi : p.flow i = 1) : 0 < x i := by
    by_cases ht : tail i ∈ C
    · simpa [early,ht] using hp i hi
    exact (zero_ne_one ((zero hp i ht).symm.trans hi)).elim
  refine ⟨Q,B,T,early_pos hQ,fun i hi => ?_,fun i hi => ?_,fun i => ?_⟩
  · rw [hB] at hi
    by_cases hs : tail i ∈ C
    · rw [late_zero hw i hs,add_zero] at hi
      exact early_pos hR i hi
    rw [zero hR i hs,zero_add] at hi
    exact (hw i hi).trans_le (h.lle i)
  · rw [hT] at hi
    by_cases hs : tail i ∈ C
    · rw [late_zero hz i hs,add_zero] at hi
      exact early_pos hP i hi
    rw [zero hP i hs,zero_add] at hi
    exact (hz i hi).trans_le (h.lle i)
  rw [hB,hT]
  by_cases hs : tail i ∈ C
  · rw [late_zero hw i hs,late_zero hz i hs,add_zero,add_zero,add_comm (_+_),← add_assoc]
    simpa [early,hs] using hb i
  rw [zero hP i hs,zero hQ i hs,zero hR i hs,zero_add,zero_add,Int.cast_zero,mul_zero,zero_add]
  simpa [late,hs] using hc i

/-- It suffices to collect, at the heavy terminal and on crossings
with no route to the light terminal, at least D+b in total. -/
theorem solve (hm : D+b ≤ mass tail head x C {u} + mass tail head x C (away tail head x t)) :
    Good tail head s u f t x D b := by
  rcases (h.mnn (away tail head x t)).eq_or_lt with hz|hf
  · rw [← hz,add_zero] at hm
    exact h.shared hm hz.symm
  exact h.pooled hm hf

end Scene
end Msverify.K3.Independent.Suffix.Region
