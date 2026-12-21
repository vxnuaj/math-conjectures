import EvenKhintchine.SliceCompare
import EvenKhintchine.ThreeRate
import EvenKhintchine.OddHilbert

/-! A single finite-dimensional statement for all odd numbers of signs.
The parameter m counts the nonzero coordinates of the padded vector. -/
noncomputable section
namespace EK.Transition
open Real Finset
variable {m : ℕ} {p q : ℝ}

def oddRate (m : ℕ) (p : ℝ) : ℝ :=
  if m = 4 then (p-2)/64000000 else 1/3600000

theorem oddRate_pos (m : ℕ) (hp : 2 < p) : 0 < oddRate m p := by
  unfold oddRate
  split <;> linarith

theorem all_split (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) (hu : p < 3) :
    SplitGap m (oddRate m p) p := by
  by_cases h : m = 4
  · subst m
    exact Five.split hp hu
  rw [oddRate,if_neg h]
  by_cases h' : m = 2
  · subst m
    exact Three.split hp hu
  exact odd_split (by obtain ⟨i,hi⟩ := he;omega) he hp hu

theorem all_classification (hm : 2 ≤ m) (he : Even m) (hq : Crossing m q)
    (hp : 2 < p) (hu : p < 3) : Classification m q p :=
  classify hq (oddRate_pos m hp) hp hu ((all_split hm he hp hu).gap hp (oddRate_pos m hp).le)

/-- Unique crossing, quantitative estimates and all equality cases simultaneously. -/
theorem all_odd (hm : 2 ≤ m) (he : Even m) :
    ∃! q : ℝ, Crossing m q ∧ 2+1/64 < q ∧ 1/42000 < (3-q)*Strip.height (m+1) ∧
      ∀ p : ℝ, 2 < p → p < 3 →
        SplitGap m (oddRate m p) p ∧ Gap m (oddRate m p) p ∧ Classification m q p := by
  obtain ⟨q,hq,hb,hc⟩ := Lattice.all_crossing hm he
  refine ⟨q,⟨hq,hb,hc,fun p hp hu => ?_⟩,?_⟩
  · have hs := all_split hm he hp hu
    exact ⟨hs,hs.gap hp (oddRate_pos m hp).le,all_classification hm he hq hp hu⟩
  intro r h
  exact (hq.unique h.1.inside.1 h.1.inside.2).mp h.1.tie

theorem log_candidate_gap (hm : 2 ≤ m) (he : Even m) :
    entropy (flat (m+1)) + 1/(40000*(↑(m+1:ℕ):ℝ)^2) ≤ entropy (flat m) := by
  have hh := (Lattice.oneSmall_bounds he hm (Set.right_mem_Icc.mpr zero_le_one)).2
  have ht : Lattice.oneSmall m 1 = flat (m+1) := by
    funext i
    cases i using Fin.cases <;> simp [Lattice.oneSmall,flat]
  rw [ht,one_pow] at hh
  exact le_trans (add_le_add le_rfl (one_div_le_one_div_of_le (by positivity)
    (by push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) m]))) hh

theorem all_log_rate (hm : 2 ≤ m) (he : Even m) (hx : m ≠ 4)
    (a : Fin (m+1) → ℝ) (ha : ∑ i,a i^2=1) :
    entropy a + 1/7200000*padCost a ≤ entropy (flat m) := by
  have hm0 : 0 < m := by omega
  have h := Lattice.branch_log hm0 ha (1/3600000*padCost a)
    (1/3600000*cost a (flat (m+1))) (by
      intro p hp hu
      rw [max_comm]
      simpa only [oddRate,if_neg hx] using all_split hm he hp hu a ha)
  have h1 := log_candidate_gap hm he
  have ht := (cost_compare hm0 a).2
  have ht' : padCost a ≤ 2*cost a (flat (m+1))+8/(↑(m+1:ℕ):ℝ)^2 := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [ht]
  apply le_sub_iff_add_le.mp
  apply h.trans
  refine max_le (by linarith only [padCost_nn a]) ?_
  rw [show 1/(40000*(↑(m+1:ℕ):ℝ)^2) =
    (8/(↑(m+1:ℕ):ℝ)^2)/320000 by ring] at h1
  linarith only [h1,ht',show 0 ≤ 8/(↑(m+1:ℕ):ℝ)^2 by positivity]

theorem all_log (hm : 2 ≤ m) (he : Even m) (hx : m ≠ 4)
    (a : Fin (m+1) → ℝ) (ha : ∑ i,a i^2=1) :
    entropy a ≤ entropy (flat m) ∧ (entropy a = entropy (flat m) ↔ IsPad a) := by
  have hr := all_log_rate hm he hx a ha
  refine ⟨by linarith [padCost_nn a],?_,?_⟩
  · intro h
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (fun j => cost a (pad j))
    rw [padCost,hj] at hr
    exact ⟨j,cost_zero (by linarith [cost_nonneg a (pad j)])⟩
  intro h
  have ht := deriv_moment a
  rw [show moment a = moment (flat m) from funext (padded_eq h)] at ht
  exact ht.unique (deriv_moment _)

end EK.Transition

namespace EK.Hilbert
open Transition
variable {m : ℕ} {p q : ℝ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {v : Fin (m+1) → H}

theorem all_odd (hm : 2 ≤ m) (he : Even m) (hq : Crossing m q)
    (hp : 2 < p) (hu : p < 3) (hv : unit v) :
    momentH v p ≤ Best m p ∧ (momentH v p = Best m p ↔ OnLine v ∧
      ((q ≤ p ∧ IsFlat (lengths v)) ∨ (p ≤ q ∧ IsPad (lengths v)))) :=
  odd_of_classification hm hp (all_classification hm he hq hp hu) hv

theorem all_odd_split (hm : 2 ≤ m) (he : Even m) (hp : 2 < p) (hu : p < 3)
    (hv : unit v) :
    momentH v p ≤ max (moment (flat (m+1)) p - (p-2)*(reduced (oddRate m p)*fullPenalty v))
      (moment (flat m) p - (p-2)*(reduced (oddRate m p)*padPenalty v)) :=
  split_lift hm hp (by linarith) (oddRate_pos m hp) (all_split hm he hp hu) hv

theorem all_odd_log (hm : 2 ≤ m) (he : Even m) (hx : m ≠ 4) (hv : unit v) :
    entropyH v + reduced (1/7200000)*padPenalty v ≤ entropy (flat m) ∧
      (entropyH v = entropy (flat m) ↔ OnLine v ∧ IsPad (lengths v)) := by
  exact ⟨pad_log_lift hm (by norm_num) (all_log_rate hm he hx) hv,
    (lift_log (by omega) (all_log hm he hx) (fun _ => support_pad hm) hv).2⟩

end EK.Hilbert
