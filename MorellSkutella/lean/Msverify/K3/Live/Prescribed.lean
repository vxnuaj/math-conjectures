/- Ordinary carriers with a prescribed third path. -/
import Msverify.K3.Core.OpenFaces
import Msverify.K3.Core.ThinLoss
import Msverify.K3.Live.AbsorbedBranch

namespace Msverify.K3.Prescribed
open Live

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}

/-- Total positive imbalance for a proposed real centre. -/
noncomputable def error (tail head : A → V) (b : V → ℤ) (w : A → ℝ) : ℝ :=
  ∑ v, max 0 ((b v : ℝ) - div tail head w v)

omit [DecidableEq A] in
theorem error_iff (b : V → ℤ) (w : A → ℝ) :
    error tail head b w < 1 ↔
      ∀ S : Finset V, (∑ v ∈ S, b v : ℤ) < ∑ v ∈ S, div tail head w v + (1 : ℝ) := by
  let f := fun v => (b v : ℝ) - div tail head w v
  constructor
  · intro h S
    have hl : (∑ v ∈ S, f v) ≤ error tail head b w :=
      (Finset.sum_le_sum (s := S) fun v _ => le_max_right (0:ℝ) (f v)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ => le_max_left _ _)
    have hh := hl.trans_lt h
    unfold f at hh
    rw [Finset.sum_sub_distrib] at hh
    push_cast
    linarith
  · intro h
    let S := Finset.univ.filter fun v => 0 < f v
    have he : (∑ v ∈ S, f v) = error tail head b w := by
      unfold S error
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      change (if 0 < f v then f v else 0) = max 0 (f v)
      split
      · exact (max_eq_right (by linarith)).symm
      · exact (max_eq_left (by linarith)).symm
    rw [← he]
    specialize h S
    push_cast at h
    unfold f
    rw [Finset.sum_sub_distrib]
    linarith

variable (X : K3FractionalFlow tail head I)
  (P : DirectedPath tail head I.source (I.terminal 2))

/-- Cap every guard at k, and prevent the entire carrier from using thin P-arcs. -/
noncomputable def centre (k : ℤ) (a : A) : ℝ := by
  classical
  exact if X.Thin a ∧ P.flow a = 1 then 0
    else if NeedsGuard X P a then min (Caps.z X a) (k : ℝ) else Caps.z X a

theorem band (hm : 2 ≤ I.m) (a : A) (ha : NeedsGuard X P a) :
    Caps.z X a < 2 ∧ X.undiscountedLower a ≤ 1 := by
  have hh : X.aggregate a < I.d2 + I.d3 := by
    rcases ha with h|h
    · linarith [I.d3_pos]
    · exact h.2
  have h3 : 2 * I.d3 ≤ I.c := two_e3_le_c_of_two_le_m hm
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  have hu : Caps.z X a < 2 := (div_lt_iff₀ (show 0 < I.c from I.e2_pos)).mpr
    (by linarith [I.d2_eq_c_add_rho2,mul_nonneg I.rho1_nonneg (X.normalized_nonneg 0 a)])
  have hl := (Int.le_floor.mp (Caps.rows X a).2.1).trans_lt hu
  have h : X.undiscountedLower a < 2 := by exact_mod_cast hl
  exact ⟨hu,by omega⟩

theorem extract (hm : 2 ≤ I.m) {k : ℤ} (hk : 1 ≤ k)
    (h : error tail head (lowerSupply tail head I) (centre X P k) < 1) :
    ∃ C : ThinCappedCarrier X (lowerSupply tail head I),
      (∀ a, X.Thin a → C.carrier a + P.flow a ≤ 1) ∧
      (∀ a, NeedsGuard X P a → C.carrier a ≤ k) := by
  classical
  obtain ⟨n,hn,hd⟩ := Caps.near _ _ lowerSupply_sum_zero ((error_iff _ _).mp h)
  have hlow (a) : X.undiscountedLower a ≤ n a := by
    apply le_trans _ (hn a).1
    apply Int.le_floor.mpr
    have hl := Int.le_floor.mp (Caps.rows X a).2.1
    unfold centre
    split
    · rename_i ht
      rw [X.windows.thin_lower_zero _ ht.1, Int.cast_zero]
    split
    · rename_i hg
      exact le_min hl (by exact_mod_cast ((band X P hm a hg).2.trans hk))
    exact hl
  have ht (a) (ha : X.Thin a) : n a + P.flow a ≤ 1 := by
    have hh := (hn a).2
    rcases P.flow_eq_zero_or_one a with h0 | h1
    · have he : centre X P k a ≤ Caps.z X a := by
        rw [centre,if_neg (by simp [h0])]
        split
        · exact min_le_left _ _
        exact le_rfl
      have hu := hh.trans ((Int.ceil_mono he).trans ((Caps.rows X a).2.2.1 ha))
      omega
    rw [centre,if_pos ⟨ha,h1⟩,Int.ceil_zero] at hh
    omega
  refine ⟨⟨n,fun a => (X.undiscountedLower_nonneg a).trans (hlow a),hlow,
    fun a ha => (le_add_of_nonneg_right (P.flow_nonneg a)).trans (ht a ha),hd⟩,ht,?_⟩
  intro a hg
  apply (hn a).2.trans
  apply Int.ceil_le.mpr
  unfold centre
  split
  · exact_mod_cast (show (0 : ℤ) ≤ k by omega)
  exact min_le_right _ _

theorem js (hm : 2 ≤ I.m)
    (h : error tail head (lowerSupply tail head I) (centre X P I.q) < 1) :
    ∃ (n : A → ℤ), (∀ a, 0 ≤ n a) ∧ (∀ v, div tail head n v = lowerSupply tail head I v) ∧
    ∃ (Q : DirectedPath tail head I.source (I.terminal 0))
      (R : DirectedPath tail head I.source (I.terminal 1)), ∀ a, JS.Rows X n Q R P a := by
  obtain ⟨C,ht,hg⟩ := extract X P hm I.one_le_q h
  exact ⟨C.carrier,C.nonneg,C.divergence,finish X _ C.nonneg C.divergence P
    (fun a => (undiscountedLower_mul_c_ge X C.lower a).trans
      (le_add_of_nonneg_right (mul_nonneg I.d3_pos.le (by exact_mod_cast P.flow_nonneg a)))) ht hg⟩

theorem k43 (h : error tail head (lowerSupply tail head I) (centre X P 2) < 1) :
    K43PiThinAvoidance X := by
  intro _ _ hm
  obtain ⟨C,ht,_⟩ := extract X P hm (by decide : (1:ℤ) ≤ 2) h
  obtain ⟨Q,R,hd,_⟩ := twoPathSelection C.carrier C.nonneg C.divergence ∅ (by simp)
  exact ⟨⟨⟨C,Q,R,hd,fun a ha => (hd a).trans (C.thin_cap a ha)⟩,P,
    fun a ha => (add_le_add_left (hd a) _).trans (ht a ha)⟩⟩

noncomputable def thinSet : Finset A := by
  classical
  exact Finset.univ.filter fun a => X.Thin a ∧ P.flow a = 1

theorem by_mass (hm : 2 ≤ I.m) {k : ℤ} (hk : 2 ≤ k)
    (h : (∑ a ∈ thinSet X P, X.aggregate a) + I.rho2 + I.d3 < I.c) :
    error tail head (lowerSupply tail head I) (centre X P k) < 1 := by
  classical
  have hc : 0 < I.c := I.e2_pos
  let Z := thinSet X P
  let W := centre X P k
  have hnon (a) : W a ≤ Caps.z X a := by
    unfold W centre
    split
    · have hn : (0 : ℝ) ≤ X.undiscountedLower a := by exact_mod_cast X.undiscountedLower_nonneg a
      exact hn.trans (Int.le_floor.mp (Caps.rows X a).2.1)
    split
    · exact min_le_left _ _
    exact le_rfl
  have hdiff (a) : (Caps.z X a - W a) * I.c ≤ if a ∈ Z then X.aggregate a else 0 := by
    by_cases ht : X.Thin a ∧ P.flow a = 1
    · have he : a ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
      rw [if_pos he]
      unfold W centre
      rw [if_pos ht,sub_zero,Caps.z,div_mul_cancel₀ _ hc.ne']
      exact sub_le_self _ (mul_nonneg I.rho1_nonneg (X.normalized_nonneg _ _))
    have he : a ∉ Z := fun h' => ht (Finset.mem_filter.mp h').2
    rw [if_neg he]
    unfold W centre
    rw [if_neg ht]
    split
    · rename_i hg
      have hle : Caps.z X a ≤ k := (band X P hm a hg).1.le.trans (by exact_mod_cast hk)
      rw [min_eq_left hle,sub_self,zero_mul]
    rw [sub_self,zero_mul]
  apply (error_iff _ _).mpr
  intro S
  have h1 := ThinLoss.balance X S
  rw [crossing_identity] at h1 ⊢
  have hin := Finset.sum_le_sum (s := inCut tail head S) fun a _ => hnon a
  have hout : (∑ a ∈ outCut tail head S, (Caps.z X a - W a) * I.c) ≤
      ∑ a ∈ thinSet X P, X.aggregate a := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _ => mul_nonneg (sub_nonneg.mpr (hnon a)) hc.le))
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) fun a _ => hdiff a)
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib] at hout
  apply lt_of_mul_lt_mul_right _ hc.le
  change _ < ((∑ a ∈ outCut tail head S, W a) - ∑ a ∈ inCut tail head S, W a + 1) * I.c
  have hi := mul_le_mul_of_nonneg_right hin hc.le
  split_ifs at h1 <;> linarith [I.rho2_nonneg,I.d3_pos]

theorem by_length (hm : 2 ≤ I.m) {k : ℤ} (hk : 2 ≤ k)
    (h : ((thinSet X P).card : ℤ) + 2 ≤ I.m) :
    error tail head (lowerSupply tail head I) (centre X P k) < 1 := by
  classical
  apply by_mass X P hm hk
  have hs : (∑ a ∈ thinSet X P, X.aggregate a) ≤ ∑ _ ∈ thinSet X P, I.d3 :=
    Finset.sum_le_sum fun a ha => (show X.aggregate a < I.d3 from (Finset.mem_filter.mp ha).2.1).le
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  have hr : I.rho2 < I.d3 := I.rho2_lt_e3
  have hl : ((thinSet X P).card : ℝ) + 2 ≤ I.m := by exact_mod_cast h
  have he : I.c = (I.m : ℝ) * I.d3 := rfl
  linarith [mul_le_mul_of_nonneg_right hl I.d3_pos.le]

theorem short_path (hm : 2 ≤ I.m) (h : ((thinSet X P).card : ℤ) + 2 ≤ I.m) :
    K43PiThinAvoidance X ∧ (2 ≤ I.q → JS.At X) := by
  refine ⟨k43 X P (by_length X P hm le_rfl h),fun hq => ?_⟩
  obtain ⟨n,hn,hd,Q,R,hh⟩ := js X P hm (by_length X P hm hq h)
  exact ⟨n,hn,hd,Q,R,P,hh⟩


end Msverify.K3.Prescribed
