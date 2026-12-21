/- S*'s implication, counterexamples to sharing shortcuts, and the
signed deficit calculation in NOTES-K3. See Windows.md. -/
import Msverify.K3.Historical.Mixtures
import Msverify.K3.Historical.Parallel
import Msverify.K3.Historical.Repair

namespace Msverify.K3.Historical.Rules

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I) (n : A → ℤ)
variable (r : Routing tail head I.source I.terminal)
variable (P : DirectedPath tail head I.source (I.terminal 2))

theorem sstar_double (h : Sstar X n (r 2))
    (hp : ∀ a, (r 0).flow a + (r 1).flow a ≤ n a) : Mixtures.Double X r := by
  refine ⟨?_,?_⟩
  · intro a
    have hb : Base X n (r 0) (r 1) (r 2) := ⟨h.1,hp,fun a => (h.2 a).1⟩
    have hf : (n a:ℝ) - (r 1).flow a - (r 0).flow a ≤ (I.q:ℝ) - 1 :=
      by exact_mod_cast (forced X n _ _ _ hb a).1
    have hl := ((lower_iff X n _ a).mp (h.2 a).1).2
    have hu := (upper_iff X n _ a).mp (h.2 a).2
    have hw : 0 ≤ X.upperWindow a := le_max_right _ _
    have he : 0 ≤ X.lowerWindow a := le_max_right _ _
    have hh : ((r 0).flow a:ℝ) + (r 1).flow a ≤ n a := by exact_mod_cast hp a
    have hh' : 0 ≤ ((r 0).flow a:ℝ) := by exact_mod_cast (r 0).flow_nonneg a
    have hq : (1:ℝ) ≤ I.q := by exact_mod_cast I.one_le_q
    unfold K3Instance.c at hl hu
    unfold Mixtures.rounded Mixtures.limit K3Instance.e1
    constructor
    · have he' : (r 0).flow a + ((r 1).flow a:ℝ) ≤ (I.q:ℝ)*(r 0).flow a + (r 1).flow a :=
        by linarith [mul_le_mul_of_nonneg_right hq hh']
      linarith [mul_le_mul_of_nonneg_left hf I.e2_pos.le,
        mul_le_mul_of_nonneg_left he' I.e2_pos.le]
    · rcases (r 0).flow_eq_zero_or_one a with u|u
      · rw [u,Int.cast_zero] at hh ⊢
        refine le_trans ?_ (le_max_right _ _)
        rcases (r 1).flow_eq_zero_or_one a with v|v
        · refine le_trans ?_ (le_max_right _ _)
          have hx : 0 ≤ X.roundedAggregate a := by
            unfold K3FractionalFlow.roundedAggregate
            exact add_nonneg (add_nonneg (mul_nonneg I.e1_pos.le (X.normalized_nonneg _ _))
              (mul_nonneg I.e2_pos.le (X.normalized_nonneg _ _))) (X.nonneg _ _)
          rw [v,Int.cast_zero]
          linarith
        · refine le_trans ?_ (le_max_left _ _)
          rw [v,Int.cast_one] at hh ⊢
          linarith [mul_le_mul_of_nonneg_left hh I.e2_pos.le]
      · refine le_trans ?_ (le_max_left _ _)
        rw [u,Int.cast_one] at hh ⊢
        linarith [mul_le_mul_of_nonneg_left hh I.e2_pos.le]
  · intro a
    have hh := sstar_every X n _ _ _ h hp a
    simpa only [routingLoad, Fin.sum_univ_three, threePathLoad,
      K3Instance.d1,K3Instance.d2,K3Instance.d3] using hh

theorem sstar_exists (h : Sstar X n P) : ∃ p, Mixtures.Double X p := by
  obtain ⟨l,R,hl,hs⟩ := Caps.ordinary_units (I := I) n h.1.1 h.1.2
  cases l with
  | nil => simp at hl; linarith [I.one_le_q]
  | cons Q l =>
    let p : Routing tail head I.source I.terminal :=
      Fin.cases Q (Fin.cases R (Fin.cases P (fun i => Fin.elim0 i)))
    refine ⟨p,sstar_double X n p h ?_⟩
    intro a
    change Q.flow a + R.flow a ≤ _
    rw [hs,pathListFlow_cons]
    linarith [pathListFlow_nonneg tail head l a]

theorem cut_formula (S : Finset V) :
    I.c * (H19.initial tail head (lowerSupply tail head I)
      (X.discountedLower P) (upper X P) S : ℝ) =
    (∑ a ∈ outCut tail head S, (X.discountedLoad P a - I.c * (upper X P a : ℝ))) +
    ∑ a ∈ inCut tail head S, (I.c * (X.discountedLower P a : ℝ) - X.discountedLoad P a) := by
  have h := crossing_identity tail head (X.discountedLoad P) S
  simp_rw [X.div_discountedLoad P, ← Finset.mul_sum] at h
  unfold H19.initial
  push_cast
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum]
  linarith

theorem out_gap (a : A) :
    X.discountedLoad P a - I.c * (upper X P a : ℝ) < X.upperWindow a := by
  have h := (div_lt_iff₀ (show 0 < I.c from I.e2_pos)).mp
    (Int.lt_floor_add_one ((X.discountedLoad P a + I.c - X.upperWindow a) / I.c))
  unfold upper
  linarith

theorem in_gap (a : A) :
    (X.discountedLower P a = 0 ∧
      I.c * (X.discountedLower P a : ℝ) - X.discountedLoad P a = -X.discountedLoad P a) ∨
    (0 < X.discountedLower P a ∧
      I.c * (X.discountedLower P a : ℝ) - X.discountedLoad P a < X.lowerWindow a) := by
  by_cases h : X.discountedLower P a = 0
  · exact Or.inl ⟨h,by simp [h]⟩
  · have hh := (discountedLower_pointwise_augmented X (X.pathDecomposition tail head) P a).2 h
    rw [if_neg h] at hh
    exact Or.inr ⟨lt_of_le_of_ne (X.discountedLower_nonneg P a) (Ne.symm h),by linarith⟩

theorem thin_iff (a : A) (h : X.discountedLower P a ≤ upper X P a) :
    upper X P a = 0 ↔ X.discountedLoad P a < X.upperWindow a := by
  constructor
  · intro e
    simpa [e] using out_gap X P a
  · intro he
    have ht : upper X P a < 1 := by
      rw [upper, Int.floor_lt]
      norm_num
      exact (div_lt_one (show 0 < I.c from I.e2_pos)).mpr (by linarith)
    have := X.discountedLower_nonneg P a
    omega

/-- A bridge here means a single boundary arc in total. -/
theorem one_boundary (S : Finset V) (a : A)
    (h : (outCut tail head S = {a} ∧ inCut tail head S = ∅) ∨
      (outCut tail head S = ∅ ∧ inCut tail head S = {a})) :
    H19.initial tail head (lowerSupply tail head I)
      (X.discountedLower P) (upper X P) S ≤ 0 := by
  by_contra! he
  have ht : I.c ≤ I.c * (H19.initial tail head (lowerSupply tail head I)
      (X.discountedLower P) (upper X P) S : ℝ) := by
    apply le_mul_of_one_le_right I.e2_pos.le
    exact_mod_cast Int.add_one_le_of_lt he
  rw [cut_formula] at ht
  have hh : I.rho2 < I.c := I.rho2_lt_e3.trans_le I.e3_le_e2
  rcases h with ⟨ho,hi⟩|⟨ho,hi⟩
  · rw [ho,hi,Finset.sum_empty,add_zero,Finset.sum_singleton] at ht
    exact (lt_irrefl I.c) (ht.trans_lt ((out_gap X P a).trans_le
      (X.windows.upper_bounds a).2.2 |>.trans hh))
  rw [ho,hi,Finset.sum_empty,zero_add,Finset.sum_singleton] at ht
  rcases in_gap X P a with ⟨hz,_⟩|⟨_,hl⟩
  · unfold H19.initial at he
    rw [ho,hi,Finset.sum_empty,Finset.sum_singleton,hz] at he
    by_cases hs : I.source ∈ S
    · have hb := (X.successor_closed_certificate (X.pathDecomposition tail head) P S ho hs
        ).lower_supply_sum_zero
      omega
    · rw [lowerSupply_sum_of_source_not_mem S hs] at he
      have := I.one_le_q
      split_ifs at he <;> omega
  · exact (lt_irrefl I.c) (ht.trans_lt ((hl.trans_le
      (X.windows.lower_bounds a).2.2).trans hh))

end Msverify.K3.Historical.Rules

namespace Msverify.K3.Historical.Parallel.Sharing

open Rules Vertex Arc

theorem zero_entry :
    (∀ a, X.discountedLower P a ≤ upper X P a) ∧
    X.discountedLower P (lane 0) = 0 ∧ X.discountedLoad P (lane 0) = -2 ∧
    I.rho2 < I.c * (X.discountedLower P (lane 0) : ℝ) - X.discountedLoad P (lane 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (j|j) <;> fin_cases j <;>
      simp [X,I,graph,d,split,input,P,path,DirectedPath.flow,arcListFlow,
        K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,upper,
        K3FractionalFlow.lowerWindow,K3FractionalFlow.upperWindow,
        K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,
        K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,K3Instance.e3,
        K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.d1,K3Instance.d2,K3Instance.d3] <;> norm_num
  all_goals simp [X,I,graph,d,split,input,P,path,DirectedPath.flow,arcListFlow,
    K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,
    K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,
    K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,K3Instance.e3,
    K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.d1,K3Instance.d2,K3Instance.d3]
  all_goals norm_num

noncomputable def Y : K3FractionalFlow tail head I :=
  split (fun j => if j = 0 then 1 else 0) 1 (by decide) (by decide) (by decide)

def count : Arc 3 → ℤ
  | lane j => if j = 0 then 1 else if j = 1 then 2 else 0
  | last k => if k = 0 then 2 else if k = 1 then 1 else 0

def third := path (n := 3) 2 2

/-- Even singleton use everywhere and presence of R at every lower failure
do not suffice after removing the two grid steps. -/
theorem lower_issue :
    Carrier (I := I) count ∧
    (∀ a, (Q 1).flow a + (R 0).flow a ≤ count a) ∧
    (∀ a, (Q 1).flow a + (R 0).flow a + third.flow a ≤ 1) ∧
    (∀ a, count a < Y.discountedLower third a → (R 0).flow a = 1) ∧
    (∀ a, threePathLoad I (Q 1) (R 0) third a - Y.aggregate a ≤ I.d1) ∧
    I.d1 < Y.aggregate (lane 0) - threePathLoad I (Q 1) (R 0) third (lane 0) := by
  refine ⟨⟨by decide,?_⟩,by decide,by decide,?_,?_,?_⟩
  · have h : I.q = 2 := by
      simp [I,graph,d,K3Instance.q,K3Instance.e2,K3Instance.m,K3Instance.d1,
        K3Instance.d2,K3Instance.d3]
      norm_num
    unfold lowerSupply
    rw [h]
    decide
  · rintro (j|j) <;> fin_cases j <;>
      simp [Y,I,graph,d,split,input,R,third,path,DirectedPath.flow,arcListFlow,count,
        K3FractionalFlow.discountedLower,K3FractionalFlow.discountedLoad,
        K3FractionalFlow.lowerWindow,K3FractionalFlow.normalized,K3FractionalFlow.roundedAggregate,
        K3Instance.rho1,K3Instance.rho2,K3Instance.e1,K3Instance.e2,K3Instance.e3,
        K3Instance.m,K3Instance.q,K3Instance.c,K3Instance.d1,K3Instance.d2,K3Instance.d3] <;> norm_num
  · rintro (j|j) <;> fin_cases j <;>
      simp [threePathLoad,Y,I,graph,d,split,input,K3FractionalFlow.aggregate,
        K3Instance.d1,K3Instance.d2,K3Instance.d3,Q,R,third,path,
        DirectedPath.flow,arcListFlow,Fin.sum_univ_three] <;> norm_num
  · simp [threePathLoad,Y,I,graph,d,split,input,K3FractionalFlow.aggregate,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,Q,R,third,path,
      DirectedPath.flow,arcListFlow,Fin.sum_univ_three]
    norm_num

end Msverify.K3.Historical.Parallel.Sharing

namespace Msverify.K3.Historical.GraphCertificates.H06
open Rules Arc

def split : Arc → ℤ
  | a | b1 | c1 | c2 => 1
  | _ => 0

theorem window_success : Sstar flow split path3 := by
  refine ⟨⟨by decide,?_⟩,?_⟩
  · have h : graphInstance.q = 2 := by
      norm_num [graphInstance,demand,demandZ,K3Instance.q,K3Instance.e2,
        K3Instance.m,K3Instance.d1,K3Instance.d2,K3Instance.d3]
    unfold lowerSupply
    rw [h]
    decide
  · intro z
    cases z <;> simp [split,upper,K3FractionalFlow.discountedLower,
      K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
      K3FractionalFlow.upperWindow,K3FractionalFlow.roundedAggregate,
      K3FractionalFlow.normalized,flow,commodity,commodityZ,x1Z,x2Z,x3Z,graphInstance,
      demand,demandZ,K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.m,K3Instance.q,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.rho1,K3Instance.rho2,
      K3Instance.c,path3,DirectedPath.flow,arcListFlow] <;> norm_num

end Msverify.K3.Historical.GraphCertificates.H06

namespace Msverify.K3.Historical.H19

theorem one_raise :
    let t : Unit → Bool := fun _ => false
    let h : Unit → Bool := fun _ => true
    let b : Bool → ℤ := fun v => if v then -1 else 1
    let E : Finset Unit := {()}
    initial t h b 0 0 {false} = 1 ∧
    (∀ S, 0 < initial t h b 0 0 S → initial t h b 0 0 S ≤ (exits t h E S).card) ∧
    ∃ u, Run (initial t h b 0 0) (exits t h E) ∅ u ∧
      ∃ f : Unit → ℤ, (∀ a, 0 ≤ f a ∧ f a ≤ upper 0 E u a) ∧
        ∀ v, div t h f v = b v := by
  intro t h b E
  have hc : ∀ S, 0 < initial t h b 0 0 S →
      initial t h b 0 0 S ≤ (exits t h E S).card := by
    unfold t h b E
    decide +kernel
  exact ⟨by unfold t h b; decide,hc,repaired t h b 0 0 E
    (by unfold b; decide) (fun _ => le_rfl) hc⟩

end Msverify.K3.Historical.H19
