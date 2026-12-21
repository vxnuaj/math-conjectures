/- What the triple-free native system says about Q2. -/
import Msverify.K3.Core.OpenFaces
import Msverify.K3.Live.AbsorbedBranch
import Msverify.K3.Live.JointCarrier

namespace Msverify.K3.Live
open Q2.JointFractional

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} (X : K3FractionalFlow tail head I)

theorem full_iff : Nonempty (T3TripleSafeSelection X) ↔ JS.At X := by
  constructor
  · rintro ⟨⟨S,h⟩⟩
    exact ⟨S.carrier,S.carrier_nonneg,S.carrier_div,S.firstPath,S.secondPath,S.thirdPath,fun a =>
      ⟨S.lower_row a,S.domination_row a,S.first_second_row a,S.first_third_row a,
        S.second_third_row a,h a⟩⟩
  · rintro ⟨n,hn,hd,Q,R,P,h⟩
    have hdom := fun a => (h a).2.1
    have hslot (a) : n a - Q.flow a - R.flow a ≤ I.q - 1 := by
      have hc := unitsOfN_slot_cap n hn hd Q R hdom a
      have hf := unitsOfN_forced_first n hn hd Q R hdom a
      have := Q.flow_nonneg a
      omega
    exact ⟨⟨⟨n,hn,hd,Q,R,P,fun a => (h a).1,hdom,hslot,fun a => (h a).2.2.1,
      fun a => (h a).2.2.2.1,fun a => (h a).2.2.2.2.1⟩,fun a => (h a).2.2.2.2.2⟩⟩

theorem closure_iff (ho : I.OpenRegime) :
    K45DiscretionaryTripleClosure X ↔ (Nonempty (T3WithoutTriple X) → JS.At X) := by
  exact ⟨fun h h' => (full_iff X).mp (h (X.pathDecomposition tail head) ho h'),
    fun h _ _ h' => (full_iff X).mpr (h h')⟩

theorem partial_of_q2 (hm : I.m = 1) (hq : I.q = 1) (h : Q2At X) :
    Nonempty (T3WithoutTriple X) := by
  obtain ⟨p,hp⟩ := (q2_iff_triple X hq).mp h
  let n := fun a => (p 0).flow a + (p 1).flow a
  have hn (a) : 0 ≤ n a := add_nonneg ((p 0).flow_nonneg _) ((p 1).flow_nonneg _)
  have hd (v) : div tail head n v = lowerSupply tail head I v := by
    have hh := div_pathLoad p v
    have e : n = subtractPath tail head (pathLoad p) (p 2) := by
      funext a
      simp [n,subtractPath,pathLoad]
    rw [e,div_subtractPath,hh]
    unfold allBalance lowerSupply endpointBalance
    rw [hq]
    split_ifs <;> omega
  refine ⟨⟨n,hn,hd,p 0,p 1,p 2,fun a =>
    (lower_count_iff X hm a (n a) _ (add_nonneg (hn a) ((p 2).flow_nonneg a))).mp (hp.lower a),
    fun _ => le_rfl,?_,?_,?_,?_⟩⟩
  · intro a
    unfold n
    omega
  · intro a ha
    by_cases ht : X.Thin a
    · have := hp.thin a ht
      have := (p 2).flow_nonneg a
      omega
    exact hp.mid a ⟨le_of_not_gt ht,ha⟩
  · intro a ha
    have := hp.thin a ha
    have := (p 1).flow_nonneg a
    omega
  · intro a ha
    have := hp.thin a (show X.aggregate a < I.d3 by linarith [I.d2_le_d1])
    have := (p 0).flow_nonneg a
    omega

theorem q2_of_partial (hm : I.m = 1) (hq : I.q = 1)
    (hthin : ∀ a, X.Thin a → X.aggregate a < I.d2 + I.d3 - I.d1)
    (h : Nonempty (T3WithoutTriple X)) : Q2At X := by
  obtain ⟨S⟩ := h
  let p := routingOfThreePaths S.firstPath S.secondPath S.thirdPath
  have hf (a) : (p 0).flow a = S.firstPath.flow a := rfl
  have hs (a) : (p 1).flow a = S.secondPath.flow a := rfl
  have ht (a) : (p 2).flow a = S.thirdPath.flow a := rfl
  apply (q2_iff_triple X hq).mpr
  refine ⟨p,?_,?_,?_⟩
  · intro a
    have h1 := S.domination_row a
    have h2 := S.full_value_row a
    have he : S.firstPath.flow a + S.secondPath.flow a = S.carrier a := by omega
    rw [hf,hs,ht,he]
    exact (lower_count_iff X hm a _ _
      (add_nonneg (S.carrier_nonneg a) (S.thirdPath.flow_nonneg a))).mpr (S.lower_row a)
  · intro a ha
    rw [hf,hs,ht]
    have := S.first_second_row a (ha.trans_le I.d3_le_d2)
    have := S.first_third_row a ha
    have := S.second_third_row a (hthin a ha)
    omega
  · intro a ha
    rw [hf,hs]
    exact S.first_second_row a ha.2

theorem ten_of_closure (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (h : K45DiscretionaryTripleClosure X) : Q2TenAt X :=
  (ten_iff X hm hq ho).mpr fun h2 =>
    (closure_iff X ho).mp h (partial_of_q2 X hm hq h2)

theorem tied_closure (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (he : I.d1 = I.d2) :
    K45DiscretionaryTripleClosure X ↔ Q2TenAt X := by
  refine ⟨ten_of_closure X hm hq ho,fun h => (closure_iff X ho).mpr fun hp =>
    (ten_iff X hm hq ho).mp h (q2_of_partial X hm hq ?_ hp)⟩
  intro a ha
  unfold K3FractionalFlow.Thin at ha
  linarith

omit [Fintype V] in
theorem closure_of_gap (h : ∀ a, I.d2 ≤ X.aggregate a → I.d2 + I.d3 ≤ X.aggregate a) :
    K45DiscretionaryTripleClosure X := by
  rintro _ _ ⟨S⟩
  refine ⟨⟨S,fun a ha => ?_⟩⟩
  have h1 := S.first_second_row a (lt_of_not_ge fun H => ha.not_ge (h a H))
  have := S.thirdPath.flow_le_one a
  omega

theorem closure_absorbed (hm : I.m = 1) (hq : 2 ≤ I.q) :
    K45DiscretionaryTripleClosure X :=
  fun _ _ _ => (full_iff X).mpr (absorbed_joint X hm hq)

end Msverify.K3.Live
