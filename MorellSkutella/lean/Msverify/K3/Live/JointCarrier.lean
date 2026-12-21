/- Exact interface between Q2-09, Q1 and the joint selection target.
   See JointCarrier.md. The unrestricted implication remains a proposition. -/
import Msverify.K3.Live.JointSelection
import Msverify.K3.Q1.LemmaOM
import Msverify.K3.Q2.FixedCarrier
import Msverify.K3.Q2.JointFractional

namespace Msverify.K3.Live
open Q1 Q2.Foundation Q2.FixedCarrier Q2.JointFractional

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)

def Q2At : Prop :=
  ∃ P : DirectedPath tail head I.source (I.terminal 2),
    ∃ N, CarrierPathFeasible X P N

def Common : Prop :=
  ∃ W : S2XCappedCarrier X, FractionallyLabelable X W.carrier

def TripleCap (N : A → ℤ) : Prop :=
  ∀ a, X.aggregate a < I.d2 + I.d3 → N a ≤ 2

theorem q2_iff_label :
    Q2At X ↔ ∃ C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2,
      FractionallyLabelable X C.carrier := by
  constructor
  · rintro ⟨P,N,h⟩
    have hm : ∀ a, X.Mid a → N a ≤ 2 := by
      intro a ha
      have := h.mid_path_cap a ha
      have := P.flow_le_one a
      omega
    exact ⟨⟨N,h.nonneg,h.lower,h.thin_cap,hm,h.divergence⟩,
      carrierPath_to_fractionallyLabelable X P N h⟩
  · rintro ⟨C,h⟩
    obtain ⟨P,hP⟩ := fractionallyLabelable_to_carrierPath X C h
    exact ⟨P,C.carrier,hP⟩

theorem q2_iff_relief (h : MQOne I) :
    Q2At X ↔ ∃ P : DirectedPath tail head I.source (I.terminal 2),
      ∀ S : Finset V, FiniteCap X S → baselineDeficit X S ≤ relief X P S := by
  simpa only [Q2At, h, true_and] using
    pc2_iff_exists_relief_path X (X.pathDecomposition tail head)

theorem q2_iff_triple (hq : I.q = 1) :
    Q2At X ↔ ∃ p, PathFeasible tail head I.source I.terminal X.Thin X.Mid
      X.undiscountedLower p := by
  constructor
  · rintro ⟨P,N,h⟩
    obtain ⟨p,_,_,hp⟩ := (carrierPath_iff_triple X hq N P).mp h
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    exact ⟨p 2,pathLoad p,(carrierPath_iff_triple X hq _ _).mpr ⟨p,rfl,rfl,hp⟩⟩

omit [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A] in
theorem scale (hm : I.m = 1) : I.c = I.d3 ∧ 2 * I.c + I.rho2 = I.d2 + I.d3 := by
  simp [K3Instance.c,K3Instance.e2,K3Instance.rho2,hm]
  ring

omit [Fintype V] [DecidableEq A] in
theorem s2x_bounds_iff (hm : I.m = 1) (N : A → ℤ) :
    (∀ a u, s2xUpper X a = some u → N a ≤ u) ↔
    (∀ a, X.Thin a → N a ≤ 1) ∧ TripleCap X N := by
  classical
  simp only [s2xUpper, (scale hm).2]
  constructor
  · intro h
    have ht : ∀ a, X.Thin a → N a ≤ 1 :=
      fun a ha => h a 1 (by simp [ha])
    refine ⟨ht, fun a ha => ?_⟩
    by_cases hthin : X.Thin a
    · exact (ht a hthin).trans (by decide)
    · exact h a 2 (by simp [hthin, ha])
  · rintro ⟨ht,hc⟩ a u hu
    split_ifs at hu with h h'
    · cases hu
      exact ht a h
    · cases hu
      exact hc a h'

theorem common_iff (hm : I.m = 1) :
    Common X ↔ ∃ (P : DirectedPath tail head I.source (I.terminal 2)) (N : A → ℤ),
      CarrierPathFeasible X P N ∧ TripleCap X N := by
  constructor
  · rintro ⟨W,hw⟩
    obtain ⟨ht,hc⟩ := (s2x_bounds_iff X hm W.carrier).mp (fun a => (W.bounds a).2)
    let C : SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2 :=
      ⟨W.carrier,fun a => (X.undiscountedLower_nonneg a).trans (W.bounds a).1,
        fun a => (W.bounds a).1, ht, fun a ha => hc a (by linarith [ha.2,I.d3_pos]),W.divergence⟩
    obtain ⟨P,hP⟩ := fractionallyLabelable_to_carrierPath X C hw
    exact ⟨P,W.carrier,hP,hc⟩
  · rintro ⟨P,N,h,hc⟩
    have hb := (s2x_bounds_iff X hm N).mpr ⟨h.thin_cap,hc⟩
    exact ⟨⟨N,fun a => ⟨h.lower a,hb a⟩,h.divergence⟩,
      carrierPath_to_fractionallyLabelable X P N h⟩

theorem lower_count_iff (hm : I.m = 1) (a : A) (n z : ℤ) (hn : 0 ≤ n + z) :
    X.undiscountedLower a ≤ n + z ↔
      X.roundedAggregate a + X.lowerWindow a - I.c ≤ I.c * n + I.e3 * z := by
  have hnn : (0 : ℝ) ≤ ((n + z : ℤ) : ℝ) * I.c :=
    mul_nonneg (by exact_mod_cast hn) I.e2_pos.le
  have he : I.e3 = I.c := (scale hm).1.symm
  rw [K3FractionalFlow.undiscountedLower, Int.ceil_le, div_le_iff₀ (show 0 < I.c from I.e2_pos), max_le_iff,
      and_iff_right hnn, Int.cast_add, he, mul_comm _ I.c, mul_add]

theorem js_of_common (hm : I.m = 1) (hq : I.q = 1) (h : Common X) : JS.At X := by
  obtain ⟨P,N,hP,hc⟩ := (common_iff X hm).mp h
  obtain ⟨p,_,rfl,hp⟩ := (carrierPath_iff_triple X hq N P).mp hP
  let n := fun a => (p 0).flow a + (p 1).flow a
  have hn (a : A) : 0 ≤ n a := add_nonneg ((p 0).flow_nonneg _) ((p 1).flow_nonneg _)
  have hd (v : V) : div tail head n v = lowerSupply tail head I v := by
    have hh := hP.divergence v
    have e : n = subtractPath tail head (pathLoad p) (p 2) := by
      funext a
      simp [n,subtractPath,pathLoad]
    rw [e,div_subtractPath,hh]
    unfold absorbedSupply lowerSupply endpointBalance
    split_ifs <;> omega
  refine ⟨n,hn,hd,p 0,p 1,p 2,fun a => ?_⟩
  have h0 := (p 0).flow_nonneg a
  have h1 := (p 1).flow_nonneg a
  have h2 := (p 2).flow_nonneg a
  refine ⟨(lower_count_iff X hm a (n a) _ (add_nonneg (hn a) h2)).mp (hp.lower a),
    le_rfl,?_,?_,?_,hc a⟩
  · intro ha
    by_cases ht : X.Thin a
    · have := hp.thin a ht
      omega
    · exact hp.mid a ⟨le_of_not_gt ht,ha⟩
  · intro ha
    have := hp.thin a ha
    omega
  · intro ha
    have := hp.thin a (show X.aggregate a < I.d3 by linarith [I.d2_le_d1])
    omega

/-- Triple-cap obstructions for Q2 can only occur in the half-open fat band. -/
theorem common_of_no_band (hm : I.m = 1)
    (hgap : ∀ a, I.d2 ≤ X.aggregate a → I.d2 + I.d3 ≤ X.aggregate a)
    (h : Q2At X) : Common X := by
  obtain ⟨P,N,hP⟩ := h
  refine (common_iff X hm).mpr ⟨P,N,hP,fun a ha => ?_⟩
  have hu : X.aggregate a < I.d2 := lt_of_not_ge (fun h => ha.not_ge (hgap a h))
  by_cases ht : X.Thin a
  · exact (hP.thin_cap a ht).trans (by decide)
  · have := hP.mid_path_cap a ⟨le_of_not_gt ht,hu⟩
    have := P.flow_le_one a
    omega

/-- When no thin arc permits a second/third pair, the joint carrier criterion
is also necessary. In particular this holds for equal largest demands. -/
theorem common_of_js (hm : I.m = 1) (hq : I.q = 1)
    (hthin : ∀ a, X.Thin a → X.aggregate a < I.d2 + I.d3 - I.d1)
    (h : JS.At X) : Common X := by
  obtain ⟨S⟩ := (JS.iff_integer X).mp h
  obtain ⟨Q,R,P,hQ,hR,hP,_,_,_⟩ := S.paths_and_thresholds
  let p := routingOfThreePaths Q R P
  have first (a : A) : (p 0).flow a = S.first a := (hQ a).symm
  have second (a : A) : (p 1).flow a = S.second a := (hR a).symm
  have third (a : A) : (p 2).flow a = S.third a := (hP a).symm
  have rows : PathFeasible tail head I.source I.terminal X.Thin X.Mid X.undiscountedLower p := by
    constructor
    · intro a
      rw [first,second,third]
      have hlo := S.domination_row a
      have hhi := S.full_value_row a
      have hn : S.first a + S.second a = S.carrier a := by omega
      rw [hn]
      exact (lower_count_iff X hm a _ _
        (add_nonneg (S.carrier_nonneg a) (S.third_nonneg a))).mpr (S.lower_row a)
    · intro a ht
      rw [first,second,third]
      have h12 := S.first_second_row a (ht.trans_le I.d3_le_d2)
      have h13 := S.first_third_row a ht
      have h23 := S.second_third_row a (hthin a ht)
      omega
    · intro a ha
      rw [first,second]
      exact S.first_second_row a ha.2
  refine (common_iff X hm).mpr ⟨p 2,pathLoad p,
    (carrierPath_iff_triple X hq _ _).mpr ⟨p,rfl,rfl,rows⟩,fun a ha => ?_⟩
  rw [pathLoad,first,second,third]
  exact S.triple_row a ha

theorem equal_largest (hm : I.m = 1) (hq : I.q = 1)
    (he : I.d1 = I.d2) : Common X ↔ JS.At X :=
  ⟨js_of_common X hm hq,common_of_js X hm hq fun a ha => by
    unfold K3FractionalFlow.Thin at ha
    linarith⟩

def Q1At : Prop :=
  Nonempty (S2XCappedCarrier X) ∧
    ∀ a, X.Mid a → head a ∈ unreachableRegion tail head (I.terminal 2) →
      Nonempty (PC1CappedCarrier X a)

def CapAt : Prop :=
  Nonempty (SimultaneousCappedCarrier X (absorbedSupply tail head I) 1 2)

/-- The local implication asserted by the historical Q2-10 argument. -/
def Q2TenAt : Prop :=
  CapAt X ∧ Q1At X ∧ Q2At X → JS.At X

/-- Explicitly discharge the two antecedents other than Q2. -/
theorem ten_iff (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime) :
    Q2TenAt X ↔ (Q2At X → JS.At X) := by
  constructor
  · intro h h2
    obtain ⟨C,_⟩ := (q2_iff_label X).mp h2
    exact h ⟨⟨C⟩, lemmaOM X (X.pathDecomposition tail head) hm hq ho,h2⟩
  · exact fun h hc => h hc.2.2

theorem ten_of_no_band (hm : I.m = 1) (hq : I.q = 1)
    (hgap : ∀ a, I.d2 ≤ X.aggregate a → I.d2 + I.d3 ≤ X.aggregate a) :
    Q2TenAt X :=
  fun h => js_of_common X hm hq (common_of_no_band X hm hgap h.2.2)

def Q2 : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
      I.OpenRegime → MQOne I → Q2At X

def Q2Ten : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (I : K3Instance tail head) (X : K3FractionalFlow tail head I),
      I.OpenRegime → MQOne I → Q2TenAt X

theorem first_branch (h2 : Q2) (h10 : Q2Ten) :
    JS.Branch (fun m q => m = 1 ∧ q = 1) := by
  intro V A fv fa ev ea t u K X ho h
  exact (ten_iff X h.1 h.2 ho).mp (h10 V A t u K X ho h) (h2 V A t u K X ho h)

omit [Fintype V] in
private theorem misses {t : V} (p : DirectedPath tail head I.source t) {a : A}
    (h : ¬ CanReach tail head (head a) t) : p.flow a = 0 :=
  (p.flow_eq_zero_iff_not_mem a).mpr (fun ha => h (p.head_canReach_terminal_of_mem ha))

/-- No possible shared triple on an arc in the remaining band. -/
theorem common_of_separated_band (hm : I.m = 1) (hq : I.q = 1)
    (hsep : ∀ a, I.d2 ≤ X.aggregate a → X.aggregate a < I.d2 + I.d3 →
      ¬ (CanReach tail head (head a) (I.terminal 0) ∧
         CanReach tail head (head a) (I.terminal 1) ∧
         CanReach tail head (head a) (I.terminal 2)))
    (h : Q2At X) : Common X := by
  obtain ⟨P,N,hP⟩ := h
  obtain ⟨p,_,hN,_⟩ := (carrierPath_iff_triple X hq N P).mp hP
  refine (common_iff X hm).mpr ⟨P,N,hP,fun a ha => ?_⟩
  by_cases hu : X.aggregate a < I.d2
  · by_cases ht : X.Thin a
    · exact (hP.thin_cap a ht).trans (by decide)
    · have := hP.mid_path_cap a ⟨le_of_not_gt ht,hu⟩
      have := P.flow_le_one a
      omega
  · rw [← hN,pathLoad]
    have h0 := (p 0).flow_le_one a
    have h1 := (p 1).flow_le_one a
    have h2 := (p 2).flow_le_one a
    by_contra hb
    apply hsep a (le_of_not_gt hu) ha
    refine ⟨?_,?_,?_⟩
    · by_contra hu0
      have := misses (p 0) hu0
      omega
    · by_contra hu1
      have := misses (p 1) hu1
      omega
    · by_contra hu2
      have := misses (p 2) hu2
      omega

/-- If no mid head can reach both blue terminals, any decomposition
of the Q1 S2X witness suffices. No Q2 premise is used. -/
theorem common_of_separated_mid (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hsep : ∀ a, X.Mid a → ¬ (CanReach tail head (head a) (I.terminal 0) ∧
      CanReach tail head (head a) (I.terminal 1))) : Common X := by
  obtain ⟨W⟩ := s2x_q1 X (X.pathDecomposition tail head) hm hq ho
  obtain ⟨ht,hc⟩ := (s2x_bounds_iff X hm W.carrier).mp (fun a => (W.bounds a).2)
  obtain ⟨p,hN⟩ := three_paths I.dag I.terminal_ne_source
    (fun a => (X.undiscountedLower_nonneg a).trans (W.bounds a).1)
    (fun v => (W.divergence v).trans (absorbed_eq_all hq v))
  refine (common_iff X hm).mpr ⟨p 2,W.carrier,
    (carrierPath_iff_triple X hq _ _).mpr ⟨p,rfl,hN,?_⟩,hc⟩
  constructor
  · intro a
    change X.undiscountedLower a ≤ pathLoad p a
    rw [hN]
    exact (W.bounds a).1
  · intro a ha
    change pathLoad p a ≤ 1
    rw [hN]
    exact ht a ha
  · intro a ha
    have h0 := (p 0).flow_le_one a
    have h1 := (p 1).flow_le_one a
    by_contra h
    apply hsep a ha
    constructor
    · by_contra hu0
      have := misses (p 0) hu0
      omega
    · by_contra hu1
      have := misses (p 1) hu1
      omega

theorem finalGood_of_separated_mid (hm : I.m = 1) (hq : I.q = 1) (ho : I.OpenRegime)
    (hsep : ∀ a, X.Mid a → ¬ (CanReach tail head (head a) (I.terminal 0) ∧
      CanReach tail head (head a) (I.terminal 1))) :
    ∃ p : Routing tail head I.source I.terminal, FinalGood tail head X p :=
  JS.finalGood (js_of_common X hm hq (common_of_separated_mid X hm hq ho hsep))

end Msverify.K3.Live
