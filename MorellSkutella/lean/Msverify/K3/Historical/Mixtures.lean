/- H06–H12 and H15. One fixed commodity decomposition and one tuple per
member. The box is tested on rounded loads, final safety on original loads. -/
import Msverify.K3.Historical.GraphCertificates
import Msverify.EstablishedBounds.TheoremFGraph

namespace Msverify.K3.Historical.Mixtures

open EstablishedBounds.TheoremF
noncomputable section

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I)
variable (r : Routing tail head I.source I.terminal)

def rounded (a : A) : ℝ :=
  I.e1 * ((r 0).flow a : ℝ) + I.e2 * ((r 1).flow a : ℝ) + I.e3 * ((r 2).flow a : ℝ)

def limit (a : A) : ℝ :=
  max (I.e1 * ((r 0).flow a : ℝ))
    (max (I.e2 * ((r 1).flow a : ℝ)) (I.e3 * ((r 2).flow a : ℝ)))

def C4 : Prop := ∀ a, -I.e1 ≤ rounded (I := I) r a - X.roundedAggregate a ∧
    rounded (I := I) r a - X.roundedAggregate a ≤ limit (I := I) r a

def Double : Prop := C4 X r ∧ FinalGood tail head X r

def Hull : Prop :=
  ∃ (n : ℕ) (p : Fin n → Routing tail head I.source I.terminal) (w : Fin n → ℝ),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ (∀ j, Double X (p j)) ∧
    ∀ a, ∑ j, w j * rounded (I := I) (p j) a = X.roundedAggregate a

def Tree : Prop := ∃ L : GraphLeaf X, FinalGood tail head X L.route

omit [Fintype V] in
theorem hull_double (h : Hull X) : ∃ p, Double X p := by
  obtain ⟨n,p,w,_,hw,hp,_⟩ := h
  cases n with
  | zero => simp at hw
  | succ n => exact ⟨_,hp 0⟩

theorem deviation (a : A) :
    routingLoad tail head I.demand r a - X.aggregate a =
      rounded (I := I) r a - X.roundedAggregate a +
      I.rho1 * (((r 0).flow a : ℝ) - X.normalized 0 a) +
      I.rho2 * (((r 1).flow a : ℝ) - X.normalized 1 a) := by
  have h := (k3_window_certificate X (X.pathDecomposition tail head)).load_difference a
  rw [routingLoad, Fin.sum_univ_three, show I.demand 0 = I.e1 + I.rho1 by
    unfold K3Instance.rho1 K3Instance.d1; ring, show I.demand 1 = I.e2 + I.rho2 by
    unfold K3Instance.rho2 K3Instance.d2; ring]
  unfold rounded K3Instance.e3 K3Instance.d3
  linarith

theorem rounded_nonneg (a : A) : 0 ≤ rounded (I := I) r a :=
  add_nonneg (add_nonneg
    (mul_nonneg I.e1_pos.le (by exact_mod_cast (r 0).flow_nonneg a))
    (mul_nonneg I.e2_pos.le (by exact_mod_cast (r 1).flow_nonneg a)))
    (mul_nonneg I.d3_pos.le (by exact_mod_cast (r 2).flow_nonneg a))

theorem limit_bounds (a : A) : limit (I := I) r a ≤ I.e1 ∧
    ((r 0).flow a = 0 → limit (I := I) r a ≤ I.e2) := by
  have hc : I.e2 ≤ I.e1 := by
    have hq : (1 : ℝ) ≤ I.q := by exact_mod_cast I.one_le_q
    simpa [K3Instance.e1] using mul_le_mul_of_nonneg_right hq I.e2_pos.le
  have h (j : Commodity3) (b : ℝ) (hb : 0 ≤ b) : b * ((r j).flow a : ℝ) ≤ b :=
    mul_le_of_le_one_right hb (by exact_mod_cast (r j).flow_le_one a)
  have ht := max_le (h 1 _ I.e2_pos.le) ((h 2 I.e3 I.d3_pos.le).trans I.e3_le_e2)
  exact ⟨max_le (h 0 _ I.e1_pos.le) (ht.trans hc), fun e =>
    max_le (by simpa [e] using I.e2_pos.le) ht⟩

theorem sharing (hc : C4 X r) (a : A) (h₁ : (r 0).flow a = 1) (h₂ : (r 1).flow a = 1) :
    I.e1 + I.e2 ≤ rounded (I := I) r a ∧ I.e2 ≤ X.roundedAggregate a := by
  have h : I.e1 + I.e2 ≤ rounded (I := I) r a := by
    simp only [rounded, h₁, h₂, Int.cast_one, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg I.d3_pos.le (by exact_mod_cast (r 2).flow_nonneg a))
  exact ⟨h,by linarith [(hc a).2,(limit_bounds (I := I) r a).1]⟩

theorem damage (hc : C4 X r) (a : A)
    (hd : I.d1 < routingLoad tail head I.demand r a - X.aggregate a) :
    (r 0).flow a = 1 ∧ (r 1).flow a = 1 ∧
    X.roundedAggregate a + I.e1 - X.upperWindow a < rounded (I := I) r a ∧
    0 < X.upperWindow a := by
  have h := (k3_window_certificate X (X.pathDecomposition tail head)).load_difference a
  have h₁ := I.rho1_nonneg
  have h₂ := I.rho2_nonneg
  have h₃ := (limit_bounds (I := I) r a).1
  have h₄ := (hc a).2
  have hf := mul_nonneg h₁ (X.normalized_nonneg 0 a)
  have hg := mul_nonneg h₂ (X.normalized_nonneg 1 a)
  have he : I.d1 = I.e1 + I.rho1 := by unfold K3Instance.rho1; ring
  have he' : I.d2 = I.e2 + I.rho2 := by unfold K3Instance.rho2; ring
  have hw : I.rho2 * (1-X.normalized 1 a) - I.rho1 * X.normalized 0 a ≤
      X.upperWindow a := le_max_left _ _
  rw [deviation] at hd
  rcases (r 1).flow_eq_zero_or_one a with u|u
  · have hu := mul_le_mul_of_nonneg_left
      (show ((r 0).flow a : ℝ) ≤ 1 by exact_mod_cast (r 0).flow_le_one a) h₁
    rw [u,Int.cast_zero] at hd
    linarith
  rw [u,Int.cast_one] at hd
  rcases (r 0).flow_eq_zero_or_one a with v|v
  · rw [v,Int.cast_zero] at hd
    linarith [(limit_bounds (I := I) r a).2 v, I.d2_le_d1]
  rw [v,Int.cast_one] at hd
  exact ⟨v,u,by linarith,by linarith⟩

/-- For a C4 member the upper test also works with the signed window
of NOTES-K3, even when the clipped window vanishes. -/
theorem upper_exact (hc : C4 X r) (a : A) :
    I.d1 < routingLoad tail head I.demand r a - X.aggregate a ↔
    (r 0).flow a = 1 ∧ (r 1).flow a = 1 ∧
    X.roundedAggregate a + I.e1 -
      (I.rho2 * (1-X.normalized 1 a) - I.rho1 * X.normalized 0 a) <
      rounded (I := I) r a := by
  have e : I.d1 = I.e1 + I.rho1 := by unfold K3Instance.rho1; ring
  constructor
  · intro h
    obtain ⟨u,v,_⟩ := damage X r hc a h
    refine ⟨u,v,?_⟩
    rw [deviation,u,v,Int.cast_one] at h
    linarith
  · rintro ⟨u,v,h⟩
    rw [deviation,u,v,Int.cast_one]
    linarith

/-- The lower test includes the residual contributed by the first path. -/
theorem lower_exact (hc : C4 X r) (a : A) :
    I.d1 < X.aggregate a - routingLoad tail head I.demand r a ↔
      (r 1).flow a = 0 ∧ rounded (I := I) r a - X.roundedAggregate a +
        I.rho1 * ((r 0).flow a : ℝ) < X.lowerWindow a - I.e1 := by
  have e : I.d1 = I.e1 + I.rho1 := by unfold K3Instance.rho1; ring
  have hq := mul_nonneg I.rho1_nonneg
      (show (0:ℝ) ≤ (r 0).flow a by exact_mod_cast (r 0).flow_nonneg a)
  have h := (hc a).1
  have hd := deviation X r a
  have hl := ((k3_window_certificate X (X.pathDecomposition tail head)).lower_bounds a).2.2
  have hc' : I.rho2 * X.normalized 1 a - I.rho1 * (1-X.normalized 0 a) ≤
      X.lowerWindow a := le_max_left _ _
  constructor
  · intro hh
    rcases (r 1).flow_eq_zero_or_one a with u|u
    · rw [u,Int.cast_zero] at hd
      exact ⟨u, by linarith⟩
    · rw [u,Int.cast_one] at hd
      exfalso
      linarith
  · rintro ⟨u,hb⟩
    rw [u,Int.cast_zero] at hd
    unfold K3FractionalFlow.lowerWindow at hb
    rcases max_choice (I.rho2 * X.normalized 1 a - I.rho1 * (1-X.normalized 0 a)) 0 with f|f
    · rw [f] at hb
      linarith
    · rw [f] at hb
      linarith

theorem lower_on_first (hc : C4 X r) (a : A) (hq : (r 0).flow a = 1)
    (hd : I.d1 < X.aggregate a - routingLoad tail head I.demand r a) :
    I.rho1 < I.rho2 := by
  have h := ((lower_exact X r hc a).1 hd).2
  rw [hq,Int.cast_one] at h
  have hl := ((k3_window_certificate X (X.pathDecomposition tail head)).lower_bounds a).2.2
  linarith [(hc a).1]

variable {J : Type*} [Fintype J]

theorem pinch (p : J → Routing tail head I.source I.terminal) (w : J → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hc : ∀ j, C4 X (p j))
    (a : A) (hb : X.roundedAggregate a = ∑ j, w j * rounded (I := I) (p j) a)
    (U W : Finset J)
    (hu : ∀ j ∈ U, (p j 0).flow a = 1 ∧ (p j 1).flow a = 1)
    (hw : ∀ j ∈ W, I.d1 < routingLoad tail head I.demand (p j) a - X.aggregate a) :
    (∑ j ∈ U, w j) ≤ X.roundedAggregate a / (I.e1 + I.e2) ∧
    (∑ j ∈ W, w j) ≤ X.roundedAggregate a / (X.roundedAggregate a + I.e1 - X.upperWindow a) ∧
    X.roundedAggregate a / (X.roundedAggregate a + I.e1 - X.upperWindow a) < 1 := by
  let y := fun j => rounded (I := I) (p j) a
  have hy : ∀ j, 0 ≤ y j := fun j => rounded_nonneg (I := I) (p j) a
  have hq : (1 : ℝ) ≤ I.q := by exact_mod_cast I.one_le_q
  have hc₁ : I.e2 ≤ I.e1 := by
    simpa [K3Instance.e1] using mul_le_mul_of_nonneg_right hq I.e2_pos.le
  have hw' := ((k3_window_certificate X (X.pathDecomposition tail head)).upper_bounds a).2.2
  refine ⟨H10.pinch_bound_p1 w y U _ _ hn hy hb (fun j hj =>
    (sharing X _ (hc j) a (hu j hj).1 (hu j hj).2).1) (add_pos I.e1_pos I.e2_pos),
    H11.pinch_bound_p2 w y W _ _ _ hn hy hb
      (by rw [hb]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hn j) (hy j))
      (hw'.trans_lt (I.rho2_lt_e3.trans_le (I.e3_le_e2.trans hc₁))) ?_⟩
  exact fun j hj => (damage X _ (hc j) a (hw j hj)).2.2.1.le

variable {X} (L : GraphLeaf X)

theorem later (a : A) :
    |rounded (I := I) L.route a - X.roundedAggregate a - L.α a| ≤ I.e1 - I.e3 ∧
    |rounded (I := I) L.route a - X.roundedAggregate a - L.σ a| ≤ I.e1 - I.e2 := by
  have h := L.n_bounds a
  have hq := I.one_le_q
  have hb : -(I.q-1) ≤ I.q * (L.route 0).flow a - L.n a ∧
      I.q * (L.route 0).flow a - L.n a ≤ I.q-1 := by
    rcases (L.route 0).flow_eq_zero_or_one a with e|e
    · have hf := L.full a
      rw [e,mul_zero]
      omega
    · rw [e,mul_one]
      omega
  have hb' : -((I.q:ℝ)-1) ≤ (I.q:ℝ)*(L.route 0).flow a - L.n a ∧
      (I.q:ℝ)*(L.route 0).flow a - L.n a ≤ (I.q:ℝ)-1 := by exact_mod_cast hb
  have he : rounded (I := I) L.route a - X.roundedAggregate a - L.σ a =
      ((I.q:ℝ)*(L.route 0).flow a - L.n a) * I.e2 := by
    unfold rounded GraphLeaf.σ GraphLeaf.n K3Instance.e1 K3Instance.e3
    push_cast
    ring
  have hl : |rounded (I := I) L.route a - X.roundedAggregate a - L.σ a| ≤ I.e1 - I.e2 := by
    rw [he,abs_mul,abs_of_pos I.e2_pos]
    unfold K3Instance.e1
    linarith [mul_le_mul_of_nonneg_right (abs_le.mpr hb') I.e2_pos.le]
  refine ⟨?_,hl⟩
  unfold K3Instance.e3
  rw [abs_le] at hl ⊢
  constructor <;> linarith [L.sigma_eq a,(L.beta_bounds a).1,(L.beta_bounds a).2]

theorem switch (a : A) :
    (L.α a ≤ 0 → rounded (I := I) L.route a - X.roundedAggregate a < I.e1 - X.upperWindow a ∧
      routingLoad tail head I.demand L.route a - X.aggregate a < I.d1) ∧
    (0 ≤ L.α a → X.lowerWindow a - I.e1 < rounded (I := I) L.route a - X.roundedAggregate a ∧
      -I.d1 < routingLoad tail head I.demand L.route a - X.aggregate a) := by
  have h := abs_le.mp (later L a).1
  have W := k3_window_certificate X (X.pathDecomposition tail head)
  have w := W.upper_compensation a
  have l : I.rho2*X.normalized 1 a - I.rho1*(1-X.normalized 0 a) ≤ X.lowerWindow a :=
    le_max_left _ _
  have e : I.d1 = I.e1 + I.rho1 := by unfold K3Instance.rho1; ring
  have hn (i : Commodity3) (b : ℝ) (hb : 0 ≤ b) :
      0 ≤ b * ((L.route i).flow a : ℝ) ∧ b * ((L.route i).flow a : ℝ) ≤ b :=
    ⟨mul_nonneg hb (by exact_mod_cast (L.route i).flow_nonneg a),
      mul_le_of_le_one_right hb (by exact_mod_cast (L.route i).flow_le_one a)⟩
  rw [deviation]
  constructor
  · intro ha
    have hu := H15.stageA_down_upper_safe
      (rounded (I := I) L.route a - X.roundedAggregate a) I.e1 I.e3 (X.upperWindow a)
      (by linarith) (((W.upper_bounds a).2.2).trans_lt I.rho2_lt_e3)
    exact ⟨hu, by linarith [(hn 0 _ I.rho1_nonneg).2,(hn 1 _ I.rho2_nonneg).2]⟩
  · intro ha
    have hd := H15.stageA_up_lower_safe
      (rounded (I := I) L.route a - X.roundedAggregate a) I.e1 I.e3 (X.lowerWindow a)
      (by linarith) (((W.lower_bounds a).2.2).trans_lt I.rho2_lt_e3)
    exact ⟨by linarith, by linarith [(hn 0 _ I.rho1_nonneg).1,(hn 1 _ I.rho2_nonneg).1]⟩

theorem leaf_strict (a : A) :
    |rounded (I := I) L.route a - X.roundedAggregate a| < I.e1 := by
  have hs : -I.e2 < L.σ a ∧ L.σ a < I.e2 :=
    ⟨(L.data a).sigma_lower,(L.data a).sigma_upper⟩
  have hd := abs_le.mp (later L a).2
  rw [abs_lt]
  constructor <;> linarith

theorem leaf_c4 : C4 X L.route := by
  intro a
  have hs : -I.e2 < L.σ a ∧ L.σ a < I.e2 :=
    ⟨(L.data a).sigma_lower,(L.data a).sigma_upper⟩
  have hd := abs_le.mp (later L a).2
  refine ⟨by linarith,?_⟩
  unfold limit
  rcases (L.route 0).flow_eq_zero_or_one a with e|e
  · refine le_trans ?_ (le_max_right _ _)
    rcases (L.route 1).flow_eq_zero_or_one a with g|g
    · refine le_trans ?_ (le_max_right _ _)
      have hx : 0 ≤ X.roundedAggregate a := by
        unfold K3FractionalFlow.roundedAggregate
        exact add_nonneg (add_nonneg (mul_nonneg I.e1_pos.le (X.normalized_nonneg _ _))
          (mul_nonneg I.e2_pos.le (X.normalized_nonneg _ _))) (X.nonneg _ _)
      simp only [rounded,e,g,Int.cast_zero,mul_zero,zero_add]
      linarith
    · refine le_trans ?_ (le_max_left _ _)
      have hh := mul_le_mul_of_nonneg_left
        (show ((L.route 1).flow a : ℝ) ≤ L.g a by
          exact_mod_cast (show (L.route 1).flow a ≤ L.g a by linarith [L.peel₁₂ a]))
        I.e2_pos.le
      simp only [rounded,e,Int.cast_zero,mul_zero,zero_add,g,Int.cast_one,mul_one]
      unfold GraphLeaf.σ at hs
      unfold K3Instance.e3
      rw [g,Int.cast_one] at hh
      linarith
  · refine le_trans ?_ (le_max_left _ _)
    rw [e,Int.cast_one,mul_one]
    linarith

theorem tree_double (h : Tree X) : ∃ p, Double X p := by
  obtain ⟨L,hL⟩ := h
  exact ⟨_,leaf_c4 L,hL⟩

theorem tree_of_coupled (h : L.Coupled) : Tree X :=
  ⟨L,L.finalGood_of_coupled h⟩

end
end Msverify.K3.Historical.Mixtures

namespace Msverify.K3.Historical.GraphCertificates.H07

open Vertex Arc Mixtures

def splitRoute : Routing tail head s terminal :=
  Fin.cases pathA1 (Fin.cases pathB2 (Fin.cases pathB3 (fun i => Fin.elim0 i)))

/-- The successful routing alone has the prescribed rounded barycenter.
Its first commodity has probability one on lane A instead of one half. -/
theorem split_success :
    (∀ z, rounded (I := graphInstance) splitRoute z = flow.roundedAggregate z) ∧
    Double flow splitRoute ∧
    ((splitRoute 0).flow laneA : ℝ) = 1 ∧ flow.normalized 0 laneA = 1/2 := by
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  all_goals try intro z
  all_goals try cases z
  all_goals simp [rounded, limit, show splitRoute 0 = pathA1 from rfl, show splitRoute 1 = pathB2 from rfl,
    show splitRoute 2 = pathB3 from rfl, pathA1, pathB2, pathB3, routingLoad,
    DirectedPath.flow,arcListFlow,K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.aggregate,K3FractionalFlow.normalized,flow,commodity,
    commodityZ,x1Z,x2Z,x3Z,graphInstance,demand,demandZ,
    K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.m,K3Instance.q,
    K3Instance.d1,K3Instance.d2,K3Instance.d3,Fin.sum_univ_three] <;> norm_num

theorem hull : Hull flow := by
  refine ⟨1,fun _ => splitRoute, fun _ => 1, by simp, by simp,fun _ => split_success.2.1,?_⟩
  intro a
  simpa using split_success.1 a

end Msverify.K3.Historical.GraphCertificates.H07

namespace Msverify.K3.Historical.GraphCertificates.H06
open Mixtures Vertex Arc

def direct₁ : DirectedPath tail head s t1 := ⟨[c1],by decide,by decide,rfl,rfl,by simp,by decide⟩
def direct₂ : DirectedPath tail head s t2 := ⟨[c2],by decide,by decide,rfl,rfl,by simp,by decide⟩
def control : Routing tail head s terminal :=
  Fin.cases direct₁ (Fin.cases direct₂ (Fin.cases path3 (fun i => Fin.elim0 i)))

theorem exact_failure : graphInstance.OpenRegime ∧ Function.Injective terminal ∧
    C4 flow route ∧ ¬ FinalGood tail head flow route ∧ Double flow control := by
  refine ⟨?_,by unfold Function.Injective; decide,?_,route_is_not_final_good,?_,?_⟩
  · norm_num [K3Instance.OpenRegime,graphInstance,demand,demandZ,K3Instance.rho2,
      K3Instance.e2,K3Instance.m,K3Instance.d2,K3Instance.d3]
  all_goals intro z
  all_goals cases z <;>
    simp [rounded,limit,show route 0 = path1 from rfl,show route 1 = path2 from rfl,
      show route 2 = path3 from rfl,show control 0 = direct₁ from rfl,
      show control 1 = direct₂ from rfl,show control 2 = path3 from rfl,
      path1,path2,path3,direct₁,direct₂,routingLoad,DirectedPath.flow,arcListFlow,
      K3FractionalFlow.roundedAggregate,K3FractionalFlow.aggregate,
      K3FractionalFlow.normalized,flow,commodity,commodityZ,x1Z,x2Z,x3Z,
      graphInstance,demand,demandZ,K3Instance.e1,K3Instance.e2,K3Instance.e3,
      K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3,
      Fin.sum_univ_three] <;> norm_num

end Msverify.K3.Historical.GraphCertificates.H06

namespace Msverify.K3.Historical.GraphCertificates.H07
open Mixtures Vertex Arc

theorem rounded_eq (r : Routing tail head s terminal) (z : Arc) :
    rounded (I := graphInstance) r z = roundedLoad r z ∧
    limit (I := graphInstance) r z = selectedUpper r z := by
  have h {t} (p : DirectedPath tail head s t) (x : ℝ) :
      x * (p.flow z : ℝ) = if z ∈ p.arcs then x else 0 := by
    by_cases he : z ∈ p.arcs
    · simp [he,(p.flow_eq_one_iff_mem z).mpr he]
    · simp [he,(p.flow_eq_zero_iff_not_mem z).mpr he]
  have hu : graphInstance.e1 = 8 ∧ graphInstance.e2 = 4 ∧ graphInstance.e3 = 4 := by
    norm_num [graphInstance,demand,demandZ,K3Instance.e1,K3Instance.e2,K3Instance.e3,
      K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3]
  constructor
  · rw [rounded,hu.1,hu.2.1,hu.2.2,roundedLoad,routingLoad,Fin.sum_univ_three]
    rfl
  · rw [limit,hu.1,hu.2.1,hu.2.2]
    erw [h (r 0) 8,h (r 1) 4,h (r 2) 4]
    rfl

theorem exact_failure : graphInstance.OpenRegime ∧ Function.Injective terminal ∧
    C4 flow routeA ∧ C4 flow routeB ∧ (∀ z,
      (1/2:ℝ) * rounded (I := graphInstance) routeA z +
      (1/2:ℝ) * rounded (I := graphInstance) routeB z = flow.roundedAggregate z) ∧
    ¬ FinalGood tail head flow routeA ∧ ¬ FinalGood tail head flow routeB ∧ Hull flow := by
  have he : graphInstance.e1 = 8 := by
    norm_num [graphInstance,demand,demandZ,K3Instance.e1,K3Instance.e2,
      K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3]
  have h (r : Routing tail head s terminal) (hr : C4Good r) : C4 flow r := by
    intro z
    rw [he,(rounded_eq r z).1,(rounded_eq r z).2]
    exact hr z
  refine ⟨?_,by unfold Function.Injective; decide,h routeA routeA_is_c4_good,
    h routeB routeB_is_c4_good,?_,routeA_is_damaged,routeB_is_damaged,hull⟩
  · norm_num [K3Instance.OpenRegime,graphInstance,demand,demandZ,K3Instance.rho2,
      K3Instance.e2,K3Instance.m,K3Instance.d2,K3Instance.d3]
  intro z
  rw [(rounded_eq _ _).1,(rounded_eq _ _).1]
  exact rounded_barycenter z

end Msverify.K3.Historical.GraphCertificates.H07
