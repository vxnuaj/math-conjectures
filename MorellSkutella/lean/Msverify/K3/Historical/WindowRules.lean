/- H16–H23, H27, H29. The raw upper floor can be negative. -/
import Msverify.K3.Historical.WindowCutCertificates
import Msverify.K3.Historical.GraphCertificates
import Msverify.K3.Live.JointSelection
import Msverify.K3.Core.UniversalExtraction

namespace Msverify.K3.Historical.Rules

noncomputable section
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
variable {tail head : A → V} {I : K3Instance tail head}
variable (X : K3FractionalFlow tail head I) (n : A → ℤ)
variable (Q : DirectedPath tail head I.source (I.terminal 0))
variable (R : DirectedPath tail head I.source (I.terminal 1))
variable (P : DirectedPath tail head I.source (I.terminal 2))

def upper (a : A) : ℤ := ⌊(X.discountedLoad P a + I.c - X.upperWindow a) / I.c⌋

def Carrier : Prop :=
  (∀ a, 0 ≤ n a) ∧ ∀ v, div tail head n v = lowerSupply tail head I v

def Sstar : Prop := Carrier (I := I) n ∧
  ∀ a, X.discountedLower P a ≤ n a ∧ n a ≤ upper X P a

def Base : Prop := Carrier (I := I) n ∧ (∀ a, Q.flow a + R.flow a ≤ n a) ∧
  ∀ a, X.discountedLower P a ≤ n a

def Safe : Prop := ∀ a, |threePathLoad I Q R P a - X.aggregate a| ≤ I.d1

def Plain : Prop := Base X n Q R P ∧
  (∀ a, upper X P a < n a → Q.flow a + R.flow a ≤ 1) ∧ Safe X Q R P

def Restricted : Prop := Plain X n Q R P ∧ ∀ a, upper X P a < n a → n a ≤ 1

def Singleton : Prop := Restricted X n Q R P ∧
  ∀ a, upper X P a < n a → Q.flow a + R.flow a + P.flow a ≤ 1

def HasPlain : Prop := ∃ n Q R P, Plain X n Q R P
def HasRestricted : Prop := ∃ n Q R P, Restricted X n Q R P
def HasSingleton : Prop := ∃ n Q R P, Singleton X n Q R P

theorem lower_iff (a : A) : X.discountedLower P a ≤ n a ↔ 0 ≤ n a ∧
    X.roundedAggregate a + X.lowerWindow a - I.c ≤
      I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) := by
  have h : 0 < I.c := I.e2_pos
  rw [K3FractionalFlow.discountedLower, K3FractionalFlow.discountedLoad,
    Int.ceil_le, div_le_iff₀ h, max_le_iff, mul_nonneg_iff_of_pos_right h, Int.cast_nonneg_iff]
  exact and_congr_right fun _ => by constructor <;> intro <;> linarith

theorem upper_iff (a : A) : n a ≤ upper X P a ↔
    I.c * (n a : ℝ) + I.e3 * (P.flow a : ℝ) - X.roundedAggregate a ≤
      I.c - X.upperWindow a := by
  rw [upper, K3FractionalFlow.discountedLoad, Int.le_floor,
    le_div_iff₀ (show 0 < I.c from I.e2_pos)]
  constructor <;> intro <;> linarith

/-- The forced row of the historical MILP is redundant for actual paths. -/
theorem forced (h : Base X n Q R P) (a : A) :
    n a - R.flow a - Q.flow a ≤ I.q - 1 ∧ n a ≤ I.q + 1 := by
  have hu := unitsOfN_slot_cap (I := I) n h.1.1 h.1.2 Q R h.2.1 a
  have hf := unitsOfN_forced_first (I := I) n h.1.1 h.1.2 Q R h.2.1 a
  have hq := Q.flow_nonneg a
  have hr := R.flow_le_one a
  omega

/-- Hard lower, domination and singleton overflow suffice, even without the cap. -/
theorem safe_of_single (h : Base X n Q R P)
    (he : ∀ a, upper X P a < n a → Q.flow a + R.flow a + P.flow a ≤ 1) :
    Safe X Q R P := by
  have hd := X.pathDecomposition tail head
  apply raw_sufficiency X Q R P
  · exact lowerSide_theorem X hd n h.1.1 h.1.2 Q R P h.2.1
      (fun a => ((lower_iff X n P a).mp (h.2.2 a)).2)
  intro a
  rcases le_or_gt (n a) (upper X P a) with hu|hu
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := upperWindow_consistency X hd n Q R P h.2.1 a
      ((upper_iff X n P a).mp hu)
    exact ⟨fun e f _ => h₁ e f, fun e _ g => h₂ e g, fun _ f g => h₃ f g, h₄⟩
  have hm := he a hu
  exact ⟨by intros; omega,by intros; omega,by intros; omega,by intros; omega⟩

theorem sstar_every (h : Sstar X n P) (hp : ∀ a, Q.flow a + R.flow a ≤ n a) :
    Safe X Q R P :=
  safe_of_single X n Q R P ⟨h.1,hp,fun a => (h.2 a).1⟩
    (fun a ha => False.elim ((not_lt.mpr (h.2 a).2) ha))

theorem sstar_plain (h : Sstar X n P) : HasSingleton X := by
  obtain ⟨l,R',hl,hs⟩ := Caps.ordinary_units (I := I) n h.1.1 h.1.2
  cases l with
  | nil => simp at hl; linarith [I.one_le_q]
  | cons Q' l =>
    have hp (a : A) : Q'.flow a + R'.flow a ≤ n a := by
      rw [hs,pathListFlow_cons]
      linarith [pathListFlow_nonneg tail head l a]
    have hu (a : A) : ¬upper X P a < n a := not_lt.mpr (h.2 a).2
    exact ⟨n,Q',R',P,⟨⟨⟨h.1,hp,fun a => (h.2 a).1⟩,
      fun a e => (hu a e).elim, sstar_every X n Q' R' P h hp⟩,
      fun a e => (hu a e).elim⟩, fun a e => (hu a e).elim⟩

theorem plain_iff :
    Plain X n Q R P ↔ (Carrier (I := I) n ∧ (∀ a, JS.Rows X n Q R P a) ∧
      ∀ a, upper X P a < n a → Q.flow a + R.flow a ≤ 1) := by
  constructor
  · rintro ⟨h,havoid,hs⟩
    refine ⟨h.1,?_,havoid⟩
    intro a
    have hu := (abs_le.mp (hs a)).2
    unfold threePathLoad at hu
    have hq := Q.flow_nonneg a
    have hr := R.flow_nonneg a
    have hp := P.flow_nonneg a
    have ht := I.d3_pos
    have hd := I.d2_le_d1
    have hm := I.d3_le_d2
    refine ⟨((lower_iff X n P a).mp (h.2.2 a)).2,h.2.1 a,?_,?_,?_,?_⟩ <;>
      intro hlt <;> by_contra hgt
    · have eq : Q.flow a = 1 := by have := Q.flow_le_one a; have := R.flow_le_one a; omega
      have er : R.flow a = 1 := by have := Q.flow_le_one a; have := R.flow_le_one a; omega
      rw [eq,er,Int.cast_one] at hu
      nlinarith [(show 0 ≤ (P.flow a : ℝ) by exact_mod_cast hp)]
    · have eq : Q.flow a = 1 := by have := Q.flow_le_one a; have := P.flow_le_one a; omega
      have ep : P.flow a = 1 := by have := Q.flow_le_one a; have := P.flow_le_one a; omega
      rw [eq,ep,Int.cast_one] at hu
      nlinarith [mul_nonneg I.d2_pos.le (show 0 ≤ (R.flow a : ℝ) by exact_mod_cast hr)]
    · have er : R.flow a = 1 := by have := R.flow_le_one a; have := P.flow_le_one a; omega
      have ep : P.flow a = 1 := by have := R.flow_le_one a; have := P.flow_le_one a; omega
      rw [er,ep,Int.cast_one] at hu
      nlinarith [mul_nonneg I.d1_pos.le (show 0 ≤ (Q.flow a : ℝ) by exact_mod_cast hq)]
    · have := Q.flow_le_one a
      have := R.flow_le_one a
      have := P.flow_le_one a
      rw [show Q.flow a = 1 by omega,show R.flow a = 1 by omega,
        show P.flow a = 1 by omega,Int.cast_one] at hu
      linarith
  · rintro ⟨hc,hr,ha⟩
    have hd := fun a => (hr a).2.1
    have hl := fun a => (hr a).1
    refine ⟨⟨hc,hd,fun a => (lower_iff X n P a).mpr ⟨hc.1 a,hl a⟩⟩,ha,?_⟩
    apply raw_sufficiency X Q R P
      (lowerSide_theorem X (X.pathDecomposition tail head) n hc.1 hc.2 Q R P hd hl)
    intro a
    obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := hr a
    exact ⟨fun i j _ => le_of_not_gt fun e => by have := h₁ e; omega,
      fun i _ k => le_of_not_gt fun e => by have := h₂ e; omega,
      fun _ j k => le_of_not_gt fun e => by have := h₃ e; omega,
      fun i j k => le_of_not_gt fun e => by have := h₄ e; omega⟩

theorem plain_js (h : HasPlain X) : JS.At X := by
  obtain ⟨n,Q,R,P,h⟩ := h
  obtain ⟨hc,hr,_⟩ := (plain_iff X n Q R P).mp h
  exact ⟨n,hc.1,hc.2,Q,R,P,hr⟩

end
end Msverify.K3.Historical.Rules

namespace Msverify.K3.Historical.WindowCutCertificates.H18H21

open Vertex Arc Rules

theorem restricted_fails : ¬ HasRestricted flow ∧ ¬ HasSingleton flow := by
  have hr : ¬ HasRestricted flow := by
    rintro ⟨n,Q,R,P,h,hcap⟩
    apply no_capped_carrier_feasible P
    refine ⟨n,h.1.2.2,?_,h.1.1.2⟩
    intro a
    rcases le_or_gt (n a) (upper flow P a) with e|e
    · exact e.trans ((le_max_left _ 0).trans (le_max_left _ 1))
    · exact (hcap a e).trans (le_max_right _ _)
  exact ⟨hr,fun ⟨n,Q,R,P,h,_⟩ => hr ⟨n,Q,R,P,h⟩⟩

def first : DirectedPath tail head v0 v5 :=
  ⟨[a2,a7],by decide,by decide,rfl,rfl,by simp [tail,head],by decide⟩

def second : DirectedPath tail head v0 v2 :=
  ⟨[a0],by decide,by decide,rfl,rfl,by simp,by decide⟩

def third : ThirdPath :=
  ⟨[a1],by decide,by decide,rfl,rfl,by simp,by decide⟩

def carrier : Arc → ℤ
  | a0 | a7 => 7
  | a2 => 1
  | a4 | a6 => 6
  | _ => 0

theorem carrier_correct : Carrier (I := graphInstance) carrier := by
  refine ⟨by decide,?_⟩
  have h : graphInstance.q = 7 := by
    norm_num [graphInstance,demand,demandZ,K3Instance.q,K3Instance.e2,
      K3Instance.m,K3Instance.d1,K3Instance.d2,K3Instance.d3]
  unfold lowerSupply
  rw [h]
  decide

theorem plain_success : HasPlain flow := by
  refine ⟨carrier, first,second,third,⟨carrier_correct,by decide,?_⟩,?_,?_⟩
  · intro z
    cases z <;> simp [carrier, K3FractionalFlow.discountedLower,
      K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
      K3FractionalFlow.roundedAggregate,K3FractionalFlow.normalized,flow,
      commodity,commodityZ,x1Z,x2Z,x3Z,graphInstance,demand,demandZ,
      K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.m,K3Instance.q,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.rho1,K3Instance.rho2,
      K3Instance.c,third,DirectedPath.flow,arcListFlow] <;> norm_num
  · exact fun a _ => (show ∀ z, first.flow z + second.flow z ≤ 1 by decide) a
  · intro z
    cases z <;> simp [threePathLoad,first,second,third,K3FractionalFlow.aggregate,flow,
      commodity,commodityZ,x1Z,x2Z,x3Z,graphInstance,demand,demandZ,
      K3Instance.d1,K3Instance.d2,K3Instance.d3,DirectedPath.flow,arcListFlow,
      Fin.sum_univ_three] <;> norm_num

theorem cut_floors (P : ThirdPath) :
    upper flow P a2 = 1 ∧ upper flow P a6 = 4 := by
  have h := exact_cut_window_values P
  change max (upper flow P a2) 0 = 1 ∧ max (upper flow P a6) 0 = 4 ∧ _ at h
  omega

end Msverify.K3.Historical.WindowCutCertificates.H18H21

namespace Msverify.K3.Historical.GraphCertificates.H16
open Vertex Arc Rules

def third : DirectedPath tail head s t3 :=
  ⟨[c], by decide, by decide, rfl,rfl,by simp,by decide⟩

theorem clipping_warning : upper flow third c = -1 ∧ flow.discountedUpper third c = 0 := by
  change upper flow third c = -1 ∧ max (upper flow third c) 0 = 0
  unfold upper K3FractionalFlow.discountedLoad
  rw [exact_exclusive_windows.1, exact_exclusive_windows.2.2.1]
  norm_num [graphInstance, demand,demandZ,K3Instance.c,K3Instance.e2,K3Instance.e3,
    K3Instance.m,K3Instance.d2,K3Instance.d3,third,DirectedPath.flow,arcListFlow]

def first : DirectedPath tail head s t1 :=
  ⟨[a], by decide, by decide, rfl,rfl,by simp,by decide⟩

def second : DirectedPath tail head s t2 :=
  ⟨[b], by decide, by decide, rfl,rfl,by simp,by decide⟩

def carrier : Arc → ℤ
  | a => 2
  | b => 1
  | _ => 0

theorem singleton_success : HasSingleton flow := by
  have hb : Base flow carrier first second third := by
    refine ⟨⟨by decide,?_⟩,by decide,?_⟩
    · have h : graphInstance.q = 2 := by
        norm_num [graphInstance,demand,demandZ,K3Instance.q,K3Instance.e2,
          K3Instance.m,K3Instance.d1,K3Instance.d2,K3Instance.d3]
      unfold lowerSupply
      rw [h]
      decide
    · intro z
      cases z <;> simp [carrier, K3FractionalFlow.discountedLower,
        K3FractionalFlow.discountedLoad,K3FractionalFlow.lowerWindow,
        K3FractionalFlow.roundedAggregate,K3FractionalFlow.normalized,flow,
        commodity,commodityZ,x1Z,x2Z,x3Z,graphInstance,demand,demandZ,
        K3Instance.e1,K3Instance.e2,K3Instance.e3,K3Instance.m,K3Instance.q,
        K3Instance.d1,K3Instance.d2,K3Instance.d3,K3Instance.rho1,K3Instance.rho2,
        K3Instance.c,third,DirectedPath.flow,arcListFlow] <;> norm_num
  have he : ∀ z, first.flow z + second.flow z + third.flow z ≤ 1 := by decide
  refine ⟨carrier,first,second,third,⟨⟨hb,fun z _ => ?_,
    safe_of_single _ _ _ _ _ hb (fun z _ => he z)⟩,?_⟩,fun z _ => he z⟩
  · exact (show ∀ w, first.flow w + second.flow w ≤ 1 by decide) z
  · intro z
    cases z
    · norm_num [upper,carrier,K3FractionalFlow.discountedLoad,
        K3FractionalFlow.roundedAggregate,K3FractionalFlow.upperWindow,
        K3FractionalFlow.normalized,flow,commodity,commodityZ,x1Z,x2Z,x3Z,
        graphInstance,demand,demandZ,K3Instance.e1,K3Instance.e2,K3Instance.e3,
        K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,K3Instance.d3,
        K3Instance.rho1,K3Instance.rho2,K3Instance.c,third,DirectedPath.flow,
        arcListFlow]
      simp
      norm_num
    all_goals exact fun _ => by decide

end Msverify.K3.Historical.GraphCertificates.H16

namespace Msverify.K3.Historical.GraphCertificates.H16
open Vertex Arc Rules

theorem exact_failure :
    graphInstance.OpenRegime ∧ Function.Injective graphInstance.terminal ∧
    (¬ ∃ n P, Sstar flow n P) ∧ HasSingleton flow := by
  refine ⟨?_,?_,?_,singleton_success⟩
  · norm_num [graphInstance,demand,demandZ,K3Instance.OpenRegime,K3Instance.rho2,
      K3Instance.e2,K3Instance.m,K3Instance.d2,K3Instance.d3]
  · unfold Function.Injective
    decide
  · rintro ⟨n,P,h⟩
    have hu (z₀ : Arc) (ha : P.flow z₀ = 1)
        (he : flow.roundedAggregate z₀ = 3/2) (hw : flow.upperWindow z₀ = 2) : False := by
      have hk := (upper_iff flow n P z₀).mp (h.2 z₀).2
      rw [ha,Int.cast_one,he,hw] at hk
      have hc : graphInstance.c = 3 := by
        norm_num [graphInstance,demand,demandZ,K3Instance.c,K3Instance.e2,K3Instance.m,
          K3Instance.d2,K3Instance.d3]
      rw [hc,show graphInstance.e3 = 3 by norm_num [graphInstance,demand,demandZ,
        K3Instance.e3,K3Instance.d3]] at hk
      linarith [show (0:ℝ) ≤ n z₀ by exact_mod_cast h.1.1 z₀]
    obtain ⟨u,v,w,z⟩ := exact_exclusive_windows
    exact (third_path_uses_c_or_d P).elim (fun t => hu c t u w) (fun t => hu d t v z)

end Msverify.K3.Historical.GraphCertificates.H16

namespace Msverify.K3.Historical.WindowCutCertificates.H18H21
open Vertex Arc Rules

theorem intervals (P : ThirdPath) :
    ∀ a, flow.discountedLower P a ≤ upper flow P a := by
  intro a
  have h : P.flow a = 0 ∨ (P.flow a = 1 ∧ rank (head a) ≤ rank v3) := by
    rcases P.flow_eq_zero_or_one a with h|h
    · exact Or.inl h
    exact Or.inr ⟨h,le_of_not_gt (fun e => by
      have he := path_flow_eq_zero_of_terminal_rank_lt_head P a e
      omega)⟩
  cases a <;> rcases h with h|⟨h,k⟩
  all_goals try exact (absurd k (by decide))
  all_goals norm_num [upper,K3FractionalFlow.discountedLower,
    K3FractionalFlow.discountedLoad,K3FractionalFlow.roundedAggregate,
    K3FractionalFlow.normalized,K3FractionalFlow.upperWindow,
    K3FractionalFlow.lowerWindow,flow,commodity,commodityZ,x1Z,x2Z,x3Z,
    graphInstance,demand,demandZ,K3Instance.e1,K3Instance.e2,K3Instance.e3,
    K3Instance.c,K3Instance.m,K3Instance.q,K3Instance.d1,K3Instance.d2,
    K3Instance.d3,K3Instance.rho1,K3Instance.rho2,h]

theorem exact_failure :
    graphInstance.OpenRegime ∧ Function.Injective graphInstance.terminal ∧
    (∀ P : ThirdPath, (∀ a, flow.discountedLower P a ≤ upper flow P a) ∧
      ((repairableExits P).card : ℤ) < witnessDeficit P) ∧
    ¬ HasRestricted flow ∧ ¬ HasSingleton flow ∧ HasPlain flow := by
  refine ⟨?_,?_,fun P => ⟨intervals P,(alpha_prime_a_full_refutation P).2.2.2⟩,
    restricted_fails.1,restricted_fails.2,plain_success⟩
  · norm_num [graphInstance,demand,demandZ,K3Instance.OpenRegime,K3Instance.rho2,
      K3Instance.e2,K3Instance.m,K3Instance.d2,K3Instance.d3]
  · unfold Function.Injective
    decide

end Msverify.K3.Historical.WindowCutCertificates.H18H21
