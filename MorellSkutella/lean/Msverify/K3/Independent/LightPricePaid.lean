/- Add a direct arc carrying the missing reference mass. It always
   permits a strictly feasible paid solution at tied largest weights. -/
import Msverify.K3.Independent.AmplifyLimit
import Msverify.K3.Independent.EightGraph
import Msverify.K3.Core.NearSupply

namespace Msverify.K3.LightPrice

open Finset Amplify

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b c : ℝ}

def two (t : Fin 3 → V) : Fin 2 → V := ![t 0,t 1]

omit [DecidableEq A] in
theorem heavy (hx : FractionalMultiflow u v s t (weights D c) x)
    (hc : 0 < c) (hle : c < D) :
    ∃ N, IntegralMultiflow u v s (two t) (fun _ => 1) N ∧
      ∀ a, |D * (N a : ℝ) - x a| < D := by
  have hD := hc.trans hle
  let z := fun a => D⁻¹ * x a
  let B := intMultiflowBalance s (two t) (fun _ => 1)
  have law (w) : div u v z w = (B w : ℝ) + realEndpointBalance s (t 2) (c/D) w := by
    rw [div_const_mul,hx.2]
    simp only [multiflowBalance,Fin.sum_univ_three,weights,B,intMultiflowBalance,two,
      Fin.sum_univ_two,realEndpointBalance,endpointBalance]
    simp
    split_ifs <;> field_simp <;> ring
  have cut (S : Finset V) : ((∑ w ∈ S, B w : ℤ) : ℝ) < ∑ w ∈ S, div u v z w + 1 := by
    simp_rw [law]
    rw [sum_add_distrib,sum_realEndpointBalance,Int.cast_sum]
    have a : 0 < c/D := by positivity
    have d := (div_lt_one hD).mpr hle
    split_ifs <;> linarith
  obtain ⟨N,hN,bal⟩ := Caps.near z B (intMultiflowBalance_sum ..) cut
  refine ⟨N,⟨fun a => (Int.floor_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hD.le)
    (hx.1 a))).trans (hN a).1,bal⟩,fun a => ?_⟩
  have hl : (⌊z a⌋ : ℝ) ≤ N a := by exact_mod_cast (hN a).1
  have hu : (N a : ℝ) ≤ ⌈z a⌉ := by exact_mod_cast (hN a).2
  have ha : |(N a : ℝ) - z a| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Int.lt_floor_add_one (z a),Int.ceil_lt_add_one (z a)]
  have r := mul_lt_mul_of_pos_left ha hD
  rw [← abs_of_pos hD,← abs_mul] at r
  rw [mul_sub,show D * z a = x a by unfold z; field_simp,mul_one,abs_of_pos hD] at r
  exact r

abbrev Extra (A : Type) := A ⊕ Unit
def tail (u : A → V) (s : V) : Extra A → V := Sum.elim u (fun _ => s)
def head (v : A → V) (t : Fin 3 → V) : Extra A → V := Sum.elim v (fun _ => t 2)
abbrev link : Extra A := .inr ()
noncomputable def ref (x : A → ℝ) (r : ℝ) : Extra A → ℝ := Sum.elim x (fun _ => r)

omit [DecidableEq A] [Fintype V] in
theorem augmented_div {M : Type} [AddCommGroup M] (y : Extra A → M) (w : V) :
    div (tail u s) (head v t) y w = div u v (fun e => y (.inl e)) w +
      ((if w = s then y link else 0) - (if w = t 2 then y link else 0)) := by
  simp [div,sum_filter,Fintype.sum_sum_type,tail,head,link,@eq_comm V s w,@eq_comm V (t 2) w]
  simp only [sub_eq_add_neg,neg_add]
  ac_rfl

omit [DecidableEq A] in
theorem ranked (hx : FractionalMultiflow u v s t (weights D c) x)
    (dag : IsRankedDAG u v) (ne : t 2 ≠ s) (hc : 0 < c) (hD : 0 < D) :
    IsRankedDAG (tail u s) (head v t) := by
  obtain ⟨r,h⟩ := dag
  refine ⟨r,?_⟩
  rintro (a|⟨⟩)
  · exact h a
  change r s < r (t 2)
  by_contra! bad

  let W : Finset V := univ.filter fun w => r w < r s ∨ w = t 2
  have hout : 0 ≤ ∑ a ∈ outCut u v W, x a := sum_nonneg fun a _ => hx.1 a
  have hin : inCut u v W = ∅ := by
    ext a
    have := h a
    simp [inCut,W]
    by_cases he : v a = t 2 <;> simp [he] at * <;> omega
  have e := crossing_identity u v x W
  rw [hin,sum_empty,sub_zero] at e
  simp_rw [hx.2,multiflowBalance,Fin.sum_univ_three] at e
  simp only [sum_add_distrib,sum_realEndpointBalance] at e
  have ht : t 2 ∈ W := mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩
  have ns : s ∉ W := by simp [W,ne.symm]
  simp [ns,ht,weights] at e
  split_ifs at e <;> linarith

omit [Fintype V] [DecidableEq A] in
theorem equation (hx : FractionalMultiflow u v s t (weights D c) x) (h : c ≤ b) :
    FractionalMultiflow (tail u s) (head v t) s t (weights D b) (ref x (b-c)) := by
  constructor
  · rintro (a|⟨⟩)
    · exact hx.1 a
    exact sub_nonneg.mpr h
  intro w
  rw [augmented_div]
  change div u v x w + _ = _
  rw [hx.2]
  simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,weights,link,ref]
  split_ifs <;> ring

theorem paid (hx : FractionalMultiflow u v s t (weights D c) x)
    (dag : IsRankedDAG u v) (sep : ∀ i, t i ≠ s)
    (hc : 0 < c) (cl : c < D) (b : ℝ) :
    ∃ R : Routing (tail u s) (head v t) s t,
      (∀ a, |routingLoad (tail u s) (head v t) (weights D b) R a - ref x (b-c) a| < D) ∧
      routingLoad (tail u s) (head v t) (weights D b) R link = b := by
  obtain ⟨N,hN,err⟩ := heavy hx hc cl
  have ns : ∀ i, two t i ≠ s := by
    intro i; fin_cases i
    · exact sep 0
    exact sep 1
  obtain ⟨p,hp⟩ := Eight.units dag ns hN
  let f (i : Fin 3) : Extra A → ℤ :=
    Sum.elim (![(p 0).flow,(p 1).flow,fun _ => 0] i) (fun _ => if i = 2 then 1 else 0)
  have ok (i) : ∃ r : DirectedPath (tail u s) (head v t) s (t i),
      ∀ e, f i e = r.flow e := by
    apply exists_directedPath_eq_integerUnitFlow _ _ (sep i)
      (ranked hx dag (sep 2) hc (hc.trans cl))
    · rintro (e|⟨⟩)
      · fin_cases i
        · exact (p 0).flow_nonneg e
        · exact (p 1).flow_nonneg e
        exact le_rfl
      simp [f]; split <;> decide
    intro w
    rw [augmented_div]
    fin_cases i
    · change div u v (p 0).flow w + _ = _
      rw [DirectedPath.div_flow]; simp +decide [f,two,link]
    · change div u v (p 1).flow w + _ = _
      rw [DirectedPath.div_flow]; simp +decide [f,two,link]
    simp +decide [f,link,div,endpointBalance]
  choose r hr using ok
  have atLink : routingLoad (tail u s) (head v t) (weights D b) r link = b := by
    simp +decide [routingLoad,← hr,f,link,weights]
  refine ⟨r,?_,atLink⟩
  rintro (a|⟨⟩)
  · have e := err a
    rw [hp,Fin.sum_univ_two] at e
    simpa +decide [routingLoad,Fin.sum_univ_three,← hr,f,weights,ref,mul_add] using e
  rw [atLink]
  change |b - (b-c)| < D
  simpa [abs_of_pos hc] using cl

end Msverify.K3.LightPrice
