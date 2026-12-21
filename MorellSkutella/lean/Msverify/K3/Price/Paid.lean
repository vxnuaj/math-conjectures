/- Paid witness on one direct terminal arc, allowing transit.
See Paid.md. -/
import Msverify.K3.Live.Omit
import Msverify.K2.Cost

namespace Msverify.K3.Price

open Finset

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {d : Fin 3 → ℝ}
  {e : A} {i : Fin 3} {D : ℝ}

namespace Paid

private theorem two {T : Fin 2 → V} {r : Fin 2 → ℝ}
    (dag : IsRankedDAG u v) (inj : Function.Injective T) (nt : ∀ j, T j ≠ s)
    (hd : ∀ j, 0 < r j) (hx : FractionalMultiflow u v s T r x) (e : A) :
    ∃ p : Routing u v s T, (∀ a, x a = 0 → routingLoad u v r p a = 0) ∧
      (∀ a, |routingLoad u v r p a - x a| < C1.largest r) ∧
      routingLoad u v r p e ≤ x e := by
  obtain ⟨w,hm,hr⟩ := CostQuestion.mixture_two _ _ u v s T r x
    ((C1.ranked_iff_acyclic ..).mp dag) inj nt hd ((C1.equationOne_iff inj nt).mpr hx)
  obtain ⟨p,hp,hc⟩ := TwoCost.select (ok := fun p => 0 < w.weight p)
    w hm (fun _ h => h) (fun a => if a = e then 1 else 0)
  refine ⟨p,?_,hr p hp,by simpa [EstablishedBounds.cost] using hc⟩
  intro a ha
  have nn (q : Routing u v s T) := routingLoad_nonneg u v (fun j => (hd j).le) q a
  apply le_antisymm _ (nn p)
  by_contra! bad
  have ht : 0 < x a := by
    rw [← hm a]
    exact sum_pos' (fun q _ => mul_nonneg (w.nonneg q) (nn q))
      ⟨p,mem_univ _,mul_pos hp bad⟩
  exact ht.ne' ha

/- The reduced input includes r omitted at the priced terminal.
Whenever r is positive, the priced arc has been entirely erased. -/
private theorem residual {r : ℝ} (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (upper : ∀ j, d j ≤ D)
    (hr : 0 ≤ r) (small : r < D) (zero : 0 < r → x e = 0)
    (hx : ∀ a, 0 ≤ x a)
    (bal : ∀ z, div u v x z = realEndpointBalance s (t 0) (d 0) z +
      realEndpointBalance s (t 1) (d 1) z + realEndpointBalance s (t 2) r z) :
    ∃ P : DirectedPath u v s (t 0), ∃ Q : DirectedPath u v s (t 1),
      let y := fun a => d 0 * (P.flow a : ℝ) + d 1 * (Q.flow a : ℝ)
      (∀ a, x a = 0 → y a = 0) ∧ (∀ a, |y a - x a| < D) ∧ y e ≤ x e := by
  rcases hr.eq_or_lt with h|h
  · subst r
    let T : Fin 2 → V := ![t 0,t 1]
    let R : Fin 2 → ℝ := ![d 0,d 1]
    have ti : Function.Injective T := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp +decide [T,inj.eq_iff]
    have tn : ∀ j, T j ≠ s := by intro j; fin_cases j <;> simp [T,nt]
    have rp : ∀ j, 0 < R j := by intro j; fin_cases j <;> simp [R,hd]
    have rd : C1.largest R ≤ D := by
      apply sup'_le
      intro j _
      fin_cases j <;> simp [R,upper]
    have good : FractionalMultiflow u v s T R x := by
      refine ⟨hx,fun z => ?_⟩
      rw [bal]
      simp [multiflowBalance,Fin.sum_univ_two,T,R,realEndpointBalance]
      split_ifs <;> ring
    obtain ⟨p,hz,herr,hpay⟩ := two dag ti tn rp good e
    refine ⟨p 0,p 1,?_⟩
    simp only [routingLoad,Fin.sum_univ_two] at hz herr hpay
    exact ⟨hz,fun a => (herr a).trans_le rd,hpay⟩
  · have sum : ∑ _ : Unit, r = r := by simp
    obtain ⟨P,Q,hP,hQ,fit⟩ := Omit.omit_family
      (t := fun _ : Unit => t 2) (d := fun _ => r) dag (nt 0) (nt 1)
      (hd 0) (hd 1) (upper 0) (upper 1) (fun _ => hr)
      (sum.le.trans small.le) hx (by simpa [multiflowBalance] using bal)
    have hz (a) (ha : x a = 0) : d 0 * (P.flow a : ℝ) + d 1 * (Q.flow a : ℝ) = 0 := by
      have p0 := (P.flow_eq_zero_or_one a).resolve_right (fun h' => (hP a h').ne' ha)
      have q0 := (Q.flow_eq_zero_or_one a).resolve_right (fun h' => (hQ a h').ne' ha)
      simp [p0,q0]
    refine ⟨P,Q,hz,fun a => ?_,(hz e (zero h)).le.trans (hx e)⟩
    have H := fit a
    dsimp only at H
    rw [abs_lt]
    constructor <;> linarith [H.1,H.2.2 (sum.trans_lt small)]

private theorem at_last (dag : IsRankedDAG u v) (inj : Function.Injective t)
    (nt : ∀ j, t j ≠ s) (hd : ∀ j, 0 < d j) (upper : ∀ j, d j ≤ D)
    (hx : FractionalMultiflow u v s t d x)
    (src : u e = s) (sink : v e = t 2) (payer : 0 < x e) :
    ∃ p : Routing u v s t, (∀ a, x a = 0 → routingLoad u v d p a = 0) ∧
      (∀ a, |routingLoad u v d p a - x a| < D) ∧
      routingLoad u v d p e ≤ max (d 2) (x e) := by
  let E : DirectedPath u v s (t 2) :=
    ⟨[e],by simp,by simp,src,sink,by simp,by simp [sink,(nt 2).symm]⟩
  have use : E.flow e = 1 := (E.flow_eq_one_iff_mem e).mpr (by simp [E])
  have miss (a) (ha : a ≠ e) : E.flow a = 0 :=
    (E.flow_eq_zero_iff_not_mem a).mpr (by simp [E,ha])
  let q := min (d 2) (x e)
  let X (a : A) := x a - q * E.flow a
  have xe : X e = x e - q := by simp [X,use]
  have other (a) (ha : a ≠ e) : X a = x a := by simp [X,miss a ha]
  have nn (a) : 0 ≤ X a := by
    by_cases ha : a = e
    · rw [ha,xe]
      exact sub_nonneg.mpr (min_le_right _ _)
    rw [other a ha]
    exact hx.1 a
  have bal (z) : div u v X z = realEndpointBalance s (t 0) (d 0) z +
      realEndpointBalance s (t 1) (d 1) z + realEndpointBalance s (t 2) (d 2-q) z := by
    have eq : div u v X z = div u v x z - div u v (fun a => q * E.flow a) z := by
      simp only [div,X,sum_sub_distrib]
      ring
    rw [eq,hx.2,E.real_div_smul,multiflowBalance,Fin.sum_univ_three]
    simp only [realEndpointBalance]
    split_ifs <;> ring
  have small : d 2 - q < D := by unfold q; linarith [upper 2,lt_min (hd 2) payer]
  have erase (h : 0 < d 2 - q) : X e = 0 := by
    rw [xe]
    have hl : x e ≤ d 2 := by
      by_contra! hn
      rw [show q = d 2 from min_eq_left hn.le] at h
      linarith
    rw [show q = x e from min_eq_right hl,sub_self]
  obtain ⟨P,Q,hz,fit,pay⟩ := residual (d := d) dag inj nt hd upper
    (sub_nonneg.mpr (min_le_left (d 2) (x e))) small erase nn bal
  dsimp only at hz fit pay
  let p : Routing u v s t := Fin.cases P (Fin.cases Q (Fin.cases E (fun i => Fin.elim0 i)))
  have load (a) : routingLoad u v d p a =
      d 0 * (P.flow a : ℝ) + d 1 * (Q.flow a : ℝ) + d 2 * (E.flow a : ℝ) := by
    rw [routingLoad,Fin.sum_univ_three]
    rfl
  refine ⟨p,?_,?_,?_⟩
  · intro a ha
    have ne : a ≠ e := by rintro rfl; exact payer.ne' ha
    rw [load,hz a ((other a ne).trans ha),miss a ne]
    simp
  · intro a
    rw [load]
    by_cases ha : a = e
    · subst a
      rw [use,Int.cast_one,mul_one]
      rcases le_total (d 2) (x e) with h|h
      · have H := fit e
        rw [xe,show q = d 2 from min_eq_left h] at H
        rw [show ∀ y : ℝ, y + d 2 - x e = y - (x e - d 2) by intro y; ring]
        exact H
      · have eq : X e = 0 := by rw [xe,show q = x e from min_eq_right h,sub_self]
        rw [hz e eq,zero_add,abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [upper 2]
    rw [miss a ha,Int.cast_zero,mul_zero,add_zero,← other a ha]
    exact fit a
  · rw [load,use,Int.cast_one,mul_one]
    rw [xe] at pay
    rcases le_total (d 2) (x e) with h|h
    · rw [max_eq_right h]
      rw [show q = d 2 from min_eq_left h] at pay
      linarith
    · rw [max_eq_left h]
      rw [show q = x e from min_eq_right h] at pay
      linarith

end Paid

theorem paid (dag : IsRankedDAG u v) (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (src : u e = s) (sink : v e = t i) (payer : 0 < x e) :
    ∃ p : Routing u v s t, (∀ j, Omit.Supported x (p j)) ∧
      (∀ a, |routingLoad u v d p a - x a| < C1.largest d) ∧
      routingLoad u v d p e ≤ max (d i) (x e) := by
  let σ := Equiv.swap (2 : Fin 3) i
  have he : σ 2 = i := Equiv.swap_apply_left _ _
  have upper (j) : (d ∘ σ) j ≤ C1.largest d := le_sup' d (mem_univ (σ j))
  have perm : FractionalMultiflow u v s (t ∘ σ) (d ∘ σ) x := by
    refine ⟨hx.1,fun z => ?_⟩
    rw [C1.permute_balance,hx.2]
  obtain ⟨r,hz,fit,pay⟩ := Paid.at_last dag (inj.comp σ.injective)
    (fun j => nt (σ j)) (fun j => hd (σ j)) upper perm src (by simp [he,sink]) payer
  obtain ⟨p,hp⟩ := C1.unpermute (d := d) σ r
  refine ⟨p,?_,fun a => by rw [hp]; exact fit a,?_⟩
  · intro j a ha
    have pos : 0 < routingLoad u v d p a := by
      unfold routingLoad
      exact sum_pos' (fun k _ => mul_nonneg (hd k).le (by exact_mod_cast (p k).flow_nonneg a))
        ⟨j,mem_univ _,by simpa [ha] using hd j⟩
    rw [hp] at pos
    exact lt_of_le_of_ne (hx.1 a) fun h => pos.ne' (hz a h.symm)
  · rw [hp]
    rw [he] at pay
    exact pay

end Msverify.K3.Price
