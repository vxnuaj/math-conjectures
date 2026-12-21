/- Weak factor two for a single direct price and the residual
   problem for factor three halves. See Direct.md. -/
import Msverify.K3.Price.Recover
import Msverify.K3.Price.Paid
import Msverify.K3.Price.Strict

namespace Msverify.K3.Price
open Finset C1 Lead

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ}
  {d : Fin 3 → ℝ} {i : Fin 3} {e : A} {M : Finset A}

def LeadExists (d : Fin 3 → ℝ) := ∃ k, ∀ j, j ≠ k → d j < d k

def Fit (strict : Prop) (u v : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ)
    (x : A → ℝ) (p : Routing u v s t) : Prop :=
  (∀ j, Omit.Supported x (p j)) ∧
  (∀ a, |routingLoad u v d p a - x a| ≤ largest d) ∧
  (strict → ∀ a, |routingLoad u v d p a - x a| < largest d)

def Close (u v : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) :=
  Fit (LeadExists d) u v s t d

omit [Fintype V] in
theorem erase (mark : ∀ a ∈ M, u a = s ∧ v a = t i)
    (hx : FractionalMultiflow u v s t d x) :
    FractionalMultiflow u v s t (lower d i (∑ e ∈ M, x e))
      (fun e => if e ∈ M then 0 else x e) := by
  refine ⟨fun a => by dsimp only; split; exact le_rfl; exact hx.1 a,fun w => ?_⟩
  let y := fun e => if e ∈ M then x e else 0
  have cut (j : A → V) (z : V) (h : ∀ e ∈ M, j e = z) :
      (∑ e ∈ univ.filter (fun e => j e = w), y e) = if w = z then ∑ e ∈ M, x e else 0 := by
    rw [sum_filter]
    have he (e : A) : (if j e = w then y e else 0) =
        if e ∈ M then (if w = z then x e else 0) else 0 := by
      by_cases hm : e ∈ M
      · simp [y,hm,h e hm,eq_comm]
      simp [y,hm]
    simp_rw [he]
    split <;> simp_all only [ite_true,ite_false,sum_const_zero,← sum_filter,filter_mem_eq_inter,
      univ_inter]
  have eq : (fun e => if e ∈ M then 0 else x e) = fun e => x e - y e := by
    ext e; simp [y]; split <;> simp
  have dif : div u v (fun e => x e - y e) w = div u v x w - div u v y w := by
    simp only [div,sum_sub_distrib]; ring
  rw [eq,dif,hx.2,div,cut u s (fun a h => (mark a h).1),cut v (t i) (fun a h => (mark a h).2)]
  unfold multiflowBalance
  calc
    _ = ∑ j, (realEndpointBalance s (t j) (d j) w -
            if j=i then realEndpointBalance s (t i) (∑ e ∈ M, x e) w else 0) := by
      simp [sum_sub_distrib,realEndpointBalance]
    _ = _ := by
      refine sum_congr rfl fun j _ => ?_
      by_cases eq : j = i
      · subst j; simp [lower,realEndpointBalance]; split_ifs <;> ring
      simp [lower,eq]

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem restore {strict : Prop} (hx : ∀ a, 0 ≤ x a) (lt : ∑ a ∈ M, x a < d i)
    (p : Routing u v s t) (hp : Fit strict u v s t d (fun a => if a ∈ M then 0 else x a) p) :
    Fit strict u v s t d x p ∧ ∀ a ∈ M, routingLoad u v d p a = 0 := by
  have out (j a) (h : (p j).flow a = 1) : a ∉ M := by
    intro ha
    simpa [ha] using hp.1 j a h
  have zero (a) (ha : a ∈ M) : routingLoad u v d p a = 0 := by
    apply sum_eq_zero
    intro j _
    have z := ((p j).flow_eq_zero_or_one a).resolve_right (fun h => out j a h ha)
    simp [z]
  have small (a) (ha : a ∈ M) : |routingLoad u v d p a - x a| < largest d := by
    rw [zero a ha,zero_sub,abs_neg,abs_of_nonneg (hx a)]
    exact ((single_le_sum (fun e _ => hx e) ha).trans_lt lt).trans_le (le_sup' d (mem_univ i))
  refine ⟨⟨fun j a h => ?_,fun a => ?_,fun lead a => ?_⟩,zero⟩
  · simpa [out j a h] using hp.1 j a h
  · by_cases h : a ∈ M
    · exact (small a h).le
    simpa [h] using hp.2.1 a
  by_cases h : a ∈ M
  · exact small a h
  simpa [h] using hp.2.2 lead a

/-- At a tied maximum the erased mass may be larger than half. -/
theorem tied_avoid {D b : ℝ} (dag : IsRankedDAG u v) (nt : ∀ j, t j ≠ s)
    (hb : 0 < b) (hd : b ≤ D) (hx : FractionalMultiflow u v s t ![D,D,b] x)
    (mark : ∀ a ∈ M, u a = s ∧ v a = t 1) (lt : ∑ a ∈ M, x a < D)
    (outside : ∑ a ∈ M, x a ≤ b ∨ 2*b ≤ D) :
    ∃ p : Routing u v s t, (∀ j, Omit.Supported x (p j)) ∧
      (∀ a, |routingLoad u v ![D,D,b] p a - x a| ≤ D) ∧
      (2*b ≤ D → b ≤ ∑ a ∈ M, x a → ∀ a, |routingLoad u v ![D,D,b] p a - x a| < D) ∧
      ∀ a ∈ M, routingLoad u v ![D,D,b] p a = 0 := by
  let δ := ∑ a ∈ M, x a
  let z := fun a => if a ∈ M then 0 else x a
  have nn : 0 ≤ δ := sum_nonneg fun a _ => hx.1 a
  have h := erase mark hx
  have eq : lower ![D,D,b] 1 δ = ![D,D-δ,b] := by
    ext j; fin_cases j <;> simp +decide [lower]
  change FractionalMultiflow u v s t (lower ![D,D,b] 1 δ) z at h
  rw [eq] at h
  have top : largest ![D,D,b] = D := by
    apply largest_eq_of_sorted (d:=![D,D,b])
    apply Fin.antitone_iff_succ_le.mpr
    intro i; fin_cases i <;> simp [hd]
  let strict := 2*b ≤ D ∧ b ≤ δ
  have get : ∃ p, Fit strict u v s t ![D,D,b] z p := by
    by_cases test : strict
    · obtain ⟨p,hp,err⟩ := small dag nt hb (sub_pos.mpr lt) test.1
        (by change D-δ+b ≤ D; linarith [test.2]) h
      exact ⟨p,hp,fun a => by rw [top]; exact (err a).le,fun _ a => by rw [top]; exact err a⟩
    have le : δ ≤ b := by
      rcases outside with a|a
      · exact a
      exact le_of_not_ge fun l => test ⟨a,l⟩
    obtain ⟨p,hp,err⟩ := gate dag nt hb hd (show 0 < D-δ from sub_pos.mpr lt)
      (sub_le_self _ nn) (by linarith) h
    exact ⟨p,hp,fun a => by rw [top]; exact err a,fun k => (test k).elim⟩
  obtain ⟨p,hp⟩ := get
  obtain ⟨fit,zero⟩ := restore (i:=1) hx.1 lt p hp
  exact ⟨p,fit.1,by simpa only [top] using fit.2.1,
    fun e f => by simpa only [top] using fit.2.2 ⟨e,f⟩,zero⟩

theorem avoid (dag : IsRankedDAG u v) (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (mark : ∀ a ∈ M, u a = s ∧ v a = t i) (low : 2 * (∑ a ∈ M, x a) < d i) :
    ∃ p : Routing u v s t, Close u v s t d x p ∧ ∀ a ∈ M, routingLoad u v d p a = 0 := by
  let δ := ∑ a ∈ M, x a
  have nn : 0 ≤ δ := sum_nonneg (fun a _ => hx.1 a)
  have lt : δ < d i := by change 2*δ < d i at low; linarith
  have solve (g : Fin 3 → ℝ) (z : A → ℝ) (hg : ∀ j, 0 < g j) (half : 2*δ < g i)
      (hz : FractionalMultiflow u v s t (lower g i δ) z) :
      Recover u v s t g z (largest g) :=
    recover half_corner dag inj nt hg nn (by linarith) (by linarith) hz
  have h := erase mark hx
  by_cases lead : LeadExists d
  · obtain ⟨k,hk⟩ := lead
    obtain ⟨p,hp,err⟩ := unique solve nt hd nn low h hk
    exact ⟨p,restore (strict:=LeadExists d) hx.1 lt p ⟨hp,fun a => (err a).le,fun _ => err⟩⟩
  obtain ⟨p,hp,err⟩ := solve d _ hd low h
  exact ⟨p,restore (strict:=LeadExists d) hx.1 lt p ⟨hp,err,fun l => (lead l).elim⟩⟩

theorem direct (dag : IsRankedDAG u v) (inj : Function.Injective t) (nt : ∀ j, t j ≠ s)
    (hd : ∀ j, 0 < d j) (hx : FractionalMultiflow u v s t d x)
    (src : u e = s) (dst : v e = t i) :
    ∃ p : Routing u v s t, Close u v s t d x p ∧ routingLoad u v d p e ≤ 2*x e ∧
      (2*x e < d i → routingLoad u v d p e = 0) ∧
      (d i ≤ 2*x e → ∀ a, |routingLoad u v d p a - x a| < largest d) := by
  by_cases half : 2*x e < d i
  · obtain ⟨p,hp,h⟩ := avoid (i:=i) (M:={e}) dag inj nt hd hx
      (fun a ha => by rw [mem_singleton.mp ha]; exact ⟨src,dst⟩) (by simpa using half)
    have z := h e (mem_singleton_self e)
    exact ⟨p,hp,by linarith [hx.1 e],fun _ => z,fun he => (half.not_ge he).elim⟩
  obtain ⟨p,hp,err,pay⟩ := paid dag inj nt hd hx src dst (by linarith [hd i])
  exact ⟨p,⟨hp,fun a => (err a).le,fun _ => err⟩,
    pay.trans (max_le (le_of_not_gt half) (by linarith [hx.1 e])),fun h => (half h).elim,fun _ => err⟩

def Factor (r : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin 3 → V) (d : Fin 3 → ℝ) (x : A → ℝ) (e : A) (i : Fin 3),
    IsRankedDAG u v → Function.Injective t → (∀ j, t j ≠ s) → (∀ j, 0 < d j) →
    FractionalMultiflow u v s t d x → u e = s → v e = t i →
    ∃ p : Routing u v s t, (∀ j, Omit.Supported x (p j)) ∧
      (∀ a, |routingLoad u v d p a - x a| ≤ largest d) ∧ routingLoad u v d p e ≤ r*x e

theorem two : Factor 2 := by
  intro V A fv fa ev ea u v s t d x e i dag inj nt hd hx src dst
  obtain ⟨p,hp,pay,_⟩ := direct dag inj nt hd hx src dst
  exact ⟨p,hp.1,hp.2.1,pay⟩

theorem improved (extra : Corner (2/3)) : Factor (3/2) := by
  intro V A fv fa ev ea u v s t d x e i dag inj nt hd hx src dst
  by_cases h : x e < 2/3*d i
  · let M := ({e} : Finset A)
    have sum : ∑ a ∈ M, x a = x e := by simp [M]
    have mark : ∀ a ∈ M, u a = s ∧ v a = t i := by
      intro a ha; rw [mem_singleton.mp ha]; exact ⟨src,dst⟩
    have lt : ∑ a ∈ M, x a < d i := by linarith [hd i]
    obtain ⟨p,hp,err⟩ := recover extra dag inj nt hd (sum_nonneg (fun a _ => hx.1 a)) lt
      (by linarith) (erase mark hx)
    obtain ⟨fit,z⟩ := restore (strict:=False) hx.1 lt p ⟨hp,err,fun h => h.elim⟩
    exact ⟨p,fit.1,fit.2.1,by rw [z e (mem_singleton_self e)]; linarith [hx.1 e]⟩
  obtain ⟨p,hp,err,pay⟩ := paid dag inj nt hd hx src dst (by linarith [hd i])
  exact ⟨p,hp,fun a => (err a).le,pay.trans (max_le (by linarith) (by linarith [hx.1 e]))⟩

end Msverify.K3.Price
