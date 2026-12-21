/- Cost-free three-demand rounding is equivalent to any finite
   approximation factor at one direct arc to the light terminal. -/
import Msverify.K3.Independent.LightPricePaid
import Msverify.K3.Independent.FiniteStrict

namespace Msverify.K3.LightPrice

open Finset Amplify

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b c : ℝ}

/-- Every marked arc goes directly from the source to the third destination. -/
def Direct (u v : A → V) (s : V) (t : Fin 3 → V) (M : Finset A) :=
  ∀ e ∈ M, u e = s ∧ v e = t 2

theorem supported (solve : C1.ThreeDemands) (hb : 0 < b) (hd : b ≤ D) :
    Claim false true D b b := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  have pos (i : Fin 3) : 0 < weights D b i := by fin_cases i <;> simp [weights] <;> linarith
  have order : Antitone (weights D b) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro i; fin_cases i <;> simp [weights,hd]
  obtain ⟨R,supp,hr⟩ := Game.weak_supported solve ((C1.ranked_iff_acyclic ..).mp dag) sep pos hx
  rw [C1.largest_eq_of_sorted order] at hr
  refine ⟨R,fun a => ⟨hr a,by simp,fun _ hz => ?_⟩⟩
  apply sum_eq_zero
  intro i _
  have h : (R i).flow a = 0 := ((R i).flow_eq_zero_or_one a).resolve_right
    (fun he => (supp i a he).ne hz.symm)
  simp [h]

omit [Fintype V] in
theorem erase (M : Finset A) (mark : Direct u v s t M)
    (hx : FractionalMultiflow u v s t (weights D b) x) :
    FractionalMultiflow u v s t (weights D (b-∑ e ∈ M, x e))
      (fun e => if e ∈ M then 0 else x e) := by
  refine ⟨fun a => by dsimp only; split; exact le_rfl; exact hx.1 a,fun w => ?_⟩
  let y := fun e => if e ∈ M then x e else 0
  have cut (i : A → V) (z : V) (h : ∀ e ∈ M, i e = z) :
      (∑ e ∈ univ.filter (fun e => i e = w), y e) = if w = z then ∑ e ∈ M, x e else 0 := by
    rw [sum_filter]
    have he (e : A) : (if i e = w then y e else 0) =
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
  rw [eq,dif,hx.2,div,cut u s (fun e a => (mark e a).1),cut v (t 2) (fun e a => (mark e a).2)]
  simp only [multiflowBalance,Fin.sum_univ_three,weights,realEndpointBalance]
  simp
  split_ifs <;> ring

theorem avoid (solve : C1.ThreeDemands) (hb : 0 < b) (hd : b ≤ D)
    (dag : IsRankedDAG u v) (inj : Function.Injective t) (sep : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow u v s t (weights D b) x)
    (M : Finset A) (mark : Direct u v s t M) (small : ∑ e ∈ M, x e < b) :
    ∃ R : Routing u v s t, (∀ a, |routingLoad u v (weights D b) R a - x a| ≤ D) ∧
      ∀ e ∈ M, routingLoad u v (weights D b) R e = 0 := by
  have hc := sub_pos.mpr small
  have le := sub_le_self b (sum_nonneg (s:=M) (fun e _ => hx.1 e))
  obtain ⟨R,hR⟩ := downward (hb.trans_le hd) hc le (supported solve hb hd)
    _ _ u v s t _ dag inj sep (erase M mark hx)
  have zero (e) (he : e ∈ M) := (hR e).2.2 rfl (if_pos he)
  refine ⟨R,fun a => ?_,zero⟩
  by_cases hm : a ∈ M
  · have hu := single_le_sum (f:=x) (fun i _ => hx.1 i) hm
    rw [zero a hm,zero_sub,abs_neg,abs_of_nonneg (hx.1 a)]
    exact hu.trans (small.le.trans hd)
  simpa [hm] using (hR a).1

def Estimate (D b r : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin 3 → V) (x : A → ℝ) (e : A),
    IsRankedDAG u v → Function.Injective t → (∀ i, t i ≠ s) →
    FractionalMultiflow u v s t (weights D b) x →
    u e = s → v e = t 2 → 0 < x e → x e < b →
    (∃ R : Routing u v s t, (∀ a, |routingLoad u v (weights D b) R a - x a| < D) ∧
      routingLoad u v (weights D b) R e = b) →
    ∃ R : Routing u v s t, (∀ a, |routingLoad u v (weights D b) R a - x a| ≤ D) ∧
      routingLoad u v (weights D b) R e ≤ r * x e

theorem zero_price (solve : C1.ThreeDemands) (hb : 0 < b) (hd : b ≤ D) : Estimate D b 0 := by
  intro V A fv fa ev ea u v s t x a dag inj sep hx hu hv _ small _
  obtain ⟨R,hr,he⟩ := avoid solve hb hd dag inj sep hx {a}
    (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨hu,hv⟩) (by simpa using small)
  exact ⟨R,hr,by rw [he a (mem_singleton_self a),zero_mul]⟩

theorem restrict (hb : 0 < b) (hd : b ≤ D)
    (dag : IsRankedDAG u v) (sep : ∀ i, t i ≠ s)
    (R : Routing (tail u s) (head v t) s t)
    (err : ∀ e, |routingLoad (tail u s) (head v t) (weights D b) R e - ref x c e| ≤ D)
    (cheap : routingLoad (tail u s) (head v t) (weights D b) R link < b) :
    ∃ p : Routing u v s t, ∀ a, |routingLoad u v (weights D b) p a - x a| ≤ D := by
  have zero (i : Fin 3) : (R i).flow link = 0 := by
    have le : weights D b i * ((R i).flow link : ℝ) ≤
        routingLoad (tail u s) (head v t) (weights D b) R link := by
      apply single_le_sum (s := univ) _ (mem_univ i)
      intro j _
      have hw : 0 ≤ weights D b j := by fin_cases j <;> simp [weights] <;> linarith
      exact mul_nonneg hw (by exact_mod_cast (R j).flow_nonneg link)
    rcases (R i).flow_eq_zero_or_one link with he|he
    · exact he
    rw [he,Int.cast_one,mul_one] at le
    have hw : b ≤ weights D b i := by fin_cases i <;> simp [weights,hd]
    exact False.elim ((hw.trans le).not_gt cheap)
  have unit (i : Fin 3) (w : V) :
      div u v (fun a => (R i).flow (.inl a)) w = endpointBalance s (t i) 1 w := by
    have h := DirectedPath.div_flow _ _ (R i) w
    rw [augmented_div,zero i] at h
    simpa only [ite_self,sub_zero,add_zero] using h
  choose p hp using fun i => exists_directedPath_eq_integerUnitFlow u v (sep i) dag
    (fun a => (R i).flow (.inl a)) (fun a => (R i).flow_nonneg _) (unit i)
  refine ⟨p,fun a => ?_⟩
  simpa only [routingLoad,← hp,ref,Sum.elim_inl] using err (.inl a)

theorem recover {r : ℝ} (est : Estimate D b r) (hc : 0 < c) (hcb : c < b) (hd : b ≤ D)
    (tiny : r * (b-c) < b) : Claim false false D b c := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  have hdag := ranked hx dag (sep 2) hc ((hc.trans hcb).trans_le hd)
  obtain ⟨R,err,cheap⟩ := est _ _ _ _ _ _ _ link hdag inj sep (equation hx hcb.le) rfl rfl
    (sub_pos.mpr hcb) (sub_lt_self b hc) (paid hx dag sep hc (hcb.trans_le hd) b)
  obtain ⟨p,hp⟩ := restrict (hc.trans hcb) hd dag sep R err (lt_of_le_of_lt cheap tiny)
  exact ⟨p,fun a => ⟨hp a,by simp,by simp⟩⟩

theorem cofinal {r : ℝ} (est : Estimate D b r) (hb : 0 < b) (hd : b ≤ D) :
    Claim false false D b b := by
  apply Amplify.limit (hb.trans_le hd) hb
  intro δ hδ
  have lt : 0 < min b (min δ (b / (|r|+1))) := by positivity
  obtain ⟨a,ha,ha'⟩ := exists_between lt
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha'
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have h₅ := (lt_div_iff₀ (show 0 < |r| + 1 by positivity)).mp h₄
  refine ⟨b-a,by linarith,by linarith,by linarith,recover est (by linarith) (by linarith) hd ?_⟩
  linarith [mul_le_mul_of_nonneg_right (le_abs_self r) ha.le]

theorem equivalence : C1.ThreeDemands ↔
    ∀ D b : ℝ, 0 < b → b ≤ D → ∃ r : ℝ, Estimate D b r := by
  constructor
  · exact fun solve _ _ hb hd => ⟨0,zero_price solve hb hd⟩
  intro fits
  apply Amplify.equivalent.mpr
  intro D b c hc hcb hd
  have hb := hc.trans hcb
  obtain ⟨r,h⟩ := fits D b hb hd
  exact downward (hb.trans_le hd) hc hcb.le (cofinal h hb hd)

end Msverify.K3.LightPrice
