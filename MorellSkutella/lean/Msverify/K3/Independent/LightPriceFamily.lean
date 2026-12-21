/- Failure is equivalent to a single graph with an affine family
   of references forcing a fixed charge as its priced load tends to zero. -/
import Msverify.K3.Independent.LightPrice
import Msverify.K3.Independent.SevenSixths

namespace Msverify.K3.LightPrice

open Finset Amplify

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ} {D b c : ℝ}

theorem equal (hD : 0 < D) : Claim false false D D D := by
  intro V A fv fa ev ea u v s t x dag inj sep hx
  have he (i) : weights D D i = D := by fin_cases i <;> rfl
  have order : Antitone (weights D D) := by
    intro i j _
    rw [he,he]
  have loss : SevenSixths.loss D D ≤ 0 := by
    have h := PriceBounds.surcharge_le hD le_rfl (le_refl (1 : ℕ))
    exact (min_le_left _ _).trans (by simpa using h)
  obtain ⟨R,hR,_⟩ := SevenSixths.by_ratio u v s t _ x
    ((C1.ranked_iff_acyclic ..).mp dag) inj sep (fun i => by rw [he]; exact hD)
    ((C1.equationOne_iff inj sep).mpr hx) (Equiv.refl _) order
  rw [C1.largest_eq_of_sorted order] at hR
  refine ⟨R,fun a => ⟨?_,by simp,by simp⟩⟩
  apply (hR a).le.trans
  exact add_le_of_nonpos_right loss

theorem bad (fail : ¬ C1.ThreeDemands) :
    ∃ D b : ℝ, 0 < b ∧ b < D ∧ ¬ Claim false false D b b := by
  by_contra! h
  apply fail
  apply Amplify.equivalent.mpr
  intro D b c hc hcb hd
  have hb := hc.trans hcb
  apply downward (hb.trans_le hd) hc hcb.le
  rcases hd.eq_or_lt with he|lt
  · subst b; exact equal hb
  exact h D b hb lt

def Family : Prop :=
  ∃ (D b δ : ℝ) (V A : Type) (_fv : Fintype V) (_fa : Fintype A)
    (_ev : DecidableEq V) (_ea : DecidableEq A)
    (u v : A → V) (s : V) (t : Fin 3 → V) (e : A) (x h : A → ℝ),
    0 < b ∧ b < D ∧ 0 < δ ∧ δ ≤ b ∧
    IsRankedDAG u v ∧ Function.Injective t ∧ (∀ i, t i ≠ s) ∧
    u e = s ∧ v e = t 2 ∧
    ∀ r : ℝ, 0 ≤ r → r < δ →
      let z (a : A) := x a + r * h a
      z e = r ∧ FractionalMultiflow u v s t (weights D b) z ∧
      (∃ R : Routing u v s t, (∀ a, |routingLoad u v (weights D b) R a - z a| < D) ∧
        routingLoad u v (weights D b) R e = b) ∧
      ∀ R : Routing u v s t, (∀ a, |routingLoad u v (weights D b) R a - z a| ≤ D) →
        b ≤ routingLoad u v (weights D b) R e

theorem build (hb : 0 < b) (hd : b < D) (dag : IsRankedDAG u v)
    (inj : Function.Injective t) (sep : ∀ i, t i ≠ s)
    (hx : FractionalMultiflow u v s t (weights D b) x)
    (fail : ¬ ∃ R : Routing u v s t, ∀ e, |routingLoad u v (weights D b) R e - x e| ≤ D) :
    Family := by
  have pos (i : Fin 3) : 0 ≤ weights D b i := by fin_cases i <;> simp [weights] <;> linarith
  obtain ⟨g,hg,he⟩ := hx.exists_pathDecomposition u v dag sep pos
  let m (a : A) := -(g 2 a / b)
  let w (r : ℝ) (a : A) := x a + r * m a
  have cont (a : A) : Continuous (fun r => w r a) := by unfold w; fun_prop
  obtain ⟨δ,hδ,keep⟩ := Metric.eventually_nhds_iff.mp (finite_change w cont D b 0)
  refine ⟨D,b,min b δ,V,Extra A,inferInstance,inferInstance,inferInstance,inferInstance,
    tail u s,head v t,s,t,link,ref x 0,ref m 1,hb,hd,lt_min hb hδ,min_le_left _ _,
    ranked hx dag (sep 2) hb (hb.trans hd),inj,sep,rfl,rfl,?_⟩
  intro r hr hr'
  have hrb := (lt_min_iff.mp hr').1
  have small : dist r 0 < δ := by simpa [Real.dist_eq,abs_of_nonneg hr] using (lt_min_iff.mp hr').2
  have hy : FractionalMultiflow u v s t (weights D (b-r)) (w r) := by
    let q : Fin 3 → A → ℝ := ![g 0,g 1,fun a => (b-r)/b * g 2 a]
    have eq : w r = fun a => ∑ i, q i a := by
      ext a
      unfold w m
      rw [← he a]
      simp [q,Fin.sum_univ_three]
      field_simp
      ring
    rw [eq]
    apply realSTFlow_sum u v
    intro i
    have base j := (hg j).realSTFlow u v
    fin_cases i
    · exact base 0
    · exact base 1
    have h := (base 2).scale u v (z := (b-r)/b) (div_nonneg (sub_nonneg.mpr hrb.le) hb.le)
    change RealSTFlow u v s (t 2) ((b-r)/b*b) _ at h
    rw [div_mul_cancel₀ _ hb.ne'] at h
    exact h
  have eq : (fun a => ref x 0 a + r * ref m 1 a) = ref (w r) (b-(b-r)) := by
    funext a
    rcases a with a|⟨⟩
    · rfl
    simp [ref]
  dsimp only
  simp only [show ∀ a, ref x 0 a + r * ref m 1 a = ref (w r) (b-(b-r)) a from congrFun eq]
  refine ⟨by simp [ref,link],equation hy (sub_le_self _ hr),
    paid hy dag sep (sub_pos.mpr hrb) ((sub_le_self _ hr).trans_lt hd) b,?_⟩
  intro R hR
  by_contra! cheap
  obtain ⟨P,hP⟩ := restrict hb hd.le dag sep R hR cheap
  apply fail
  refine ⟨P,fun a => ?_⟩
  obtain ⟨f,hf⟩ := realized (D:=D) (b:=b) P a
  rw [hf]
  simpa [w] using keep small a f (by rw [← hf]; exact hP a)

theorem sharp : ¬ C1.ThreeDemands ↔ Family := by
  constructor
  · intro fail
    obtain ⟨D,b,hb,hd,h⟩ := bad fail
    unfold Claim at h
    push Not at h
    obtain ⟨V,A,fv,fa,ev,ea,u,v,s,t,x,dag,inj,sep,hx,h⟩ := h
    apply build hb hd dag inj sep hx
    rintro ⟨R,hR⟩
    obtain ⟨a,ha⟩ := h R
    exact ha ⟨hR a,by simp,by simp⟩
  rintro ⟨D,b,δ,V,A,fv,fa,ev,ea,u,v,s,t,e,x,h,hb,hd,hδ,_,dag,inj,sep,hu,hv,att⟩ solve
  obtain ⟨zero,hx,_,price⟩ := att 0 le_rfl hδ
  obtain ⟨P,hP,h0⟩ := avoid solve hb hd.le dag inj sep hx {e}
    (by intro i hi; rw [mem_singleton.mp hi]; exact ⟨hu,hv⟩)
    (by rw [sum_singleton]; exact zero.trans_lt hb)
  exact hb.not_ge ((price P hP).trans_eq (h0 e (mem_singleton_self _)))

end Msverify.K3.LightPrice
