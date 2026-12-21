/- Linear scale for preserving strict failures, quadratic scale
   for exact preservation including equality and support. -/
import Msverify.K3.Independent.CompressRoute
import Msverify.K3.Independent.AmplifyLimit

namespace Msverify.K3.Compress

open Finset

variable {V A I : Type} [Fintype V] [Fintype A] [Fintype I] [DecidableEq V]
  [DecidableEq A] [DecidableEq I] {u v : A → V} {s : V} {t : I → V}
  {D b : ℝ} {x : A → ℝ} {q p : ℤ}

def size (A : Type) [Fintype A] : ℤ := Fintype.card A + 1

theorem positive (A : Type) [Fintype A] : 1 ≤ size A := by unfold size; omega

/-- One replacement chosen before the routing on the original graph. -/
theorem preserve (hb : 0 < b) (hd : b ≤ D) (ℓ : I)
    (hx : FractionalMultiflow u v s t (weights ℓ D b) x) :
    ∃ (q p : ℤ) (z : A → ℤ), 0 < p ∧ p ≤ q ∧ q ≤ 2*size A*size A ∧
      FractionalMultiflow u v s t (weights ℓ (q:ℝ) p) (fun a => (z a : ℝ)) ∧
      (∀ a, x a = 0 ↔ z a = 0) ∧
      ∀ (R : Routing u v s t) (a : A),
        let E := |routingLoad u v (weights ℓ D b) R a - x a|
        let F := |routingLoad u v (weights ℓ (q:ℝ) p) R a - z a|
        (F < q ↔ E < D) ∧ (F ≤ q ↔ E ≤ D) := by
  obtain ⟨q,p,bound,g⟩ := quadratic hb hd (positive A)
  obtain ⟨z,hz,ok⟩ := replace g (hb.trans_le hd) (by decide) le_rfl ℓ hx
  refine ⟨q,p,z,g.pos,g.le,bound,hz,fun a => ?_,fun R a => ((ok a).arc ℓ R a).2 rfl⟩
  obtain ⟨l,_,r,e⟩ := (ok a).keep (i:=0) (j:=0) (by decide) (by decide)
  simp only [Int.cast_zero,zero_mul,zero_add] at l r e
  constructor
  · intro h; exact le_antisymm (l h.le) (r h.ge)
  intro h
  exact (hx.1 a).eq_or_lt.resolve_right (fun h' => by have := e h'; omega) |>.symm

theorem strict (hb : 0 < b) (hd : b ≤ D) (ℓ : I)
    (hx : FractionalMultiflow u v s t (weights ℓ D b) x) :
    ∃ (q p : ℤ) (z : A → ℤ), 0 < p ∧ p ≤ q ∧ q ≤ size A ∧
      FractionalMultiflow u v s t (weights ℓ (q:ℝ) p) (fun a => (z a : ℝ)) ∧
      (∀ a, x a = 0 → z a = 0) ∧
      ∀ (R : Routing u v s t) (a : A),
        |routingLoad u v (weights ℓ (q:ℝ) p) R a - z a| < q →
        |routingLoad u v (weights ℓ D b) R a - x a| < D := by
  obtain ⟨q,p,bound,g⟩ := linear hb hd (positive A)
  obtain ⟨z,hz,ok⟩ := replace g (hb.trans_le hd) le_rfl (by decide) ℓ hx
  refine ⟨q,p,z,g.pos,g.le,bound,hz,fun a h => ?_,fun R a => ((ok a).arc ℓ R a).1⟩
  obtain ⟨l,_,r,_⟩ := (ok a).keep (i:=0) (j:=0) (by decide) (by decide)
  simp only [Int.cast_zero,zero_mul,zero_add] at l r
  exact le_antisymm (l h.le) (r h.ge)

theorem finite (hp : 0 < p) (hl : p ≤ q) (ℓ : I) (dag : IsRankedDAG u v)
    (sep : ∀ i, t i ≠ s) {z : A → ℤ}
    (hz : FractionalMultiflow u v s t (weights ℓ (q:ℝ) p) (fun a => (z a : ℝ))) (a : A) :
    0 ≤ z a ∧ z a ≤ Fintype.card I * q := by
  have le i : 0 ≤ weights ℓ (q:ℝ) p i ∧ weights ℓ (q:ℝ) p i ≤ q := by
    unfold weights; split <;> constructor <;> norm_cast <;> omega
  obtain ⟨g,hg,eq⟩ := hz.exists_pathDecomposition u v dag sep (fun i => (le i).1)
  have h : (z a : ℝ) ≤ ∑ _ : I, (q:ℝ) := by
    rw [← show ∑ i, g i a = (z a : ℝ) from eq a]
    exact sum_le_sum fun i _ => ((hg i).flow_le_value _ _ _).trans (le i).2
  simp only [sum_const,card_univ,nsmul_eq_mul] at h
  exact ⟨by exact_mod_cast (show (0:ℝ) ≤ z a from hz.1 a),by exact_mod_cast h⟩

def Tests : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin 3 → V) (q p : ℤ) (z : A → ℤ),
    IsRankedDAG u v → Function.Injective t → (∀ i, t i ≠ s) →
    0 < p → p ≤ q → q ≤ 2*size A*size A → (∀ a, 0 ≤ z a ∧ z a ≤ 3*q) →
    FractionalMultiflow u v s t (Amplify.weights q p) (fun a => z a) →
    ∃ R : Routing u v s t, ∀ a, |routingLoad u v (Amplify.weights q p) R a - z a| ≤ q

theorem three : C1.ThreeDemands ↔ Tests := by
  constructor
  · intro solve V A fv fa ev ea u v s t q p z dag inj sep hp hl _ _ hz
    obtain ⟨R,hR⟩ := Amplify.necessary solve (b:=(p:ℝ)) (D:=(q:ℝ))
      (by exact_mod_cast hp) (by exact_mod_cast hl) _ _ u v s t _ dag inj sep hz
    exact ⟨R,fun a => (hR a).1⟩
  intro tests
  apply EqualTop.iff_tied.mpr
  intro V A fv fa ev ea u v K X inj _ he
  have old : weights (2:Fin 3) K.d2 K.d3 = K.demand := by
    ext i; fin_cases i
    · exact he.symm
    · rfl
    · rfl
  obtain ⟨q,p,z,hp,hl,bd,hz,_,ok⟩ := preserve K.d3_pos K.d3_le_d2 (2:Fin 3)
    (u:=u) (v:=v) (x:=X.aggregate) (s:=K.source) (t:=K.terminal)
    (by rw [old]; exact X.isFractional u v)
  have bounds := finite hp hl _ K.dag K.terminal_ne_source hz
  have new : weights (2:Fin 3) (q:ℝ) p = Amplify.weights q p := by ext i; fin_cases i <;> rfl
  rw [new] at hz
  obtain ⟨R,hR⟩ := tests _ _ u v K.source K.terminal q p z K.dag inj K.terminal_ne_source hp hl bd
    (by simpa using bounds) hz
  refine ⟨R,fun a => ?_⟩
  have h := (ok R a).2
  rw [old,new] at h
  rw [he]
  exact h.mp (hR a)

end Msverify.K3.Compress
