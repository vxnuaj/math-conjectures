import Repair.Heavy
import Repair.Atoms
open Finset Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
open Dist
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  (w : ∀ i, Dist (V i))

def fibreMass (i j : I) (q : Dist (V i)) (P : Rel V) (a : V i) (v : V i → Prop)
    (y : Point V) :=
  (w j).mass fun b => ¬P (update (update y j b) i a) ∧
    ∀ c, 0 < q.p c → v c → P (update (update y j b) i c)

def forecast (D : Finset I) (Z : ℝ) (i j : I) (q : Dist (V i)) (P : Rel V) (t : ℝ)
    (a : V i) (v : V i → Prop) : Prop :=
  (tensor w).mass (fun y => t ≤ fibreMass w i j q P a v y) < t^(D.card - 2) / Z

theorem forecast_mono (D : Finset I) (Z : ℝ) (i j : I) (q : Dist (V i)) (P : Rel V) (t : ℝ) (a : V i) :
    Monotone (forecast w D Z i j q P t a) := by
  intro f g h u
  refine lt_of_le_of_lt ((tensor w).mass_mono ?_) u
  intro y hy
  exact hy.trans ((w j).mass_mono fun _ h' => ⟨h'.1,fun c hc e => h'.2 c hc (h _ e)⟩)

theorem forecast_support (D : Finset I) (Z : ℝ) (i j : I) (q : Dist (V i)) (P : Rel V) (t : ℝ) (a : V i)
    (f g : V i → Prop) (h : ∀ c, 0 < q.p c → (f c ↔ g c)) :
    forecast w D Z i j q P t a f ↔ forecast w D Z i j q P t a g := by
  have e (y : Point V) (b : V j) :
      (∀ c, 0 < q.p c → f c → P (update (update y j b) i c)) ↔
      (∀ c, 0 < q.p c → g c → P (update (update y j b) i c)) :=
    ⟨fun u c hc v => u c hc ((h c hc).mpr v),fun u c hc v => u c hc ((h c hc).mp v)⟩
  simp only [forecast,fibreMass,e]

theorem above_single (i : I) (r : Point V → Point V → Prop) (P : Rel V) (x : Point V) :
    above w {i} r P x = (w i).mass (fun b => P (update x i b) ∧ r x (update x i b)) := by
  have e (y : Point V) (b : V i) : redrawOn {i} x (update y i b) = update x i b := by
    funext j
    by_cases hj : j = i
    · subst j;simp [redrawOn]
    simp [redrawOn,hj]
  rw [above,Dist.mass,Dist.reset w i]
  simp only [e,Dist.const,Dist.mass]
  apply Dist.congr; intro x; split_ifs <;> rfl

theorem forecast_negative (D : Finset I) (Z : ℝ) (hZ : 0 < Z)
    (fix : ∀ x (E : Rel V), (tensor w).mass (fun y => E (redrawOn D x y)) ≤ Z * (tensor w).mass E)
    (i j : I) (hi : i ∈ D) (hj : j ∈ D) (hne : j ≠ i) (q : Dist (V i)) (P : Rel V) {t : ℝ}
    (ht : 0 < t) (hb : ∀ k, incoherent w (profile i q P) k ≤ t^2) (a : V i) :
    (tensor w).mass (fun x => ¬ P (update x i a) ∧
      extend i (forecast w D Z i j q P t) P (update x i a)) ≤
      ((D.card - 2 : ℕ) + 1:ℝ) * (3*t) := by
  let r := profile i q P
  have re : ∀ x, r x x := fun _ _ _ h => h
  have tr : ∀ x y z, r x y → r y z → r x z :=
    fun _ _ _ u v c hc h => v c hc (u c hc h)
  let N := fun x : Point V => ¬ P (update x i a)
  let B := fun x => N x ∧ t ≤ above w {j} r N x
  let s := (D.erase i).erase j
  have card : s.card = D.card - 2 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne,hj⟩),
      card_erase_of_mem hi]
    omega
  have lift (x : Point V) : above w s r B x ≤
      Z * (tensor w).mass (fun y => t ≤ fibreMass w i j q P a (fun b => P (update x i b)) y) := by
    refine le_trans ((tensor w).mass_mono ?_) (fix x _)
    intro y hy
    have f := hy.1.2
    rw [above_single] at f
    refine f.trans ((w j).mass_mono ?_)
    intro b g
    have e (c : V i) :
        update (update (redrawOn s x y) j b) i c = update (update (redrawOn D x y) j b) i c := by
      funext k
      by_cases ki : k = i
      · subst k; simp
      by_cases kj : k = j
      · subst k; simp [hne]
      simp [redrawOn,s,ki,kj]
    have u := tr _ _ _ hy.2 g.2
    simpa only [N,r,profile,e] using And.intro g.1 u
  have h₁ := few_small w r re tr N ht {j} hb
  have h₂ := few_small w r re tr B ht s hb
  have z : 2*t+t^2/t = 3*t := by field_simp; ring
  rw [card_singleton,Nat.cast_one,one_mul,pow_one,z] at h₁
  rw [card,z] at h₂
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add h₂ h₁)
  apply Dist.mass_add
  intro x hx
  rcases lt_or_ge (above w {j} r N x) t with l|l
  · exact .inr ⟨hx.1,l⟩
  refine .inl ⟨⟨hx.1,l⟩,lt_of_le_of_lt (lift x) ?_⟩
  simpa only [extend,forecast,update_self,update_idem,lt_div_iff₀' hZ] using hx.2

theorem forecast_error (D : Finset I) (Z : ℝ) (hZ : 0 < Z)
    (fix : ∀ x (E : Rel V), (tensor w).mass (fun y => E (redrawOn D x y)) ≤ Z * (tensor w).mass E)
    (i j : I) (hi : i ∈ D) (hj : j ∈ D) (hne : j ≠ i) (q : Dist (V i)) (P : Rel V) {t : ℝ}
    (ht : 0 < t) (hb : ∀ k, incoherent w (profile i q P) k ≤ t^2) :
    distEdit w P (extend i (forecast w D Z i j q P t) P) ≤
      ((D.card - 2 : ℕ) + 1:ℝ) * (3*t) +
        heavyPairs w i j q P t / (t^(D.card - 2) / Z) := by
  rw [distEdit,Dist.mass,Dist.reset w i,heavyPairs,div_eq_inv_mul,← Dist.mul]
  rw [← (w i).const (((D.card - 2 : ℕ) + 1:ℝ) * (3*t)),← Dist.add]
  apply (w i).mono
  intro a
  let Q := extend i (forecast w D Z i j q P t) P
  let B := fun x => P (update x i a) ∧ ¬ Q (update x i a)
  rw [← div_eq_inv_mul]
  refine le_trans ?_ (add_le_add (forecast_negative w D Z hZ fix i j hi hj hne q P ht hb a)
    ((tensor w).threshold B (div_pos (pow_pos ht _) hZ) (fun _ => mass_nn _ _) ?_))
  · apply Dist.mass_add
    intro x h
    by_cases g : P (update x i a)
    · exact .inr ⟨g,fun e => h (iff_of_true g e)⟩
    exact .inl ⟨g,by by_contra u; exact h (iff_of_false g u)⟩
  intro x hx
  have h := hx.2
  simp only [Q,extend,forecast,update_self,update_idem,not_lt] at h
  exact h.trans ((tensor w).mass_mono fun _ hy => ⟨hx.1,hy⟩)

end Ferrers.Stab
