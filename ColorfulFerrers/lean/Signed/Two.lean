import Signed.PairFailure
import Signed.Product

/-! The weighted deficit of omitting two points differing in every color. -/

noncomputable section
open Finset Function
open scoped Classical
namespace Ferrers.Signed

variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I] {V : I → Type}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
  (e : I ≃ Fin (Fintype.card I)) (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
  (a b : Point V) (h : ∀ i, a i ≠ b i)

def removePair : Finset (Point V) := ({a,b} : Finset (Point V))ᶜ

omit [Nontrivial I] [∀ i, Nonempty (V i)] in
theorem omitted_pair : (fun z => z ∉ removePair a b) = twoPoints a b := by
  funext z
  simp [removePair,twoPoints]
  tauto

include h

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Nonempty (V i)] in
theorem two_code : Law.Code ![a,b] := by
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  intro c d he
  have he' := congrFun he ⟨j,hj⟩
  fin_cases c <;> fin_cases d <;> simp [Law.line,h j,(h j).symm] at he' ⊢

theorem two_deficit :
    let F := removePair a b
    let p := normal w hw
    0 < ridgeProduct p F ∧
      1 - tau e w F / tau e w univ / ridgeProduct p F =
        ∏ i, p.odds i (a i) (b i) := by
  intro F p
  let u : Fin 2 → Point V := ![a,b]
  have hc : Law.Code u := two_code a b h
  have inj : Injective u := fun _ _ he => hc (Classical.arbitrary I) (by dsimp; rw [he])
  have he : (fun z => z ∉ F) = fun z => z ∈ Set.range u := by
    rw [omitted_pair]
    funext z
    apply propext
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hp : 0 < p.diagProd univ u := by
    refine prod_pos fun j _ => prod_pos fun i _ => ?_
    have ht := p.pair_sum i (h i)
    have ha := p.pos i (a i)
    have hb := p.pos i (b i)
    fin_cases j
    · change 0 < 1 - p.p i (a i)
      linarith
    · change 0 < 1 - p.p i (b i)
      linarith
  have hd : ridgeProduct p F = p.diagProd univ u := by
    rw [ridgeProduct_eq p a,he,← Hbox_eq,code_lines p a u hc,p.H_code hc]
  refine ⟨hd.symm ▸ hp,?_⟩
  rw [tau_minor e w hw a, he, code_minor _ _ u inj, hd]
  change 1 - (p.gram univ u).det / p.diagProd univ u = _
  rw [p.two,mul_div_cancel_right₀ _ hp.ne',sub_sub_cancel]
  simp [Law.corr,u,h]

end Ferrers.Signed
