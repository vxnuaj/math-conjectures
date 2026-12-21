/- One coordinate detects failure for arbitrarily many equal heavy labels. -/
import Msverify.K3.Independent.FiniteExact
import Msverify.K3.Independent.EventGap

namespace Msverify.K3.Game.Slots
open Finset

variable {n k D R : ℕ} {d : Fin k → ℕ} {t : Fin n → Fin k} {ℓ : Fin k}
    {L : List (Finset (Fin n))} {f : Fin k → Fin n}

def fiber (t : Fin n → Fin k) (j : Fin k) := univ.filter fun x => t x = j

@[simp] theorem mem {x : Fin n} {j : Fin k} : x ∈ fiber t j ↔ t x = j := by simp [fiber]

theorem occupied (hc : Copies t d) (hR : R ≤ D) {j : Fin k} (hd : d j = D)
    (fit : |weight d (fiber t j) f - ((fiber t j).card : ℤ)| < (R : ℤ)) :
    ∃ i, t (f i) = j := by
  by_contra! h
  have he : weight d (fiber t j) f = 0 := by simp [weight,h]
  rw [he,show (fiber t j).card = D from (hc j).trans hd,zero_sub,abs_neg,
    Int.abs_natCast] at fit
  omega

theorem unchanged {i j : Fin k} {a b : Fin n}
    (mv : Forward.Exchange (fiber t i) a b) : t a = j ↔ t b = j := by
  rcases mv with rfl|⟨ha,hb⟩
  · rfl
  rw [mem.mp ha,mem.mp hb]

theorem force (hc : Copies t d) (hR : R ≤ D) (hd : ∀ j, j ≠ ℓ → d j = D)
    (J : Finset (Fin k)) (hl : ℓ ∉ J) (L : List (Finset (Fin n))) :
    ∃ W : List (Finset (Fin n)), ∀ f, Run d R W f → t (f ℓ) = ℓ →
      ∃ g, Run d R L g ∧ t (g ℓ) = ℓ ∧ ∀ j ∈ J, ∃ i, t (g i) = j := by
  induction J using Finset.induction_on generalizing L with
  | empty => exact ⟨L,fun f a b => ⟨f,a,b,by simp⟩⟩
  | @insert j J _hj ih =>
    simp only [mem_insert,not_or] at hl
    obtain ⟨W,hW⟩ := ih hl.2 (fiber t j :: L)
    refine ⟨W,fun f a b => ?_⟩
    obtain ⟨g,hg,e,p⟩ := hW f a b
    cases hg with
    | @step _ _ u _ prior fit mv =>
      refine ⟨u,prior,(unchanged (mv ℓ)).mpr e,?_⟩
      intro l h
      rcases mem_insert.mp h with rfl|h
      · exact occupied hc hR (hd _ (Ne.symm hl.1)) fit
      obtain ⟨i,hi⟩ := p l h
      exact ⟨i,(unchanged (mv i)).mpr hi⟩

def Hits (t : Fin n → Fin k) (d : Fin k → ℕ) (R : ℕ) (ℓ : Fin k) : Prop :=
  ∀ L, ∃ f, Run d R L f ∧ t (f ℓ) = ℓ

theorem project (hc : Copies t d) (hR : R ≤ D) (hd : ∀ j, j ≠ ℓ → d j = D) :
    Strict d R ↔ Hits t d R ℓ := by
  constructor
  · intro solve L
    obtain ⟨f,ht,h⟩ := necessary hc solve L
    exact ⟨f,h,ht ℓ⟩
  intro hits
  apply sufficient hc
  intro L
  obtain ⟨W,hw⟩ := force hc hR hd (univ.erase ℓ) (by simp) L
  obtain ⟨f,hf,he⟩ := hits W
  obtain ⟨g,hg,hℓ,h⟩ := hw f hf he
  have surj : Function.Surjective (t ∘ g) := by
    intro j
    by_cases hj : j = ℓ
    · exact ⟨ℓ,hj ▸ hℓ⟩
    exact h j (by simp [hj])
  let p := Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr surj,surj⟩
  have h0 : p.symm ℓ = ℓ := p.symm_apply_eq.mpr hℓ.symm
  refine ⟨g ∘ p.symm,p.apply_symm_apply,Stable.reorder hg p.symm ?_⟩
  intro i
  by_cases hi : i = ℓ
  · simp [hi,h0]
  rw [hd i hi,hd _ (fun e => hi (p.symm.injective (e.trans h0.symm)))]

noncomputable def dead (d : Fin k → ℕ) (R : ℕ) (ℓ : Fin k)
    (L : List (Finset (Fin n))) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ¬ ∃ f, Run d R L f ∧ f ℓ = i

theorem relabel (hc : Copies t d) (p : Equiv.Perm (Fin n)) : Copies (t ∘ p) d := by
  intro i
  rw [← hc i]
  exact card_bij' (fun a _ => p a) (fun a _ => p.symm a)
    (by simp) (by simp) (by simp) (by simp)

theorem criterion (hc : Copies t d) (hR : R ≤ D) (hd : ∀ j, j ≠ ℓ → d j = D) :
    Strict d R ↔ ∀ L : List (Finset (Fin n)), (dead d R ℓ L).card < d ℓ := by
  classical
  constructor
  · intro solve L
    by_contra! h
    obtain ⟨C,sub,eq⟩ := exists_subset_card_eq h
    let e : ↥(fiber t ℓ) ≃ ↥C := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe,Fintype.card_coe,eq]; exact hc ℓ)
    let p := Equiv.extendSubtype e
    obtain ⟨f,hf,ht⟩ := (project (relabel hc p.symm) hR hd).mp solve L
    have he : f ℓ ∈ C := by
      rw [← p.apply_symm_apply (f ℓ)]
      exact Equiv.extendSubtype_mem e _ (mem.mpr ht)
    exact (mem_filter.mp (sub he)).2 ⟨f,hf,rfl⟩
  intro h
  apply (project hc hR hd).mpr
  intro L
  by_contra bad
  have sub : fiber t ℓ ⊆ dead d R ℓ L := by
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rintro ⟨f,hf,rfl⟩
    exact bad ⟨f,hf,mem.mp hi⟩
  exact (Nat.not_le.mpr (h L)) ((hc ℓ).symm.trans_le (card_le_card sub))

end Msverify.K3.Game.Slots
