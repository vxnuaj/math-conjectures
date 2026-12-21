import Covering.IdleSample

/-! Two vector assignments. The second sample is charged only on cells
where the first assignment is dependent. -/
open Finset Classical
noncomputable section
namespace Cube.Idle
variable {I : Type} [Fintype I] [DecidableEq I] {q d l t L k e z : ℕ} [NeZero q]
    {g : Bool} {u p b : ℝ}

theorem choose_vectors (S : Finset (Cell I q)) (e R : ℕ)
    (hc : ∀ A ∈ S, (live (plain A)).card + e ≤ R) :
    ∃ v : I → Bits R, ((S.filter (fun A => ¬Indep v (live (plain A)))).card:ℝ) ≤
      (1/2^e) * S.card := by
  let E := fun (v : I → Bits R) => S.filter (fun A => ¬Indep v (live (plain A)))
  have h : ∀ A ∈ S, (univ.filter (fun v : I → Bits R => ¬Indep v (live (plain A)))).card * 2^e ≤
      Fintype.card (I → Bits R) := by
    intro A ha
    have hh := dep_card (V := Bits R) (live (plain A))
    rw [bits_card] at hh
    apply le_of_mul_le_mul_left _ (show 0 < 2^(live (plain A)).card by positivity)
    rw [mul_left_comm]
    exact le_trans (by rw [← pow_add]; gcongr <;> first | decide | exact hc A ha) hh
  have hc : (∑ v, (E v).card * 2^e) ≤ ∑ _ : I → Bits R, S.card := by
    simp only [E,card_filter,sum_mul]
    rw [sum_comm,sum_const,card_univ,smul_eq_mul,mul_comm]
    apply le_trans _ (sum_const_nat (s := S) (f := fun _ => Fintype.card (I → Bits R))
      (by intros; rfl)).le
    refine sum_le_sum fun A ha => ?_
    simpa only [card_filter,sum_mul] using h A ha
  obtain ⟨v,_,hv⟩ := exists_le_of_sum_le univ_nonempty hc
  refine ⟨v,?_⟩
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hv

def price (p b : ℝ) (z e : ℕ) := p + b/2^z + 3/2^e

theorem block (k : ℕ)
    (h : demand I q d l t (width q d L z) e g false u p)
    (h' : demand I q d l t (width q d L e) e g true u b) :
    ∃ S ⊆ group I q d l L k,
      (S.card:ℝ) ≤ price p b z e * (group I q d l L k).card ∧
      ∀ D : Finset I, D.card = d → ∀ x : I → Fin q, (base D (collapse ∘ x)).card ≤ k →
        k < (base D (collapse ∘ x)).card + L → t ≤ (S ∩ hits g D x l).card := by
  let U := group I q d l L k
  have sz (a : ℕ) : ∀ P ∈ U, (live (plain P)).card+a ≤ k+d+a :=
    fun P hp => Nat.add_le_add_right (mem_filter.mp (mem_filter.mp hp).2).2.2 _
  obtain ⟨v,hv⟩ := choose_vectors U z _ (sz z)
  obtain ⟨w,hw⟩ := choose_vectors U e _ (sz e)
  let E := fun P : Cell I q => ¬Indep v (live (plain P))
  let F := U.filter fun P => ¬Indep w (live (plain P))
  obtain ⟨A,hA,ha,ta⟩ := sample v (fun _ => True) (k:=k) (z:=z) (bits_card _) h
  obtain ⟨B,hB,hb,tb⟩ := sample w E (k:=k) (z:=e) (bits_card _) h'
  refine ⟨A ∪ (B ∪ F),union_subset hA (union_subset hB (filter_subset ..)),?_,?_⟩
  · have hc : ((A ∪ (B ∪ F)).card:ℝ) ≤ A.card + ((B.card:ℝ) + F.card) := by
      exact_mod_cast (card_union_le A (B ∪ F)).trans
        (Nat.add_le_add_left (card_union_le B F) _)
    apply hc.trans
    apply (add_le_add ha (add_le_add hb hw)).trans
    simp only [filter_true]
    have hb' : b*((U.filter E).card:ℝ) ≤ b*(1/2^z*U.card) :=
      mul_le_mul_of_nonneg_left hv h'.1
    rw [@filter_congr_decidable _ U E (fun _ => instDecidableNot) (fun a => Classical.propDecidable (E a))] at hb'
    refine le_trans (b := p*U.card + 1/2^e*(U.card:ℝ) +
      (b*(1/2^z*U.card) + 1/2^e*U.card + 1/2^e*U.card)) ?_ ?_
    · exact add_le_add le_rfl (add_le_add (add_le_add hb' le_rfl) le_rfl)
    unfold price U
    exact le_of_eq (by ring)
  intro D hd x hk hu
  by_cases hi : Indep v (support D x)
  · exact (ta D x hd hk hu hi (fun _ _ => trivial)).trans (card_le_card
      (inter_subset_inter (subset_union_left) (Subset.refl _)))
  have hs (P) (hp : P ∈ requests g true D x l) : live (plain P) = support D x :=
    equal_support (hits_row _ _ _ _ (req_hits _ _ _ _ _ hp)) ((mem_filter.mp hp).2 rfl)
  by_cases hj : Indep w (support D x)
  · have he : ∀ P ∈ requests g true D x l, E P := fun P hp => by
      unfold E
      rw [hs _ hp]
      exact hi
    exact (tb D x hd hk hu hj he).trans (card_le_card (inter_subset_inter
      (Subset.trans subset_union_left subset_union_right) (Subset.refl _)))
  apply (h'.2.2 D x hd).2.1.trans
  apply card_le_card
  intro P hp
  have hp' := req_hits _ _ _ _ _ hp
  refine mem_inter.mpr ⟨mem_union_right _ (mem_union_right _ (mem_filter.mpr
    ⟨inside hd hk hu (hits_row _ _ _ _ hp'),?_⟩)),hp'⟩
  rw [hs _ hp]
  exact hj

end Cube.Idle
