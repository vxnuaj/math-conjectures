import SmallCaps.Numerical

noncomputable section
namespace SmallCaps
open Finset Real

/-- The two formulas in the indexing of the original question.
The sign equation uses an actual Gaussian integral. Both admissible sets
range over every finite dimension, with the small cap fixed first. -/
theorem original_formulas :
    ∀ N : ℕ, 28002 ≤ N → Odd N →
      let m := N - 2
      (∀ β : ℝ, 1 / √(N:ℝ) ≤ β → β < 1 / √(m:ℝ) →
        let A := E fun x : Cube m => gaussian (fun z => |β * walk x + √(1 - m*β^2) * z|)
        let K := {v : ℝ | ∃ n, ∃ a : Vec n,
          ((∑ i, a i ^ 2) = 1 ∧ ∀ i, |a i| ≤ β) ∧ E (fun x => |lin a x|) = v}
        IsLUB K (max (√(N:ℝ) * u N) A) ∧
        (sSup K ∈ K ↔ A ≤ √(N:ℝ) * u N) ∧
        ∀ {n : ℕ} (a : Vec n), (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ β) →
          (E (fun x => |lin a x|) = sSup K ↔ flat N a ∧ A ≤ √(N:ℝ) * u N)) ∧
      (∀ θ : ℝ, u N ≤ θ → θ < u m →
        let equation := fun t : ℝ => 0 < t ∧
          E (fun x : Cube m => gaussian (fun z => walk x * sg (t * walk x + z))) = m*θ
        (∃! t, equation t) ∧
        ∀ t, equation t →
          let B := m * θ^2 + (2 * E fun x : Cube m => φ (t * walk x))^2
          let F := {v : ℝ | ∃ n, ∃ f : Cube n → ℝ,
            (∀ x, |f x| = 1) ∧ (∀ i, |coeff f i| ≤ θ) ∧ (∑ i, coeff f i ^ 2) = v}
          let L := max ((√(N:ℝ) * u N)^2) B
          IsLUB F L ∧ (L ∈ F ↔ B ≤ (√(N:ℝ) * u N)^2) ∧
          IsLUB (GoodSet θ) L ∧ (L ∈ GoodSet θ ↔ B ≤ (√(N:ℝ) * u N)^2) ∧
          IsLUB (RelaxSet θ) L ∧ (L ∈ RelaxSet θ ↔ B ≤ (√(N:ℝ) * u N)^2) ∧
          ∀ {n : ℕ} (f : Cube n → ℝ), (∀ x, |f x| ≤ 1) → (∀ i, |coeff f i| ≤ θ) →
            (∑ i, coeff f i ^ 2) ≤ L ∧
            ((∑ i, coeff f i ^ 2) = L ↔ majority N f ∧ B ≤ (√(N:ℝ) * u N)^2)) := by
  intro N hN ho
  let m := N - 2
  have hm : 28000 ≤ m := by unfold m; omega
  have hNe : m+2 = N := by unfold m; omega
  have hm' : Odd m := by
    obtain ⟨k,hk⟩ := ho
    exact ⟨k-1, by omega⟩
  obtain ⟨hk,hf⟩ := explicit_both hm' hm
  dsimp only
  change (∀ β : ℝ, _ → β < 1 / √(m:ℝ) → _) ∧ _
  constructor
  · intro β hb hb'
    obtain ⟨hl,ha,he⟩ := (hk β ⟨by rwa [hNe],hb'⟩).1
    rw [hNe] at hl ha he
    have hs : sSup (Kset β) = max (M N) (G m β) := hl.csSup_eq (by
      exact ⟨M N, by rw [← hNe]; exact flatExists hm' ⟨by rwa [hNe],hb'⟩⟩)
    refine ⟨hl,?_,fun a hu hc => ?_⟩
    · exact hs.symm ▸ ha
    exact (congrArg (moment a = ·) hs).to_iff.trans (he a ⟨hu,hc⟩)
  intro θ ht ht'
  obtain ⟨⟨t,hs,hu⟩,hp,_⟩ := hf θ ⟨by rwa [hNe],ht'⟩
  refine ⟨⟨t,(slope_sign_iff m θ t).mp hs,fun z hz =>
    hu z ((slope_sign_iff m θ z).mpr hz)⟩, fun z hz => ?_⟩
  obtain ⟨hl,ha,hs',he⟩ := hp z ((slope_sign_iff m θ z).mpr hz)
  rw [hNe] at hl ha hs' he
  have hi := (good_inclusions θ).1.trans (good_inclusions θ).2.1
  have hg := hs' _ (Set.Subset.refl _) hi
  have hr := hs' _ hi (Set.Subset.refl _)
  exact ⟨hl,ha,hg.1,hg.2,hr.1,hr.2,he⟩

end SmallCaps
