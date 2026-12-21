import SmallCaps.FirstCases

/-! Direct formulations of the Boolean class comparison and distance
estimates in terms of the supremum over signs. -/

noncomputable section
namespace SmallCaps.Chow

variable {θ p : ℝ} {n : ℕ} {f g : Cube n → ℝ}

theorem sign_lub (ht : 0 < θ) : IsLUB (RelaxSet θ) (sSup (Fset θ)) := by
  obtain ⟨z,hz⟩ := all_lub ht
  obtain ⟨hl,hr,_⟩ := good_inclusions θ
  have hn : (Fset θ).Nonempty :=
    ⟨_,0,fun _ => 1,by simp [boolean],fun i => Fin.elim0 i,rfl⟩
  rw [(hz _ hl hr).csSup_eq hn]
  exact hz _ (hl.trans hr) (Set.Subset.refl _)

theorem class_values (ht : 0 < θ) :
    let z := sSup (Fset θ)
    0 < z ∧
    ∀ S ∈ ({GoodSet θ, Fset θ, RelaxSet θ, influenceSet θ, monotoneSet θ} : Set (Set ℝ)),
      IsLUB S z ∧ (z ∈ S ↔ z ∈ Fset θ) := by
  have hz := sign_lub ht
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := good_inclusions θ
  refine ⟨lub_pos ht hz,fun S hS => ?_⟩
  have inc : GoodSet θ ⊆ S ∧ S ⊆ RelaxSet θ := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
    rcases hS with rfl|rfl|rfl|rfl|rfl
    · exact ⟨Set.Subset.refl _,h₁.trans h₂⟩
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₁.trans h₂,Set.Subset.refl _⟩
    · exact ⟨h₃.trans h₄,h₅.trans h₂⟩
    · exact ⟨h₃,h₄.trans (h₅.trans h₂)⟩
  have ha := all_attain ht inc.1 inc.2 (sSup (Fset θ))
  have hb := all_attain ht h₁ h₂ (sSup (Fset θ))
  have he := ha.2.trans hb.2.symm
  refine ⟨ha.1.mpr hz, ?_⟩
  exact ⟨fun h => (he.mp ⟨h,(ha.1.mpr hz).1⟩).1,
    fun h => (he.mpr ⟨h,(hb.1.mpr hz).1⟩).1⟩

theorem class_maximizer (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ)
    (he : W f = sSup (Fset θ)) :
    (∃ w : Fin n → ℤ, ∀ x, 0 < f x * lin (head w) x ∧ f x = sg (lin (head w) x)) ∧
    E f = 0 ∧ (∃ d, Good (f ∘ reflect d)) ∧ ∀ i, influence f i = |coeff f i| := by
  have hz : W f ∈ upperBounds (RelaxSet θ) := he.symm ▸ (sign_lub ht).1
  obtain ⟨d,hg,hz₀,_⟩ := optimal_good ht hf hc hz
  exact ⟨strict_max ht hf hc hz,hz₀,⟨d,hg⟩,optimal_influence ht hf hc hz⟩

theorem value_deficits (ht : 0 < θ) (hf : bounded f) (hc : cap (coeff f) θ) :
    (∀ p > 0, p * (1 - E (fun x => |f x|)) ≤ θ →
      W f + (1 - E (fun x => |f x|))^2 * sSup (Fset p) ≤ sSup (Fset θ)) ∧
    (∀ g : Cube n → ℝ, bounded g → cap (coeff g) θ →
      sSup (Fset θ) * (l1 f g)^2 ≤
        2*(sSup (Fset θ) - W f) + 2*(sSup (Fset θ) - W g) + distanceSq f g) := by
  refine ⟨fun p hp hs => ?_,fun _ hg hd => inverse_chow ht (sign_lub ht) hf hc hg hd⟩
  have he : spare f = 1 - E (fun x => |f x|) := by rw [spare,E_sub,E_const]
  rw [← he]
  exact spare_gain hf hc (sign_lub ht).1 hp (by rwa [mul_comm,he]) (sign_lub hp)

/-- The two opposite constant signs are feasible at every positive cap.
Their signed correlations agree, but their distance is positive. -/
theorem deficits_essential (ht : 0 < θ) :
    let f : Cube 1 → ℝ := fun _ => 1
    let g : Cube 1 → ℝ := fun _ => -1
    boolean f ∧ boolean g ∧ cap (coeff f) θ ∧ cap (coeff g) θ ∧
    distanceSq f g = 0 ∧ l1 f g = 2 ∧
    distanceSq f g < sSup (Fset θ) * l1 f g ^ 2 := by
  have h (v : ℝ) (i : Fin 1) : coeff (fun _ => v) i = 0 := by
    rw [coeff,E_mul,X_mean,mul_zero]
  have he : l1 (fun _ : Cube 1 => 1) (fun _ => -1) = 2 := by
    norm_num [l1,E_const]
  have hp := (class_values ht).1
  simp [boolean,cap,distanceSq,h,he,ht.le,hp]

end SmallCaps.Chow
