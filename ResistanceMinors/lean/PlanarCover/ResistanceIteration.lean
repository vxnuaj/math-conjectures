module
public import PlanarCover.ResistanceEnergy
/-! The paper's arbitrary real per-layer budget and the interval
constraint in the free-energy estimate. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Wired
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
    {A B F H : Finset V} {k : ℕ}

structure Trial (A B : Finset V) (f : V → ℝ) : Prop extends Boundary A B f where
  bound : ∀ x, 0 ≤ f x ∧ f x ≤ 1

/-- The tag sum counts both orientations of every direct contact. -/
theorem free_unit (sc : SimpleConnected G) (th : Thin G k)
    (ca : conn G A) (cb : conn G B) (nb : B.Nonempty) (dis : Disjoint A B)
    (fr : Rim G A B F) (hr : Rim G B A H) (fk : F.card ≤ k) (hk : H.card ≤ k) :
    ∃ f, Trial A B f ∧ dir G f - (total G (tag A B):ℝ)/2 ≤ (k:ℝ)^2 := by
  obtain ⟨z,a,b,e⟩ := wired G sc th A B F H ca cb nb dis fr hr fk hk
  have bound : E G z - total G (tag A B) ≤ 2*(k:ℚ)^2 := by
    simpa only [total,free,E,sum_sub_distrib] using e
  have m : (E G z:ℝ) - (total G (tag A B):ℝ) ≤ 2*(k:ℝ)^2 := by exact_mod_cast bound
  let g := fun x => (z x : ℝ)
  have d : Boundary A B g := ⟨fun x i => by simp [g,a x i], fun x i => by simp [g,b x i]⟩
  obtain ⟨u,v,l⟩ := clip_trial G d
  refine ⟨clip ∘ g,⟨u,v⟩,?_⟩
  rw [cast_energy] at m
  change realE G g - _ ≤ _ at m
  unfold dir at l ⊢
  linarith only [l,m]

def LayerBudget (G : V → Finset V) (k : ℕ) (b : ℝ) : Prop :=
  ∀ A B F H : Finset V, conn G A → A.Nonempty → conn G B → B.Nonempty → Disjoint A B →
    Rim G A ∅ F → Rim G B ∅ H → F.card ≤ k → H.card ≤ k →
    ∃ f, Trial A B f ∧ dir G f ≤ b

theorem iterate (sc : SimpleConnected G) (th : Thin G k) (hk : 1 ≤ k)
    {b : ℝ} (budget : LayerBudget G k b) : Compared G b := by
  intro u v ne
  have r : 0 < resistance G u v := inv_pos.mpr (capacity_pos sc ne)
  rw [← div_le_iff₀ r]
  by_contra! bad
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn bad
  obtain ⟨j,_,t⟩ := budget {u} {v} {u} {v} (one G _) (singleton_nonempty _)
    (one G _) (singleton_nonempty _) (by simpa using ne)
    (fun _ i _ _ _ _ => i) (fun _ i _ _ _ _ => i) (by simpa using hk) (by simpa using hk)
  have pos : (0:ℚ) ≤ q := by exact_mod_cast (dir_nonneg G j).trans (t.trans lo.le)
  have bound : PerLayer G k (2*q) := by
    intro A B F H ca cb nb d fr hr fk ak
    rcases A.eq_empty_or_nonempty with e | na
    · refine ⟨fun _ => 0,?_,fun _ _ => rfl,?_⟩
      · simp [e]
      simpa [E] using (mul_nonneg (show (0:ℚ) ≤ 2 by norm_num) pos)
    obtain ⟨g,w,a⟩ := budget A B F H ca na cb nb d fr hr fk ak
    obtain ⟨f,p,h⟩ := solve sc na d
    refine ⟨f,p.one,p.zero,?_⟩
    have l := (h.minimum sc na w.toBoundary).1.trans (a.trans lo.le)
    have y : (E G f:ℝ) ≤ 2*(q:ℝ) := by
      rw [cast_energy]
      unfold dir at l
      linarith only [l]
    exact_mod_cast y
  exact hi.not_ge ((div_le_iff₀ r).mpr (real_of_ratio sc (by_layers G sc th hk bound) u v ne))

end Cover.Voltage.Wired
end
