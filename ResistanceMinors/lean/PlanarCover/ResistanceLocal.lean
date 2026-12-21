module
public import PlanarCover.ResistanceComponents
/-! Local free cost as a real minimum. Trial budgets continue to
count each active edge twice. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Five
open Finset
variable {V : Type} [DecidableEq V] {G : V → Finset V}
    {U A B C H Z W : Finset V} {a : V}

def region (G : V → Finset V) (U A B : Finset V) (x : V) :=
  (G x).filter (active U A B x)

lemma region_sym (s : Sym G) (U A B : Finset V) : Sym (region G U A B) :=
  fun x y => by simp only [region,mem_filter,symm_active U A B x y,s x y]

variable [Fintype V]

lemma region_cost (G : V → Finset V) (U A B : Finset V) (f : V → ℚ) :
    E (region G U A B) f = total G (bill U A B f) := by simp only [E,region,sum_filter,total,bill]

def localCosts (G : V → Finset V) (U A B : Finset V) : Set ℝ :=
  {v | ∃ f, Wired.Trial A B f ∧ dir (region G U A B) f = v}

def localValue (G : V → Finset V) (U A B : Finset V) : ℝ := sInf (localCosts G U A B)

lemma costs_bdd (G : V → Finset V) (U A B : Finset V) :
    BddBelow (localCosts G U A B) := by
  refine ⟨0,?_⟩
  rintro _ ⟨f,_,rfl⟩
  exact dir_nonneg _ _

lemma local_nonneg (G : V → Finset V) (U A B : Finset V) : 0 ≤ localValue G U A B := by
  by_cases h : (localCosts G U A B).Nonempty
  · refine le_csInf h ?_
    rintro _ ⟨f,_,rfl⟩
    exact dir_nonneg _ _
  simp [localValue,Set.not_nonempty_iff_eq_empty.mp h]

omit [DecidableEq V] [Fintype V] in
lemma cast_fixed {f : V → ℚ} (h : Slabs.Fixed A B f) :
    Wired.Trial A B (fun x => (f x : ℝ)) := by
  refine ⟨⟨fun x i => by simp [h.one x i],fun x i => by simp [h.zero x i]⟩,?_⟩
  intro x
  exact ⟨by exact_mod_cast (h.range x).1,by exact_mod_cast (h.range x).2⟩

lemma trial_le {M : ℚ} (h : Trial G U A B M) :
    localValue G U A B ≤ (M:ℝ)/2 := by
  obtain ⟨f,c,u,v,e⟩ := h
  have r := cast_fixed (show Slabs.Fixed A B f from ⟨u,v,c⟩)
  refine le_trans (csInf_le (costs_bdd G U A B) ⟨_,r,rfl⟩) ?_
  rw [dir,← cast_energy,region_cost]
  exact div_le_div_of_nonneg_right (Rat.cast_le.mpr e) (by norm_num)

theorem local_minimum (s : Sym G) (d : Disjoint A B) (U : Finset V) :
    IsLeast (localCosts G U A B) (localValue G U A B) ∧
    ∃ M : ℚ, Trial G U A B M ∧ localValue G U A B = (M:ℝ)/2 := by
  let D := region G U A B
  have sym : Sym D := region_sym s _ _ _
  obtain ⟨f,c,h⟩ := Wired.solve_components sym d
  let g : V → ℝ := fun x => f x
  have r : IsLeast (localCosts G U A B) (dir D g) := by
    refine ⟨⟨g,cast_fixed c,rfl⟩,?_⟩
    rintro _ ⟨v,t,rfl⟩
    exact h.optimal sym t.toBoundary
  have z : localValue G U A B = dir D g := r.csInf_eq
  refine ⟨z.symm ▸ r, E D f,⟨f,c.range,c.one,c.zero,?_⟩,?_⟩
  · exact (region_cost _ _ _ _ _).symm.le
  rw [z,cast_energy]
  rfl

theorem local_swap (s : Sym G) (d : Disjoint A B) (U : Finset V) :
    localValue G U A B = localValue G U B A := by
  obtain ⟨m,p,i⟩ := (local_minimum s d U).2
  obtain ⟨n,q,j⟩ := (local_minimum s d.symm U).2
  exact le_antisymm ((trial_le q.swap).trans_eq j.symm) ((trial_le p.swap).trans_eq i.symm)

theorem source_union (s : Sym G) (d : Disjoint A B) (e : Disjoint C B) (U : Finset V) :
    localValue G U (A ∪ C) B ≤ localValue G U A B + localValue G U C B := by
  obtain ⟨m,p,i⟩ := (local_minimum s d U).2
  obtain ⟨n,q,j⟩ := (local_minimum s e U).2
  rw [i,j,← add_div,← Rat.cast_add]
  exact trial_le (p.union q)

theorem sink_union (s : Sym G) (d : Disjoint A B) (e : Disjoint A C) (U : Finset V) :
    localValue G U A (B ∪ C) ≤ localValue G U A B + localValue G U A C := by
  rw [local_swap s (disjoint_union_right.mpr ⟨d,e⟩),local_swap s d,local_swap s e]
  exact source_union s d.symm e.symm U

theorem detour_value (sym : Sym G) (ex : Excludes G 3) (au : a ∉ U) (ab : a ∉ B)
    (ub : Disjoint U B) (cb : conn G B) (p : Bridge G {a} B Z)
    (zu : Disjoint Z U) (hb : H ⊆ B) :
    localValue G U {a} H ≤ (1+(H.card:ℝ))/2 := by
  simpa using trial_le (detour sym ex au ab ub cb p zu hb)

theorem blocked_value (sym : Sym G) (ex : Excludes G 3)
    (au : a ∉ U) (ab : a ∉ B) (ub : Disjoint U B) (cb : conn G B)
    (p : Bridge G {a} B Z) (zu : Disjoint Z U)
    (q : Bridge G {a} B W) (wu : Disjoint W U) (zw : Disjoint Z W) :
    localValue G U {a} B = 0 := by
  refine le_antisymm ?_ (local_nonneg ..)
  simpa using trial_le (blocked sym ex au ab ub cb p zu q wu zw)

theorem blocked_subset (sym : Sym G) (ex : Excludes G 3)
    (au : a ∉ U) (ab : a ∉ B) (ub : Disjoint U B) (cb : conn G B)
    (p : Bridge G {a} B Z) (zu : Disjoint Z U)
    (q : Bridge G {a} B W) (wu : Disjoint W U) (zw : Disjoint Z W) (hb : H ⊆ B) :
    localValue G U {a} H = 0 := by
  obtain ⟨C,r⟩ := reach G U a B
  have z : Trial G U {a} H 0 := by
    refine r.zero sym au ab ub hb fun x e => ?_
    exact no_three sym ex r.con cb (r.away ab ub) (r.lift p zu) (r.lift q wu)
      (r.exit ub e) zw (by simpa using disjoint_left.mp zu.symm e.1)
      (by simpa using disjoint_left.mp wu.symm e.1)
  refine le_antisymm ?_ (local_nonneg ..)
  simpa using trial_le z

end Cover.Voltage.Five
end
