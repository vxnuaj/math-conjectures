module
public import PlanarCover.Currents
/-! Coarea bounds on the sum of the largest incoming currents. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {A B X P Q D : Finset V} {f : V → ℚ} {x y : V} {t : ℚ} {r : V → ℕ} {k : ℕ}

def crossings (G : V → Finset V) (f : V → ℚ) (x y : V) (t : ℚ) : ℚ :=
  if y ∈ G x ∧ t ≤ f x ∧ f y < t then 1 else 0

lemma cross_pos : 0 < crossings G f x y t ↔ y ∈ G x ∧ t ≤ f x ∧ f y < t := by
  unfold crossings
  split <;> simp_all

lemma avg_cross (d : Levels f) (G : V → Finset V) (x y : V) :
    d.avg (crossings G f x y) = flow G f x y := by
  by_cases h : y ∈ G x
  · unfold crossings
    simpa [flow,h] using d.descend x y
  simp [crossings,flow,h,Levels.avg]

def down (G : V → Finset V) (f : V → ℚ) (x : V) := (G x).filter (fun y => f y < f x)

def rich (G : V → Finset V) (B : Finset V) (f : V → ℚ) (x : V) :=
  adj G B x ∨ 3 ≤ (down G f x).card

lemma rich_low (h : Solved G X A B f) (a : rich G B f x) (e : f x < t) :
    adj G B x ∨ 3 ≤ (G x ∩ low X f t).card := by
  refine a.imp_right (fun b => b.trans (card_le_card ?_))
  intro y hy
  obtain ⟨m,i⟩ := mem_filter.mp hy
  exact mem_inter.mpr ⟨m,mem_filter.mpr ⟨h.supp x m,i.trans e⟩⟩

lemma poor_high (h : Solved G X A B f) (o : Ranked G X A B r)
    (i : x ∈ interior X A B) (n : ¬rich G B f x) (e : t ≤ f x) :
    adj G A x ∨ 3 ≤ (G x ∩ high X f t).card := by
  rcases o x i with u|u|m
  · exact .inl u
  · exact False.elim (n (.inl u))
  right
  have a : (G x ∩ prior X r x).card ≤ (G x ∩ high X f t).card + (down G f x).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro y hy
    have g := (mem_inter.mp hy).1
    rcases le_or_gt t (f y) with j|j
    · exact mem_union_left _ (mem_inter.mpr ⟨g,mem_filter.mpr ⟨h.supp _ g,j⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨g,lt_of_lt_of_le j e⟩)
  have b : ¬3 ≤ (down G f x).card := fun l => n (.inr l)
  omega

variable [Fintype V]

lemma count_positive (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) (d : Parts G X A B P Q)
    {u : V → ℚ} {a : ℚ} (na : 0 ≤ a) (mx : ∀ x ∈ D, u x ≤ a)
    (charge : ∀ x ∈ D, 0 < u x → x ∈ P ∧ x ∉ A ∧ adj G Q x ∧ (adj G A x ∨ 3 ≤ (G x ∩ P).card)) :
    ∑ x ∈ D, u x ≤ a * (6*k) := by
  let M := D.filter fun x => 0 < u x
  have n : M.card ≤ 6*k := large_boundary cl.2 cl.1 th h.ca h.na d.cp d.cq d.left d.disj
    (o.side cl.2 d) (fun x m => charge x (mem_filter.mp m).1 (mem_filter.mp m).2)
  have z : (M.card:ℚ) ≤ 6*k := by exact_mod_cast n
  calc
    _ ≤ ∑ x ∈ D, if 0 < u x then a else 0 := by
      refine sum_le_sum fun x i => ?_
      split
      · exact mx x i
      exact not_lt.mp (by assumption)
    _ = (M.card:ℚ)*a := by rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ a*(6*k) := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left z na

lemma rich_sum (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) (i : D ⊆ interior X A B) (j : ∀ x ∈ D, rich G B f x) :
    ∑ x ∈ D, incoming G f x ≤ 6*k := by
  obtain ⟨d⟩ := levels h.range
  let w := fun x => crossings G f (parent G f x) x
  have z (x) : incoming G f x = d.avg (w x) := (avg_cross d G _ _).symm
  simp only [z,← d.exchange]
  refine le_trans (d.mono (v := fun _ => 6*k) ?_) (d.const _).le
  intro t ht
  have g := h.level (d.bound t ht).1 (d.bound t ht).2
  have m (x) (_ : x ∈ D) : w x t ≤ 1 := by unfold w crossings; split <;> norm_num
  rw [← one_mul (6*(k:ℚ))]
  refine count_positive h.dual o.flip cl th g.flip (by norm_num) m ?_
  intro x hx l
  obtain ⟨a,_,b⟩ := inside.mp (i hx)
  obtain ⟨e,s,v⟩ := cross_pos.mp l
  exact ⟨mem_filter.mpr ⟨a,v⟩,b,⟨parent G f x,mem_filter.mpr
    ⟨h.supp _ ((cl.2 _ _).mp e),s⟩,e⟩,rich_low h (j x hx) v⟩

lemma poor_sum (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) (i : D ⊆ interior X A B) (j : ∀ x ∈ D, ¬rich G B f x) :
    ∑ x ∈ D, incoming G f x ≤ 2*(6*k) := by
  obtain ⟨d⟩ := levels h.range
  let w := fun x t => ∑ y, crossings G f x y t
  have z (x) (hx : x ∈ D) : incoming G f x ≤ d.avg (w x) := by
    unfold w
    rw [d.exchange univ (crossings G f x)]
    simp only [avg_cross]
    exact incoming_le h (i hx)
  refine le_trans (sum_le_sum z) ?_
  rw [← d.exchange]
  refine le_trans (d.mono (v := fun _ => 2*(6*k)) ?_) (d.const _).le
  intro t ht
  have g := h.level (d.bound t ht).1 (d.bound t ht).2
  have m (x) (hx : x ∈ D) : w x t ≤ 2 := by
    have n : ¬3 ≤ (down G f x).card := fun l => j x hx (.inr l)
    have a : (down G f x).card ≤ 2 := by omega
    let Z := univ.filter fun y => y ∈ G x ∧ t ≤ f x ∧ f y < t
    have e : Z ⊆ down G f x := by
      intro y hy
      obtain ⟨r,s,l⟩ := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨r,lt_of_lt_of_le l s⟩
    have b : (Z.card:ℚ) ≤ 2 := by exact_mod_cast (card_le_card e).trans a
    simpa only [w,crossings,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using b
  refine count_positive h o cl th g (by norm_num) m ?_
  intro x hx l
  have exist : ∃ y, 0 < crossings G f x y t := by
    by_contra! r'
    exact l.not_ge (sum_nonpos (fun y _ => r' y))
  obtain ⟨y,v⟩ := exist
  obtain ⟨a,b,_⟩ := inside.mp (i hx)
  obtain ⟨e,s,u⟩ := cross_pos.mp v
  exact ⟨mem_filter.mpr ⟨a,s⟩,b,⟨y,mem_filter.mpr ⟨h.supp _ e,u⟩,(cl.2 _ _).mp e⟩,
    poor_high h o (i hx) (j x hx) s⟩

theorem maximal_current (h : Solved G X A B f) (o : Ranked G X A B r)
    (cl : Clean G) (th : Thin G k) :
    ∑ x ∈ interior X A B, incoming G f x ≤ 18*k := by
  classical
  let D := (interior X A B).filter (rich G B f)
  have a := rich_sum h o cl th (D := D) (filter_subset _ _) (fun _ e => (mem_filter.mp e).2)
  have b := poor_sum h o cl th (D := interior X A B \ D) sdiff_subset
    (fun _ e j => (mem_sdiff.mp e).2 (mem_filter.mpr ⟨(mem_sdiff.mp e).1,j⟩))
  rw [← sum_sdiff (show D ⊆ interior X A B from filter_subset _ _)]
  linarith only [a,b]

end Cover.Voltage.Slabs
end

