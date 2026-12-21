import CenterCount
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {w : Fin n → ℤ → ℝ}

theorem hull {T : Finset (Vec n)} {q : Vec n → ℝ} (sub : T ⊆ Icc l u)
    (pos : ∀ x ∈ T, 0 < q x) (norm : ∑ x ∈ T, q x = 1)
    (mean : ∀ j, ∑ x ∈ T, ((A *ᵥ x) j : ℝ) * q x = (b j:ℝ)) :
    ∃ L U, T ⊆ Icc L U ∧ l ≤ L ∧ U ≤ u ∧ Center A L U b := by
  have ne : T.Nonempty := by
    by_contra e
    simp [not_nonempty_iff_eq_empty.mp e] at norm
  choose L hL mn using fun i : Fin n => exists_min_image T (fun x => x i) ne
  choose U hU mx using fun i : Fin n => exists_max_image T (fun x => x i) ne
  let z (i : Fin n) := ∑ x ∈ T, (x i:ℝ)*q x
  refine ⟨fun i => L i i,fun i => U i i,
    fun x hx => mem_Icc.mpr ⟨fun i => mn i x hx,fun i => mx i x hx⟩,
    fun i => (mem_Icc.mp (sub (hL i))).1 i,fun i => (mem_Icc.mp (sub (hU i))).2 i,
    z,?_,?_⟩
  · funext j
    change _ = (b j : ℝ)
    rw [← mean]
    simp only [mulVec,dotProduct,z,liftA,map_apply,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,
      mul_assoc]
    rw [sum_comm]
  intro i
  have lo : ∑ x ∈ T, (L i i:ℝ)*q x = L i i := by rw [← mul_sum,norm,mul_one]
  have hi : ∑ x ∈ T, (U i i:ℝ)*q x = U i i := by rw [← mul_sum,norm,mul_one]
  rcases (mn i _ (hU i)).eq_or_lt with e|e
  · right; refine ⟨e,?_⟩
    refine Eq.trans ?_ lo
    apply sum_congr rfl
    intro x hx
    rw [le_antisymm ((mx i x hx).trans e.ge) (mn i x hx)]
  left
  constructor
  · refine lo.symm.trans_lt (sum_lt_sum (fun x hx =>
      mul_le_mul_of_nonneg_right (Int.cast_le.mpr (mn i x hx)) (pos x hx).le)
      ⟨U i,hU i,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e) (pos _ (hU i))⟩)
  exact lt_of_lt_of_eq (sum_lt_sum (fun x hx =>
    mul_le_mul_of_nonneg_right (Int.cast_le.mpr (mx i x hx)) (pos x hx).le)
    ⟨L i,hL i,mul_lt_mul_of_pos_right (Int.cast_lt.mpr e) (pos _ (hL i))⟩) hi

theorem active (A : Mat r n) (l u : Vec n) (b : Vec r)
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    ∃ L U, l ≤ L ∧ U ≤ u ∧ Center A L U b ∧
      ∀ y ∈ Y, fiber A (Icc L U) y = fiber A (Icc l u) y := by
  let T := (Icc l u).filter (fun x => A *ᵥ x ∈ Y)
  let d (y) := ((fiber A (Icc l u) y).card:ℝ)
  let q (x) := p (A *ᵥ x) / d (A *ᵥ x)
  have dn (y) (hy : y ∈ Y) : 0 < d y := Nat.cast_pos.mpr (card_pos.mpr (ne y hy))
  have qp (x) (hx : x ∈ T) := div_pos (pos _ (mem_filter.mp hx).2) (dn _ (mem_filter.mp hx).2)
  have push (f : Vec r → ℝ) : ∑ x ∈ T, f (A *ᵥ x) * q x = ∑ y ∈ Y, f y * p y := by
    rw [← sum_fiberwise_of_maps_to (s := T) (t := Y) (g := A.mulVec)
      (fun x hx => (mem_filter.mp hx).2)]
    apply sum_congr rfl
    intro y hy
    have eq : fiber A T y = fiber A (Icc l u) y := by
      ext x
      simp only [fiber,T,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hy⟩,h.2⟩⟩
    change ∑ x ∈ fiber A T y, _ = _
    rw [eq,sum_congr rfl (g := fun _ => f y * (p y/d y)) (fun x hx => by
      simp only [q,(mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
    change d y * _ = _
    rw [mul_left_comm,mul_div_cancel₀ _ (dn y hy).ne']
  have qt : ∑ x ∈ T, q x = 1 := by simpa [norm] using push (fun _ => 1)
  obtain ⟨L,U,sub,hL,hU,c⟩ := hull (A := A) (b := b) (q := q)
    (l := l) (u := u) (T := T) (filter_subset _ _) qp qt
    (fun j => (push (fun y => (y j:ℝ))).trans (mean j))
  refine ⟨L,U,hL,hU,c,fun y hy => Subset.antisymm
    (filter_subset_filter _ (Icc_subset_Icc hL hU)) ?_⟩
  intro x hx
  obtain ⟨e,f⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨sub (mem_filter.mpr ⟨e,by rw [f]; exact hy⟩),f⟩

end Mass.Counting
