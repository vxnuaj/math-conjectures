import RankEntropy
noncomputable section
open Matrix Finset Real
open scoped Matrix
namespace Mass.Counting
variable {r n : ℕ} {A : Mat r n} {l u : Vec n} {b : Vec r} {w : Fin n → ℤ → ℝ}

theorem weightedRankJensen (tu : A.IsTotallyUnimodular) (s : ∀ i, Site (w i) (l i) (u i))
    (Y : Finset (Vec r)) (p : Vec r → ℝ) (pos : ∀ y ∈ Y, 0 < p y)
    (norm : ∑ y ∈ Y, p y = 1) (mean : ∀ j, ∑ y ∈ Y, (y j:ℝ) * p y = (b j:ℝ))
    (ne : ∀ y ∈ Y, (fiber A (Icc l u) y).Nonempty) :
    0 < count A l u w b ∧ exp (∑ y ∈ Y, log (count A l u w y) * p y) ≤
      (2*√constant)^(liftA A).rank * count A l u w b := by
  obtain ⟨f,h⟩ := selectRows A
  let M := A.submatrix f id
  let F := fun y : Vec r => y ∘ f
  let T := Y.image F
  let q (z) := ∑ y ∈ Y.filter (fun y => F y = z), p y
  have eq (g : Vec (liftA A).rank → ℝ) :
      ∑ z ∈ T, g z * q z = ∑ y ∈ Y, g (F y) * p y := by
    rw [← sum_fiberwise_of_maps_to (s := Y) (t := T) (g := F)
      (fun y hy => mem_image_of_mem _ hy) (fun y => g (F y)*p y)]
    apply sum_congr rfl
    intro z _
    simp only [q,mul_sum]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  have nn (z) (hz : z ∈ T) : 0 < q z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact sum_pos (fun x hx => pos _ (mem_filter.mp hx).1) ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
  have tot : ∑ z ∈ T, q z = 1 := by simpa only [one_mul,norm] using eq (fun _ => 1)
  have me (i) : ∑ z ∈ T, (z i:ℝ)*q z = (F b i:ℝ) :=
    (eq (fun z => (z i:ℝ))).trans (mean (f i))
  have ce (y) (hy : (fiber A (Icc l u) y).Nonempty) :
      fiber M (Icc l u) (F y) = fiber A (Icc l u) y := by
    obtain ⟨x,hx⟩ := hy
    rw [← (mem_filter.mp hx).2]
    change fiber M _ (M *ᵥ x) = _
    simp only [fiber,M,h]
  have nz (z) (hz : z ∈ T) : (fiber M (Icc l u) z).Nonempty := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    rw [ce y (ne y hy)]; exact ne y hy
  have pn := (shifted tu s Y p pos norm mean ne).1
  have cb : (fiber A (Icc l u) b).Nonempty := by
    by_contra e
    simp [count,not_nonempty_iff_eq_empty.mp e] at pn
  have E := (weightedJensen (tu.submatrix f id) s T q nn tot me nz).2
  change exp (∑ z ∈ T, log (count M l u w z) * q z) ≤ _ * count M l u w (F b) at E
  rw [eq (fun z => log (count M l u w z)),count,ce b cb] at E
  refine ⟨pn,le_trans (le_of_eq ?_) E⟩
  congr 1
  exact sum_congr rfl fun y hy => by rw [count,count,ce y (ne y hy)]

end Mass.Counting
