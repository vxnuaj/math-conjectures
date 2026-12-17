import Heft.Phase
import Mathlib.Tactic.Choose

namespace Heft
open Finset

private lemma remainder {m : ℕ} (hm : 0 < m) {x a : ℤ} (hx : 1 ≤ x)
    (h : (m:ℤ) ∣ x - a) :
    (x-1).toNat % m = ((a-1) % m).toNat := by
  have he : (x-1) % (m:ℤ) = (a-1) % m := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,show x-1-(a-1) = x-a by omega]
    exact Int.dvd_iff_emod_eq_zero.mp h
  have hn : 0 ≤ (a-1) % (m:ℤ) := Int.emod_nonneg _ (by omega)
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod,Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg hn,he]

private lemma normalize {m n : ℕ} {a : ℤ} (hm : 0 < m)
    (h : ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ y ≤ n ∧ (m:ℤ) ∣ x-a ∧ (m:ℤ) ∣ y-a) :
    ((a-1) % (m:ℤ)).toNat < m ∧ ((a-1) % (m:ℤ)).toNat + m < n := by
  obtain ⟨x,y,hx,hxy,hy,h1,h2⟩ := h
  have h3 : (m:ℤ) ∣ y-x := by
    rw [show y-x = y-a-(x-a) by omega]
    exact dvd_sub h2 h1
  have := Int.le_of_dvd (by omega) h3
  rw [← remainder hm hx h1]
  exact ⟨Nat.mod_lt _ hm, by have := Nat.mod_le (x-1).toNat m; omega⟩

private lemma class_bound {n m a u : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hu : u < 20) (ha : a < m) (hh : a+m < n) :
    let d : ℝ := 2520/n
    d * lattice ((20*(a:ℝ)+u)*d) (20*m*d) n ≤ (253915366005/40) * (1/(m:ℝ)) := by
  let d : ℝ := 2520/n
  have hd : 0 < d := by unfold d; positivity
  have hd' : (n:ℝ)*d = 2520 := by unfold d; field_simp
  have hu' : (u:ℝ) < 20 := by exact_mod_cast hu
  have ha' : (a:ℝ)+1 ≤ m := by exact_mod_cast ha
  have hh' : (a:ℝ)+m+1 ≤ n := by exact_mod_cast hh
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have low : (20*(a:ℝ)+u)*d ≤ 20*m*d := mul_le_mul_of_nonneg_right (by linarith) hd.le
  have top : (20*(a:ℝ)+u)*d + 20*m*d ≤ 50400 := by
    have h := mul_le_mul_of_nonneg_right
      (show 20*(a:ℝ)+u+20*m ≤ 20*n by linarith) hd.le
    linarith
  have endpt : 50400 ≤ (20*(a:ℝ)+u)*d + n*(20*m*d) := by
    have he : (n:ℝ)*(20*m*d) = 20*m*((n:ℝ)*d) := by ring
    rw [he,hd']
    have hi : 0 ≤ (20*(a:ℝ)+u)*d := by positivity
    linarith
  have hb := lattice_bound (by positivity) (by positivity) low top n endpt
  dsimp only
  apply (mul_le_mul_iff_right₀ (show 0 < (m:ℝ) by positivity)).mp
  rw [show (m:ℝ) * ((253915366005/40) * (1/(m:ℝ))) = (253915366005/40) by field_simp]
  change (m:ℝ) * (d * lattice ((20*(a:ℝ)+u)*d) (20*m*d) n) ≤ _
  linarith

-- Split every covered integer into twenty equal grid cells. Choose one
-- covering class for each integer, retaining the cell index and quotient.
private lemma packing {n r : ℕ} (m a : Fin r → ℕ)
    (hc : ∀ x : ℕ, x < n → ∃ i, x % m i = a i) (d : ℝ) :
    lattice 0 d (20*n) ≤ ∑ i, ∑ u ∈ range 20,
      lattice ((20*(a i:ℝ)+u)*d) (20*m i*d) n := by
  let T := (univ : Finset (Fin r)) ×ˢ (range 20 ×ˢ range n)
  let f (p : Fin r × ℕ × ℕ) : ℝ :=
    W ((20*(a p.1:ℝ)+p.2.1)*d + p.2.2*(20*m p.1*d))
  have he : ∑ p ∈ T, f p = ∑ i, ∑ u ∈ range 20,
      lattice ((20*(a i:ℝ)+u)*d) (20*m i*d) n := by
    simp only [T,sum_product,f,lattice]
  rw [← he]
  let g (p : Fin r × ℕ × ℕ) : ℕ := 20 * (a p.1 + m p.1*p.2.2) + p.2.1
  have cov (x : ℕ) (hx : x ∈ range (20*n)) : ∃ p ∈ T, g p = x := by
    rw [mem_range] at hx
    obtain ⟨i,hi⟩ := hc (x/20) (by omega)
    refine ⟨(i,x%20,x/20/m i),mem_product.mpr ⟨mem_univ _,mem_product.mpr
      ⟨mem_range.mpr (by dsimp; omega),mem_range.mpr ((Nat.div_le_self _ _).trans_lt (by omega))⟩⟩,?_⟩
    dsimp [g]
    rw [← hi,Nat.mod_add_div,Nat.div_add_mod]
  -- Use a subtype so even the empty index type needs no default element.
  let D := range (20*n)
  choose w hw heq using fun x : ↥D => cov x.val x.property
  let U := D.attach.image w
  have sub : U ⊆ T := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    exact hw x
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => nonneg _))
  symm
  apply sum_bij (fun p _ => g p)
  · intro p hp
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    rw [heq]; exact x.property
  · intro p hp q hq he'
    obtain ⟨x,_,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,rfl⟩ := mem_image.mp hq
    rw [heq,heq] at he'
    exact congrArg w (Subtype.ext he')
  · intro x hx
    exact ⟨w ⟨x,hx⟩,mem_image.mpr ⟨⟨x,hx⟩,mem_attach _ _,rfl⟩,heq ⟨x,hx⟩⟩
  · intro p _
    unfold f g
    congr 1
    push_cast
    ring

theorem stronger
    (n r : ℕ) (hn : 0 < n) (m : Fin r → ℕ) (a : Fin r → ℤ)
    (hm : ∀ i, 0 < m i)
    (cover : ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ) → ∃ i : Fin r, (m i : ℤ) ∣ x - a i)
    (twoHits : ∀ i : Fin r, ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ y ≤ (n : ℤ) ∧
      (m i : ℤ) ∣ x - a i ∧ (m i : ℤ) ∣ y - a i) :
    (12551040 : ℝ) / 12794929 ≤ ∑ i : Fin r, (1 : ℝ) / (m i : ℝ) := by
  let b (i : Fin r) := ((a i-1) % (m i:ℤ)).toNat
  have hb (i) : b i < m i ∧ b i + m i < n := normalize (hm i) (twoHits i)
  have hc (x : ℕ) (hx : x < n) : ∃ i, x % m i = b i := by
    obtain ⟨i,hi⟩ := cover (x+1) (by omega) (by omega)
    exact ⟨i,by simpa [b] using remainder (hm i) (by omega) hi⟩
  let d : ℝ := 2520/n
  have h := mul_le_mul_of_nonneg_left (packing m b hc d) (by unfold d; positivity : 0 ≤ d)
  have hgrid : d*lattice 0 d (20*n) = 124537694400 := grid n hn
  rw [hgrid,mul_sum] at h
  have bound : (124537694400:ℝ) ≤ (253915366005/2) * ∑ i, (1:ℝ) / m i := by
    rw [mul_sum]
    refine h.trans (sum_le_sum fun i _ => ?_)
    rw [mul_sum]
    have h1 := sum_le_sum (s:=range 20) (fun u hu =>
      class_bound hn (hm i) (mem_range.mp hu) (hb i).1 (hb i).2)
    refine h1.trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  linarith

theorem restricted_cover_heft
    (n r : ℕ) (hn : 0 < n) (m : Fin r → ℕ) (a : Fin r → ℤ)
    (hm : ∀ i, 0 < m i)
    (cover : ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ) → ∃ i : Fin r, (m i : ℤ) ∣ x - a i)
    (twoHits : ∀ i : Fin r, ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ y ≤ (n : ℤ) ∧
      (m i : ℤ) ∣ x - a i ∧ (m i : ℤ) ∣ y - a i) :
    (19611 : ℝ) / 20000 ≤ ∑ i : Fin r, (1 : ℝ) / (m i : ℝ) := by
  linarith [stronger n r hn m a hm cover twoHits]

theorem no_light_cover (n r : ℕ) (hn : 0 < n) (m : Fin r → ℕ) (a : Fin r → ℤ)
    (hm : ∀ i, 0 < m i)
    (cover : ∀ x : ℤ, 1 ≤ x → x ≤ (n : ℤ) → ∃ i : Fin r, (m i : ℤ) ∣ x - a i)
    (twoHits : ∀ i : Fin r, ∃ x y : ℤ, 1 ≤ x ∧ x < y ∧ y ≤ (n : ℤ) ∧
      (m i : ℤ) ∣ x - a i ∧ (m i : ℤ) ∣ y - a i) :
    ¬ ∑ i : Fin r, (1 : ℝ) / (m i : ℝ) < 49/50 := by
  linarith [restricted_cover_heft n r hn m a hm cover twoHits]
end Heft
