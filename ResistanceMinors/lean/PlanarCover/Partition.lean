module
public import PlanarCover.BranchSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Lower bounds by partitions with no part larger than half the total. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Strip

variable {k l s t d q : ℕ} {x y : ℝ} {m : ℚ}

/-- The period can depend on the quality of the approximation. -/
def Reaches (k s : ℕ) (x : ℝ) : Prop :=
  ∀ z : ℝ, z < x → ∃ (m : ℚ) (d : ℕ), z < (m:ℝ) ∧ 2 ≤ d ∧
    ∀ i : ℕ, 0 < i → Scaled k s (d*i-2) m

lemma Reaches.bound (h : Reaches k s x) (hk : 0 < k) : x ≤ optimum k := by
  by_contra! z
  obtain ⟨m,d,v,p,u⟩ := h _ z
  obtain ⟨j,b⟩ := exists_nat_gt ((10*optimum k-2*m)/((m:ℝ)-optimum k))
  have l : j ≤ d*(j+2)-2 := by have := Nat.mul_le_mul_right (j+2) p; omega
  have sl := (div_lt_iff₀ (sub_pos.mpr v)).mp
    (b.trans_le (Nat.cast_le.mpr l))
  linarith only [sl,(u (j+2) (by omega)).lower hk le_rfl]

lemma Scaled.relax (h : Scaled k s q m) (p : k ≤ l) : Scaled l s q m := by
  obtain ⟨V,_,_,G,a,b,v,w,u,z⟩ := h
  exact ⟨V,inferInstance,inferInstance,G,a,b,v,⟨fun A B T a b d t =>
    (w.global A B T a b d t).trans p,w.split⟩,u,z⟩

lemma Reaches.relax (h : Reaches k s x) (p : k ≤ l) : Reaches l s x := by
  intro z b
  obtain ⟨m,d,u,v,w⟩ := h z b
  exact ⟨m,d,u,v,fun _ hi => (w _ hi).relax p⟩

theorem Reaches.plus (a : Reaches k s x) (b : Reaches k t y)
    (hk : 2 ≤ k) (cost : s+t ≤ k) : Reaches k (s+t) (x+y) := by
  intro z h
  obtain ⟨m,d,u,v,w⟩ := a ((x-y+z)/2) (by linarith)
  obtain ⟨n,e,g,j,p⟩ := b ((y-x+z)/2) (by linarith)
  refine ⟨m+n,d*e,by push_cast;linarith,?_,?_⟩
  · exact v.trans (Nat.le_mul_of_pos_right _ (by omega))
  intro i hi
  have p' := p (d*i) (by positivity)
  rw [← mul_assoc,mul_comm e d] at p'
  have w' := w (e*i) (by positivity)
  rw [← mul_assoc] at w'
  simpa only [max_self,max_eq_left cost] using w'.parallel p' hk hk

theorem reaches_optimum (two : 2 ≤ s) : Reaches (s+s) s (optimum s) := by
  intro z v
  have h : 0 < optimum s := by linarith only [lower_optimum (show 0 < s by omega)]
  obtain ⟨m,u,w⟩ := exists_rat_btwn (max_lt v h)
  obtain ⟨d,p,j⟩ := series_available (by omega : 0 < s) w
  have pm : 0 < m := by exact_mod_cast (max_lt_iff.mp u).2
  refine ⟨m,d*2,(max_lt_iff.mp u).1,by omega,?_⟩
  intro i hi
  rw [mul_assoc]
  exact (j.repeat_mul two pm p (2*i) (by omega)).scaled two
    ((show 2 ≤ 2*i by omega).trans (Nat.le_mul_of_pos_left _ p))

theorem reaches_two : Reaches 2 1 2 := by
  intro z h
  obtain ⟨r,u⟩ := exists_nat_gt (1/(2-z))
  have v : 1 < r*(2-z) := (div_lt_iff₀ (by linarith)).mp u
  have l : ((r:ℝ)+1)*(2-(c r:ℝ)) ≤ 1 := by exact_mod_cast (c_bounds r).2.2
  refine ⟨c r,2,?_,le_rfl,fun i _ => path (2*i-2) r⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (r:ℝ)+1 by positivity)
  linarith only [v,h,l]

def value (s : ℕ) : ℝ := if s = 1 then 2 else optimum s

lemma part (pos : 0 < s) (small : s+s ≤ k) : Reaches k s (value s) := by
  unfold value
  split
  · subst s
    exact reaches_two.relax small
  · exact (reaches_optimum (by omega)).relax small

lemma combine (L : List ℕ) (nonempty : L ≠ []) (total : L.sum ≤ k)
    (small : ∀ s ∈ L, 0 < s ∧ s+s ≤ k) :
    Reaches k L.sum (L.map value).sum := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    obtain ⟨p,s⟩ := small v List.mem_cons_self
    have x := part p s
    by_cases empty : L = []
    · simpa [empty]
    rw [List.sum_cons] at total
    have y := ih empty (by omega) (fun u hu => small _ (List.mem_cons_of_mem _ hu))
    simpa using x.plus y (by omega) total

theorem partition (L : List ℕ) (hk : 0 < k) (total : L.sum ≤ k)
    (small : ∀ s ∈ L, 0 < s ∧ s+s ≤ k) : (L.map value).sum ≤ optimum k := by
  by_cases empty : L = []
  · simp only [empty,List.map_nil,List.sum_nil]
    linarith only [lower_optimum hk]
  exact (combine L empty total small).bound hk

theorem replicate_bound (hs : 0 < s) (hl : 2 ≤ l) (j : ℕ) :
    (l:ℝ) * optimum s + 2*j ≤ optimum (l*s+j) := by
  let L := List.replicate l s ++ List.replicate j 1
  have big : s+s ≤ l*s+j := by
    have z := Nat.mul_le_mul_right s hl
    omega
  have z := partition (k := l*s+j) L (by omega) (by simp [L]) (by
    intro u h
    rcases List.mem_append.mp h with h|h
    · have e := (List.mem_replicate.mp h).2
      omega
    · have e := (List.mem_replicate.mp h).2
      omega)
  have b : optimum s ≤ value s := by
    unfold value
    split
    · subst s; linarith only [small_optima.1]
    · exact le_rfl
  simp [L,show value 1 = 2 by simp [value]] at z
  linarith only [z,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α := ℝ) l)]

end Cover.Voltage.Parallel
end
