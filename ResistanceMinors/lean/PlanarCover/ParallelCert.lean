module
public import PlanarCover.ParallelEnergy
public import PlanarCover.PowerLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Rational common-length certificates which add under parallel union. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Parallel
open Finset Five Strip Sum

variable {V U : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]

lemma merge_exists (G : V → Finset V) (a b : V) (H : U → Finset U) (c d : U)
    (ab : a ≠ b) (cd : c ≠ d) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (K : W → Finset W) (f : V → W) (g : U → W), Merge G a b H c d K f g := by
  classical
  let W := V ⊕ {y : U // y ≠ c ∧ y ≠ d}
  let f : V → W := inl
  let g (y : U) : W := if yc : y = c then inl a else if yd : y = d then inl b
    else inr ⟨y,yc,yd⟩
  let K (x : W) := univ.filter fun y => embeddedEdge G f x y ∨ embeddedEdge H g x y
  refine ⟨W,inferInstance,inferInstance,K,f,g,inl_injective,?_,by simp [g,f],
    by simp [g,f,Ne.symm cd],?_,?_,by simp [K]⟩
  · intro i j e
    unfold g at e
    split_ifs at e <;> simp_all [W]
  · intro x y e
    unfold f g at e
    split_ifs at e <;> simp_all [W]
  · rintro (x|⟨y,p,q⟩)
    · exact Or.inl (ran_point _ _)
    · exact Or.inr (mem_ran.mpr ⟨y,by simp [g,p,q]⟩)

/-- k is the global count, s the count for opposite terminal sets.
The energy certificate is normalized to a common denominator q+10. -/
def Scaled (k s q : ℕ) (m : ℚ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : V → Finset V) (a b : V),
    SimpleConnected G ∧ Limits G a b k s ∧ a ∉ ball G b (q+1) ∧
    ∀ z : V → ℚ, z a = 1 → z b = 0 → 2*m ≤ ((q:ℚ)+10)*E G z

variable {k l s t q : ℕ} {m n : ℚ}

theorem Scaled.parallel (x : Scaled k s q m) (y : Scaled l t q n) (two : 2 ≤ k) (two' : 2 ≤ l) :
    Scaled (max (max k l) (s+t)) (s+t) q (m+n) := by
  obtain ⟨V,_,_,G,a,b,p,h,w,j⟩ := x
  obtain ⟨U,_,_,H,c,d,r,e,o,i⟩ := y
  obtain ⟨W,_,_,K,f,g,z⟩ := merge_exists G a b H c d (far_ne w) (far_ne o)
  refine ⟨W,_,_,K,f a,f b,z.connected p r,z.compose p r h e two two',z.preserve w o,?_⟩
  intro v va vb
  rw [z.energy p w]
  have u := i (v ∘ g) (by simp [← z.start,va]) (by simp [← z.stop,vb])
  linarith only [j (v ∘ f) va vb,u]

theorem Scaled.lower (h : Scaled k s q m) (hk : 0 < k) (l : k ≤ t) :
    ((q:ℝ)+2)*m ≤ ((q:ℝ)+10)*optimum t := by
  obtain ⟨V,_,_,G,a,b,p,h,w,z⟩ := h
  have ne := far_ne w
  have i := capacity_pos p ne
  have ex := excludes_of_thin p.2.1 h.original
  have y := valid_down (attained (hk.trans_le l)) l G p ex a b ne
  rw [resistance,← div_eq_mul_inv,le_div_iff₀ i] at y
  have cost (f : V → ℚ) (ha : f a = 1) (hb : f b = 0) :
      2*m/((q:ℚ)+10) ≤ E G f := by
    rw [div_le_iff₀ (by positivity),mul_comm (E G f)]
    exact z _ ha hb
  have u := lower_capacity ne cost
  push_cast at u
  rw [div_le_iff₀ (by positivity)] at u
  have d : (q:ℝ)+2 ≤ distance G a b := by
    exact_mod_cast (show q+2 ≤ distance G a b from (far_iff p).mp w)
  have a := mul_le_mul_of_nonneg_right d i.le
  linarith only [mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (q:ℝ)+2),
    mul_le_mul_of_nonneg_left (a.trans y) (by positivity : 0 ≤ (q:ℝ)+10)]

lemma arbitrary_length (hk : 0 < k) (l : k ≤ t) (h : ∀ q, Scaled k s q m) :
    (m:ℝ) ≤ optimum t := by
  by_contra! z
  obtain ⟨q,b⟩ := exists_nat_gt ((10*optimum t-2*m)/((m:ℝ)-optimum t))
  linarith only [(div_lt_iff₀ (sub_pos.mpr z)).mp b,(h q).lower hk l]

theorem strip (q r : ℕ) : Scaled 4 2 q (mass r) := by
  obtain ⟨G,a,b,sc,ex,far,w⟩ := certificate q r
  have g := strip_limits sc.2.1 (thin_of_excludes sc.2.1 ex) a b
  refine ⟨_,_,_,G,a,b,sc,g,far,?_⟩
  intro z ha hb
  have h : mass r ≤ 5 := by unfold mass; linarith only [(c_bounds r).2.1]
  exact (unit_bound _ _ (mass_pos r) a b w z ha hb).trans
    (mul_le_mul_of_nonneg_right (by linarith only [h]) (nn G z))

end Cover.Voltage.Parallel
end
