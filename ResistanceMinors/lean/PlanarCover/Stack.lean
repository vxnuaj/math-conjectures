module
public import PlanarCover.Slab
public import PlanarCover.Dirichlet
/-! Stacking disjoint unit drops at a chosen length scale. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {A C : Finset V} {m k p i d : ℕ} {x y b : V}

lemma within (sc : SimpleConnected G) : x ∈ ball G b d ↔ distance G x b ≤ d := by
  rw [← not_lt,← far_iff sc,not_not]

lemma next_dist (sc : SimpleConnected G) (e : y ∈ G x) (b : V) :
    distance G y b ≤ distance G x b+1 :=
  (within sc).mp (absorb G _ (distance_mem sc x b) e)

lemma add_on (sym : Sym G)
    (inside : A ⊆ C) (exit : ∀ x ∈ C, ∀ y ∈ G x, y ∉ C → x ∈ ball G b d)
    {f g : V → ℚ} (u : Fixed A (ball G b d) f)
    (v : ∀ x ∈ C, g x = (i:ℚ)) (vb : g b = 0) :
    ∃ z, (∀ x ∈ A, z x = (i:ℚ)+1) ∧ z b = 0 ∧ E G z ≤ E G f + E G g := by
  let z (x : V) := (if x ∈ C then f x else 0) + g x
  refine ⟨z,fun x hx => by simp [z,inside hx,u.one _ hx,v _ (inside hx),add_comm],
    by simp [z,vb,u.zero _ (center G b d)],?_⟩
  unfold E
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y e => ?_
  by_cases xc : x ∈ C <;> by_cases yc : y ∈ C
  · simp [z,xc,yc,v _ xc,v _ yc]
  · simp only [z,if_pos xc,if_neg yc,u.zero _ (exit _ xc _ e yc),zero_add]
    linarith only [sq_nonneg (0 - f y)]
  · simp only [z,if_neg xc,if_pos yc,u.zero _ (exit _ yc _ ((sym _ _).mp e) xc),zero_add]
    linarith only [sq_nonneg (f x-0)]
  · simp [z,xc,yc,sq_nonneg]

def SlabCost (G : V → Finset V) (m : ℕ) (q : ℚ) :=
  ∀ {A B : Finset V} {r : V → ℕ}, conn G A → A.Nonempty → conn G B → B.Nonempty →
    Heights G A B r (4*m) → Price G A B q

lemma stack {q : ℚ} (sc : SimpleConnected G) (cost : SlabCost G m q)
    (b : V) (n : ℕ) (ca : conn G A) (na : A.Nonempty)
    (far : ∀ x ∈ A, n*(4*m) ≤ distance G x b) :
    ∃ f, (∀ x ∈ A, f x = (n:ℚ)) ∧ f b = 0 ∧ E G f ≤ (n:ℚ)*q := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => 0,by simp,by simp,by simp [E]⟩
  | succ n ih =>
    let d := n*(4*m)
    let r := fun x => d+4*m - distance G x b
    have a (x) (hx : x ∈ A) : d+4*m ≤ distance G x b := by
      simpa only [Nat.succ_mul,d] using far x hx
    have h : Heights G A (ball G b d) r (4*m) := by
      refine ⟨fun x hx => Nat.sub_eq_zero_of_le (a _ hx),?_,?_⟩
      · intro x hx
        have := (within sc).mp hx
        unfold r; omega
      · intro x y e
        have := next_dist sc ((sc.2.1 _ _).mp e) b
        unfold r; omega
    obtain ⟨f,u,w⟩ := cost ca na
      (ball_conn G b d) ⟨_,center G b d⟩ h
    let X := univ.filter fun x => d ≤ distance G x b
    obtain ⟨t,at'⟩ := na
    let C := cell G X t
    have ax : A ⊆ X := fun x hx => mem_filter.mpr ⟨mem_univ _,(Nat.le_add_right _ _).trans (a x hx)⟩
    have inc : A ⊆ C := subset_cell ax ca at'
    have out (x) (cx : x ∈ C) (y) (e : y ∈ G x) (ny : y ∉ C) : x ∈ ball G b d := by
      have lt : distance G y b < d := by
        by_contra! ge
        have yx : y ∈ X := mem_filter.mpr
          ⟨mem_univ y,ge⟩
        have z := cell_mem G yx
        rw [← cell_edge (cell_sub _ _ _ cx) yx e,← cell_eq cx] at z
        exact ny z
      have := next_dist sc ((sc.2.1 _ _).mp e) b
      exact (within sc).mpr (by omega)
    obtain ⟨g,v,gb,t⟩ := ih (cell_conn G X t) ⟨t,inc at'⟩
      (fun _ hx => (mem_filter.mp (cell_sub _ _ _ hx)).2)
    obtain ⟨z,za,zb,j⟩ := add_on sc.2.1 inc out u v gb
    exact ⟨z,by simpa only [Nat.cast_succ] using za,zb,j.trans (by push_cast; linarith only [w,t])⟩


theorem point (sc : SimpleConnected G) (th : Thin G k) (pk : 0 < k)
    (a b : V) (ab : a ≠ b) : ∃ f, f a = 1 ∧ f b = 0 ∧ E G f ≤ 28*k := by
  have h (v : V) : (G v ∩ {a}).card ≤ 1 :=
    (card_le_card inter_subset_right).trans_eq (card_singleton _)
  obtain ⟨f,z,t⟩ := sparse_side ⟨sc.1,sc.2.1⟩ th (one G a) (one G b)
    (singleton_nonempty _) (by simpa using ab) (p := 1) le_rfl (fun v _ _ => h v)
  refine ⟨f,z.one a (mem_singleton_self _),z.zero b (mem_singleton_self _),?_⟩
  have c := contacts G (F := {a}) (H := {b}) (k := 1) (by simp) (by simp)
  have eq : total G (free {a} {b} f) = E G f - total G (tag {a} {b}) := by
    simp only [total,E,free,sum_sub_distrib]
  norm_num at c t
  linarith only [eq,c,t,show (1:ℚ) ≤ k by exact_mod_cast pk]

theorem stack_ratio {q : ℚ} (sc : SimpleConnected G) (th : Thin G k) (pk : 0 < k)
    (pm : 0 < m) (base : 28*k ≤ q) (cost : SlabCost G m q) :
    Ratio G (4*q*m) := by
  intro a b d hd far
  have t := (far_iff sc).mp far
  have link : d ≤ distance G a b := by omega
  have bound : (0:ℚ) ≤ q := le_trans (by positivity) base
  by_cases le : d < 4*m
  · have ne : a ≠ b := by
      rintro rfl
      exact far (center _ _ _)
    obtain ⟨f,x,y,ef⟩ := point sc th pk a b ne
    have u : E G f ≤ q := ef.trans base
    have j : (d:ℚ) ≤ 8*m := by exact_mod_cast (show d ≤ 8*m by omega)
    exact ⟨f,x,y,by linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℚ) d),
      mul_le_mul_of_nonneg_right j bound]⟩
  let n := d / (4*m)
  have mp : 0 < 4*m := by omega
  have np : 1 ≤ n := (Nat.le_div_iff_mul_le mp).mpr (by simpa using le_of_not_gt le)
  have nle : n*(4*m) ≤ d := Nat.div_mul_le_self _ _
  have a' : d < (n+1)*(4*m) :=
    (Nat.div_lt_iff_lt_mul mp).mp (Nat.lt_succ_self n)
  have u : d ≤ 8*n*m := by
    calc
      d ≤ (n+1)*(4*m) := a'.le
      _ ≤ (2*n)*(4*m) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have up : (d:ℚ) ≤ 8*n*m := by exact_mod_cast u
  obtain ⟨f,x,y,e⟩ := stack sc cost b n (one G a) (singleton_nonempty _)
    (fun v h => by rw [mem_singleton.mp h]; exact nle.trans link)
  have nz : (0:ℚ) < n := by exact_mod_cast np
  refine ⟨fun z => f z / n,?_,by simp [y],?_⟩
  · simp [x a (mem_singleton_self _),nz.ne']
  rw [scale,← mul_div_assoc,div_le_iff₀ (pow_pos nz 2)]
  linarith only [mul_le_mul_of_nonneg_right up (nn G f),
    mul_le_mul_of_nonneg_left e (show (0:ℚ) ≤ 8*n*m by positivity)]

theorem factor (sc : SimpleConnected G) (th : Thin G k) (pk : 0 < k) (pp : 3 ≤ p)
    (big : 24*k*2^p < 3^p) (pm : 0 < m) (size : k ≤ p*m^3) :
    Ratio G (496*p*k*m) := by
  have u : 28*(k:ℚ) ≤ 124*p*k := by
    have a : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    linarith only [Nat.cast_nonneg (α := ℚ) k,
      mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℚ) k)]
  rw [show 496*(p:ℚ)*k*m = 4*(124*p*k)*m by ring]
  exact stack_ratio sc th pk pm u (slab ⟨sc.1,sc.2.1⟩ th pk pp big pm size)

/-- A finite, integer-parameter estimate in the real Dirichlet normalization. -/
theorem finite_bound (sc : SimpleConnected G) (ex : Excludes G (k+1)) (pk : 0 < k)
    (pp : 3 ≤ p) (big : 24*k*2^p < 3^p) (pm : 0 < m) (size : k ≤ p*m^3) :
    Compared G (496*(p:ℝ)*k*m) := by
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat] using
    real_of_ratio sc (factor sc (thin_of_excludes sc.2.1 ex) pk pp big pm size)

end Cover.Voltage.Slabs
end

