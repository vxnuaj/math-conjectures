import SmallCaps.Basic

/-! Finite rational maximization in a box. Move the first coordinate
to a feasible endpoint without decreasing the objective. Substitute
that endpoint in the constraints and recurse in one less dimension. -/
noncomputable section
namespace SmallCaps.Box
open Finset
variable {n : ℕ}

abbrev FormQ (n : ℕ) := ℚ × (Fin n → ℚ)

def realVec (u : Fin n → ℚ) : Vec n := fun i => u i

def eval (c : FormQ n) (v : Vec n) := (c.1:ℝ) + ∑ i, (c.2 i:ℝ)*v i

def value (c : FormQ n) (u : Fin n → ℚ) := c.1 + ∑ i, c.2 i*u i

theorem cast_value (c : FormQ n) (u : Fin n → ℚ) :
    (value c u : ℝ) = eval c (realVec u) := by
  simp [value,eval,realVec]

def good (A : Finset (FormQ n)) (v : Vec n) :=
  (∀ i, |v i| ≤ 1) ∧ ∀ c ∈ A, eval c v ≤ 0

def wall (n : ℕ) (d : ℚ) : FormQ (n+1) := (-1, Fin.cons d (fun _ => 0))

def faces (A : Finset (FormQ (n+1))) :=
  insert (wall n 1) (insert (wall n (-1)) A)

def solve (c : FormQ (n+1)) : FormQ n :=
  (-c.1/c.2 0,fun i => -c.2 i.succ/c.2 0)

def subst (c : FormQ (n+1)) (r : FormQ n) : FormQ n :=
  (c.1+c.2 0*r.1,fun i => c.2 i.succ+c.2 0*r.2 i)

def reduce (A : Finset (FormQ (n+1))) (r : FormQ n) :=
  (faces A).image fun c => subst c r

theorem eval_cons (c : FormQ (n+1)) (x : ℝ) (v : Vec n) :
    eval c (Fin.cons x v) = (c.1:ℝ) + ((c.2 0:ℝ)*x + ∑ i, (c.2 i.succ:ℝ)*v i) := by
  simp [eval,Fin.sum_univ_succ]

theorem eval_wall (d : ℚ) (x : ℝ) (v : Vec n) :
    eval (wall n d) (Fin.cons x v) = -1 + d*x := by
  simp [eval_cons,wall]

theorem good_cons (A : Finset (FormQ (n+1))) (x : ℝ) (v : Vec n) :
    good A (Fin.cons x v) ↔
      (∀ i, |v i| ≤ 1) ∧ ∀ c ∈ faces A, eval c (Fin.cons x v) ≤ 0 := by
  have hu : (∀ i, |(Fin.cons x v : Vec (n+1)) i| ≤ 1) ↔
      |x| ≤ 1 ∧ ∀ i, |v i| ≤ 1 := by simp [Fin.forall_fin_succ]
  rw [good,hu]
  simp only [faces,forall_mem_insert,eval_wall,Rat.cast_one,Rat.cast_neg,
    abs_le,one_mul,neg_mul]
  constructor
  · rintro ⟨⟨⟨hl,hh⟩,ht⟩,hp⟩
    exact ⟨ht,by linarith,by linarith,hp⟩
  rintro ⟨ht,hl,hh,hp⟩
  exact ⟨⟨⟨by linarith,by linarith⟩,ht⟩,hp⟩

theorem eval_subst (c : FormQ (n+1)) (r : FormQ n) (v : Vec n) :
    eval (subst c r) v = eval c (Fin.cons (eval r v) v) := by
  rw [eval_cons]
  simp only [eval,subst,Rat.cast_add,Rat.cast_mul,add_mul,sum_add_distrib,mul_assoc,← mul_sum]
  ring

theorem eval_solve (c : FormQ (n+1)) (v : Vec n) {x : ℝ}
    (hc : (c.2 0:ℝ) ≠ 0) (he : eval c (Fin.cons x v) = 0) :
    eval (solve c) v = x := by
  rw [eval_cons] at he
  simp only [eval,solve,Rat.cast_div,Rat.cast_neg,div_mul_eq_mul_div,
    ← sum_div,neg_mul,sum_neg_distrib,← add_div]
  rw [div_eq_iff hc]
  linarith only [he]

theorem good_reduce (A : Finset (FormQ (n+1))) (r : FormQ n) (v : Vec n) :
    good (reduce A r) v ↔ good A (Fin.cons (eval r v) v) := by
  rw [good_cons]
  simp only [good,reduce,forall_mem_image,eval_subst]

theorem eval_move (c : FormQ (n+1)) (x d t : ℝ) (v : Vec n) :
    eval c (Fin.cons (x+d*t) v) = eval c (Fin.cons x v) + (c.2 0:ℝ)*d*t := by
  rw [eval_cons,eval_cons]
  ring

theorem endpoint {A : Finset (FormQ (n+1))} {x : ℝ} {v : Vec n}
    (hv : good A (Fin.cons x v)) (b : FormQ (n+1)) :
    ∃ c ∈ faces A, good (reduce A (solve c)) v ∧
      eval b (Fin.cons x v) ≤ eval (subst b (solve c)) v := by
  obtain ⟨hu,hf⟩ := (good_cons A x v).mp hv
  obtain ⟨d,hd,hs⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ 0 ≤ (b.2 0:ℝ)*d := by
    rcases le_total 0 (b.2 0:ℝ) with h|h
    · exact ⟨1,Or.inl rfl,by simpa only [mul_one] using h⟩
    exact ⟨-1,Or.inr rfl,by simpa only [mul_neg_one,neg_nonneg] using h⟩
  let S := (faces A).filter fun c => 0 < (c.2 0:ℝ)*d
  have hS : S.Nonempty := by
    rcases hd with rfl|rfl
    · exact ⟨wall n 1, by simp [S,faces,wall]⟩
    exact ⟨wall n (-1), by simp [S,faces,wall]⟩
  let time := fun c : FormQ (n+1) => -eval c (Fin.cons x v)/((c.2 0:ℝ)*d)
  obtain ⟨c,hc,hm⟩ := exists_min_image S time hS
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hc
  have ht : 0 ≤ time c := div_nonneg (neg_nonneg.mpr (hf c h₁)) h₂.le
  have he : eval c (Fin.cons (x+d*time c) v) = 0 := by
    rw [eval_move]
    unfold time
    rw [mul_div_cancel₀ _ h₂.ne',add_neg_cancel]
  have hz := eval_solve c v (left_ne_zero_of_mul h₂.ne') he
  refine ⟨c,h₁,?_,?_⟩
  · rw [good_reduce,hz,good_cons]
    refine ⟨hu,fun a ha => ?_⟩
    rw [eval_move]
    rcases le_or_gt ((a.2 0:ℝ)*d) 0 with hl|hl
    · exact add_nonpos (hf a ha) (mul_nonpos_of_nonpos_of_nonneg hl ht)
    have h := (le_div_iff₀ hl).mp (hm a (mem_filter.mpr ⟨ha,hl⟩))
    linarith only [h]
  rw [eval_subst,hz,eval_move]
  exact le_add_of_nonneg_right (mul_nonneg hs ht)

def join (r : FormQ n) (u : Fin n → ℚ) : Fin (n+1) → ℚ :=
  Fin.cons (value r u) u

theorem join_real (r : FormQ n) (u : Fin n → ℚ) :
    realVec (join r u) = Fin.cons (eval r (realVec u)) (realVec u) := by
  funext i
  cases i using Fin.cases <;> simp [join,realVec,cast_value]

def candidates : (n : ℕ) → Finset (FormQ n) → Finset (Fin n → ℚ)
  | 0, _ => {fun _ => 0}
  | n+1, A => (faces A).biUnion fun c =>
      (candidates n (reduce A (solve c))).image (join (solve c))

theorem candidate_ge (A : Finset (FormQ n)) (b : FormQ n) (v : Vec n) (hv : good A v) :
    ∃ u ∈ candidates n A, good A (realVec u) ∧ eval b v ≤ eval b (realVec u) := by
  induction n with
  | zero =>
    have he : v = realVec (fun _ : Fin 0 => 0) := by ext i; exact Fin.elim0 i
    exact ⟨_,by rw [candidates]; exact mem_singleton_self _,he ▸ hv,le_of_eq (congrArg _ he)⟩
  | succ n ih =>
    obtain ⟨x,y,rfl⟩ : ∃ x : ℝ, ∃ y : Vec n, v = Fin.cons x y := by
      refine ⟨v 0,fun i => v i.succ,?_⟩
      funext i
      cases i using Fin.cases <;> simp
    obtain ⟨c,hc,hy,hb⟩ := endpoint hv b
    obtain ⟨u,hu,ha,he⟩ := ih _ (subst b (solve c)) y hy
    refine ⟨join (solve c) u,?_,?_,?_⟩
    · rw [candidates]
      exact mem_biUnion.mpr ⟨c,hc,mem_image_of_mem _ hu⟩
    · rw [join_real,← good_reduce]
      exact ha
    rw [join_real,← eval_subst]
    exact hb.trans he

def feasible (A : Finset (FormQ n)) :=
  (candidates n A).filter fun u =>
    (∀ i, |u i| ≤ 1) ∧ ∀ c ∈ A, value c u ≤ 0

theorem mem_feasible (A : Finset (FormQ n)) (u : Fin n → ℚ) :
    u ∈ feasible A ↔ u ∈ candidates n A ∧ good A (realVec u) := by
  rw [feasible,mem_filter,good]
  simp only [← cast_value,realVec,Rat.cast_nonpos]
  norm_cast

def scores (A : Finset (FormQ n)) (b : FormQ n) :=
  (feasible A).image (value b)

def best (A : Finset (FormQ n)) (b : FormQ n) : ℚ :=
  if h : (scores A b).Nonempty then (scores A b).max' h else 0

theorem best_spec (A : Finset (FormQ n)) (b : FormQ n) (hA : ∃ v, good A v) :
    (∃ u : Fin n → ℚ, good A (realVec u) ∧ value b u = best A b) ∧
    ∀ v, good A v → eval b v ≤ (best A b:ℝ) := by
  have hp (x : Vec n) (hx : good A x) : ∃ u ∈ feasible A, eval b x ≤ (value b u:ℝ) := by
    obtain ⟨u,h₁,h₂,h₃⟩ := candidate_ge A b x hx
    exact ⟨u,(mem_feasible A u).mpr ⟨h₁,h₂⟩,by rw [cast_value]; exact h₃⟩
  obtain ⟨x,hx⟩ := hA
  obtain ⟨v,hv,_⟩ := hp x hx
  have he : (scores A b).Nonempty := ⟨value b v,mem_image_of_mem _ hv⟩
  rw [best,dif_pos he]
  constructor
  · obtain ⟨u,hu,hu'⟩ := mem_image.mp (max'_mem (scores A b) he)
    exact ⟨u,((mem_feasible A u).mp hu).2,hu'⟩
  intro y hy
  obtain ⟨u,hu,hh⟩ := hp y hy
  exact hh.trans (by exact_mod_cast le_max' (scores A b) (value b u) (mem_image_of_mem _ hu))

end SmallCaps.Box
