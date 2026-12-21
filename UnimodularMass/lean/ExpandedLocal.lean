import DimensionLocal

/-! Independent checks of the local and dimension statements.
All site probabilities below are functions on the full integer line.
The extended comparison moves the two negative parts to opposite sides. -/

noncomputable section
open Finset Real Matrix Mass
open scoped Matrix ENNReal
namespace ReviewLocal

variable {n r : ℕ} {A : Matrix (Fin r) (Fin n) ℤ} {b : Fin r → ℤ}
  {p : Fin n → ℤ → ℝ} {q : (Fin n → ℤ) → ℝ}

structure Sites (p : Fin n → ℤ → ℝ) : Prop where
  nn : ∀ i k, 0 ≤ p i k
  total : ∀ i, HasSum (p i) 1
  interval : ∀ i j k l, j ≤ k → k ≤ l → 0 < p i j → 0 < p i l → 0 < p i k
  concave : ∀ i k, p i (k-1) * p i (k+1) ≤ (p i k)^2
  second : ∀ i, Summable fun k : ℤ => (k:ℝ)^2 * p i k

def Sites.laws (s : Sites p) (i : Fin n) : Law :=
  ⟨p i, s.nn i, s.total i, s.interval i, s.concave i, s.second i⟩

def mean (p : Fin n → ℤ → ℝ) (i : Fin n) := ∑' k : ℤ, (k:ℝ) * p i k

def varAt (p : Fin n → ℤ → ℝ) (i : Fin n) :=
  ∑' k : ℤ, ((k:ℝ) - mean p i)^2 * p i k

def product (p : Fin n → ℤ → ℝ) (x : Fin n → ℤ) := ∏ i, p i (x i)

def image (A : Mat r n) (p : Fin n → ℤ → ℝ) (y : Vec r) :=
  ∑' x : Vec n, if A *ᵥ x = y then product p x else 0

def reg (A : Mat r n) (p : Fin n → ℤ → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j =>
    (∑ k, (A i k:ℝ) * varAt p k * (A j k:ℝ)) + if i = j then 1/12 else 0

theorem covariance (s : Sites p) : S A s.laws = reg A p := by
  ext i j
  simp [S, liftA, reg, Matrix.mul_apply, Matrix.diagonal_apply]
  rfl

def dimAt (A : Mat r n) (p : Fin n → ℤ → ℝ) (b : Vec r) :=
  Module.finrank ℝ (vectorSpan ℝ
    {z : Fin n → ℝ | (∀ i, ∃ l : ℤ, 0 < p i l ∧
      ∃ u : ℤ, 0 < p i u ∧ (l:ℝ) ≤ z i ∧ z i ≤ (u:ℝ)) ∧
      A.map Int.cast *ᵥ z = fun i => (b i:ℝ)})

def loss (A : Mat r n) (p : Fin n → ℤ → ℝ) (b : Vec r) :=
  ((dimAt A p b - 1 : ℕ):ℝ) * log 2

def cuts (A : Mat r n) (p : Fin n → ℤ → ℝ) (b : Vec r) :=
  ∀ l u : Vec n, (∀ i k, l i ≤ k → k ≤ u i → 0 < p i k) →
    convexHull ℝ ((fun x : Vec n => fun i => (x i:ℝ)) ''
      (↑((Icc l u).filter fun x => A *ᵥ x = b) : Set (Vec n))) =
    Set.Icc (fun i => (l i:ℝ)) (fun i => (u i:ℝ)) ∩
      {z : Fin n → ℝ | A.map Int.cast *ᵥ z = fun i => (b i:ℝ)}

theorem boxCondition (s : Sites p) (h : cuts A p b) :
    Mass.intervalIntegral A (supportIntervals s.laws) b := by
  intro l u sub L U ll uu
  exact h L U fun i k lo hi => sub i ⟨(ll i).trans lo, hi.trans (uu i)⟩

def terms {α : Type} (w : α → ℝ) (x : α) := -w x * log (w x)
def H {α : Type} (w : α → ℝ) := ∑' x, terms w x

/-- Each negative part is integrable, including for a convex test with
infinite positive expectation. -/
theorem negative {α : Type} (w : α → ℝ) (k : α → ℤ)
    (hw : ∀ x, 0 ≤ w x) (tot : HasSum w 1)
    (first : Summable fun x => (k x:ℝ) * w x) (f : ℝ → ℝ) (cv : ConvexOn ℝ Set.univ f) :
    Summable fun x => max (-(f (k x) * w x)) 0 := by
  obtain ⟨a,c,lo,_⟩ := integerLower cv 0
  have sm : Summable (fun x => (a * k x + c) * w x) := by
    simp only [add_mul, mul_assoc]
    exact (first.mul_left a).add (tot.summable.mul_left c)
  apply Summable.of_nonneg_of_le (fun x => le_max_right _ _) _ sm.abs
  intro x
  exact max_le ((neg_le_neg (mul_le_mul_of_nonneg_right (lo _) (hw x))).trans
    (neg_le_abs _)) (abs_nonneg _)

def plus {α : Type} (u : α → ℝ) := ∑' x, ENNReal.ofReal (max (u x) 0)
def minus {α : Type} (u : α → ℝ) := ∑' x, ENNReal.ofReal (max (-(u x)) 0)

theorem extended {α β : Type} {u : α → ℝ} {v : β → ℝ}
    (nu : Summable fun x => max (-u x) 0) (nv : Summable fun x => max (-v x) 0)
    (cmp : ∀ a, HasSum u a → ∃ b ≤ a, HasSum v b) :
    plus v + minus u ≤ plus u + minus v := by
  by_cases h : plus u = ∞
  · simp [h]
  have pu : Summable (fun x => max (u x) 0) := by
    exact (ENNReal.summable_toReal h).congr fun x => ENNReal.toReal_ofReal (le_max_right _ _)
  have su : HasSum u ((∑' x, max (u x) 0) - ∑' x, max (-u x) 0) := by
    refine (pu.hasSum.sub nu.hasSum).congr_fun ?_
    intro x
    rcases le_total (u x) 0 with t|t
    · rw [max_eq_right t, max_eq_left (neg_nonneg.mpr t)]
      ring
    rw [max_eq_left t, max_eq_right (neg_nonpos.mpr t), sub_zero]
  obtain ⟨b,hb,sv⟩ := cmp _ su
  have pv : HasSum (fun x => max (v x) 0) (b + ∑' x, max (-v x) 0) := by
    refine (sv.add nv.hasSum).congr_fun ?_
    intro x
    rcases le_total (v x) 0 with t|t
    · rw [max_eq_right t, max_eq_left (neg_nonneg.mpr t)]
      ring
    rw [max_eq_left t, max_eq_right (neg_nonpos.mpr t), add_zero]
  unfold plus minus
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) pv.summable,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) nu,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) pu,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) nv,
    ← ENNReal.ofReal_add (tsum_nonneg fun _ => le_max_right _ _)
      (tsum_nonneg fun _ => le_max_right _ _),
    ← ENNReal.ofReal_add (tsum_nonneg fun _ => le_max_right _ _)
      (tsum_nonneg fun _ => le_max_right _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [pv.tsum_eq]
  linarith

def comparisons (p : Fin n → ℤ → ℝ) (q : Vec n → ℝ) :=
  ∀ i (f : ℝ → ℝ), ConvexOn ℝ Set.univ f →
    let u := fun k : ℤ => f k * p i k
    let v := fun x : Vec n => f (x i) * q x
    (∀ a, HasSum u a → ∃ b ≤ a, HasSum v b) ∧
    Summable (fun k => max (-u k) 0) ∧ Summable (fun x => max (-v x) 0) ∧
    plus v + minus u ≤ plus u + minus v

theorem signed (s : Sites p) (hq : Discrete.First q)
    (cv : Discrete.convexOrder (joint s.laws) q) : comparisons p q := by
  intro i f c u v
  have cmp : ∀ a, HasSum u a → ∃ b ≤ a, HasSum v b :=
    fun a h => cv i f c a (Discrete.jointSum s.laws i (fun k => f k) h)
  have nu := negative (p i) id (s.nn i) (s.total i) (integrability (s.laws i)).1 f c
  have nv := negative q (fun x => x i) hq.nn hq.norm (hq.coord i) f c
  exact ⟨cmp, nu, nv, extended nu nv cmp⟩

def centered (A : Mat r n) (p : Fin n → ℤ → ℝ) (b : Vec r) :=
  A.map Int.cast *ᵥ mean p = fun j => (b j:ℝ)

def input (A : Mat r n) (p : Fin n → ℤ → ℝ) :=
  HasSum (product p) 1 ∧ HasSum (image A p) 1 ∧
  (∀ y, HasSum (fun x => if A *ᵥ x = y then product p x else 0) (image A p y)) ∧
  (∀ i, HasSum (fun k : ℤ => (k:ℝ) * p i k) (mean p i) ∧
    HasSum (fun k : ℤ => ((k:ℝ) - mean p i)^2 * p i k) (varAt p i)) ∧
  Summable (terms (product p)) ∧ Summable (terms (image A p)) ∧ 0 < (reg A p).det

theorem convergence (s : Sites p) : input A p := by
  have j := Discrete.jointFirst s.laws
  have o := j.output A
  rw [Discrete.outputMass] at o
  refine ⟨j.norm, o.norm, ?_, fun i => ⟨(integrability (s.laws i)).1.hasSum,
    (integrability (s.laws i)).2.hasSum⟩, j.entSum.summable, o.entSum.summable,
    (covariance (A := A) s) ▸ detPositive A s.laws⟩
  intro y
  suffices sm : Summable (fun x => if A *ᵥ x = y then product p x else 0) from sm.hasSum
  exact j.norm.summable.of_nonneg_of_le
    (fun x => by split <;> first | exact j.nn x | exact le_rfl)
    (fun x => by split <;> first | exact le_rfl | exact j.nn x)

theorem projection (s : Sites p) (hb : centered A p b) :
    input A p ∧ H (image A p) ≤ (log (reg A p).det + r * log (2*π*exp 1))/2 := by
  have g := Discrete.projectedEntropy (A := A) (p := s.laws) (b := b) hb
  rw [Discrete.outputMass, SupportBox.budget, covariance] at g
  exact ⟨convergence s, g⟩

def output (A : Mat r n) (p : Fin n → ℤ → ℝ) (b : Vec r) (q : Vec n → ℝ) (d : ℝ) :=
  (∀ x, 0 ≤ q x) ∧ HasSum q 1 ∧
  (∀ x, q x ≠ 0 → A *ᵥ x = b ∧ 0 < product p x ∧ ∀ i, 0 < p i (x i)) ∧
  (∀ i, HasSum (fun x => (x i:ℝ) * q x) (mean p i)) ∧
  (∀ i, ∃ v ≤ varAt p i, HasSum (fun x => ((x i:ℝ) - mean p i)^2 * q x) v) ∧
  comparisons p q ∧ Summable (terms q) ∧
  HasSum (fun x => q x * log (q x / product p x)) d ∧
  (∃ c ≤ H (product p), HasSum (fun x => -log (product p x) * q x) c ∧ d = c - H q) ∧
  -log (image A p b) ≤ d ∧ d ≤ H (product p) - H q

theorem sameLaw (s : Sites p) (hq : Discrete.First q)
    (off : ∀ x, A *ᵥ x ≠ b → q x = 0) (ac : ∀ x, joint s.laws x = 0 → q x = 0)
    (m : Discrete.avg q = means s.laws)
    (cv : Discrete.convexOrder (joint s.laws) q) {d : ℝ}
    (ds : HasSum (fun x => relative (q x) (joint s.laws x)) d) :
    0 < image A p b ∧ output A p b q d := by
  obtain ⟨pos, lower⟩ := onFiberCost hq ac off ds
  obtain ⟨e,le,se⟩ := Discrete.relativeEntropy hq ac cv
  have upper : d ≤ H (product p) - H q := (ds.unique se).le.trans le
  refine ⟨pos, hq.nn, hq.norm, ?_, ?_, (fromOrder hq m cv).2, signed s hq cv,
    hq.entSum.summable, ds, ?_, lower, upper⟩
  · intro x hx
    have nz : joint s.laws x ≠ 0 := mt (ac x) hx
    exact ⟨Classical.byContradiction (mt (off x) hx),
      (nn _ _).lt_of_ne nz.symm, Discrete.jointSupport x nz⟩
  · intro i
    rw [← show Discrete.avg q i = mean p i from congrFun m i]
    exact (hq.coord i).hasSum
  refine ⟨d + H q, (le_sub_iff_add_le.mp upper), ?_, (add_sub_cancel_right d _).symm⟩
  refine (ds.add hq.entSum).congr_fun ?_
  intro x
  change -log (joint s.laws x) * q x = relative (q x) (joint s.laws x) + negMulLog (q x)
  by_cases z : q x = 0
  · simp [z, relative]
  rw [relative, log_div z (mt (ac x) z), negMulLog]
  ring

/-- The central section is box-integral. The matrix itself can be arbitrary. -/
theorem dimensional (s : Sites p) (hb : centered A p b) (hi : cuts A p b) :
    input A p ∧ 0 < image A p b ∧ ∃ q d, output A p b q d ∧
      H (product p) - H (image A p) - loss A p b ≤ H q ∧
      H (product p) - H q ≤ H (image A p) + loss A p b ∧
      d ≤ H (image A p) + loss A p b ∧
      H (image A p) + loss A p b ≤
        (log (reg A p).det + r * log (2*π*exp 1))/2 + loss A p b := by
  obtain ⟨pos,q,hq,off,ac,m,cv,lb,d,ds,_,dc,up,_⟩ := Mass.intrinsic (boxCondition s hi) hb
  unfold Discrete.conditional at lb
  rw [Discrete.outputMass] at lb up
  exact ⟨convergence s, pos, q, d, (sameLaw s hq off ac m cv ds).2, lb, up, dc.trans up,
    add_le_add_left (projection s hb).2 _⟩

def C := 4 * π * exp 1 * √(2/3)

/-- The upper estimate needs no assumption on the projected mean. -/
theorem upper (s : Sites p) (tu : A.IsTotallyUnimodular) :
    ∀ y, image A p y ≤ 2^r / √(reg A p).det := by
  intro y
  rw [← covariance s]
  exact upperSharp tu s.laws y

theorem sharpSigned (s : Sites p) (tu : A.IsTotallyUnimodular) (hb : centered A p b) :
    input A p ∧ 0 < image A p b ∧ ∃ q d, output A p b q d ∧
      d ≤ (log (reg A p).det + r * log C)/2 := by
  obtain ⟨q,w,f,m,cv,d,ds,_,le⟩ := Mass.signedLocal (p := s.laws) (b := b) tu hb
  obtain ⟨pos,out⟩ := sameLaw s f w.onFiber w.ac m cv ds
  rw [← covariance s]
  exact ⟨convergence s, pos, q, d, out, le⟩

/-- Both minima use one probability law and one absolutely convergent divergence. -/
theorem chooseBound (s : Sites p) (tu : A.IsTotallyUnimodular) (hb : centered A p b) :
    input A p ∧ 0 < image A p b ∧ ∃ q d, output A p b q d ∧
      d ≤ min ((log (reg A p).det + r * log C)/2) (H (image A p) + loss A p b) ∧
      d ≤ min ((log (reg A p).det + r * log C)/2)
        ((log (reg A p).det + r * log (2*π*exp 1))/2 + loss A p b) := by
  obtain ⟨_,_,_,q,w,f,m,cv,d,ds,_,cost,det⟩ := Mass.dimensionLocal tu s.laws b hb
  obtain ⟨pos,out⟩ := sameLaw s f w.onFiber w.ac m cv ds
  rw [← covariance s]
  rw [imageBudget, Discrete.outputMass] at cost
  exact ⟨convergence s, pos, q, d, out, cost, det⟩

theorem inversePower {x : ℝ} (h : 0 ≤ x) (m : ℕ) :
    x ^ (-(m:ℝ)/2) = 1 / (√x)^m := by
  rw [show -(m:ℝ)/2 = -(1/2 * (m:ℝ)) by ring, Real.rpow_neg h,
    Real.rpow_mul_natCast h, Real.sqrt_eq_rpow]
  exact (one_div _).symm

/-- The entire final display in Theorem 1.2, including the two outside inequalities. -/
theorem scaled (s : Sites p) (tu : A.IsTotallyUnimodular) (hb : centered A p b) :
    (4*π*exp 1)^(-(r:ℝ)/2) ≤ C^(-(r:ℝ)/2) ∧
    C^(-(r:ℝ)/2) ≤ √(reg A p).det * image A p b ∧
    √(reg A p).det * image A p b ≤ √(reg A p).det * (⨆ y, image A p y) ∧
    √(reg A p).det * (⨆ y, image A p y) ≤ 2^r ∧ (2:ℝ)^r ≤ 8^r := by
  have c : 0 < C := by unfold C; positivity
  have le : C ≤ 4*π*exp 1 :=
    mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by norm_num))
  obtain ⟨lo,mid,hi,_⟩ := Mass.dimensionLocal tu s.laws b hb
  rw [inversePower (by positivity), inversePower c.le, ← covariance s]
  have d := sqrt_pos.mpr (detPositive A s.laws)
  refine ⟨one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (sqrt_nonneg _) (Real.sqrt_le_sqrt le) r), ?_,
    mul_le_mul_of_nonneg_left mid d.le, ?_, pow_le_pow_left₀ (by norm_num) (by norm_num) r⟩
  · rw [mul_comm]
    exact (div_le_iff₀ d).mp lo
  rw [mul_comm]
  exact (le_div_iff₀ d).mp hi

/-- There is no dimension penalty for a point or a line. -/
theorem lowDimension (s : Sites p) (hb : centered A p b) (hi : cuts A p b)
    (few : dimAt A p b ≤ 1) :
    0 < image A p b ∧ ∃ q d, output A p b q d ∧
      H (product p) - H (image A p) ≤ H q ∧ d ≤ H (image A p) := by
  obtain ⟨_,pos,q,d,out,he,_,cost,_⟩ := dimensional s hb hi
  have z : loss A p b = 0 := by simp [loss, Nat.sub_eq_zero_of_le few]
  rw [z, sub_zero] at he
  rw [z, add_zero] at cost
  exact ⟨pos,q,d,out,he,cost⟩

/-- With no rows the determinant and the sole image mass are one.
The same-witness estimate forces divergence zero. -/
theorem noRows (s : Sites p) (A : Mat 0 n) (b : Vec 0) :
    (reg A p).det = 1 ∧ image A p b = 1 ∧ ∃ q, output A p b q 0 := by
  have tu : A.IsTotallyUnimodular := by
    rw [isTotallyUnimodular_iff]
    intro k i j
    cases k with
    | zero => exact ⟨.pos, by rw [det_isEmpty]; rfl⟩
    | succ k => exact Fin.elim0 (i 0)
  have hb : centered A p b := Subsingleton.elim _ _
  have eq (x : Vec n) : A *ᵥ x = b := Subsingleton.elim _ _
  have im : image A p b = 1 := by
    simp only [image, eq, if_true]
    exact (normalized s.laws).tsum_eq
  have det : (reg A p).det = 1 := det_isEmpty
  obtain ⟨_,_,q,d,out,bnd,_⟩ := chooseBound s tu hb
  have hi := (le_min_iff.mp bnd).1
  have lo : -log (image A p b) ≤ d := by
    obtain ⟨_,_,_,_,_,_,_,_,_,bound,_⟩ := out
    exact bound
  rw [im,log_one, neg_zero] at lo
  simp only [det, log_one, Nat.cast_zero, zero_mul, add_zero, zero_div] at hi
  exact ⟨det,im,q,(le_antisymm hi lo) ▸ out⟩

/-- The empty product has central dimension zero and only the zero image.
This case also checks the entire diagonal regularizer with arbitrary row count. -/
theorem noColumns (p : Fin 0 → ℤ → ℝ) (A : Mat r 0) :
    dimAt A p 0 = 0 ∧ (reg A p).det = (1/12:ℝ)^r ∧ image A p 0 = 1 ∧
      ∃ q, output A p 0 q 0 := by
  have s : Sites p :=
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  have tu : A.IsTotallyUnimodular := by
    rw [isTotallyUnimodular_iff]
    intro k i j
    cases k with
    | zero => exact ⟨.pos, by rw [det_isEmpty]; rfl⟩
    | succ k => exact Fin.elim0 (j 0)
  have hb : centered A p 0 := by
    ext i
    simp [mulVec, dotProduct]
  have dim : dimAt A p 0 = 0 := by
    unfold dimAt
    exact Module.finrank_zero_of_subsingleton
  have regEq : reg A p = Matrix.diagonal (fun _ : Fin r => (1:ℝ)/12) := by
    ext i j
    simp [reg, Matrix.diagonal_apply]
  have det : (reg A p).det = (1/12:ℝ)^r := by simp [regEq, det_diagonal]
  have eq (x : Vec 0) : A *ᵥ x = 0 := by
    ext i
    simp [mulVec, dotProduct]
  have im (y : Vec r) : image A p y = if y = 0 then 1 else 0 := by
    by_cases e : y = 0
    · subst y
      simp only [image, eq, if_true]
      exact (normalized s.laws).tsum_eq
    simp [image, eq, e, Ne.symm e]
  have mass0 : image A p 0 = 1 := by simp [im]
  have h : H (image A p) = 0 := by
    have t (y : Vec r) : terms (image A p) y = 0 := by
      rw [terms, im]
      split <;> simp
    simp [H,t]
  obtain ⟨_,_,q,d,out,bnd,_⟩ := chooseBound s tu hb
  have hi := (le_min_iff.mp bnd).2
  have lo : -log (image A p 0) ≤ d := by
    obtain ⟨_,_,_,_,_,_,_,_,_,bound,_⟩ := out
    exact bound
  rw [mass0,log_one, neg_zero] at lo
  simp [h,loss,dim] at hi
  exact ⟨dim,det,mass0,q,(le_antisymm hi lo) ▸ out⟩

#print axioms covariance
#print axioms boxCondition
#print axioms convergence
#print axioms projection
#print axioms negative
#print axioms extended
#print axioms signed
#print axioms sameLaw
#print axioms dimensional
#print axioms upper
#print axioms sharpSigned
#print axioms chooseBound
#print axioms inversePower
#print axioms scaled
#print axioms lowDimension
#print axioms noRows
#print axioms noColumns

end ReviewLocal
