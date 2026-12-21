import IntegralBox

noncomputable section
open Finset Matrix
open scoped Matrix
namespace Mass

variable {r n : ℕ}

def wt (w : Fin n → ℤ → ℝ) (x : Vec n) := ∏ i, w i (x i)

def count (A : Mat r n) (l u : Vec n) (w : Fin n → ℤ → ℝ) (y : Vec r) :=
  ∑ x ∈ fiber A (Icc l u) y, wt w x

/-- Heights increase up to the centre t/2, which can be half-integral. -/
structure Profile (f : ℤ → ℝ) (l t : ℤ) : Prop where
  nn : ∀ a, l ≤ a → a ≤ t-a → 0 ≤ f a
  symm : ∀ a, l ≤ a → a ≤ t-l → f (t-a) = f a
  inc : ∀ a, l < a → a ≤ t-a → f (a-1) ≤ f a

def jump (f : ℤ → ℝ) (l a : ℤ) := if a = l then f a else f a - f (a-1)

def levels (l t : ℤ) := Icc l (t/2)

theorem jumpSum (f : ℤ → ℝ) {l c : ℤ} (le : l ≤ c) :
    ∑ a ∈ Icc l c, jump f l a = f c := by
  induction c, le using Int.leInduction with
  | base => simp [jump]
  | succ c h ih =>
    rw [show Icc l (c+1) = insert (c+1) (Icc l c) by
      ext i; simp only [mem_insert, mem_Icc]; omega, sum_insert (by simp), ih,
      jump, if_neg (by omega)]
    simp

theorem Profile.layer {f : ℤ → ℝ} {l t : ℤ} (p : Profile f l t) (z : ℤ)
    (hz : l ≤ z) (hu : z ≤ t-l) :
    f z = ∑ a ∈ levels l t, if a ≤ z ∧ z ≤ t-a then jump f l a else 0 := by
  rw [← sum_filter, show ((levels l t).filter fun a => a ≤ z ∧ z ≤ t-a) =
      Icc l (min z (t-z)) by ext; simp only [levels, mem_filter, mem_Icc]; omega,
      jumpSum _ (by omega)]
  rcases le_total z (t-z) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, p.symm z hz hu]

theorem Profile.jump {f : ℤ → ℝ} {l t : ℤ} (p : Profile f l t) {a : ℤ}
    (ha : a ∈ levels l t) : 0 ≤ Mass.jump f l a := by
  obtain ⟨h,k⟩ := mem_Icc.mp ha
  unfold Mass.jump
  split
  · exact p.nn a h (by omega)
  · exact sub_nonneg.mpr (p.inc a (by omega) (by omega))

theorem expandCount (A : Mat r n) (l t : Vec n) (w : Fin n → ℤ → ℝ) (y : Vec r)
    (hp : ∀ i, Profile (w i) (l i) (t i)) :
    count A l (t-l) w y =
      ∑ a ∈ Fintype.piFinset (fun i => levels (l i) (t i)),
        (fiber A (Icc a (t-a)) y).card * ∏ i, jump (w i) (l i) (a i) := by
  classical
  let F := fiber A (Icc l (t-l)) y
  let L := fun i => levels (l i) (t i)
  let J := fun i => jump (w i) (l i)
  have e (x : Vec n) (hx : x ∈ F) :
      wt w x = ∑ a ∈ Fintype.piFinset L,
        if a ≤ x ∧ x ≤ t-a then ∏ i, J i (a i) else 0 := by
    obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp hx).1
    unfold wt
    rw [prod_congr rfl (fun i _ => (hp i).layer (x i) (a i) (b i)),
      prod_univ_sum L (fun i d => if d ≤ x i ∧ x i ≤ t i-d then J i d else 0)]
    apply sum_congr rfl
    intro d _
    rw [prod_ite_zero]
    simp only [mem_univ, forall_true_left, forall_and, Pi.le_def, Pi.sub_apply]
  unfold count
  rw [sum_congr rfl e, sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← sum_filter]
  have sub : l ≤ a := fun i => (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).1
  have h : (F.filter fun x => a ≤ x ∧ x ≤ t-a) = fiber A (Icc a (t-a)) y := by
    ext x
    simp only [F, fiber, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,
      fun h => ⟨⟨⟨sub.trans h.1.1,h.1.2.trans (sub_le_sub_left sub t)⟩,h.2⟩,h.1⟩⟩
  rw [h, sum_const, nsmul_eq_mul]

theorem weightedCenter {A : Mat r n} (tu : A.IsTotallyUnimodular)
    (l t : Vec n) (w : Fin n → ℤ → ℝ) (b y : Vec r)
    (hc : A *ᵥ t = b+b) (hp : ∀ i, Profile (w i) (l i) (t i)) :
    count A l (t-l) w y ≤ count A l (t-l) w b := by
  rw [expandCount _ _ _ _ _ hp, expandCount _ _ _ _ _ hp]
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast centralBox (l := a) (u := t-a) tu (by rw [add_sub_cancel, hc]) y
  exact prod_nonneg fun i _ => (hp i).jump (Fintype.mem_piFinset.mp ha i)


structure Site (f : ℤ → ℝ) (l u : ℤ) : Prop where
  pos : ∀ i, l ≤ i → i ≤ u → 0 < f i
  lc : ∀ i, l < i → i < u → f (i-1) * f (i+1) ≤ f i ^ 2

theorem Site.balance {l u : ℤ} {f : ℤ → ℝ} (p : Site f l u) (i j : ℤ)
    (hi : l < i) (h : i ≤ j) (hj : j < u) :
    f (i-1)*f (j+1) ≤ f i * f j := by
  induction j, h using Int.leInduction with
  | base => simpa [sq] using p.lc i hi hj
  | succ j h ih =>
    apply le_of_mul_le_mul_left _ (p.pos j (by omega) (by omega))
    have a := p.lc (j+1) (by omega) hj
    rw [add_sub_cancel_right] at a
    linarith [mul_le_mul_of_nonneg_left a (p.pos (i-1) (by omega) (by omega)).le,
      mul_le_mul_of_nonneg_right (ih (by omega)) (p.pos (j+1) (by omega) (by omega)).le]

theorem Site.profile {l u : ℤ} {f : ℤ → ℝ} (p : Site f l u) (t : ℤ) :
    Profile (fun a => f a * f (t-a)) (max l (t-u)) t where
  nn a l1 l2 := mul_nonneg (p.pos _ (by omega) (by omega)).le
    (p.pos _ (by omega) (by omega)).le
  symm a _ _ := by rw [sub_sub_cancel,mul_comm]
  inc a l1 l2 := by
    rw [show t - (a-1) = t-a+1 by omega]
    exact p.balance _ _ (by omega) l2 (by omega)

def pairWeight (w : Fin n → ℤ → ℝ) (t : Vec n) (i : Fin n) (a : ℤ) :=
  w i a * w i (t i - a)

def sums (l u : Vec n) :=
  (Icc l u ×ˢ Icc l u).image fun z => z.1 + z.2

theorem pairGroup (A : Mat r n) (l u : Vec n) (w : Fin n → ℤ → ℝ) (y z : Vec r)
    (t : Vec n) :
    (∑ q ∈ (fiber A (Icc l u) y ×ˢ fiber A (Icc l u) z) with q.1 + q.2 = t,
      wt w q.1 * wt w q.2) =
      if A *ᵥ t = y+z then
        count A (l ⊔ (t-u)) (t - (l ⊔ (t-u))) (pairWeight w t) y else 0 := by
  have box (x : Vec n) : x ∈ Icc (l ⊔ (t-u)) (t - (l ⊔ (t-u))) ↔
      x ∈ Icc l u ∧ t-x ∈ Icc l u := by
    simp only [mem_Icc, sup_le_iff, Pi.le_def, Pi.sub_apply, Pi.sup_apply]
    constructor
    · rintro ⟨⟨a,b⟩,c⟩
      refine ⟨⟨a,fun i => ?_⟩,fun i => ?_,fun i => ?_⟩
      all_goals specialize c i; specialize b i; omega
    · rintro ⟨⟨a,b⟩,c,d⟩
      refine ⟨⟨a,fun i => ?_⟩,fun i => ?_⟩
      all_goals specialize b i; specialize c i; specialize d i; omega
  split
  · rename_i he
    apply sum_bij' (fun p _ => p.1) (fun x _ => (x,t-x))
    · rintro ⟨x,y'⟩ hp
      simp only [mem_filter, mem_product, fiber] at hp
      simp only [fiber,mem_filter,box]
      rw [← hp.2,add_sub_cancel_left]
      exact ⟨⟨hp.1.1.1,hp.1.2.1⟩,hp.1.1.2⟩
    · intro x hx
      simp only [fiber,mem_filter,box] at hx
      simp [mem_filter, fiber, hx.1.1, hx.1.2, hx.2, mulVec_sub, he]
    · rintro ⟨x,y'⟩ hp
      have eq : x + y' = t := (mem_filter.mp hp).2
      simp [← eq]
    · intros; rfl
    · rintro ⟨x,y'⟩ hp
      have eq : x + y' = t := (mem_filter.mp hp).2
      simp [wt, pairWeight, ← eq, prod_mul_distrib]
  · rename_i he
    apply sum_eq_zero
    rintro ⟨x,y'⟩ hp
    simp only [mem_filter, mem_product, fiber] at hp
    exact (he (by rw [← hp.2, mulVec_add, hp.1.1.2, hp.1.2.2])).elim

theorem squareExpand (A : Mat r n) (l u : Vec n) (w : Fin n → ℤ → ℝ) (y z : Vec r) :
    count A l u w y * count A l u w z = ∑ t ∈ sums l u,
      if A *ᵥ t = y+z then
        count A (l ⊔ (t-u)) (t - (l ⊔ (t-u))) (pairWeight w t) y else 0 := by
  simp_rw [← pairGroup]
  rw [sum_fiberwise_of_maps_to, count, count, sum_mul_sum, sum_product]
  intro q h
  obtain ⟨a,b⟩ := mem_product.mp h
  exact mem_image.mpr ⟨q,mem_product.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp b).1⟩,rfl⟩

theorem midpointCount {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {l u : Vec n} {w : Fin n → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (b y z : Vec r) (he : y+z = b+b) :
    count A l u w y * count A l u w z ≤ count A l u w b ^ 2 := by
  rw [sq, squareExpand, squareExpand, he]
  apply sum_le_sum
  intro t _
  split
  · rename_i h
    exact weightedCenter tu _ _ _ b y h fun i => (s i).profile _
  · exact le_rfl


theorem posCountIff {A : Mat r n} {l u : Vec n} {w : Fin n → ℤ → ℝ}
    (s : ∀ i, Site (w i) (l i) (u i)) (y : Vec r) :
    0 < count A l u w y ↔ (fiber A (Icc l u) y).Nonempty := by
  constructor
  · intro h
    by_contra h'
    rw [count,not_nonempty_iff_eq_empty.mp h',sum_empty] at h
    exact lt_irrefl _ h
  · intro h
    apply sum_pos _ h
    intro x hx
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact prod_pos fun i _ => (s i).pos _ (hl i) (hu i)

theorem countConvexSupport {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {l u : Vec n} {w : Fin n → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    {y z b : Vec r} (hy : 0 < count A l u w y) (hz : 0 < count A l u w z)
    (a c : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (sum : a+c = 1)
    (eq : a • liftV y + c • liftV z = liftV b) :
    0 < count A l u w b := by
  obtain ⟨x,hx⟩ := (posCountIff s _).mp hy
  obtain ⟨v,hv⟩ := (posCountIff s _).mp hz
  obtain ⟨ix,ex⟩ := (liftBox (A := A) (l := l) (u := u) (b := y) x).mpr hx
  obtain ⟨iv,ev⟩ := (liftBox (A := A) (l := l) (u := u) (b := z) v).mpr hv
  apply (posCountIff s _).mpr
  apply feasible (x := a • liftV x + c • liftV v) tu
  refine ⟨convex_Icc _ _ ix iv ha hc sum, ?_⟩
  change liftA A *ᵥ _ = liftV b
  change liftA A *ᵥ liftV x = liftV y at ex
  change liftA A *ᵥ liftV v = liftV z at ev
  rw [mulVec_add, mulVec_smul, mulVec_smul, ex, ev, eq]

def line (b d : Vec r) (k : ℤ) := b + k • d

theorem liftLine (b d : Vec r) (k : ℤ) :
    liftV (line b d k) = liftV b + (k:ℝ) • liftV d := by
  ext i
  simp [liftV, line]

theorem lineInterval {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {l u : Vec n} {w : Fin n → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (b d : Vec r) (i j k : ℤ) (h : i ≤ j) (g : j ≤ k)
    (hi : 0 < count A l u w (line b d i)) (hk : 0 < count A l u w (line b d k)) :
    0 < count A l u w (line b d j) := by
  rcases (h.trans g).eq_or_lt with he | he
  · rwa [show j = i by omega]
  have a : (i:ℝ) ≤ j := by exact_mod_cast h
  have c : (j:ℝ) ≤ k := by exact_mod_cast g
  have e : (i:ℝ) < k := by exact_mod_cast he
  have hp : 0 < (k:ℝ) - i := by linarith
  refine countConvexSupport tu s hi hk (((k:ℝ)-j)/(k-i)) (((j:ℝ)-i)/(k-i))
    (div_nonneg (by linarith) hp.le) (div_nonneg (by linarith) hp.le) ?_ ?_
  · field_simp; ring
  · simp only [liftLine]
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring

theorem lineLC {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {l u : Vec n} {w : Fin n → ℤ → ℝ} (s : ∀ i, Site (w i) (l i) (u i))
    (b d : Vec r) (i : ℤ) :
    count A l u w (line b d (i-1)) * count A l u w (line b d (i+1)) ≤
      count A l u w (line b d i)^2 := by
  apply midpointCount tu s
  simp only [line, sub_smul, one_smul, add_smul]
  abel

open Trunc in
theorem brackets (p : Law) :
    (∃ i : ℤ, 0 < p.p i ∧ (i:ℝ) ≤ p.mean) ∧
    (∃ j : ℤ, 0 < p.p j ∧ p.mean ≤ (j:ℝ)) := by
  have ne : ∃ i, 0 < p.p i := by
    by_contra! h
    have e : p.p = 0 := funext fun i => le_antisymm (h i) (p.nonneg i)
    have a := p.prob.tsum_eq
    simp [e] at a
  obtain ⟨k,hk⟩ := ne
  have z := centered p
  constructor
  · by_contra! h
    have hn : ∀ i, 0 ≤ m1 p i := by
      intro i
      rcases (p.nonneg i).eq_or_lt with e|e
      · simp [m1,← e]
      · exact mul_nonneg (sub_nonneg.mpr (h i e).le) e.le
    have q := z.summable.tsum_pos hn k (mul_pos (sub_pos.mpr (h k hk)) hk)
    rw [z.tsum_eq] at q
    exact lt_irrefl _ q
  · by_contra! h
    have hn : ∀ i, 0 ≤ -m1 p i := by
      intro i
      rcases (p.nonneg i).eq_or_lt with e|e
      · simp [m1,← e]
      · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h i e).le) e.le)
    have q := z.neg.summable.tsum_pos hn k
      (neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr (h k hk)) hk))
    rw [z.neg.tsum_eq, neg_zero] at q
    exact lt_irrefl _ q

theorem massPositive {A : Mat r n} (tu : A.IsTotallyUnimodular)
    {p : Fin n → Law} {b : Vec r} (hb : Central A p b) :
    0 < mass A p b := by
  choose l hl using fun i => (brackets (p i)).1
  choose u hu using fun i => (brackets (p i)).2
  have hf : (fun i => (p i).mean) ∈ boxFiber A l u b :=
    ⟨⟨fun i => (hl i).2, fun i => (hu i).2⟩, hb⟩
  obtain ⟨x,hx⟩ := feasible tu hf
  obtain ⟨a,e⟩ := mem_filter.mp hx
  obtain ⟨c,d⟩ := mem_Icc.mp a
  let f (v : Vec n) := if A *ᵥ v = b then joint p v else 0
  have nnf : ∀ v, 0 ≤ f v := fun v => by unfold f; split <;> simp [nn]
  have hs : Summable f := (normalized p).summable.of_nonneg_of_le nnf
    (fun v => by unfold f; split <;> simp [nn])
  apply hs.tsum_pos nnf x
  rw [show f x = joint p x from if_pos e]
  exact prod_pos fun i _ => (p i).interval _ _ _ (c i) (d i) (hl i).1 (hu i).1

end Mass
