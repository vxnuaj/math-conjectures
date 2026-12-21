module
public import PlanarCover.Distance
/-! Wired regions with small frontiers. The energy of direct contacts
is subtracted before bisecting a voltage drop. -/
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)
variable (sc : SimpleConnected G) {k : ℕ} (thin : Thin G k)

def Rim (A B F : Finset V) := ∀ u ∈ A, ∀ v ∈ G u, v ∉ A → v ∉ B → u ∈ F

def tag (A B : Finset V) (u v : V) : ℚ :=
  if u ∈ A ∧ v ∈ B ∨ v ∈ A ∧ u ∈ B then 1 else 0

def free (A B : Finset V) (f : V → ℚ) (u v : V) :=
  (f u - f v)^2 - tag A B u v

def total (r : V → V → ℚ) := ∑ u, ∑ v ∈ G u, r u v

lemma contacts {F H : Finset V} (hf : F.card ≤ k) (hh : H.card ≤ k) :
    total G (tag F H) ≤ 2*(k:ℚ)^2 := by
  let t := fun (S T : Finset V) (u v : V) => if u ∈ S ∧ v ∈ T then (1:ℚ) else 0
  have ct (S T : Finset V) : total G (t S T) ≤ (S.card:ℚ)*T.card := by
    calc
      _ ≤ ∑ u : V, ∑ v : V, t S T u v := sum_le_sum fun u _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => by unfold t; split <;> simp)
      _ = _ := by simp [t,ite_and]
  have h : total G (tag F H) ≤ total G (t F H) + total G (t H F) := by
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    unfold tag t
    split_ifs <;> first | norm_num1; done | grind
  have le : (F.card:ℚ)*H.card ≤ (k:ℚ)^2 := by
    rw [sq]; exact_mod_cast Nat.mul_le_mul hf hh
  linarith [ct F H,ct H F]

include sc thin in
lemma divide (A B : Finset V) (ca : conn G A) (cb : conn G B)
    (nb : B.Nonempty) (dis : Disjoint A B) :
    ∃ C T, A ⊆ C ∧ conn G (Cᶜ) ∧ conn G (C ∪ T) ∧ Disjoint C B ∧
      T ⊆ Cᶜ ∧ Disjoint T B ∧ T.card ≤ k ∧
      (∀ x ∈ C, ∀ y ∈ G x, y ∉ C → (x ∈ A ∧ y ∈ B) ∨ y ∈ T) := by
  classical
  obtain ⟨C,sub,hc,cd,mk,mx⟩ := expand G A B ca dis
  let T := univ.filter fun v => v ∉ C ∧ v ∉ B ∧ adj G C v
  have tt (v) (hv : v ∈ T) := (mem_filter.mp hv).2
  have tk : T.card ≤ k := thin C B T hc cb cd (by
    intro v hv
    obtain ⟨h1,h2,h3⟩ := tt v hv
    exact ⟨h1,h2,h3,mx v h3 h1 h2⟩)
  have ct := grow G C T hc (fun v hv => (tt v hv).2.2)
  have tsub : T ⊆ Cᶜ := fun v hv => mem_compl.mpr (tt v hv).1
  have td : Disjoint T B := disjoint_left.mpr fun v hv => (tt v hv).2.1
  refine ⟨C,T,sub,?_,ct,cd,tsub,td,tk,?_⟩
  · obtain ⟨b,hb⟩ := nb
    have bc : B ⊆ Cᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp cd.symm h)
    intro c he x y hx hy
    have same (v) (hv : v ∈ B) : c v = c b :=
      cb c (fun i j hi hj => he i j (bc hi) (bc hj)) v b hv hb
    have out (u v) (hu : u ∈ C) (hv : v ∉ C) (e : v ∈ G u) : c v = c b := by
      by_cases vb : v ∈ B
      · exact same v vb
      obtain ⟨z,hz,ez⟩ := mx v ⟨u,hu,e⟩ hv vb
      exact (he z v (bc hz) (mem_compl.mpr hv) ez).symm.trans (same z hz)
    let p := fun u => if u ∈ C then c b else c u
    have eq : ∀ u v, True → True → v ∈ G u → p u = p v := by
      intro u v _ _ e
      unfold p
      split_ifs with a d d
      · rfl
      · exact (out u v a d e).symm
      · exact out v u d a ((sc.2.1 u v).mp e)
      · exact he u v (mem_compl.mpr a) (mem_compl.mpr d) e
    simpa [p,mem_compl.mp hx,mem_compl.mp hy] using sc.2.2 p eq x y trivial trivial
  · intro x hx y e h
    by_cases ey : y ∈ B
    · exact .inl ⟨mk x hx ⟨y,ey,(sc.2.1 _ _).mp e⟩,ey⟩
    · exact .inr (mem_filter.mpr ⟨mem_univ _,h,ey,x,hx,e⟩)


omit [Fintype V] in
lemma tag_le {A B C F T : Finset V} {u v : V}
    (h : ∀ x y, (x = u ∧ y = v ∨ x = v ∧ y = u) →
      x ∈ A → y ∈ C → y ∈ B ∨ (x ∈ F ∧ y ∈ T)) :
    tag A C u v ≤ tag A B u v + tag F T u v := by
  have h₁ := h u v (.inl ⟨rfl,rfl⟩)
  have h₂ := h v u (.inr ⟨rfl,rfl⟩)
  unfold tag
  split_ifs <;> grind

omit [Fintype V] in
lemma tag_rev (A B : Finset V) (u v : V) : tag A B u v = tag B A u v := by
  unfold tag; split_ifs <;> grind

lemma orth {C : Finset V} {u v : V} {f g : V → ℚ} {j : ℚ}
    (hf : ∀ x ∈ Cᶜ, f x = 0) (hg : ∀ x ∈ C, g x = j)
    (hu : u ∈ C → v ∉ C → g v = j)
    (hv : v ∈ C → u ∉ C → g u = j) :
    (f u + g u - (f v + g v))^2 = (f u - f v)^2 + (g u - g v)^2 := by
  by_cases a : u ∈ C
  · by_cases b : v ∈ C
    · rw [hg u a, hg v b]; ring
    · rw [hg u a, hu a b]; ring
  · by_cases b : v ∈ C
    · rw [hg v b, hv b a]; ring
    · rw [hf u (mem_compl.mpr a),hf v (mem_compl.mpr b)]; ring

include sc in
lemma split_cost {A B C F H T : Finset V} {f g : V → ℚ}
    (sub : A ⊆ C) (cd : Disjoint C B) (td : Disjoint T B)
    (fr : Rim G A B F) (hr : Rim G B A H)
    (out : ∀ x ∈ C, ∀ y ∈ G x, y ∉ C → (x ∈ A ∧ y ∈ B) ∨ y ∈ T)
    (f1 : ∀ x ∈ A, f x = 1) (f0 : ∀ x ∈ Cᶜ, f x = 0)
    (g1 : ∀ x ∈ C ∪ T, g x = 1) (g0 : ∀ x ∈ B, g x = 0) :
    4*total G (free A B (fun x => (f x + g x)/2)) ≤
    total G (free A Cᶜ f) + total G (free (C ∪ T) B g) +
    total G (tag F T) + total G (tag H T) := by
  unfold total
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun v e => ?_
  have rel (x y) (h : x=u ∧ y=v ∨ x=v ∧ y=u) : y ∈ G x := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact (sc.2.1 _ _).mp e
  have a : tag A Cᶜ u v ≤ tag A B u v + tag F T u v := by
    apply tag_le
    intro x y he hx hy
    have hn := mem_compl.mp hy
    have ex := rel x y he
    by_cases h : y ∈ B
    · exact .inl h
    exact .inr ⟨fr x hx y ex (fun w => hn (sub w)) h,
      (out x (sub hx) y ex hn).resolve_left (fun w => h w.2)⟩
  have b : tag (C ∪ T) B u v ≤ tag A B u v + tag H T u v := by
    rw [tag_rev (C ∪ T), tag_rev A]
    apply tag_le
    intro x y he hx hy
    have ex := rel x y he
    have xn := disjoint_left.mp cd.symm hx
    by_cases h : y ∈ A
    · exact .inl h
    have yc : y ∉ C := by
      intro w
      have ty := out y w x ((sc.2.1 _ _).mp ex) xn
      -- A neighbour in B cannot also belong to the separator.
      exact h (ty.resolve_right (fun t => disjoint_left.mp td t hx)).1
    exact .inr ⟨hr x hx y ex (fun w => disjoint_left.mp td ((mem_union.mp hy).resolve_left yc) w) h,(mem_union.mp hy).resolve_left yc⟩
  have ab : (f u + g u - (f v + g v))^2 =
      (f u - f v)^2 + (g u - g v)^2 + 2 * tag A B u v := by
    have one (x) (hx : x ∈ A) := g1 x (mem_union_left _ (sub hx))
    have zero (x) (hx : x ∈ B) := f0 x (mem_compl.mpr (disjoint_left.mp cd.symm hx))
    unfold tag
    split
    next h =>
      rcases h with ⟨l,r⟩|⟨l,r⟩
      · rw [f1 u l,one u l,zero v r,g0 v r]; ring
      · rw [f1 v l,one v l,zero u r,g0 u r]; ring
    next h =>
      rw [mul_zero,add_zero]
      apply orth f0 (fun x hx => g1 x (mem_union_left _ hx))
      · exact fun h₁ h₂ => g1 v (mem_union_right _ ((out u h₁ v e h₂).resolve_left
          fun w => h (.inl w)))
      · exact fun h₁ h₂ => g1 u (mem_union_right _ ((out v h₁ u ((sc.2.1 _ _).mp e) h₂).resolve_left
          fun w => h (.inr w)))
  unfold free
  linarith only [a,b,ab]


include sc thin in
theorem wired (A B F H : Finset V) (ca : conn G A) (cb : conn G B)
    (nb : B.Nonempty) (dis : Disjoint A B) (fr : Rim G A B F) (hr : Rim G B A H)
    (fk : F.card ≤ k) (hk : H.card ≤ k) :
    ∃ f, (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0) ∧
      total G (free A B f) ≤ 2*(k:ℚ)^2 := by
  suffices ∀ n : ℕ, (A ∪ B)ᶜ.card ≤ n → ∃ f, (∀ x ∈ A, f x = 1) ∧
      (∀ x ∈ B, f x = 0) ∧ total G (free A B f) ≤ 2*(k:ℚ)^2 from
    this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing A B F H with
  | h n ih =>
    intro hn
    obtain ⟨C,T,sub,cc,ct,cd,tc,td,tk,out⟩ := divide G sc thin A B ca cb nb dis
    have bc : B ⊆ Cᶜ := fun _ h => mem_compl.mpr (disjoint_left.mp cd.symm h)
    have away : Disjoint (C ∪ T) B := disjoint_union_left.mpr ⟨cd,td⟩
    have inC : C ⊆ C ∪ T := subset_union_left
    have rev (u) (hu : u ∈ Cᶜ) (v) (e : v ∈ G u) (hv : v ∈ C) (na : v ∉ A) :
        u ∈ T := (out v hv u ((sc.2.1 _ _).mp e) (mem_compl.mp hu)).resolve_left
          fun w => na w.1
    by_cases nt : T.Nonempty
    · obtain ⟨t,ht⟩ := nt
      have lt (D : Finset V) (hd : A ∪ B ⊆ D) (td' : t ∈ D) :
          Dᶜ.card < n := by
        refine lt_of_lt_of_le (card_lt_card ⟨?_,?_⟩) hn
        · exact fun x hx => mem_compl.mpr fun w => mem_compl.mp hx (hd w)
        · intro bad
          apply mem_compl.mp (bad (x := t) (mem_compl.mpr ?_)) td'
          intro w
          exact (mem_union.mp w).elim (fun h => mem_compl.mp (tc ht) (sub h))
            (disjoint_left.mp td ht)
      have l := lt (A ∪ Cᶜ) (union_subset_union (Subset.refl _) bc) (mem_union_right _ (tc ht))
      have r := lt (C ∪ T ∪ B) (union_subset_union (sub.trans inC) (Subset.refl _))
        (mem_union_left _ (mem_union_right _ ht))
      have lf : Rim G A Cᶜ F := fun x hx y e na nc =>
        fr x hx y e na (fun h => nc (bc h))
      have lh : Rim G Cᶜ A T := fun x hx y e nc na =>
        rev x hx y e (by simpa using nc) na
      have rf : Rim G (C ∪ T) B T := by
        intro x hx y e nc nb'
        rcases mem_union.mp hx with a|a
        · exact ((out x a y e (fun h => nc (inC h))).elim
            (fun h => (nb' h.2).elim) fun h => (nc (mem_union_right _ h)).elim)
        · exact a
      have rh : Rim G B (C ∪ T) H := fun x hx y e nby nc =>
        hr x hx y e nby (fun h => nc (inC (sub h)))
      obtain ⟨f,f1,f0,ef⟩ := ih _ l A Cᶜ F T ca cc (nb.mono bc)
        (disjoint_left.mpr fun _ ha h => mem_compl.mp h (sub ha)) lf lh fk tk le_rfl
      obtain ⟨g,g1,g0,eg⟩ := ih _ r (C ∪ T) B T H ct cb nb away rf rh tk hk le_rfl
      refine ⟨fun x => (f x + g x)/2,?_,?_,?_⟩
      · intro x h; dsimp only; rw [f1 x h,g1 x (inC (sub h))]; norm_num
      · intro x h; dsimp only; rw [f0 x (bc h),g0 x h]; norm_num
      · linarith only [split_cost G sc sub cd td fr hr out f1 f0 g1 g0,ef,eg,
          contacts G fk tk,contacts G hk tk]
    · let f := fun x => if x ∈ C then (1:ℚ) else 0
      refine ⟨f,fun x h => if_pos (sub h),fun x h => if_neg (mem_compl.mp (bc h)),?_⟩
      have zero : total G (free A B f) ≤ 0 := by
        refine sum_nonpos fun u _ => sum_nonpos fun v e => ?_
        unfold free f tag
        have cross (x y) (hx : x ∈ C) (ee : y ∈ G x) (hy : y ∉ C) :
            x ∈ A ∧ y ∈ B := (out x hx y ee hy).resolve_right fun z => nt ⟨y,z⟩
        have uv := fun hx hy => cross u v hx e hy
        have vu := fun hx hy => cross v u hx ((sc.2.1 _ _).mp e) hy
        split_ifs <;> grind
      exact zero.trans (by positivity)


include sc thin in
lemma full_wired (A B F H : Finset V) (ca : conn G A) (cb : conn G B)
    (nb : B.Nonempty) (dis : Disjoint A B) (fr : Rim G A ∅ F) (hr : Rim G B ∅ H)
    (fk : F.card ≤ k) (hk : H.card ≤ k) :
    ∃ f, (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0) ∧ E G f ≤ 4*(k:ℚ)^2 := by
  obtain ⟨f,fa,fb,h⟩ := wired G sc thin A B F H ca cb nb dis
    (fun x hx y e hn _ => fr x hx y e hn (notMem_empty _))
    (fun x hx y e hn _ => hr x hx y e hn (notMem_empty _)) fk hk
  refine ⟨f,fa,fb,?_⟩
  have eh : E G f ≤ total G (free A B f) + total G (tag F H) := by
    unfold E total
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun v e => ?_
    have ft (x y) (hx : x ∈ A) (hy : y ∈ B) (he : y ∈ G x) :
        x ∈ F ∧ y ∈ H :=
      ⟨fr x hx y he (disjoint_left.mp dis.symm hy) (notMem_empty _),
       hr y hy x ((sc.2.1 _ _).mp he) (disjoint_left.mp dis hx) (notMem_empty _)⟩
    have uv := fun hx hy => ft u v hx hy e
    have vu := fun hx hy => ft v u hx hy ((sc.2.1 _ _).mp e)
    unfold free tag
    split_ifs <;> grind
  linarith only [h,eh,contacts G fk hk]

variable (hk : 1 ≤ k)
/-- Twice the energy available at one separation of connected regions. -/
def PerLayer (k : ℕ) (L : ℚ) :=
  ∀ A B F H : Finset V, conn G A → conn G B → B.Nonempty → Disjoint A B →
    Rim G A ∅ F → Rim G B ∅ H → F.card ≤ k → H.card ≤ k →
    ∃ f, (∀ x ∈ A, f x = 1) ∧ (∀ x ∈ B, f x = 0) ∧ E G f ≤ L

/-- The comparison for a rational factor, using twice-counted energy. -/
def Ratio (C : ℚ) :=
  ∀ a b : V, ∀ d : ℕ, 0 < d → a ∉ ball G b (d-1) →
    ∃ f, f a = 1 ∧ f b = 0 ∧ (d:ℚ)*E G f ≤ 2*C

include sc thin hk in
lemma climb_with {L : ℚ} (budget : PerLayer G k L) (b : V) (n : ℕ) (A F : Finset V) (ca : conn G A)
    (fr : Rim G A ∅ F) (fk : F.card ≤ k) (far : Disjoint A (ball G b n)) :
    ∃ f, (∀ x ∈ A, f x = (n:ℚ)+1) ∧ f b = 0 ∧
      E G f ≤ ((n:ℚ)+1)*L := by
  induction n generalizing A F with
  | zero =>
    obtain ⟨f,fa,fb,h⟩ := budget A {b} F {b} ca (one G b)
      (singleton_nonempty _) far fr (fun _ hx _ _ _ _ => hx) fk (by simpa using hk)
    exact ⟨f,by simpa using fa,fb b (mem_singleton_self _),by simpa using h⟩
  | succ n ih =>
    have db : Disjoint A (ball G b n) :=
      disjoint_left.mpr fun _ hx hy => disjoint_left.mp far hx (larger G b n hy)
    obtain ⟨C,T,sub,cc,ct,cd,tc,td,tk,out⟩ :=
      divide G sc thin A (ball G b n) ca (ball_conn G b n) ⟨_,center G b n⟩ db
    have sep (x) (hx : x ∈ C) (y) (e : y ∈ G x) (hy : y ∉ C) : y ∈ T :=
      (out x hx y e hy).resolve_left fun w =>
        disjoint_left.mp far w.1 (absorb G n w.2 ((sc.2.1 _ _).mp e))
    have rf : Rim G (C ∪ T) ∅ T := by
      intro x hx y e ny _
      rcases mem_union.mp hx with a|a
      · exact (ny (mem_union_right _ (sep x a y e (fun h => ny (mem_union_left _ h))))).elim
      · exact a
    have cf : Rim G Cᶜ ∅ T := fun x hx y e hy _ =>
      sep y (by simpa using hy) x ((sc.2.1 _ _).mp e) (mem_compl.mp hx)
    have bc := mem_compl.mpr (disjoint_left.mp cd.symm (center G b n))
    obtain ⟨f,fa,f0,ef⟩ := budget A Cᶜ F T ca cc ⟨b,bc⟩
      (disjoint_left.mpr fun _ h w => mem_compl.mp w (sub h)) fr cf fk tk
    obtain ⟨g,g1,g0,eg⟩ := ih (C ∪ T) T ct rf tk (disjoint_union_left.mpr ⟨cd,td⟩)
    refine ⟨fun x => f x + g x,?_,?_,?_⟩
    · intro x h
      dsimp only
      rw [fa x h,g1 x (mem_union_left _ (sub h)),Nat.cast_succ]; ring
    · simp [f0 b bc,g0]
    · have cost : E G (fun x => f x + g x) = E G f + E G g := by
        unfold E
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y he => ?_
        apply orth f0 (fun v hv => g1 v (mem_union_left _ hv))
        · exact fun a d => g1 y (mem_union_right _ (sep x a y he d))
        · exact fun a d => g1 x (mem_union_right _ (sep y a x ((sc.2.1 _ _).mp he) d))
      rw [cost,Nat.cast_succ]
      linarith only [eg,ef]

include sc thin hk in
lemma climb (b : V) (n : ℕ) (A F : Finset V) (ca : conn G A)
    (fr : Rim G A ∅ F) (fk : F.card ≤ k) (far : Disjoint A (ball G b n)) :
    ∃ f, (∀ x ∈ A, f x = (n:ℚ)+1) ∧ f b = 0 ∧
      E G f ≤ ((n:ℚ)+1)*(4*(k:ℚ)^2) := by
  exact climb_with G sc thin hk (full_wired G sc thin) b n A F ca fr fk far

include sc thin hk in
theorem by_layers {C : ℚ} (budget : PerLayer G k (2*C)) : Ratio G C := by
  intro a b d hd ha
  obtain ⟨f,fa,fb,ef⟩ := climb_with G sc thin hk budget b (d-1) {a} {a}
    (one G a) (fun _ h _ _ _ _ => h) (by simpa using hk) (by simpa using ha)
  have eq : ((d-1:ℕ):ℚ)+1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  have hp : (0:ℚ) < d := by exact_mod_cast hd
  rw [eq] at ef
  refine ⟨fun x => f x / d,?_,by simp [fb],?_⟩
  · simp [fa a (mem_singleton_self a),eq,hp.ne']
  · rw [scale,← mul_div_assoc,div_le_iff₀ (pow_pos hp 2)]
    linarith only [mul_le_mul_of_nonneg_left ef hp.le]

include sc hk in
theorem quadratic (ex : Excludes G (k+1)) : Compares G (2*k^2) := by
  intro a b d hd ha
  obtain ⟨f,fa,fb,ef⟩ := climb G sc (thin_of_excludes sc.2.1 ex) hk b (d-1) {a} {a}
    (one G a) (fun _ h _ _ _ _ => h) (by simpa using hk) (by simpa using ha)
  have eq : ((d-1:ℕ):ℚ)+1 = d := by exact_mod_cast Nat.sub_add_cancel hd
  have hp : (0:ℚ) < d := by exact_mod_cast hd
  rw [eq] at ef
  refine ⟨fun x => f x / d,?_,by simp [fb],?_⟩
  · simp [fa a (mem_singleton_self a),eq,hp.ne']
  · rw [scale,← mul_div_assoc,div_le_iff₀ (pow_pos hp 2)]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left ef hp.le]

end Cover.Voltage

