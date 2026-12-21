module
public import PlanarCover.Interface
/-! Energy charges for contacts and for free edges at two interfaces. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Slabs
open Finset Five
variable {V : Type} [DecidableEq V] {G : V → Finset V}
variable {R U C A B P Q : Finset V} {k p i : ℕ} {x y : V}

def fee (P Q : Finset V) (x y : V) : ℚ := if x ∈ P ∧ y ∈ Q then 1 else 0

lemma count_fee [Fintype V] (sym : Sym G) (P Q : Finset V) :
    total G (tag P Q) ≤ 2 * total G (fee P Q) := by
  have e : total G (fee Q P) = total G (fee P Q) := by
    have eq (S T : Finset V) : total G (fee S T) =
        ∑ x, ∑ y, (if y ∈ G x then fee S T x y else 0) := by simp [total]
    rw [eq,eq,sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [sym v u,fee,and_comm]
  apply le_trans (b := total G (fee P Q) + total G (fee Q P)) _ (by rw [e,two_mul])
  unfold total
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  unfold tag fee
  split_ifs <;> first | norm_num1; done | grind

lemma amount [Fintype V] (h : ∀ x ∈ P, (G x ∩ Q).card ≤ p) (le : P.card ≤ k) :
    total G (fee P Q) ≤ (k:ℚ)*p := by
  have c (x) : ∑ y ∈ G x, fee P Q x y ≤ if x ∈ P then (p:ℚ) else 0 := by
    split
    next t =>
      have e : ∑ y ∈ G x, fee P Q x y = ((G x ∩ Q).card:ℚ) := by
        simp [fee,t]
      rw [e]
      exact_mod_cast h x t
    next t => simp [fee,t]
  refine (sum_le_sum (s := univ) (fun x _ => c x)).trans ?_
  simpa using mul_le_mul_of_nonneg_right (show (P.card:ℚ) ≤ k by exact_mod_cast le)
    (show (0:ℚ) ≤ p by positivity)

lemma count_tag [Fintype V] (sym : Sym G) (h : ∀ x ∈ P, (G x ∩ Q).card ≤ p)
    (le : P.card ≤ k) : total G (tag P Q) ≤ 2*k*(p:ℚ) := by
  linarith only [amount h le,count_fee sym P Q]

lemma count_cut [Fintype V] (L : Layout G A B R U C k) (hi : i ≤ 2) :
    total G (tag (bank G R U C (i+1)) (rest G R U C (i+1))) ≤ 2*k := by
  let H := torso G R U
  let D := stage H R C i
  let F := front H R D
  let T := rest G R U C (i+1)
  have p : ∀ x ∈ F, (G x ∩ T).card ≤ 1 := by
    intro x h
    refine (card_le_card ?_).trans (L.pk.sparse hi h)
    intro y g
    obtain ⟨e,l⟩ := mem_inter.mp g
    obtain ⟨r,n⟩ := mem_sdiff.mp l
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨t_edge (mem_front.mp h).1 r
      (by rintro rfl; exact L.sc.1 x e) e,r⟩,n⟩
  have fk : F.card ≤ k := (L.pk.bound (by omega)).trans L.root_count
  have m : total G (fee (bank G R U C (i+1)) T) ≤ total G (fee F T) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y e => ?_
    unfold fee
    split
    next t =>
      obtain ⟨xq,yq⟩ := t
      obtain ⟨yr,yn⟩ := mem_sdiff.mp yq
      have g : y ∈ H x := t_edge (L.inside _ xq) yr
        (by rintro rfl; exact L.sc.1 x e) e
      have n : x ∉ D := fun h => yn (touch_next h yr g)
      unfold bank at xq
      rw [stage] at xq
      rw [if_pos ⟨(mem_union.mp xq).resolve_left n,yq⟩]
    next => split <;> norm_num
  have a := (count_fee L.sc.2 (bank G R U C (i+1)) T).trans
    (mul_le_mul_of_nonneg_left (m.trans (amount p fk)) (by norm_num))
  simpa only [Nat.cast_one,mul_one] using a

lemma tag_nn (A B : Finset V) (x y : V) : 0 ≤ tag A B x y := by
  unfold tag; split <;> norm_num

structure Fixed (A B : Finset V) (f : V → ℚ) : Prop where
  one : ∀ x ∈ A, f x = 1
  zero : ∀ x ∈ B, f x = 0
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1

variable {f g : V → ℚ}

lemma Fixed.nn (h : Fixed A B f) (x y : V) : 0 ≤ free A B f x y := by
  unfold free tag
  split
  next e =>
    rcases e with ⟨i,j⟩|⟨i,j⟩
    · rw [h.one x i,h.zero y j]; norm_num
    · rw [h.one y i,h.zero x j]; norm_num
  · simp only [sub_zero]; exact sq_nonneg _

def half (f g : V → ℚ) := fun x => (f x+g x)/2

omit [DecidableEq V] in
lemma Fixed.pair (h : Fixed A B f) (j : Fixed P Q g)
    {D X : Finset V} (da : D ⊆ A) (dp : D ⊆ P) (xb : X ⊆ B) (xq : X ⊆ Q) :
    Fixed D X (half f g) :=
  ⟨fun x t => by norm_num [half,h.one _ (da t),j.one _ (dp t)],
    fun x t => by norm_num [half,h.zero _ (xb t),j.zero _ (xq t)],fun x => by
      have a := h.range x
      have b := j.range x
      unfold half; constructor <;> linarith⟩


lemma Fixed.limit (h : Fixed A B f) (x y : V) : free A B f x y ≤ 1 := by
  have l := h.range x
  have u := h.range y
  have a : -1 ≤ f x-f y := by linarith
  have b : f x-f y ≤ 1 := by linarith
  have t := mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ f x-f y+1 by linarith)
  unfold free
  linarith only [t,tag_nn A B x y]

lemma swap_free (A B : Finset V) (f : V → ℚ) (x y : V) :
    free A B f x y = free A B f y x := by
  unfold free tag
  rw [sub_sq_comm (f x)]
  simp only [or_comm]

lemma swap_tag (A B : Finset V) (x y : V) : tag A B x y = tag A B y x := by
  unfold tag
  simp only [or_comm]

def bright [Fintype V] (G : V → Finset V) (b : V) (f : V → ℚ) (x : V) :=
  if x ∈ cell G univ b then f x else 1

lemma Fixed.brighten [Fintype V] {b : V} (h : Fixed A B f) (cb : conn G B)
    (hb : b ∈ B) : Fixed A B (bright G b f) := by
  refine ⟨fun x hx => by simp [bright,h.one x hx],fun x hx => ?_,fun x => ?_⟩
  · rw [bright,if_pos (subset_cell (subset_univ B) cb hb hx),h.zero _ hx]
  · unfold bright; split
    · exact h.range x
    · norm_num

lemma stay [Fintype V] (G : V → Finset V) (b : V) (e : y ∈ G x) :
    x ∈ cell G univ b ↔ y ∈ cell G univ b := by
  have c := cell_edge (mem_univ x) (mem_univ y) e
  constructor
  · intro t; rw [cell_eq t,c]; exact cell_mem _ (mem_univ _)
  · intro t; rw [cell_eq t,← c]; exact cell_mem _ (mem_univ _)

namespace Layout
variable (L : Layout G A B R U C k)
include L

lemma contact (n : x ∉ A) (m : y ∉ A) (e : y ∈ G x) (i : ℕ) :
    tag (pole G A R U C i) (shore G R U C i) x y ≤
    tag (bank G R U C i) (rest G R U C i) x y := by
  unfold tag
  split
  next t =>
    rcases t with ⟨a,b⟩ | ⟨a,b⟩
    · rw [if_pos (.inr (L.restricted m n ((L.sc.2 _ _).mp e) b a))]
    · rw [if_pos (.inl (L.restricted n m e b a))]
  next => split <;> norm_num

lemma blend (u : Fixed (pole G A R U C 2) (shore G R U C 2) f)
    (v : Fixed (pole G A R U C 3) (shore G R U C 3) g) :
    Fixed A B (half f g) := u.pair v (safe 2) (safe 3) (L.safe' 2) (L.safe' 3)

lemma root_edge (u : Fixed (pole G A R U C 2) (shore G R U C 2) f)
    (v : Fixed (pole G A R U C 3) (shore G R U C 3) g) (a : x ∈ A) (e : y ∈ G x) :
    free A B (half f g) x y ≤ tag A (bank G R U C 3 \ B) x y := by
  have w := L.blend u v
  by_cases b : y ∈ B
  · unfold free
    rw [w.one x a,w.zero y b,show tag A B x y = 1 by exact if_pos (.inl ⟨a,b⟩)]
    norm_num
    exact tag_nn .. 
  by_cases t : y ∈ bank G R U C 3
  · unfold tag
    rw [if_pos (.inl ⟨a,mem_sdiff.mpr ⟨t,b⟩⟩)]
    exact w.limit _ _
  have ey : half f g y = 1 := by
    rcases L.all y with h|h|h
    · exact w.one _ h
    · have n : y ∉ bank G R U C 2 := fun j => t (later _ _ _ 2 j)
      have p : y ∈ pole G A R U C 2 := into _ _ _ _ (mem_union_right _ (mem_sdiff.mpr ⟨h,n⟩))
      have q : y ∈ pole G A R U C 3 := into _ _ _ _ (mem_union_right _ (mem_sdiff.mpr ⟨h,t⟩))
      norm_num [half,u.one _ p,v.one _ q]
    exact (L.quiet _ h ⟨_,a,e⟩).elim
  unfold free
  rw [w.one _ a,ey]
  linarith only [tag_nn A B x y,tag_nn A (bank G R U C 3 \ B) x y]

lemma local_bound [Fintype V] {b : V} (hb : b ∈ B) (u : Fixed (pole G A R U C 2) (shore G R U C 2) f)
    (v : Fixed (pole G A R U C 3) (shore G R U C 3) g) (e : y ∈ G x) :
    4*free A B (bright G b (half f g)) x y ≤
    free (pole G A R U C 2) (shore G R U C 2) f x y +
    free (pole G A R U C 3) (shore G R U C 3) g x y +
    tag (bank G R U C 2) (rest G R U C 2) x y +
    tag (bank G R U C 3) (rest G R U C 3) x y +
    4*tag A (bank G R U C 3 \ B) x y := by
  by_cases bx : x ∈ cell G univ b
  swap
  · have by' : y ∉ cell G univ b := fun h => bx ((stay G b e).mpr h)
    have li : free A B (bright G b (half f g)) x y ≤ 0 := by
      rw [free,bright,if_neg bx,bright,if_neg by']
      linarith only [tag_nn A B x y]
    linarith only [li,u.nn x y,v.nn x y,
      tag_nn (bank G R U C 2) (rest G R U C 2) x y,
      tag_nn (bank G R U C 3) (rest G R U C 3) x y,
      tag_nn A (bank G R U C 3 \ B) x y]
  have by' := (stay G b e).mp bx
  rw [show free A B (bright G b (half f g)) x y = free A B (half f g) x y by
    rw [free,bright,if_pos bx,bright,if_pos by',free]]
  have root_step : free A B (half f g) x y ≤ tag A (bank G R U C 3 \ B) x y →
      4*free A B (half f g) x y ≤
      free (pole G A R U C 2) (shore G R U C 2) f x y +
      free (pole G A R U C 3) (shore G R U C 3) g x y +
      tag (bank G R U C 2) (rest G R U C 2) x y +
      tag (bank G R U C 3) (rest G R U C 3) x y +
      4*tag A (bank G R U C 3 \ B) x y := by
    intro h
    linarith only [h,u.nn x y,v.nn x y,
      tag_nn (bank G R U C 2) (rest G R U C 2) x y,
      tag_nn (bank G R U C 3) (rest G R U C 3) x y]
  by_cases a : x ∈ A
  · exact root_step (L.root_edge u v a e)
  by_cases b : y ∈ A
  · apply root_step
    rw [swap_free,swap_tag]
    exact L.root_edge u v b ((L.sc.2 _ _).mp e)
  have h : 4*(half f g x - half f g y)^2 = (f x-f y)^2+(g x-g y)^2 := by
    unfold half
    rcases L.overlap_drops hb bx by' a b e with ⟨p,q⟩|⟨p,q⟩
    · rw [u.one _ p,u.one _ q]; ring
    · rw [v.zero _ p,v.zero _ q]; ring
  unfold free
  linarith only [h,L.contact a b e 2,L.contact a b e 3,tag_nn A B x y,
    tag_nn A (bank G R U C 3 \ B) x y]


lemma pay [Fintype V] {b : V} (hb : b ∈ B) (u : Fixed (pole G A R U C 2) (shore G R U C 2) f)
    (v : Fixed (pole G A R U C 3) (shore G R U C 3) g)
    (h : total G (free (pole G A R U C 2) (shore G R U C 2) f) ≤ 26*k)
    (j : total G (free (pole G A R U C 3) (shore G R U C 3) g) ≤ 26*k)
    (pp : 1 ≤ p) (ex : ∀ x, x ∉ A → x ∉ B → (G x ∩ A).card ≤ p) :
    total G (free A B (bright G b (half f g))) ≤ 26*p*k := by
  have w : 4*total G (free A B (bright G b (half f g))) ≤
      total G (free (pole G A R U C 2) (shore G R U C 2) f) +
      total G (free (pole G A R U C 3) (shore G R U C 3) g) +
      total G (tag (bank G R U C 2) (rest G R U C 2)) +
      total G (tag (bank G R U C 3) (rest G R U C 3)) +
      4*total G (tag A (bank G R U C 3 \ B)) := by
    unfold total
    simp only [mul_sum,← sum_add_distrib]
    exact sum_le_sum fun _ _ => sum_le_sum fun _ e => L.local_bound hb u v e
  have b := count_tag (Q := A) (p := p) L.sc.2 (fun x e =>
    ex x (disjoint_left.mp L.ar.symm (L.inside _ (mem_sdiff.mp e).1)) (mem_sdiff.mp e).2)
    (L.few (i := 3) (by decide))
  rw [show tag (bank G R U C 3 \ B) A = tag A (bank G R U C 3 \ B) from
    funext fun x => funext fun y => tag_rev _ _ x y] at b
  push_cast at b
  have t : (k:ℚ) ≤ p*(k:ℚ) := le_mul_of_one_le_left (by positivity) (by exact_mod_cast pp)
  linarith only [w,h,j,t,b,count_cut L (i := 1) (by decide),count_cut L (i := 2) (by decide)]

end Layout

def Allow (G : V → Finset V) (A B : Finset V) (p : ℕ) :=
  ∀ x, x ∉ A → x ∉ B → (G x ∩ A).card ≤ p

def FreeDrop [Fintype V] (G : V → Finset V) (A B : Finset V) (q : ℚ) :=
  ∃ f, Fixed A B f ∧ total G (free A B f) ≤ q

lemma no_exposure [Fintype V] (sym : Sym G) (d : Disjoint A B)
    (h : ∀ x, x ∉ A → x ∉ B → ¬adj G A x) {q : ℚ} (le : 0 ≤ q) :
    FreeDrop G A B q := by
  let g := fun v => if v ∈ A then (1:ℚ) else 0
  refine ⟨g,⟨by simp [g],fun x hx => by simp [g,disjoint_left.mp d.symm hx],
    by intro x; unfold g; split <;> norm_num⟩,?_⟩
  apply le_trans _ le
  apply le_of_eq
  refine sum_eq_zero fun x _ => sum_eq_zero fun y e => ?_
  have l : x ∈ A → y ∉ A → y ∉ B → False := fun a b c => h y b c ⟨x,a,e⟩
  have r : y ∈ A → x ∉ A → x ∉ B → False := fun a b c => h x b c ⟨y,a,(sym _ _).mp e⟩
  have s := fun a => disjoint_left.mp d (a : x ∈ A)
  have t := fun b => disjoint_left.mp d (b : y ∈ A)
  unfold free tag g
  split_ifs <;> first | norm_num; done | grind

/-- The first pole may be arbitrarily large. Only its multiplicity at
vertices outside the two poles is charged. Directed energy counts twice. -/
theorem sparse_side [Fintype V] (sc : Clean G) (th : Thin G k)
    (ca : conn G A) (cb : conn G B) (nb : B.Nonempty) (d : Disjoint A B)
    (pp : 1 ≤ p) (ex : Allow G A B p) : FreeDrop G A B (26*p*k) := by
  suffices ∀ n, (A ∪ B)ᶜ.card ≤ n → FreeDrop G A B (26*p*k) from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing A B p with
  | h n ih =>
    intro hn
    by_cases quiet : ∀ x, x ∉ A → x ∉ B → ¬adj G A x
    · exact no_exposure sc.2 d quiet (by positivity)
    push Not at quiet
    obtain ⟨x,xa,xb,g⟩ := quiet
    obtain ⟨R,U,C,L⟩ := get_layout sc th ca cb nb d
    have rx : x ∈ R := ((L.all _).resolve_left xa).resolve_right (fun t => L.quiet _ t g)
    have step (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ 2) :
        FreeDrop G (pole G A R U C (i+1)) (shore G R U C (i+1)) (26*k) := by
      let S := pole G A R U C (i+1)
      let T := shore G R U C (i+1)
      have sub : A ∪ B ⊆ S ∪ T := union_subset_union (Layout.safe _) (L.safe' _)
      have j : x ∈ S ∪ T := by
        by_cases t : x ∈ bank G R U C (i+1)
        · exact mem_union_right _ (into _ _ _ _ t)
        exact mem_union_left _ (into _ _ _ _ (mem_union_right _ (mem_sdiff.mpr ⟨rx,t⟩)))
      have lt : (S ∪ T)ᶜ.card < n := by
        apply lt_of_lt_of_le _ hn
        exact card_lt_card ⟨compl_subset_compl.mpr sub,fun s =>
          mem_compl.mp (s (show x ∈ (A ∪ B)ᶜ by simp [xa,xb])) j⟩
      have m := ih _ lt (L.outer _) (L.inner lo hi) (nb.mono (L.safe' _))
        (L.disjoint _) (p := 1) le_rfl (fun _ => L.sparse lo hi) le_rfl
      simpa only [Nat.cast_one,mul_one] using m
    obtain ⟨f,u,h⟩ := step 1 (by decide) (by decide)
    obtain ⟨g,v,t⟩ := step 2 (by decide) (by decide)
    obtain ⟨b,hb⟩ := nb
    exact ⟨_,(L.blend u v).brighten L.cb hb,L.pay hb u v h t pp ex⟩

end Cover.Voltage.Slabs
end

