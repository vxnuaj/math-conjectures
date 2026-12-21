module
public import PlanarCover.Dirichlet
public import Mathlib.Data.Fintype.Sigma
/-! Complete joins of consecutive layers. -/
@[expose] public section
namespace Cover.Voltage.Bands
open Finset

section General
variable {V : Type} [Fintype V] (r : V → ℕ)

def part (i : ℕ) := univ.filter (fun x => r x = i)
def joins (x : V) := univ.filter (fun y => r x+1 = r y ∨ r y+1 = r x)

@[simp] lemma linked (x y : V) :
    y ∈ joins r x ↔ r x+1 = r y ∨ r y+1 = r x := by simp [joins]

@[simp] lemma member (i : ℕ) (x : V) : x ∈ part r i ↔ r x = i := by simp [part]

lemma order (d : ℕ) (b : ∀ x, r x ≤ d) :
    Fintype.card V = ∑ i ∈ range (d+1), (part r i).card := by
  calc
    _ = ∑ _x : V, (1:ℕ) := by simp
    _ = ∑ x : V, ∑ i ∈ range (d+1), if r x = i then (1:ℕ) else 0 := by
      refine sum_congr rfl fun x _ => ?_
      simp [Nat.lt_succ_of_le (b x)]
    _ = _ := by rw [sum_comm]; simp [part]

lemma level_bound [DecidableEq V] (x y : V) (n : ℕ) (h : x ∈ ball (joins r) y n) :
    r x ≤ r y+n := by
  classical
  induction n generalizing x with
  | zero => simp only [ball,mem_singleton] at h; simp [h]
  | succ n ih =>
    rw [ball.eq_2] at h
    rcases mem_union.mp h with m|m
    · exact (ih _ m).trans (by omega)
    obtain ⟨z,hz,ez⟩ := (mem_filter.mp m).2
    have l := ih _ hz
    rw [linked] at ez
    omega

lemma simple {d : ℕ} (lo : ∀ i, i ≤ d → (part r i).Nonempty) (hi : ∀ x, r x ≤ d)
    (z : V) (s : part r 0 = {z}) : SimpleConnected (joins r) := by
  refine ⟨by simp,fun x y => by simp [or_comm],?_⟩
  intro c e x y _ _
  have t (n : ℕ) (u : V) (h : r u = n) : c u = c z := by
    induction n generalizing u with
    | zero =>
      have a := (member r 0 u).mpr h
      rw [s] at a
      rw [mem_singleton.mp a]
    | succ n ih =>
      obtain ⟨v,hv⟩ := lo n (by have := hi u; omega)
      rw [member] at hv
      exact (e u v trivial trivial ((linked ..).mpr (by omega))).trans (ih _ hv)
  exact (t _ x rfl).trans (t _ y rfl).symm

def cross (f : V → ℚ) (i : ℕ) :=
  ∑ x ∈ part r i, ∑ y ∈ part r (i+1), (f x-f y)^2

lemma directed_total (f : V → ℚ) (d : ℕ) (hi : ∀ x, r x ≤ d) :
    ∑ i ∈ range d, cross r f i =
    ∑ x, ∑ y, if r x+1 = r y then (f x-f y)^2 else 0 := by
  simp only [cross,part,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq]
  split
  next h => simp [eq_comm]
  next h =>
    symm
    refine sum_eq_zero fun y _ => if_neg ?_
    rw [mem_range] at h
    have := hi y
    omega

lemma energy (f : V → ℚ) (d : ℕ) (hi : ∀ x, r x ≤ d) :
    E (joins r) f = 2*∑ i ∈ range d, cross r f i := by
  rw [two_mul,directed_total r f d hi]
  conv_rhs => rhs; rw [sum_comm]
  simp only [E,joins,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  split_ifs <;> first | exfalso; omega | ring




def avg (f : V → ℚ) (i : ℕ) := (∑ x ∈ part r i, f x) / (part r i).card
def step (w : ℕ → ℕ) (i : ℕ) : ℚ := 1 / ((w i:ℚ)*w (i+1))

lemma piece (f : V → ℚ) (t : ℚ) (i : ℕ)
    (a : 0 < (part r i).card) (b : 0 < (part r (i+1)).card) :
    2*t*(avg r f i - avg r f (i+1)) ≤
    cross r f i + t^2*step (fun n => (part r n).card) i := by
  have u : (0:ℚ) < (part r i).card := by exact_mod_cast a
  have v : (0:ℚ) < (part r (i+1)).card := by exact_mod_cast b
  let s := t / ((part r i).card * ((part r (i+1)).card:ℚ))
  have h : ∑ x ∈ part r i, ∑ y ∈ part r (i+1), 2*s*(f x - f y) ≤
      ∑ x ∈ part r i, ∑ y ∈ part r (i+1), ((f x-f y)^2+s^2) := by
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => by linarith only [sq_nonneg (f x-f y-s)]
  simp only [← mul_sum, sum_sub_distrib, sum_const,nsmul_eq_mul, sum_add_distrib] at h
  have eq : 2*t*(avg r f i-avg r f (i+1)) =
      2*s*(((part r (i+1)).card:ℚ)*(∑ x ∈ part r i, f x) -
        ((part r i).card:ℚ)*(∑ y ∈ part r (i+1), f y)) := by
    unfold s avg
    field_simp
  have ee : t^2*step (fun n => (part r n).card) i =
      ((part r (i+1)).card:ℚ)*(((part r i).card:ℚ)*s^2) := by
    unfold s step
    field_simp
  rw [eq,ee]
  exact h

lemma series {w : ℕ → ℕ} {d : ℕ} (hi : ∀ x, r x ≤ d)
    (sz : ∀ i, i ≤ d → (part r i).card = w i) (pos : ∀ i, i ≤ d → 0 < w i)
    {a b : V} (ha : part r 0 = {a}) (hb : part r d = {b}) (f : V → ℚ) (t : ℚ) :
    4*t*(f a - f b) ≤ E (joins r) f + 2*t^2*∑ i ∈ range d, step w i := by
  have h (i) (e : i ∈ range d) : 2*t*(avg r f i - avg r f (i+1)) ≤
      cross r f i + t^2*step w i := by
    rw [mem_range] at e
    have le := Nat.le_of_lt e
    have u := piece r f t i (by rw [sz i le]; exact pos i le)
      (by rw [sz (i+1) e]; exact pos (i+1) e)
    unfold step at *
    simpa only [sz i le,sz (i+1) e] using u
  have p := sum_le_sum h
  have z : ∑ i ∈ range d, (avg r f i - avg r f (i+1)) = f a - f b := by
    have y := sum_range_sub (fun i => -avg r f i) d
    simp only [neg_sub_neg,avg,ha,hb,sum_singleton,card_singleton,Nat.cast_one,div_one] at y
    exact y
  rw [← mul_sum,z,sum_add_distrib,← mul_sum] at p
  rw [energy _ _ _ hi]
  linarith only [p]

end General

abbrev Pts (d : ℕ) (w : ℕ → ℕ) := Σ i : Fin (d+1), Fin (w i)
def rank (d : ℕ) (w : ℕ → ℕ) (x : Pts d w) := x.1.val

lemma width (d : ℕ) (w : ℕ → ℕ) (i : ℕ) (le : i ≤ d) : (part (rank d w) i).card = w i := by
  let g : Fin (w i) → Pts d w := fun x => ⟨⟨i,Nat.lt_succ_of_le le⟩,x⟩
  have inj : Function.Injective g := fun a b h => by simpa [g] using h
  have eq : part (rank d w) i = univ.image g := by
    ext x
    rw [member,mem_image]
    constructor
    · rcases x with ⟨⟨j,lj⟩,x⟩
      intro h
      change j = i at h
      subst j
      exact ⟨x,mem_univ _,rfl⟩
    · rintro ⟨z,_,rfl⟩
      rfl
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]


lemma small {V : Type} [Fintype V] {G : V → Finset V} {k : ℕ}
    (le : Fintype.card V ≤ k+2) : Thin G k := by
  classical
  intro A B S _ _ d f
  by_cases h : S.Nonempty
  · obtain ⟨x,hx⟩ := h
    obtain ⟨_,_,⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := f x hx
    have na : a ∉ S := fun h => (f _ h).1 ha
    have nb : b ∉ S := fun h => (f _ h).2.1 hb
    have ne : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
    have c := (card_le_univ (insert a (insert b S))).trans le
    rwa [card_insert_of_notMem (by simp [na,ne]),card_insert_of_notMem nb,
      Nat.add_le_add_iff_right,Nat.add_le_add_iff_right] at c
  · simp [not_nonempty_iff_eq_empty.mp h]

def sizes (u i : ℕ) :=
  if i = 0 ∨ i = 2*u+3 then 1 else
  if i = 1 ∨ i = 2*u+2 then 2*u^3 else 2*u^2

lemma sizes_pos {u : ℕ} (h : 2 ≤ u) (i : ℕ) : 0 < sizes u i := by
  have t : 0 < u := by omega
  unfold sizes; split_ifs <;> positivity

lemma split_sum {T : Type} [AddCommMonoid T] (g : ℕ → T) (v : ℕ) :
    ∑ i ∈ range (v+4), g i =
      g 0 + g 1 + ∑ j ∈ range v, g (j+2) + g (v+2) + g (v+3) := by
  rw [sum_range_succ,sum_range_succ,sum_range_succ',sum_range_succ']
  ac_rfl

lemma mid {u i : ℕ} (h : 2 ≤ i) (l : i ≤ 2*u+1) : sizes u i = 2*u^2 := by
  unfold sizes
  split_ifs <;> omega

lemma out_left (u : ℕ) : sizes u 0 = 1 := by simp [sizes]
lemma out_right (u : ℕ) : sizes u (2*u+3) = 1 := by simp [sizes]
lemma in_left (u : ℕ) : sizes u 1 = 2*u^3 := by
  unfold sizes
  rw [if_neg (by omega),if_pos (by omega)]
lemma in_right (u : ℕ) : sizes u (2*u+2) = 2*u^3 := by
  unfold sizes
  rw [if_neg (by omega),if_pos (by omega)]

lemma size_eq (u : ℕ) :
    Fintype.card (Pts (2*u+3) (sizes u)) = (2*u)^3+2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (sizes u),split_sum (sizes u) (2*u),out_left,out_right,
    in_left,in_right]
  rw [sum_congr (s₂ := range (2*u)) (g := fun _ => 2*u^2) rfl
    (fun i hi => mid (by omega) (by rw [mem_range] at hi; omega))]
  rw [sum_const,card_range,smul_eq_mul]
  ring

/-- The identity in the numerical example before padding, with q = 2u. -/
lemma series_value {u : ℕ} (h : 2 ≤ u) :
    let q := 2*(u:ℚ)
    ∑ i ∈ range (2*u+3), step (sizes u) i = 8/q^3 + 16/q^5 + 4*(q-1)/q^4 := by
  let v := 2*u-1
  have d : 2*u+3 = v+4 := by unfold v; omega
  dsimp only
  rw [d,split_sum]
  have c (i) (hi : i ∈ range v) :
      step (sizes u) (i+2) = 1/((2*(u:ℚ)^2)*(2*(u:ℚ)^2)) := by
    rw [mem_range] at hi
    unfold v at hi
    rw [step,mid (by omega) (by omega),mid (by omega) (by omega)]
    push_cast
    rfl
  rw [sum_congr rfl c,sum_const,card_range,nsmul_eq_mul]
  have eq : (v:ℚ) = 2*(u:ℚ)-1 := by
    unfold v
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have up : (0:ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  rw [eq,show v+2=2*u+1 by unfold v; omega,show v+3=2*u+2 by unfold v; omega]
  simp only [step,Nat.zero_add,out_left,out_right,in_left,in_right,
    mid (u := u) (i := 2) (by omega) (by omega),mid (u := u) (i := 2*u+1) (by omega) le_rfl]
  push_cast
  field_simp
  ring

lemma series_bound {u : ℕ} (h : 2 ≤ u) :
    ∑ i ∈ range (2*u+3), step (sizes u) i ≤ 12/(2*(u:ℚ))^3 := by
  rw [series_value h]
  have t : (2:ℚ) ≤ u := by exact_mod_cast h
  have up : (0:ℚ) < u := by linarith
  field_simp
  linarith only [t]

/-- A graph on q³+2 vertices when q=2u. -/
abbrev Family (u : ℕ) := Pts (2*u+3) (sizes u)
def graph (u : ℕ) : Family u → Finset (Family u) := joins (rank (2*u+3) (sizes u))

theorem witness (u k : ℕ) (h : 2 ≤ u) (le : (2*u)^3 ≤ k) :
    SimpleConnected (graph u) ∧ Excludes (graph u) (k+1) ∧
    ∃ a b, a ≠ b ∧ (2*u+3) ≤ distance (graph u) a b ∧
      (2*(u:ℝ))^3/12 ≤ capacity (graph u) a b := by
  let d := 2*u+3
  let r := rank d (sizes u)
  have hi (x : Family u) : r x ≤ d := Nat.le_of_lt_succ x.1.isLt
  have lo (i : ℕ) (l : i ≤ d) : (part r i).Nonempty :=
    card_pos.mp ((sizes_pos h i).trans_eq (width d (sizes u) i l).symm)
  obtain ⟨b,hb⟩ := card_eq_one.mp ((width d (sizes u) 0 (by omega)).trans (out_left u))
  obtain ⟨a,ha⟩ := card_eq_one.mp ((width d (sizes u) d le_rfl).trans (out_right u))
  have sc : SimpleConnected (graph u) := simple r lo hi b hb
  have ex := excludes_of_thin sc.2.1 (small (k := k) (by
    change Fintype.card (Pts (2*u+3) (sizes u)) ≤ k+2
    rw [size_eq]
    omega))
  have ra : r a = d := (member r d a).mp (by rw [ha]; exact mem_singleton_self _)
  have rb : r b = 0 := (member r 0 b).mp (by rw [hb]; exact mem_singleton_self _)
  have ne : a ≠ b := by intro g; rw [g,rb] at ra; unfold d at ra; omega
  have far := level_bound r a b _ (distance_mem sc a b)
  rw [ra,rb,zero_add] at far
  refine ⟨sc,ex,a,b,ne,far,?_⟩
  let T : ℚ := (2*(u:ℚ))^3/12
  have low (f : Family u → ℚ) (ea : f a = 1) (eb : f b = 0) :
      2*T ≤ E (graph u) f := by
    have eq := series r hi (width d (sizes u)) (fun i _ => sizes_pos h i) hb ha f (-T)
    rw [ea,eb] at eq
    have v := mul_le_mul_of_nonneg_left (series_bound h) (sq_nonneg T)
    have t : 0 < u := by omega
    have y : T^2*(12/(2*(u:ℚ))^3) = T := by
      unfold T
      field_simp
    rw [y] at v
    change 2*T ≤ E (joins r) f
    unfold d at eq
    linarith only [eq,v]
  have z := lower_capacity ne low
  unfold T at z
  push_cast at z
  linarith only [z]

theorem superlinear (u k : ℕ) (h : 2 ≤ u) (le : (2*u)^3 ≤ k) :
    SimpleConnected (graph u) ∧ Excludes (graph u) (k+1) ∧
    ∃ a b, a ≠ b ∧ (2*(u:ℝ))^4/12 * resistance (graph u) a b <
      (distance (graph u) a b : ℝ) := by
  obtain ⟨sc,ex,a,b,ne,far,cap⟩ := witness u k h le
  refine ⟨sc,ex,a,b,ne,?_⟩
  have d : 2*(u:ℝ) < (distance (graph u) a b : ℝ) := by exact_mod_cast (show
    2*u < distance (graph u) a b by omega)
  have pos := capacity_pos sc ne
  rw [resistance,← div_eq_mul_inv,div_lt_iff₀ pos]
  linarith only [mul_lt_mul_of_pos_right d pos,
    mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 2*u by positivity)]

theorem no_linear (C : ℝ) (k₀ : ℕ) :
    ∃ k ≥ k₀, ¬(∀ {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V),
      SimpleConnected G → Excludes G (k+1) → Compared G (C*k)) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (12*C)
  let u := m+k₀+2
  have h : 2 ≤ u := by unfold u; omega
  have lt : 12*C < 2*(u:ℝ) :=
    hm.trans (by exact_mod_cast (show m < 2*u by unfold u; omega))
  have l : k₀ ≤ (2*u)^3 :=
    le_trans (by unfold u; omega : k₀ ≤ 2*u) (Nat.le_self_pow (by decide) _)
  refine ⟨(2*u)^3,l,?_⟩
  intro c
  obtain ⟨sc,ex,a,b,ne,gt⟩ := superlinear u _ h le_rfl
  have claim := c _ sc ex a b ne
  push_cast at claim
  have pos : (0:ℝ) < (2*u)^3 := by
    have : 0 < u := by omega
    positivity
  have le : C*(2*(u:ℝ))^3 ≤ (2*(u:ℝ))^4/12 := by
    linarith only [mul_lt_mul_of_pos_right lt pos]
  exact gt.not_ge (claim.trans (mul_le_mul_of_nonneg_right le
    (inv_nonneg.mpr (capacity_pos sc ne).le)))

end Cover.Voltage.Bands

