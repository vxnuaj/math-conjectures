module
public import PlanarCover.Bands
public import PlanarCover.Stack
/-! A fixed-order comparison. All intermediate vertices, including those beyond
the last distance layer, are counted before optimizing the two end widths. -/
@[expose] public section
noncomputable section
namespace Cover.Voltage.Bands
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {G : V → Finset V}
variable {a b : V} {d : ℕ} {r : V → ℕ}

def label (G : V → Finset V) (a b : V) (d : ℕ) (x : V) :=
  if x = a then d else min (d-1) (distance G x b)

lemma labels (sc : SimpleConnected G) (e : distance G a b = d) (p : 2 ≤ d) :
    let r := label G a b d
    part r 0 = {b} ∧ part r d = {a} ∧ (∀ x, r x ≤ d) ∧
    (∀ x y, y ∈ G x → r y ≤ r x + 1) := by
  have n : b ≠ a := by
    intro eq
    have i := (Slabs.within sc).mp (center G b 0)
    rw [eq] at i e
    omega
  have z := (Slabs.within sc).mp (center G b 0)
  refine ⟨?_,?_,?_,?_⟩
  · ext x
    rw [member,mem_singleton]
    constructor
    · intro h
      have j : distance G x b ≤ 0 := by unfold label at h; split at h <;> omega
      exact zero_ball ((Slabs.within sc).mpr j)
    rintro rfl
    unfold label
    rw [if_neg n]
    omega
  · ext x
    rw [member,mem_singleton]
    by_cases w : x = a
    · simp [label,w]
    rw [label,if_neg w,iff_false_intro w]
    simp only [iff_false]
    omega
  · intro x
    unfold label
    split <;> omega
  · intro x y h
    have w := Slabs.next_dist sc h b
    unfold label
    split_ifs <;> subst_vars <;> omega

omit [DecidableEq V] in
lemma full (sc : SimpleConnected G) (ha : part r d = {a}) (hb : part r 0 = {b})
    (lip : ∀ x y, y ∈ G x → r y ≤ r x+1) (i) (hi : i ≤ d) : 0 < (part r i).card := by
  rw [card_pos]
  have ra := (member r d a).mp (by rw [ha]; simp)
  have rb := (member r 0 b).mp (by rw [hb]; simp)
  by_cases z : i = 0
  · exact ⟨b,by rw [z,hb]; simp⟩
  by_contra n
  have miss (v) : r v ≠ i := fun e => n ⟨v,(member r _ v).mpr e⟩
  let c := fun x => decide (r x < i)
  have t (u v) (h : v ∈ G u) : c u = c v := by
    have := lip u v h
    have := lip v u ((sc.2.1 _ _).mp h)
    have := miss u
    have := miss v
    apply decide_eq_decide.mpr
    omega
  have h := sc.2.2 c (fun _ _ _ _ e => t _ _ e) a b trivial trivial
  simp [c,ra,rb,hi.not_gt,show 0 < i by omega] at h

def profile (r : V → ℕ) (i : ℕ) := (part r i).card
def staircase (r : V → ℕ) (x : V) := ∑ i ∈ range (r x), step (profile r) i

omit [DecidableEq V] in
lemma stair_energy (hi : ∀ x, r x ≤ d) :
    E (joins r) (staircase r) = 2 * ∑ i ∈ range d, step (profile r) i := by
  rw [energy r _ d hi]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  let g := fun x => (staircase r) x
  have eq (x) (hx : x ∈ part r i) (y) (hy : y ∈ part r (i+1)) :
      (g x-g y)^2 = (step (profile r) i)^2 := by
    unfold g staircase
    rw [(member r _ _).mp hx,(member r _ _).mp hy,sum_range_succ]
    ring
  unfold cross
  rw [sum_congr rfl (fun x hx => sum_congr rfl (eq x hx))]
  simp only [sum_const,nsmul_eq_mul]
  change (profile r i:ℚ) * ((profile r (i+1):ℚ) * _) = _
  rw [← mul_assoc]
  unfold step
  simp only [one_div,sq,← mul_assoc]
  field_simp

lemma stair_le (sc : SimpleConnected G) (lip : ∀ x y, y ∈ G x → r y ≤ r x+1) :
    E G (staircase r) ≤ E (joins r) (staircase r) := by
  apply sum_le_sum
  intro x _
  have rep (S : Finset V) : (∑ y ∈ S, (staircase r x-staircase r y)^2) =
      ∑ y, if y ∈ S then (staircase r x-staircase r y)^2 else 0 := by simp
  rw [rep,rep (joins r x)]
  refine sum_le_sum fun y _ => ?_
  by_cases t : y ∈ G x
  · rw [if_pos t]
    by_cases e : y ∈ joins r x
    · rw [if_pos e]
    rw [if_neg e]
    have := lip x y t
    have := lip y x ((sc.2.1 _ _).mp t)
    rw [linked] at e
    simp [staircase,show r x = r y by omega]
  rw [if_neg t]
  split <;> simp [sq_nonneg]

theorem layer_resistance (sc : SimpleConnected G) (ne : a ≠ b)
    (ha : part r d = {a}) (hb : part r 0 = {b}) (hi : ∀ x, r x ≤ d)
    (lip : ∀ x y, y ∈ G x → r y ≤ r x+1) :
    ((∑ i ∈ range d, step (profile r) i : ℚ) : ℝ) ≤ resistance G a b := by
  let z := ∑ i ∈ range d, step (profile r) i
  have p := capacity_pos sc ne
  by_cases nz : 0 < z
  case neg =>
    exact le_trans (by exact_mod_cast le_of_not_gt nz) (inv_nonneg.mpr p.le)
  have ra := (member r d a).mp (by rw [ha]; simp)
  have rb := (member r 0 b).mp (by rw [hb]; simp)
  have c := cap_le (G := G) (a := a) (b := b) (f := fun x => staircase r x / z)
    (show staircase r a / z = 1 by rw [staircase,ra]; exact div_self nz.ne')
    (by simp [staircase,rb])
  rw [scale] at c
  have t : (E G (staircase r):ℝ) ≤ 2*z := by
    exact_mod_cast ((stair_le sc lip).trans_eq (stair_energy hi))
  have u : (0:ℝ) < z := by exact_mod_cast nz
  push_cast at c
  change (z:ℝ) ≤ (capacity G a b)⁻¹
  rw [← one_div,le_div_iff₀ p]
  apply le_of_mul_le_mul_left _ u
  linarith only [(le_div_iff₀ (pow_pos u 2)).mp c,t]


lemma tangent {u v t : ℚ} (hu : 0 < u) (hv : 0 < v) (ht : 0 ≤ t) :
    3*t^2 - (u+v)*t^3 ≤ 1/(u*v) := by
  apply le_trans (b := 4/(u+v)^2)
  · rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg (sq_nonneg (t*(u+v)-2))
      (show 0 ≤ t*(u+v)+1 by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [sq_nonneg (u-v)]

def middle (w : ℕ → ℕ) (s : ℕ) : ℚ := ∑ j ∈ range (s+1), (w (j+2):ℚ)

lemma middle_pos (w : ℕ → ℕ) (s : ℕ) (p : 0 < w 2) : 0 < middle w s := by
  have a : (0:ℚ) < w 2 := by exact_mod_cast p
  exact a.trans_le (single_le_sum (f := fun i => (w (i+2):ℚ)) (fun _ _ => by positivity)
    (mem_range.mpr (show 0 < s+1 by omega)))

lemma middle_cost (w : ℕ → ℕ) (s : ℕ) (p : ∀ j, j ≤ s+4 → 0 < w j) :
    (s:ℚ)^3/(middle w s)^2 ≤ ∑ j ∈ range s, step w (j+2) := by
  let Y := middle w s
  let t := (s:ℚ)/Y
  have hp : 0 < Y := middle_pos w s (p 2 (by omega))
  have tp : 0 ≤ t := by unfold t; positivity
  have a (j) (hj : j ∈ range s) :
      3*t^2 - ((w (j+2):ℚ)+w (j+2+1))*t^3 ≤ step w (j+2) := by
    rw [mem_range] at hj
    exact tangent (by exact_mod_cast p (j+2) (by omega))
      (by exact_mod_cast p (j+2+1) (by omega)) tp
  apply le_trans _ (sum_le_sum a)
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,← sum_mul,sum_add_distrib]
  have b : ∑ j ∈ range s, (w (j+2):ℚ) ≤ Y := by
    unfold Y middle
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (by positivity)
  have c : ∑ j ∈ range s, (w (j+2+1):ℚ) ≤ Y := by
    unfold Y middle
    rw [sum_range_succ']
    simp only [show ∀ i : ℕ, i+1+2 = i+2+1 from fun _ => rfl]
    exact le_add_of_nonneg_right (by positivity)
  have id : (s:ℚ)^3/(middle w s)^2 = s*(3*t^2) - (Y+Y)*t^3 := by
    change (s:ℚ)^3/Y^2 = _
    unfold t
    field_simp
    ring
  rw [id]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (add_le_add b c) (by positivity)) _

def outer (w : ℕ → ℕ) (s : ℕ) : ℚ := w 1 + (w (s+3):ℚ)

lemma end_cost (w : ℕ → ℕ) (s : ℕ) (p : ∀ j, j ≤ s+4 → 0 < w j)
    (l : w 0 = 1) (r : w (s+4) = 1) :
    4/outer w s ≤ step w 0 + step w (s+3) := by
  have a : (0:ℚ) < w 1 := by exact_mod_cast p 1 (by omega)
  have b : (0:ℚ) < w (s+3) := by exact_mod_cast p (s+3) (by omega)
  simp only [outer,step,l,show s+3+1=s+4 from rfl,r,Nat.cast_one,one_mul,mul_one]
  field_simp
  linarith only [sq_nonneg ((w 1:ℚ) - w (s+3))]

lemma combined_cost (w : ℕ → ℕ) (s : ℕ) (p : ∀ j, j ≤ s+4 → 0 < w j)
    (l : w 0 = 1) (r : w (s+4) = 1) :
    4/outer w s + (s:ℚ)^3/(middle w s)^2 ≤ ∑ i ∈ range (s+4), step w i := by
  rw [split_sum]
  have g (i) : 0 ≤ step w i := by unfold step; positivity
  linarith only [end_cost w s p l r,middle_cost w s p,g 1,g (s+2)]

omit [DecidableEq V] in
lemma partition (s : ℕ) (hi : ∀ x, r x ≤ s+4)
    (l : profile r 0 = 1) (u : profile r (s+4) = 1) :
    outer (profile r) s + middle (profile r) s + 2 = Fintype.card V := by
  rw [order r _ hi]
  change _ = (↑(∑ i ∈ range (s+1+4), profile r i) : ℚ)
  rw [split_sum,l,u]
  unfold outer middle
  push_cast
  ring

theorem named_cost (sc : SimpleConnected G) (ne : a ≠ b)
    {s : ℕ} (e : distance G a b = s+4) :
    let w := profile (label G a b (s+4))
    let x := (outer w s : ℝ)
    let y := (middle w s : ℝ)
    0 < x ∧ 0 < y ∧ x+y+2 = Fintype.card V ∧
      4/x + (s:ℝ)^3/y^2 ≤ resistance G a b := by
  let r := label G a b (s+4)
  obtain ⟨hb,ha,hi,lip⟩ := labels sc e (by omega)
  have p : ∀ i, i ≤ s+4 → 0 < profile r i := full sc ha hb lip
  have l : profile r 0 = 1 := by rw [profile,show part r 0 = {b} from hb,card_singleton]
  have u : profile r (s+4) = 1 := by rw [profile,show part r (s+4) = {a} from ha,card_singleton]
  have x : 0 < outer (profile r) s := by
    have := p 1 (by omega)
    unfold outer
    positivity
  have y := middle_pos (profile r) s (p 2 (by omega))
  have z := (Rat.cast_le (K := ℝ)).mpr (combined_cost _ _ p l u)
  refine ⟨(Rat.cast_pos.mpr x),(Rat.cast_pos.mpr y),?_,?_⟩
  · exact_mod_cast partition s hi l u
  · exact le_trans (by simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_pow,
      Rat.cast_ofNat,Rat.cast_natCast] using z) (layer_resistance sc ne ha hb hi lip)

theorem cost_decomposition (sc : SimpleConnected G) (ne : a ≠ b)
    {s : ℕ} (e : distance G a b = s+4) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y+2 = Fintype.card V ∧
      4/x + (s:ℝ)^3/y^2 ≤ resistance G a b :=
  ⟨_,_,named_cost sc ne e⟩

end Cover.Voltage.Bands
end

