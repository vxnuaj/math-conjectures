module
public import PlanarCover.DualInduction
/-! Energy of a layer test. Outgoing marks need not respect the
order of the levels. Both orientations can be charged. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Bands
variable {V : Type} [Fintype V] [DecidableEq V] {d : Net V}
    {r : V → ℕ} {D : ℕ} {a b : V}

def cellSize (d : Net V) (r : V → ℕ) (i : ℕ) :=
  (d.live.filter (fun v => r v = i)).card
def extra (d : Net V) (r : V → ℕ) (i : ℕ) := cellSize d r i + 1

omit [DecidableEq V] [Fintype V] in
lemma cellSize_total (d : Net V) (hi : ∀ v, r v ≤ D) :
    ∑ i ∈ range (D+1), cellSize d r i = d.live.card := by
  calc
    _ = ∑ i ∈ range (D+1), ∑ v ∈ d.live, if r v = i then 1 else 0 := by simp [cellSize]
    _ = _ := by rw [sum_comm]; simp [Nat.lt_succ_of_le (hi _)]

omit [DecidableEq V] [Fintype V] in
lemma cellSize_full (ha : a ∈ d.live) (hb : b ∈ d.live) (ra : r a = D) (rb : r b = 0)
    (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1) (i : ℕ) (hi : i ≤ D) : 0 < cellSize d r i := by
  rw [cellSize,card_pos]
  by_cases z : i = 0
  · exact ⟨b,mem_filter.mpr ⟨hb,rb.trans z.symm⟩⟩
  by_contra n
  have miss (v) (h : v ∈ d.live) : r v ≠ i := fun e => n ⟨v,mem_filter.mpr ⟨h,e⟩⟩
  let c := fun x => decide (r x < i)
  have t (u v) (j : u ∈ d.live) (l : v ∈ d.live) (h : v ∈ d.G u) : c u = c v := by
    have := lip u v h
    have := lip v u ((d.sym _ _).mp h)
    have := miss u j
    have := miss v l
    apply decide_eq_decide.mpr
    omega
  have h := d.connected c t a b ha hb
  simp [c,ra,rb,hi.not_gt,show 0 < i by omega] at h

omit [Fintype V] in
lemma cellSize_one (ha : a ∈ d.live) (j : ℕ) (q : ∀ u, r u = j ↔ u = a) :
    cellSize d r j = 1 := by
  have : d.live.filter (fun v => r v = j) = {a} := by
    ext v
    simp [q]
    rintro rfl
    exact ha
  rw [cellSize,this,card_singleton]

def rise (r : V → ℕ) (t : ℕ → ℚ) (D : ℕ) (u v : V) :=
  ∑ i ∈ range D, if r u = i ∧ r v = i+1 then t i ^ 2 else 0

def ramp (r : V → ℕ) (t : ℕ → ℚ) (u : V) := ∑ i ∈ range (r u), t i

omit [Fintype V] [DecidableEq V] in
lemma up (t : ℕ → ℚ) (hi : ∀ u, r u ≤ D) {u v : V} (e : r v = r u + 1) :
    (ramp r t u - ramp r t v)^2 = rise r t D u v + rise r t D v u := by
  have a : r u < D := by have := hi v; omega
  have j (i) : ¬(r u + 1 = i ∧ r u = i+1) := by omega
  simp only [rise,j,ramp,e,sum_range_succ]
  rw [sum_eq_single_of_mem (r u) (mem_range.mpr a)]
  · simp
  intro i _ h
  simp [Ne.symm h]

omit [Fintype V] [DecidableEq V] in
lemma ramp_eq (t : ℕ → ℚ) (hi : ∀ u, r u ≤ D)
    (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1) {u v} (e : v ∈ d.G u) :
    (ramp r t u - ramp r t v)^2 = rise r t D u v + rise r t D v u := by
  have := lip u v e
  have := lip v u ((d.sym _ _).mp e)
  rcases (show r v = r u + 1 ∨ r u = r v + 1 ∨ r u = r v by omega) with h|h|h
  · exact up t hi h
  · rw [sub_sq_comm,add_comm]; exact up t hi h
  have j (i) : ¬(r v = i ∧ r v = i+1) := by omega
  simp [ramp,rise,h,j]

omit [Fintype V] [DecidableEq V] in
lemma rise_sum (d : Net V) (r : V → ℕ) (t : ℕ → ℚ) (D : ℕ) :
    ∑ u ∈ d.live, ∑ v ∈ d.live, rise r t D u v =
    ∑ i ∈ range D, (cellSize d r i:ℚ)*cellSize d r (i+1)*t i^2 := by
  unfold rise
  rw [sum_congr rfl fun _ _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (u : V) : (∑ v ∈ d.live, if r u = i ∧ r v = i+1 then t i^2 else 0) =
      if r u = i then (cellSize d r (i+1):ℚ)*t i^2 else 0 := by
    by_cases m : r u = i <;> simp [m,← sum_filter,cellSize]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_assoc]
  rfl

omit [DecidableEq V] in
lemma ramp_cost (t : ℕ → ℚ) (hi : ∀ u, r u ≤ D)
    (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1) :
    E d.G (ramp r t) ≤ 2*∑ i ∈ range D, (cellSize d r i:ℚ)*cellSize d r (i+1)*t i^2 := by
  have s : E d.G (ramp r t) =
      ∑ u ∈ d.live, ∑ v ∈ d.G u, (ramp r t u-ramp r t v)^2 := by
    symm
    refine sum_subset (subset_univ _) fun u _ h => sum_eq_zero fun v hv => ?_
    exact False.elim (h (d.present _ _ hv))
  rw [s,← rise_sum]
  calc
    _ ≤ ∑ u ∈ d.live, ∑ v ∈ d.live, (rise r t D u v + rise r t D v u) := by
      refine sum_le_sum fun u _ => ?_
      rw [sum_congr rfl fun v hv => ramp_eq t hi lip hv]
      refine sum_le_sum_of_subset_of_nonneg (fun v hv => d.present _ _ ((d.sym _ _).mp hv)) ?_
      intro v _ _
      unfold rise
      exact add_nonneg (sum_nonneg fun _ _ => by split <;> positivity)
        (sum_nonneg fun _ _ => by split <;> positivity)
    _ = _ := by
      simp only [sum_add_distrib,two_mul]
      congr 1
      rw [sum_comm]

omit [Fintype V] in
lemma toll_stars (f : V → ℚ) (p : V → V) {l : List V} (j : l.Nodup) :
    toll f (stars p l) = ∑ u ∈ l.toFinset, (f u-f (p u))^2 := by
  induction l with
  | nil => simp [stars,toll]
  | cons x l ih =>
    obtain ⟨m,z⟩ := List.nodup_cons.mp j
    rw [List.toFinset_cons,sum_insert (by simpa using m)]
    exact congrArg (_ + ·) (ih z)

omit [Fintype V] in
lemma ramp_toll (t : ℕ → ℚ) (hi : ∀ u, r u ≤ D)
    (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1) (p : V → V) {l : List V} (j : l.Nodup)
    (ed : ∀ u ∈ l.toFinset, p u ∈ d.G u) :
    toll (ramp r t) (stars p l) ≤
    ∑ i ∈ range D, ((cellSize d r i:ℚ)+cellSize d r (i+1))*t i^2 := by
  rw [toll_stars _ _ j]
  calc
    _ ≤ ∑ u ∈ d.live, ∑ i ∈ range D,
        ((if r u = i then t i^2 else 0) + (if r u = i+1 then t i^2 else 0)) := by
      have sub : l.toFinset ⊆ d.live := fun u h => d.present _ _ (ed u h)
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
      · refine sum_le_sum fun u h => ?_
        rw [ramp_eq t hi lip (ed u h),rise,rise,← sum_add_distrib]
        refine sum_le_sum fun i _ => add_le_add ?_ ?_ <;>
          split_ifs <;> first | exact le_rfl | positivity | tauto
      · intro u _ _
        exact sum_nonneg fun _ _ => add_nonneg (by split <;> positivity) (by split <;> positivity)
    _ = _ := by
      rw [sum_comm]
      simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,cellSize,add_mul]

lemma base_price (ha : r a = D) (hb : r b = 0) (hi : ∀ u, r u ≤ D)
    (lip : ∀ u v, v ∈ d.G u → r u ≤ r v+1) (p : V → V) {l : List V} (j : l.Nodup)
    (ed : ∀ u ∈ l.toFinset, p u ∈ d.G u) :
    ∃ f, (∑ i ∈ range D, Bands.step (extra d r) i) ≤ price d (stars p l) f a b := by
  let t := Bands.step (extra d r)
  have B : ∑ i ∈ range D, ((cellSize d r i:ℚ)*cellSize d r (i+1)*t i^2 +
      ((cellSize d r i:ℚ)+cellSize d r (i+1))*t i^2) ≤ ∑ i ∈ range D, t i := by
    refine sum_le_sum fun i _ => ?_
    have e : ((cellSize d r i:ℚ)+1)*(cellSize d r (i+1)+1)*t i^2 = t i := by
      unfold t Bands.step extra
      push_cast
      field_simp
    linarith only [e,sq_nonneg (t i)]
  rw [sum_add_distrib] at B
  refine ⟨ramp r t,?_⟩
  change (∑ i ∈ range D, t i) ≤ _
  rw [price,marked,ramp,ha,ramp,hb,sum_range_zero]
  linarith only [B,ramp_cost t hi lip,ramp_toll t hi lip p j ed]

end Cover.Voltage.Strip
