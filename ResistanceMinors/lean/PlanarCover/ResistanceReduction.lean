module
public import PlanarCover.ResistanceInsertion
/-! Eliminate the new vertices of an edge decoration exactly. For any
old boundary data the lower estimate is attained by midpoint extension.
The resulting graph is simple and unweighted. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {d e : Net V} {x y w : V} {r : ℕ}

theorem c_closed (r : ℕ) : c r = 2 - 1/2^r := by
  induction r with
  | zero => norm_num [c]
  | succ r ih => rw [c,ih,pow_succ]; ring

lemma Insert.cost (h : Insert d e x y w) (f : V → ℚ) :
    E e.G f = E d.G f + 2*(f x-f w)^2 + 2*(f y-f w)^2 := by
  have safe : Safe d.G [(x,y)] (Fintype.card V + 1) := by
    refine ⟨by simpa using h.edge,?_⟩
    intro A B T _ _ _ _ _ _
    have := card_le_univ T
    simp only [load,fee]
    split <;> omega
  rw [h.graph]
  exact growth safe h.fresh f

omit [DecidableEq V] in
lemma live_cost {f g : V → ℚ} (eq : ∀ x ∈ d.live, f x = g x) : E d.G f = E d.G g := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y j => ?_
  rw [eq _ (d.present _ _ j),eq _ (d.present _ _ ((d.sym _ _).mp j))]

theorem Decorated.lower (h : Decorated r d e x y) (f : V → ℚ) :
    E d.G f + 2*(c r-1)*(f x-f y)^2 ≤ E e.G f := by
  induction h with
  | base => simp [c]
  | @next d e g k x y w r j _ _ a b =>
    linarith only [j.cost f,a,b,midpoint r (f x) (f y) (f w)]

theorem Decorated.lift (h : Decorated r d e x y) (f : V → ℚ) :
    ∃ g : V → ℚ, (∀ x ∈ d.live, g x = f x) ∧
      E e.G g = E d.G f + 2*(c r-1)*(f x-f y)^2 := by
  induction h generalizing f with
  | base => exact ⟨f,fun _ _ => rfl,by simp [c]⟩
  | @next d e g k x y w r j l _ a b =>
    let u (z) := if z = w then (f x+f y)/2 else f z
    have uw : u w = (f x+f y)/2 := if_pos rfl
    have old (v) (i : v ∈ d.live) : u v = f v := if_neg (by rintro rfl; exact j.fresh i)
    have sub : d.live ⊆ e.live := by rw [j.vertices]; exact subset_insert ..
    have iw : w ∈ e.live := by rw [j.vertices]; exact mem_insert_self ..
    obtain ⟨v,p,hv⟩ := a u
    obtain ⟨z,q,hz⟩ := b v
    refine ⟨z,fun i hi => (q _ (l.preserve.1 (sub hi))).trans ((p _ (sub hi)).trans (old i hi)),?_⟩
    rw [hz,hv,p _ iw,p _ (sub j.both.2),j.cost,live_cost old,uw,old _ j.both.1,old _ j.both.2,c]
    ring

lemma link_energy_aux (x y : V) (ne : x ≠ y) (f : V → ℚ) :
    E (link x y) f = 2*(f x-f y)^2 := by
  have eq (z : V) : ∑ t ∈ link x y z, (f z-f t)^2 =
      (if z = x then (f x-f y)^2 else 0) + (if z = y then (f y-f x)^2 else 0) := by
    by_cases a : z = x
    · subst z; simp [link,ne]
    by_cases b : z = y
    · subst z; simp [link,a]
    simp [link,a,b]
  simp only [E,eq,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  ring

theorem farey_capacity (ne : x ≠ y) (h : Decorated r (seed ne) e x y) :
    capacity e.G x y = (c r:ℝ) := by
  have l := lower_capacity (G := e.G) ne (K := 2 * c r) (by
    intro f ha hb
    have t := h.lower f
    change E (link x y) f + _ ≤ E e.G f at t
    rw [link_energy_aux x y ne,ha,hb] at t
    linarith only [t])
  let f := fun v => if v = x then (1:ℚ) else 0
  obtain ⟨g,q,m⟩ := h.lift f
  have gx : g x = 1 := (q x (by simp [seed])).trans (if_pos rfl)
  have gy : g y = 0 := (q y (by simp [seed])).trans (if_neg ne.symm)
  have u := cap_le (G := e.G) gx gy
  change E e.G g = E (link x y) f + _ at m
  rw [link_energy_aux x y ne] at m
  simp only [f,if_pos rfl,if_neg ne.symm,sub_zero,one_pow] at m
  rw [m] at u
  push_cast at l u
  linarith only [l,u]

end Cover.Voltage.Strip
