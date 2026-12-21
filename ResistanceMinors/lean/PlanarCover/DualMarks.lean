module
public import PlanarCover.EarFamily
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Count every unused mark as one unit of extra conductance.
A voltage witness in the dual formulation can be averaged even
if the two source vertices differ. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d : Net V}
    {k : ℕ} {L M : List (V × V)} {x y w : V}

def toll (f : V → ℚ) : List (V × V) → ℚ
  | [] => 0
  | (x,y)::l => (f x-f y)^2 + toll f l

omit [Fintype V] [DecidableEq V] in
lemma toll_nn (f : V → ℚ) (L : List (V × V)) : 0 ≤ toll f L := by
  induction L with
  | nil => exact le_rfl
  | cons z _ ih => rw [toll]; positivity

omit [Fintype V] [DecidableEq V] in
lemma toll_perm (f : V → ℚ) (p : L.Perm M) : toll f L = toll f M := by
  induction p with
  | nil => rfl
  | cons e _ ih => rw [toll,toll,ih]
  | swap => simp only [toll]; ring
  | trans _ _ a b => exact a.trans b

omit [Fintype V] [DecidableEq V] in
lemma toll_mean (f g : V → ℚ) (L : List (V × V)) :
    4*toll (fun v => (f v+g v)/2) L + toll (fun v => f v-g v) L =
      2*toll f L+2*toll g L := by
  induction L with
  | nil => simp [toll]
  | cons h l ih => simp only [toll]; linarith only [ih]

def marked (d : Net V) (L : List (V × V)) (f : V → ℚ) := E d.G f / 2 + toll f L
def price (d : Net V) (L : List (V × V)) (f : V → ℚ) (x y : V) :=
  2*(f x-f y)-marked d L f

omit [DecidableEq V] in
lemma marked_mean (d : Net V) (L : List (V × V)) (f g : V → ℚ) :
    4*marked d L (fun v => (f v+g v)/2) + marked d L (fun v => f v-g v) =
      2*marked d L f+2*marked d L g := by
  have a : 4*E d.G (fun v => (f v+g v)/2) + E d.G (fun v => f v-g v) =
      2*E d.G f + 2*E d.G g := by
    simp only [E,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  unfold marked
  linarith only [a,toll_mean f g L]

omit [DecidableEq V] in
lemma price_flip (d : Net V) (L : List (V × V)) (f : V → ℚ) (x y : V) :
    price d L (fun v => -f v) x y = price d L f y x := by
  have h : toll (fun v => -f v) L = toll f L := by
    induction L with
    | nil => rfl
    | cons t l ih => rw [toll,toll,ih];ring
  have e : E d.G (fun v => -f v) = E d.G f :=
    sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  unfold price marked
  rw [e,h]
  ring

lemma on_mark (s : Safe d.G ((x,y)::L) k) (f : V → ℚ) :
    2*(f x-f y)^2 ≤ marked d ((x,y)::L) f := by
  have i : y ∈ d.G x := s.edges _ List.mem_cons_self
  have j := (d.sym _ _).mp i
  have ne : x ≠ y := by rintro rfl; exact d.simple _ i
  let F (v) := ∑ u ∈ d.G v, (f v-f u)^2
  have l : (f x-f y)^2 ≤ F x := single_le_sum (f := fun u => (f x-f u)^2)
    (fun _ _ => sq_nonneg _) i
  have r : (f y-f x)^2 ≤ F y := single_le_sum (f := fun u => (f y-f u)^2)
    (fun _ _ => sq_nonneg _) j
  have e : F x+F y ≤ E d.G f := by
    have u := sum_le_sum_of_subset_of_nonneg (f := F) (subset_univ ({x,y} : Finset V))
      (fun v _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    rw [sum_pair ne] at u
    exact u
  rw [marked,toll]
  linarith only [l,r,e,toll_nn f L]

lemma marked_lift {e : Net V} (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live)
    (z : e.G = plus d.G x y w) (f : V → ℚ) (q : ℚ) :
    ∃ g, (∀ v ∈ d.live, g v = f v) ∧ g w = (f x+f y)/2+q ∧
      marked e ((x,w)::(y,w)::L) g = marked d ((x,y)::L) f + 4*q^2 := by
  let g (v) := if v = w then (f x+f y)/2+q else f v
  have a (v) (h : v ∈ d.live) : g v = f v := if_neg (by rintro rfl; contradiction)
  have b : g w = (f x+f y)/2+q := if_pos rfl
  have t : toll g L = toll f L := by
    have aux (l : List (V × V)) (i : ∀ e ∈ l, e.2 ∈ d.G e.1) : toll g l = toll f l := by
      induction l with
      | nil => rfl
      | cons e l ih =>
        have j := i e List.mem_cons_self
        rw [toll,toll,a _ (d.present _ _ j),a _ (d.present _ _ ((d.sym _ _).mp j)),
          ih fun _ r => i _ (List.mem_cons_of_mem _ r)]
    exact aux L s.tail.edges
  have m : E d.G g = E d.G f := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v h => ?_
    rw [a _ (d.present _ _ h),a _ (d.present _ _ ((d.sym _ _).mp h))]
  refine ⟨g,a,b,?_⟩
  simp only [marked,z,growth s nw,toll,m,t,a _ (endpoints s).1,a _ (endpoints s).2,b]
  ring

/-- A new terminal gains at least 1/8 over the mean of its parents. -/
theorem inserted_price {e : Net V} (s : Safe d.G ((x,y)::L) k) (nw : w ∉ d.live)
    (z : e.G = plus d.G x y w) {v : V} (hv : v ∈ d.live) (f g : V → ℚ) :
    ∃ j, (price d ((x,y)::L) f x v + price d ((x,y)::L) g y v)/2 + 1/8 ≤
      price e ((x,w)::(y,w)::L) j w v := by
  let m := fun u => (f u+g u)/2
  let l := fun u => f u-g u
  obtain ⟨j,a,b,r⟩ := marked_lift s nw z m (1/4)
  refine ⟨j,?_⟩
  unfold price
  rw [b,a _ hv,r]
  unfold m
  have u := on_mark s l
  have p := sq_nonneg (l x-l y-1/2)
  unfold l at u p
  linarith only [u,p,marked_mean d ((x,y)::L) f g]

end Cover.Voltage.Strip
