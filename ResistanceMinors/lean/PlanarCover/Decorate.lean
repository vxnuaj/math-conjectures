module
public import PlanarCover.EarFamily
/-! An exterior binary tree of triangles supplies nearly twice the edge conductance. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] [Fintype V] {d : Net V}
variable {x y : V} {L : List (V × V)}

def c : ℕ → ℚ
  | 0 => 1
  | r+1 => 1 + c r/2

def tips : ℕ → ℕ
  | 0 => 0
  | r+1 => 1 + tips r + tips r

lemma c_bounds (r : ℕ) : 1 ≤ c r ∧ c r < 2 ∧ ((r:ℚ)+1)*(2-c r) ≤ 1 := by
  induction r with
  | zero => norm_num [c]
  | succ r ih =>
    rw [c,Nat.cast_succ]
    obtain ⟨a,b,h⟩ := ih
    refine ⟨by linarith,by linarith,?_⟩
    linarith

lemma c_pos (r : ℕ) : 0 < c r := lt_of_lt_of_le zero_lt_one (c_bounds r).1

lemma midpoint (r : ℕ) (a b w : ℚ) :
    (c (r+1)-1)*(a-b)^2 ≤ c r*(a-w)^2 + c r*(b-w)^2 := by
  rw [c]
  linarith only [mul_nonneg (c_pos r).le (sq_nonneg (a+b-2*w))]

/-- Consumes one boundary entry and adds a full decoration. The old edge
is already present, so only the increment c(r)-1 is claimed. -/
lemma decorate_many {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (s : Safe d.G ((x,y)::L) k)
    (room : d.live.card + tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (tips r) ∧ Safe e.G L k ∧
      (Raised k d ((x,y)::L) → Raised k e L) ∧
      ∀ f : V → ℚ, E d.G f + 2*(c r-1)*(f x-f y)^2 ≤ E e.G f := by
  induction r generalizing d x y L with
  | zero =>
    exact ⟨d,⟨Subset.rfl,rfl,fun _ _ => rfl⟩,s.tail,fun h => h.discard,fun f => by simp [c]⟩
  | succ r ih =>
    rw [tips] at room
    obtain ⟨e,w,a,t,l,h⟩ := next_reserved hk s (by omega)
    obtain ⟨g,b,u,m,i⟩ := ih t (by rw [a.count]; omega)
    obtain ⟨fnet,k,v,n,j⟩ := ih u (by rw [b.count,a.count]; omega)
    refine ⟨fnet,(a.trans b).trans k,v,n ∘ m ∘ l,fun f => ?_⟩
    linarith only [h f,i f,j f,midpoint r (f x) (f y) (f w)]

lemma decorate (r : ℕ) (s : Safe d.G ((x,y)::L))
    (room : d.live.card + tips r ≤ Fintype.card V) :
    ∃ e : Net V, Ext d e (tips r) ∧ Safe e.G L ∧
      ∀ f : V → ℚ, E d.G f + 2*(c r-1)*(f x-f y)^2 ≤ E e.G f :=
  by
    obtain ⟨e,a,b,_,h⟩ := decorate_many le_rfl r s room
    exact ⟨e,a,b,h⟩

end Cover.Voltage.Strip
