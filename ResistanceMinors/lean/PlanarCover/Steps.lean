module
public import PlanarCover.Decorate
/-! The strip certificate is tested against an arbitrary potential, not a
numerically computed harmonic function. -/
@[expose] public section
namespace Cover.Voltage.Strip
open Finset Five
variable {V : Type} [DecidableEq V] [Fintype V] {d : Net V}
variable {x y : V} {j : ℕ}

def mix (r : ℕ) (u v : ℚ) := (1+c r)*u + c r*v
def mass (r : ℕ) := 1+2*c r
def width (r : ℕ) := 1 + tips r + 1 + tips r

lemma mass_pos (r : ℕ) : 0 < mass r := by unfold mass; linarith [c_pos r]

lemma jump (r : ℕ) (x y u v : ℚ) :
    4*(mix r x y - mix r u v) ≤ 2*mass r +
      2*(x-u)^2 + 2*c r*(x-v)^2 + 2*c r*(y-u)^2 := by
  unfold mix mass
  linarith only [sq_nonneg (x-u-1),mul_nonneg (c_pos r).le (sq_nonneg (x-v-1)),
    mul_nonneg (c_pos r).le (sq_nonneg (y-u-1))]

lemma step (r : ℕ) (s : Safe d.G [(x,y)]) (lx : d.level x = j) (ly : d.level y = j)
    (room : d.live.card + width r ≤ Fintype.card V) :
    ∃ (e : Net V) (u v : V), Ext d e (width r) ∧ Safe e.G [(u,v)] ∧
      e.level u = j+1 ∧ e.level v = j+1 ∧
      ∀ f : V → ℚ, E d.G f + 4*(mix r (f x) (f y) - mix r (f u) (f v)) ≤
        E e.G f + 2*mass r := by
  unfold width at room
  obtain ⟨e,u,a,ue,lu,t,h⟩ := add_tip (s.turn d.sym) (by omega) (j+1)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨g,b,z,i⟩ := decorate r t (by rw [a.count]; omega)
  have f1 := (a.trans b).fix x (endpoints s).1
  have f2 := b.fix u ue
  obtain ⟨m,v,p,vm,lv,o,k⟩ := add_tip z (by rw [b.count,a.count]; omega) (j+1)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨n,q,l,w⟩ := decorate r o (by rw [p.count,b.count,a.count]; omega)
  refine ⟨n,u,v,((a.trans b).trans p).trans q,l,?_,?_,?_⟩
  · exact ((b.trans p |>.trans q).fix _ ue).trans lu
  · exact (q.fix _ vm).trans lv
  · intro f
    linarith only [h f,i f,k f,w f,jump r (f x) (f y) (f u) (f v),sq_nonneg (f u-f v)]

lemma chain (q r : ℕ) (s : Safe d.G [(x,y)]) (lx : d.level x = j) (ly : d.level y = j)
    (room : d.live.card + q * width r ≤ Fintype.card V) :
    ∃ (e : Net V) (u v : V), Ext d e (q * width r) ∧ Safe e.G [(u,v)] ∧
      e.level u = j+q ∧ e.level v = j+q ∧
      ∀ f : V → ℚ, E d.G f + 4*(mix r (f x) (f y) - mix r (f u) (f v)) ≤
        E e.G f + 2*mass r*q := by
  induction q with
  | zero =>
    refine ⟨d,x,y,⟨Subset.rfl,by simp,fun _ _ => rfl⟩,s,lx,ly,fun f => ?_⟩
    simp
  | succ q ih =>
    rw [Nat.succ_mul] at room ⊢
    obtain ⟨e,u,v,a,t,lu,lv,h⟩ := ih (by omega)
    obtain ⟨g,w,z,b,t',lw,lz,k⟩ := step r t lu lv (by rw [a.count]; omega)
    refine ⟨g,w,z,a.trans b,t',lw,lz,fun f => ?_⟩
    rw [Nat.cast_succ]
    linarith only [h f,k f]

end Cover.Voltage.Strip
