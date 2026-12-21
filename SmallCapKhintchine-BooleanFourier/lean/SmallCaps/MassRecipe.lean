import SmallCaps.MassQuadratic

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}

variable {d : ℝ}

theorem Param.first (hp : Param x k j l t z u v) :
    (1/(j:ℝ)-1/x)*(t*u)^2+2*((l:ℝ)^2-center k j l/x)*(t*u)
    + shiftR x k j l=0 := by
  have hh := hp.fst
  have ht := hp.nz
  have hz := zero_lt_one.trans_le hp.pos
  have hx := hp.xpos
  have hj := hp.count
  field_simp at hh ⊢
  linarith only [hh]

theorem Param.second (hp : Param x k j l t z u v) :
    j*((l+t*v/((j:ℝ)*z))^2-(l:ℝ)^2)=t*u := by
  have hh := hp.snd
  have hz := zero_lt_one.trans_le hp.pos
  have hj := hp.count
  field_simp at hh ⊢
  linarith only [congrArg (fun y => t*y) hh]

structure Recipe (x : ℝ) (k j l : ℕ) (r d : ℝ) : Prop where
  pos : 0 < x
  count : 0 < j
  base : 2 ≤ l
  heavy : 0 < (l:ℝ)+d
  fst : (1/(j:ℝ)-1/x)*r^2+2*((l:ℝ)^2-center k j l/x)*r + shiftR x k j l=0
  snd : j*(((l:ℝ)+d)^2-(l:ℝ)^2)=r

theorem Param.recipe (hp : Param x k j l t z u v) (hd : |t*v/((j:ℝ)*z)| ≤ 1) :
    Recipe x k j l (t*u) (t*v/((j:ℝ)*z)) := by
  have hl : (2:ℝ) ≤ l := by exact_mod_cast hp.base
  exact ⟨hp.xpos,hp.count,hp.base,by linarith only [hl,(abs_le.mp hd).1],hp.first,hp.second⟩

def blockVec (k j l : ℕ) (d : ℝ) : Vec (j+filler k j l) :=
  mix j (filler k j l) (l+d) 1

def walkVec (k j l : ℕ) := mix j (filler k j l) l 1
def space (k j l : ℕ) (d : ℝ) := 1/√(normSq (blockVec k j l d))
def trial (k j l : ℕ) (d : ℝ) : Vec (j+filler k j l) :=
  fun i => space k j l d*blockVec k j l d i

theorem walk_size (k j : ℕ) (hl : 2 ≤ l) : (size (walkVec k j l):ℝ)=center k j l := by
  rw [walkVec,mix_size,center,toll]
  push_cast
  rw [add_comm]
  exact filler_cast k j hl

theorem walk_toll (k j l : ℕ) : H (walkVec k j l)=toll j l := mix_excess _ _ _

theorem walk_parity (j : ℕ) (hl : 2 ≤ l) (hk : QI.parity o k) :
    phaseParity o (lift (walkVec k j l)) := mix_parity hk (filler_eq k j hl)

theorem Recipe.mass (h : Recipe x k j l r d) :
    normSq (blockVec k j l d)=center k j l+r := by
  rw [blockVec,mix_norm,center,toll]
  linarith only [h.snd,filler_cast k j h.base]

theorem Recipe.large (h : Recipe x k j l r d) : 0 < normSq (blockVec k j l d) := by
  have ht := h.heavy
  have hj := h.count
  rw [blockVec,mix_norm]
  positivity

theorem Recipe.four (h : Recipe x k j l r d) :
    fourth (blockVec k j l d)=center k j l+toll j l+2*(l:ℝ)^2*r+r^2/j := by
  rw [blockVec,mix_four,center,toll,← h.snd]
  have hj := h.count
  have he := filler_cast k j h.base
  unfold charge at *
  field_simp
  linarith only [he,congrArg (fun y => (j:ℝ)*y) he]

theorem Recipe.id (h : Recipe x k j l r d) :
    x*fourth (blockVec k j l d)=normSq (blockVec k j l d)^2 := by
  rw [h.four,h.mass]
  have he := h.fst
  have hj := h.count
  have hx := h.pos
  rw [shiftR] at he
  unfold center at *
  field_simp at he ⊢
  linarith only [he]

theorem Recipe.positive (h : Recipe x k j l r d) : 0 < space k j l d :=
  one_div_pos.mpr (sqrt_pos.mpr h.large)

theorem Recipe.sq (h : Recipe x k j l r d) :
    space k j l d^2=1/(center k j l+r) := by
  rw [space,div_pow,one_pow,sq_sqrt h.large.le,h.mass]

theorem Recipe.row (h : Recipe x k j l r d) : Row x (trial k j l d) := by
  have hs := h.large
  have ht : space k j l d^2=1/normSq (blockVec k j l d) := by rw [h.sq,h.mass]
  refine ⟨?_,?_⟩
  · unfold trial
    rw [QI.scaled_norm,ht]; field_simp
  have hu : fourth (trial k j l d)=space k j l d^4*fourth (blockVec k j l d) := by
    simp only [trial,fourth,mul_pow,← mul_sum]
  rw [hu,mul_left_comm,h.id,show 4=2*2 by rfl,pow_mul,ht]
  field_simp

end SmallCaps.Grid

