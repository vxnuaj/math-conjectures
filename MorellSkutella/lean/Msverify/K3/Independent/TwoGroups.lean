/- The light path and one heavy path share a destination with a variable fractional mass. -/
import Msverify.K3.Independent.RedPrefix
import Msverify.K3.Independent.FiniteNetwork

namespace Msverify.K3.TwoGroups

open Omit RedPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ}


structure Data (tail head : A → V) (s u f : V) (x : A → ℝ) (D b X Y J : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  bp : 0 < b
  bu : b ≤ D
  xp : b < X
  yp : 0 < Y
  ju : J < D
  sum : X+Y+J = 2*D+b
  cut : ∀ S : Finset V, ∃ m : ℝ, 0 ≤ m ∧ m ≤ J ∧
    ∑ v ∈ S, div tail head x v =
      (if s ∈ S then 2*D+b else 0) - (if u ∈ S then X else 0) -
      (if f ∈ S then Y else 0) - m

variable {X Y J : ℝ}

theorem Data.thread (h : Data tail head s u f x D b X Y J)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) :
    ∃ q : DirectedPath tail head s u, Covers x (D+b) q := by
  refine covers hg hu h.nn _ (add_pos (h.bp.trans_le h.bu) h.bp) ?_
  intro S ho
  obtain ⟨m,hm,hJ,he⟩ := h.cut S
  have hz : ∑ e ∈ outCut tail head S, x e = 0 :=
    Finset.sum_eq_zero fun e he => (not_lt.mp (ho e he)).antisymm (h.nn e)
  rw [crossing_identity,hz] at he
  have hi : 0 ≤ ∑ e ∈ inCut tail head S, x e := Finset.sum_nonneg fun e _ => h.nn e
  constructor
  · intro hs
    by_contra hn
    rw [if_pos hs,if_neg hn] at he
    split at he <;> linarith [h.sum,h.xp,h.yp,h.bp]
  split_ifs at he <;> linarith [h.sum,h.xp,h.yp,h.bp,h.bu]

theorem Data.count (h : Data tail head s u f x D b X Y J)
    (q : DirectedPath tail head s u) :
    ∃ N : A → ℤ, (∀ e, 0 ≤ N e ∧
      ((N e : ℝ)-1)*D < x e + (D-b)*(q.flow e : ℝ) ∧
      x e + (D-b)*(q.flow e : ℝ) < ((N e : ℝ)+1)*D) ∧
      ∀ v, div tail head N v = B s u f v := by
  have hp := h.bp.trans_le h.bu
  let z (e : A) := (x e + (D-b)*(q.flow e : ℝ))/D
  have gap (S : Finset V) :
      (∑ v ∈ S, B s u f v : ℤ) < ∑ v ∈ S, div tail head z v + (1:ℝ) := by
    obtain ⟨m,hm,hmu,he⟩ := h.cut S
    have hd (v) : div tail head z v =
        (div tail head x v + realEndpointBalance s u (D-b) v)/D := by
      rw [← q.real_div_smul tail head]
      simp only [div,z,← Finset.sum_div,Finset.sum_add_distrib,← sub_div]
      ring
    simp only [hd,B,← Finset.sum_div,Finset.sum_add_distrib,sum_endpointBalance,he]
    rw [sum_realEndpointBalance s u (D-b) S,← sub_lt_iff_lt_add,lt_div_iff₀ hp]
    split_ifs <;> push_cast <;> linarith [h.sum,h.xp,h.yp,h.ju,h.bp,h.bu]
  obtain ⟨N,hN,hd⟩ := Caps.near z _ (by simp [B,Finset.sum_add_distrib,sum_endpointBalance]) gap
  refine ⟨N,fun e => ?_,hd⟩
  have hn : 0 ≤ z e := div_nonneg (add_nonneg (h.nn e) (mul_nonneg
    (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e))) hp.le
  obtain ⟨hl,hu⟩ := hN e
  have hi : (N e : ℝ) < z e + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hu) (Int.ceil_lt_add_one (z e))
  exact ⟨(Int.floor_nonneg.mpr hn).trans hl,(lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hi),
    (div_lt_iff₀ hp).mp (Int.floor_le_iff.mp hl)⟩

theorem Data.route (h : Data tail head s u f x D b X Y J) (hg : IsRankedDAG tail head)
    (hu : u ≠ s) (hf : f ≠ s) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, let y := b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ)
           y < x e + D ∧ x e < y + D := by
  obtain ⟨q,hq⟩ := h.thread hg hu
  obtain ⟨N,hN,hd⟩ := h.count q
  obtain ⟨P,Q,R,he⟩ := split_count hg hu hf (fun e => (hN e).1) hd
  have hp := h.bp.trans_le h.bu
  have hs (e) (hn : 1 ≤ N e) : 0 < x e := by
    by_contra hn'
    have h0 := (q.flow_eq_zero_or_one e).resolve_right fun h1 => hn' (hq.1 e h1)
    have hl := (hN e).2.1
    rw [h0,Int.cast_zero,mul_zero,add_zero] at hl
    have hh : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast hn
    exact hn' (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hh) hp.le) hl)
  have hP : Supported x P := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hQ : Supported x Q := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := P.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hR : Supported x R := by
    intro e h1
    apply hs
    rw [(he e).1,h1]
    have := P.flow_nonneg e
    have := Q.flow_nonneg e
    omega
  refine ⟨P,Q,R,hP,hQ,hR,fun e => ?_⟩
  obtain ⟨hn,hl,hi⟩ := hN e
  have ey : b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ) =
      D*(N e : ℝ) - (D-b)*(P.flow e : ℝ) := by
    rw [(he e).1]
    push_cast
    ring
  dsimp only
  rw [ey]
  have hlo : 0 ≤ (D-b)*(q.flow e : ℝ) :=
    mul_nonneg (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e)
  have hhi : (D-b)*(q.flow e : ℝ) ≤ D-b :=
    mul_le_of_le_one_right (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_le_one e)
  rcases P.flow_eq_zero_or_one e with h0|h1
  · rw [h0,Int.cast_zero,mul_zero,sub_zero]
    refine ⟨?_,by linarith⟩
    have hle : N e ≤ 1 := by have := (he e).2; omega
    rcases (show N e = 0 ∨ N e = 1 by omega) with hz|hz
    · rw [hz,Int.cast_zero,mul_zero]
      exact add_pos_of_nonneg_of_pos (h.nn e) hp
    rw [hz,Int.cast_one,mul_one]
    linarith [hs e hz.ge]
  rw [h1,Int.cast_one,mul_one]
  refine ⟨by linarith,?_⟩
  by_cases hx : D+b ≤ x e
  · rw [hq.2 P hP e h1 hx,Int.cast_one,mul_one] at hi
    linarith
  have hle : 1 ≤ N e := by
    rw [(he e).1,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have h1n : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_left h1n hp.le]


open Finset Game Game.Network Game.Network.Vertex

variable {n d b₀ : ℕ}

/-- Group 0 receives the light and one heavy, group 1 the other heavy.
The demand in group 2 is omitted. -/
theorem game (L : List (Finset (Fin n))) (t : Fin n → Fin 3)
    (hp : 0 < b₀) (hu : b₀ ≤ d) (hn : n = 2*d+b₀)
    (hx : b₀ < (univ.filter fun i => t i = 0).card)
    (hy : 0 < (univ.filter fun i => t i = 1).card)
    (hj : (univ.filter fun i => t i = 2).card < d) :
    ∃ i j k, t i = 0 ∧ t j = 1 ∧ t k = 0 ∧
      Game.Run ![d,d,b₀] d L ![i,j,k] := by
  let v : Fin 3 → ℝ := fun a => (univ.filter fun i => t i = a).card
  let E := L.get
  have vt (a) : (∑ i, if t i = a then (1:ℝ) else 0) = v a := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  have sum : v 0 + v 1 + v 2 = 2*(d:ℝ)+b₀ := by
    have he : ∑ a, v a = (n:ℝ) := by
      simp_rw [← vt]
      rw [sum_comm]
      simp
    rw [Fin.sum_univ_three] at he
    rw [he]
    exact_mod_cast hn
  have frac := (C1.equationOne_iff (fun i j h => Vertex.sink.inj h)
    (fun i => by simp)).mp (equation E t _ _ (fun _ => by norm_num) vt)
  have dat : Data (Network.tail E) (Network.head E t) source (sink 0) (sink 1)
      (mass E (fun _ => 1)) d b₀ (v 0) (v 1) (v 2) := by
    refine ⟨frac.1,by exact_mod_cast hp,by exact_mod_cast hu,?_,?_,?_,sum,fun S => ?_⟩
    · unfold v; exact_mod_cast hx
    · unfold v; exact_mod_cast hy
    · unfold v; exact_mod_cast hj
    refine ⟨if sink 2 ∈ S then v 2 else 0,?_,?_,?_⟩
    · unfold v; split <;> positivity
    · unfold v; split <;> first | exact le_rfl | positivity
    simp only [frac.2,multiflowBalance,Fin.sum_univ_three,sum_add_distrib,
      sum_realEndpointBalance]
    rw [← sum]
    split <;> ring
  obtain ⟨P,Q,R,_,_,_,he⟩ := dat.route (Network.ranked E t) (by simp) (by simp)
  obtain ⟨p,hp0,hpm,hpg⟩ := Network.trace P
  obtain ⟨q,hq0,hqm,hqg⟩ := Network.trace Q
  obtain ⟨r,hr0,hrm,hrg⟩ := Network.trace R
  let w : Fin 3 → Fin (L.length+1) → Fin n := ![q,r,p]
  refine ⟨q 0,r 0,p 0,hq0,hr0,hp0,?_⟩
  have eq : ![q 0,r 0,p 0] = fun i => w i 0 := by funext i; fin_cases i <;> rfl
  rw [eq]
  refine assemble L w (fun i m => ?_) (fun m => ?_)
  · fin_cases i
    · exact hqm m
    · exact hrm m
    exact hpm m
  have ha := he (gate m)
  dsimp only at ha
  rw [hpg, hqg, hrg, mass, sum_const, nsmul_eq_mul, mul_one] at ha
  rw [weight,Fin.sum_univ_three]
  change |((if q m.succ ∈ L.get m then (d:ℤ) else 0) +
      (if r m.succ ∈ L.get m then (d:ℤ) else 0) +
      (if p m.succ ∈ L.get m then (b₀:ℤ) else 0)) - ((L.get m).card : ℤ)| < (d:ℤ)
  dsimp only [E] at ha
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  rw [abs_lt]
  split_ifs at ha ⊢ <;> push_cast at ha ⊢ <;> constructor <;> linarith only [ha.1,ha.2]


def Partner (L : List (Finset (Fin n))) (d b₀ : ℕ) (U : Finset (Fin n)) (j : Fin n) : Prop :=
  j ∉ U ∧ ∃ i ∈ U, ∃ k ∈ U, Game.Run ![d,d,b₀] d L ![i,j,k]

open scoped Classical in
theorem many (L : List (Finset (Fin n))) (U : Finset (Fin n))
    (hp : 0 < b₀) (hu : b₀ ≤ d) (hn : n = 2*d+b₀)
    (hx : b₀ < U.card) (hm : U.card ≤ d+b₀) :
    d ≤ (univ.filter (Partner L d b₀ U)).card := by
  let J := univ.filter (Partner L d b₀ U)
  by_contra! h
  have hj : J.card < d := h
  let t (i) : Fin 3 := if i ∈ U then 0 else if i ∈ J then 2 else 1
  have h0 (i) : t i = 0 ↔ i ∈ U := by unfold t; split_ifs <;> simp_all
  have h1 (i) : t i = 1 ↔ i ∉ U ∧ i ∉ J := by unfold t; split_ifs <;> simp_all
  have x0 : (univ.filter fun i => t i = 0) = U := by ext; simp [h0]
  have x1 : (univ.filter fun i => t i = 1) = (U ∪ J)ᶜ := by ext; simp [h1]
  have x2 : (univ.filter fun i => t i = 2) ⊆ J := by
    intro i hi
    have := (mem_filter.mp hi).2
    unfold t at this
    split_ifs at this <;> first | contradiction | assumption
  have hy : 0 < (univ.filter fun i => t i = 1).card := by
    rw [x1,card_compl,Fintype.card_fin]
    have := card_union_le U J
    omega
  obtain ⟨i,j,k,hi,hj,hk,hr⟩ := game L t hp hu hn (x0.symm ▸ hx) hy
    ((card_le_card x2).trans_lt hj)
  obtain ⟨hju,hjj⟩ := (h1 j).mp hj
  exact hjj (mem_filter.mpr ⟨mem_univ _,hju,i,(h0 i).mp hi,k,(h0 k).mp hk,hr⟩)

end Msverify.K3.TwoGroups
