/- The light path and one heavy path share a destination at the cut. -/
import Msverify.K3.Live.Omit

namespace Msverify.K3.RedPrefix

open Omit

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ}

/-- Cut form of sending D+b to u plus distributing D among residual
destinations, including positive mass at f. -/
structure Input (tail head : A → V) (s u f : V) (x : A → ℝ) (D b : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  bp : 0 < b
  bu : b ≤ D
  cut : ∀ S : Finset V, ∃ m : ℝ, 0 ≤ m ∧ m ≤ D ∧ (f ∉ S → m < D) ∧
    ∑ v ∈ S, div tail head x v =
      (if s ∈ S then 2*D+b else 0) - (if u ∈ S then D+b else 0) - m

omit [Fintype V] [DecidableEq A] in
theorem Input.base (h : Input tail head s u f x D b) :
    Omit.Input tail head s u u x b D D D := by
  have hp := h.bp.trans_le h.bu
  refine ⟨h.nn,h.bp,hp,h.bu,le_rfl,le_rfl,fun S => ?_⟩
  obtain ⟨m,hm,hu,_,he⟩ := h.cut S
  refine ⟨(if s ∈ S then D else 0) - m,?_,?_⟩
  · split_ifs <;> constructor <;> linarith
  rw [he]
  split_ifs <;> ring

def B (s u f v : V) : ℤ :=
  endpointBalance s u 1 v + endpointBalance s u 1 v + endpointBalance s f 1 v

/-- Any supported augmentation path works for the count rounding step. -/
theorem Input.count (h : Input tail head s u f x D b)
    (q : DirectedPath tail head s u) :
    ∃ N : A → ℤ, (∀ e, 0 ≤ N e ∧
      ((N e : ℝ)-1)*D < x e + (D-b)*(q.flow e : ℝ) ∧
      x e + (D-b)*(q.flow e : ℝ) < ((N e : ℝ)+1)*D) ∧
      ∀ v, div tail head N v = B s u f v := by
  have hp := h.bp.trans_le h.bu
  let z (e : A) := (x e + (D-b)*(q.flow e : ℝ))/D
  have gap (S : Finset V) :
      (∑ v ∈ S, B s u f v : ℤ) < ∑ v ∈ S, div tail head z v + (1:ℝ) := by
    obtain ⟨m,hm,hmu,hmf,he⟩ := h.cut S
    have hd (v) : div tail head z v =
        (div tail head x v + realEndpointBalance s u (D-b) v)/D := by
      rw [← q.real_div_smul tail head]
      simp only [div,z,← Finset.sum_div,Finset.sum_add_distrib,← sub_div]
      ring
    simp only [hd,B,← Finset.sum_div,Finset.sum_add_distrib,sum_endpointBalance,he]
    rw [sum_realEndpointBalance s u (D-b) S,← sub_lt_iff_lt_add,lt_div_iff₀ hp]
    by_cases hf : f ∈ S
    · rw [if_pos hf]
      split_ifs <;> push_cast <;> linarith
    rw [if_neg hf]
    specialize hmf hf
    split_ifs <;> push_cast <;> linarith
  obtain ⟨N,hN,hd⟩ := Caps.near z _ (by simp [B,Finset.sum_add_distrib,sum_endpointBalance]) gap
  refine ⟨N,fun e => ?_,hd⟩
  have hn : 0 ≤ z e := div_nonneg (add_nonneg (h.nn e) (mul_nonneg
    (sub_nonneg.mpr h.bu) (by exact_mod_cast q.flow_nonneg e))) hp.le
  obtain ⟨hl,hu⟩ := hN e
  have hi : (N e : ℝ) < z e + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hu) (Int.ceil_lt_add_one (z e))
  exact ⟨(Int.floor_nonneg.mpr hn).trans hl,(lt_div_iff₀ hp).mp (sub_lt_iff_lt_add.mpr hi),
    (div_lt_iff₀ hp).mp (Int.floor_le_iff.mp hl)⟩

/-- One of the two paths to u can cover all multiply used arcs. -/
theorem split_count (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    {N : A → ℤ} (hn : ∀ e, 0 ≤ N e)
    (hd : ∀ v, div tail head N v = B s u f v) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      ∀ e, N e = P.flow e + Q.flow e + R.flow e ∧ (2 ≤ N e → P.flow e = 1) := by
  let n (e : A) : ℝ := N e
  have hi : Input tail head s u f n 1 1 := by
    refine ⟨fun e => by unfold n; exact_mod_cast hn e,one_pos,le_rfl,fun S => ?_⟩
    refine ⟨if f ∈ S then 1 else 0,by split <;> norm_num,by split <;> norm_num,
      fun h => by simp [h],?_⟩
    have eq (v) : div tail head n v = (B s u f v : ℝ) := by
      rw [← hd]
      simp [div,n]
    simp only [eq,B,Int.cast_add,Finset.sum_add_distrib,← Int.cast_sum,sum_endpointBalance]
    split_ifs <;> norm_num
  obtain ⟨P,hP⟩ := hi.base.cover hg hu
  have hs : ∀ e ∈ P.arcs, 0 < N e := by
    intro e he
    exact_mod_cast (show 0 < (N e : ℝ) from hP.1 e ((P.flow_eq_one_iff_mem e).mpr he))
  obtain ⟨Q,R,he⟩ := Q2.JointFractional.two_paths tail head hg hu hf
    (subtractPath_nonneg tail head hn P hs) (by
      intro v
      rw [div_subtractPath,hd,B]
      ring)
  have eq (e) : N e = P.flow e + Q.flow e + R.flow e := by
    rw [add_assoc,he,subtractPath]
    omega
  have hQ : Supported n Q := by
    intro e hh
    have h : 0 < N e := by rw [eq,hh]; have := P.flow_nonneg e; have := R.flow_nonneg e; omega
    unfold n; exact_mod_cast h
  refine ⟨P,Q,R,fun e => ⟨eq e,fun h => ?_⟩⟩
  rcases P.flow_eq_zero_or_one e with h0|h1
  · have hh : Q.flow e = 1 := by
      have := eq e
      have := Q.flow_le_one e
      have := R.flow_le_one e
      omega
    apply hP.2 Q hQ e hh
    norm_num [n]
    exact_mod_cast h
  exact h1


/-- The remaining heavy label may be assigned to any positive residual exit. -/
theorem Input.route (h : Input tail head s u f x D b) (hg : IsRankedDAG tail head)
    (hu : u ≠ s) (hf : f ≠ s) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, let y := b*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + D*(R.flow e : ℝ)
           y < x e + D ∧ x e < y + D := by
  obtain ⟨q,hq⟩ := h.base.cover hg hu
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

end Msverify.K3.RedPrefix
