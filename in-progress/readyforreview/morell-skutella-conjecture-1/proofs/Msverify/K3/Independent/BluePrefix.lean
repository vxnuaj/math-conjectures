/- Heavy pair at u, light path at f. Test one rounded count by closed cuts. -/
import Msverify.K3.Independent.RedPrefix

namespace Msverify.K3.BluePrefix

open Omit RedPrefix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b a : ℝ}

/-- The input sends D+b to u and distributes D more, giving f positive
mass. The amount sent outside {u,f} is less than b+a. -/
structure Input (tail head : A → V) (s u f : V) (x : A → ℝ) (D b a : ℝ) : Prop where
  nn : ∀ e, 0 ≤ x e
  bp : 0 < b
  an : 0 ≤ a
  au : a ≤ D-b
  cut : ∀ S : Finset V, ∃ m : ℝ, 0 ≤ m ∧ m ≤ D ∧ (f ∉ S → m < D) ∧
    (u ∉ S → f ∉ S → m < b+a) ∧
    ∑ v ∈ S, div tail head x v =
      (if s ∈ S then 2*D+b else 0) - (if u ∈ S then D+b else 0) - m

omit [Fintype V] [DecidableEq A] in
theorem full (h : RedPrefix.Input tail head s u f x D b) :
    Input tail head s u f x D b (D-b) := by
  refine ⟨h.nn,h.bp,sub_nonneg.mpr h.bu,le_rfl,fun S => ?_⟩
  obtain ⟨m,hm,hD,hf,he⟩ := h.cut S
  exact ⟨m,hm,hD,hf,fun _ hh => by linarith [hf hh],he⟩

omit [Fintype V] [DecidableEq A] in
theorem Input.pos (h : Input tail head s u f x D b a) : 0 < D := by
  linarith [h.bp,h.an,h.au]

/-- Every eligible arc at or above D+b can be threaded by one path to f. -/
theorem Input.thread (h : Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hf : f ≠ s) :
    ∃ q : DirectedPath tail head s f, Covers x (D+b) q := by
  refine covers hg hf h.nn _ (add_pos h.pos h.bp) ?_
  intro S ho
  obtain ⟨m,hm,hD,hf',_,he⟩ := h.cut S
  have hz : ∑ e ∈ outCut tail head S, x e = 0 :=
    Finset.sum_eq_zero fun e he => (not_lt.mp (ho e he)).antisymm (h.nn e)
  rw [crossing_identity,hz] at he
  have hi : 0 ≤ ∑ e ∈ inCut tail head S, x e := Finset.sum_nonneg fun e _ => h.nn e
  constructor
  · intro hs
    by_contra hno
    rw [if_pos hs] at he
    split at he <;> linarith [hf' hno,h.bp,h.pos]
  split_ifs at he <;> linarith [h.bp,h.pos]

/-- Integer counts are measured against x with a partial augmentation on q. -/
structure Count (x : A → ℝ) (D a : ℝ) (u : V) (q : DirectedPath tail head s f)
    (N : A → ℤ) : Prop where
  rows : ∀ e, 0 ≤ N e ∧ ((N e : ℝ)-1)*D < x e + a*(q.flow e : ℝ) ∧
      x e + a*(q.flow e : ℝ) < ((N e : ℝ)+1)*D
  bal : ∀ v, div tail head N v = B s u f v

variable {q : DirectedPath tail head s f} {N : A → ℤ}

theorem Input.round (h : Input tail head s u f x D b a)
    (q : DirectedPath tail head s f) : ∃ N, Count x D a u q N := by
  let z (e : A) := (x e + a*(q.flow e : ℝ))/D
  have gap (S : Finset V) :
      (∑ v ∈ S, B s u f v : ℤ) < ∑ v ∈ S, div tail head z v + (1:ℝ) := by
    obtain ⟨m,hm,hD,hf,huf,he⟩ := h.cut S
    have hd (v) : div tail head z v =
        (div tail head x v + realEndpointBalance s f a v)/D := by
      rw [← q.real_div_smul tail head]
      simp only [div,z,← Finset.sum_div,Finset.sum_add_distrib,← sub_div]
      ring
    simp only [hd,B,← Finset.sum_div,Finset.sum_add_distrib,sum_endpointBalance,he]
    rw [sum_realEndpointBalance s f a S,← sub_lt_iff_lt_add,lt_div_iff₀ h.pos]
    by_cases hh : f ∈ S
    · rw [if_pos hh]
      split_ifs <;> push_cast <;> linarith [h.bp,h.au,h.an]
    rw [if_neg hh]
    by_cases hu : u ∈ S
    · rw [if_pos hu]
      split_ifs <;> push_cast <;> linarith [hf hh,h.bp,h.au,h.an]
    rw [if_neg hu]
    split_ifs <;> push_cast <;> linarith [hf hh,huf hu hh]
  obtain ⟨N,hN,hd⟩ := Caps.near z _ (by simp [B,Finset.sum_add_distrib,sum_endpointBalance]) gap
  refine ⟨N,fun e => ?_,hd⟩
  have hn : 0 ≤ z e := div_nonneg (add_nonneg (h.nn e) (mul_nonneg
    h.an (by exact_mod_cast q.flow_nonneg e))) h.pos.le
  obtain ⟨hl,hu⟩ := hN e
  have hi : (N e : ℝ) < z e + 1 :=
    lt_of_le_of_lt (by exact_mod_cast hu) (Int.ceil_lt_add_one (z e))
  exact ⟨(Int.floor_nonneg.mpr hn).trans hl,(lt_div_iff₀ h.pos).mp (sub_lt_iff_lt_add.mpr hi),
    (div_lt_iff₀ h.pos).mp (Int.floor_le_iff.mp hl)⟩

/-- The count cannot send a path out of S. A pair entering on e must
therefore be the two heavy paths, violating the upper error bound. -/
def Trap (tail head : A → V) (s u f : V) (x : A → ℝ) (D : ℝ) (N : A → ℤ) : Prop :=
  ∃ (S : Finset V) (e : A), s ∉ S ∧ u ∈ S ∧ f ∉ S ∧
    (∀ i ∈ outCut tail head S, N i = 0) ∧ e ∈ inCut tail head S ∧ N e = 2 ∧ x e < D

/-- On an arc eligible for the light path, one count alone would
violate the lower error bound if its mass exceeded D+b. -/
def Protects (x : A → ℝ) (D b a : ℝ) (q : DirectedPath tail head s f) : Prop :=
  ∀ p : DirectedPath tail head s f, Supported x p →
    ∀ e, p.flow e = 1 → D+b < x e → 2*D ≤ x e + a*(q.flow e : ℝ)

def Realizes (tail head : A → V) (s u f : V) (x : A → ℝ) (D b : ℝ) (N : A → ℤ) : Prop :=
  ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
    Supported x P ∧ Supported x Q ∧ Supported x R ∧
    ∀ e, N e = P.flow e + Q.flow e + R.flow e ∧
      |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D

omit [Fintype V] in
theorem Realizes.no_trap (hr : Realizes tail head s u f x D b N) :
    ¬Trap tail head s u f x D N := by
  obtain ⟨P,Q,R,_,_,_,hw⟩ := hr
  rintro ⟨S,e,hs,_,hf,ho,he,hn,hx⟩
  have zero : ∑ i ∈ outCut tail head S, R.flow i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have := ho i hi
    have := (hw i).1
    have := P.flow_nonneg i
    have := Q.flow_nonneg i
    have := R.flow_nonneg i
    omega
  have eq := crossing_identity tail head R.flow S
  simp_rw [R.div_flow] at eq
  rw [zero,sum_endpointBalance,if_neg hs,if_neg hf] at eq
  have le := Finset.single_le_sum (f := R.flow) (fun i _ => R.flow_nonneg i) he
  obtain ⟨en,bound⟩ := hw e
  have := P.flow_le_one e
  have := Q.flow_le_one e
  have := R.flow_nonneg e
  rw [show P.flow e = 1 by omega,show Q.flow e = 1 by omega,show R.flow e = 0 by omega,
    Int.cast_zero,Int.cast_one,mul_one,mul_zero,abs_le] at bound
  linarith

/-- Choose one path through all count-two arcs below D. The transshipment
test at a closed set detects exactly a trapped pair. -/
theorem Count.light (hc : Count x D a u q N) (hg : IsRankedDAG tail head)
    (hf : f ≠ s) (hn : ¬Trap tail head s u f x D N) :
    ∃ R : DirectedPath tail head s f, (∀ e, R.flow e ≤ N e) ∧
      ∀ e, 2 ≤ N e → x e < D → R.flow e = 1 := by
  classical
  let L (e : A) : ℤ := if 2 ≤ N e ∧ x e < D then 1 else 0
  let U (e : A) : ExtendedUpper := if 0 < N e then none else some 0
  have vl : ExtendedBoundsValid L U := by
    intro e
    refine ⟨by unfold L; split <;> decide,?_⟩
    intro n hn'
    by_cases he : 0 < N e
    · simp [U,he] at hn'
    simp [U,he] at hn'
    simp [L,show ¬2 ≤ N e by omega,← hn']
  have cut : ExtendedHoffmanCutCondition tail head L U (endpointBalance s f 1) := by
    intro S
    by_cases h : ∃ e ∈ outCut tail head S, 0 < N e
    · obtain ⟨e,he,hp⟩ := h
      exact Or.inl ⟨e,he,if_pos hp⟩
    right
    have ho (e) (he : e ∈ outCut tail head S) : N e = 0 :=
      le_antisymm (not_lt.mp fun hp => h ⟨e,he,hp⟩) (hc.rows e).1
    have eq := crossing_identity tail head N S
    simp only [hc.bal,B,Finset.sum_add_distrib,sum_endpointBalance] at eq
    rw [Finset.sum_eq_zero ho] at eq
    have hz : ∑ i ∈ outCut tail head S, (U i).getD 0 = 0 := by
      exact Finset.sum_eq_zero fun i hi => by simp [U,ho i hi]
    rw [hz,sum_endpointBalance]
    have le : 2 * ∑ i ∈ inCut tail head S, L i ≤ ∑ i ∈ inCut tail head S, N i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := (hc.rows i).1
      unfold L
      split <;> omega
    have hp : 0 ≤ ∑ i ∈ inCut tail head S, N i :=
      Finset.sum_nonneg fun i _ => (hc.rows i).1
    by_cases hh : f ∈ S
    · rw [if_pos hh] at eq ⊢
      split_ifs at eq ⊢ <;> omega
    rw [if_neg hh] at eq ⊢
    have hs : s ∉ S := by
      intro hs'
      rw [if_pos hs'] at eq
      split at eq <;> omega
    rw [if_neg hs] at eq ⊢
    have he : ∑ i ∈ inCut tail head S, L i = 0 := by
      refine Finset.sum_eq_zero fun i hi => if_neg ?_
      rintro ⟨h2,hx⟩
      have hi' := Finset.single_le_sum (f := N) (fun i _ => (hc.rows i).1) hi
      by_cases hu : u ∈ S
      · rw [if_pos hu] at eq
        exact hn ⟨S,i,hs,hu,hh,ho,hi,by omega,hx⟩
      rw [if_neg hu] at eq
      omega
    rw [he]
  obtain ⟨y,hy,hb⟩ := extendedBoundedTransshipment_of_cut tail head vl
    (by rw [sum_endpointBalance]; simp) cut
  obtain ⟨R,hR⟩ := exists_directedPath_eq_integerUnitFlow tail head hf hg y
    (fun e => (vl e).1.trans (hy e).1) hb
  refine ⟨R,fun e => ?_,fun e h2 hx => ?_⟩
  · by_cases he : 0 < N e
    · exact (R.flow_le_one e).trans he
    rw [← hR]
    exact ((hy e).2 0 (if_neg he)).trans (hc.rows e).1
  have h := (hy e).1
  rw [hR] at h
  exact (R.flow_le_one e).antisymm (by simpa [L,h2,hx] using h)

omit [Fintype V] in
theorem Count.support (hc : Count x D a u q N) (h : Input tail head s u f x D b a)
    (hq : Supported x q) (e : A) (hn : 1 ≤ N e) : 0 < x e := by
  by_contra hn'
  have h0 := (q.flow_eq_zero_or_one e).resolve_right fun h1 => hn' (hq e h1)
  have hl := (hc.rows e).2.1
  rw [h0,Int.cast_zero,mul_zero,add_zero] at hl
  have hh : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast hn
  exact hn' (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr hh) h.pos.le) hl)

theorem Count.exact (hc : Count x D a u q N) (h : Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Supported x q) (ht : Protects x D b a q) :
    Realizes tail head s u f x D b N ↔ ¬Trap tail head s u f x D N := by
  refine ⟨Realizes.no_trap,fun hn => ?_⟩
  obtain ⟨R,hr,hb⟩ := hc.light hg hf hn
  have hs : ∀ e ∈ R.arcs, 0 < N e := by
    intro e he
    have := hr e
    rw [(R.flow_eq_one_iff_mem e).mpr he] at this
    omega
  obtain ⟨P,Q,he⟩ := Q2.JointFractional.two_paths tail head hg hu hu
    (subtractPath_nonneg tail head (fun e => (hc.rows e).1) R hs) (by
      intro v
      rw [div_subtractPath,hc.bal,B]
      ring)
  have eq (e) : N e = P.flow e + Q.flow e + R.flow e := by
    rw [he,subtractPath]
    omega
  have hP : Supported x P := by
    intro e h1
    apply hc.support h hq
    rw [eq,h1]
    have := Q.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hQ : Supported x Q := by
    intro e h1
    apply hc.support h hq
    rw [eq,h1]
    have := P.flow_nonneg e
    have := R.flow_nonneg e
    omega
  have hR : Supported x R := by
    intro e h1
    exact hc.support h hq e (h1.ge.trans (hr e))
  refine ⟨P,Q,R,hP,hQ,hR,fun e => ⟨eq e,?_⟩⟩
  obtain ⟨_,hl,hi⟩ := hc.rows e
  have ey : D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) =
      D*(N e : ℝ) - (D-b)*(R.flow e : ℝ) := by
    rw [eq]
    push_cast
    ring
  rw [ey,abs_le]
  have hlo : 0 ≤ a*(q.flow e : ℝ) :=
    mul_nonneg h.an (by exact_mod_cast q.flow_nonneg e)
  have hhi : a*(q.flow e : ℝ) ≤ a :=
    mul_le_of_le_one_right h.an (by exact_mod_cast q.flow_le_one e)
  rcases R.flow_eq_zero_or_one e with h0|h1
  · rw [h0,Int.cast_zero,mul_zero,sub_zero]
    refine ⟨by linarith,?_⟩
    have hle : N e ≤ 2 := by
      have := eq e
      have := P.flow_le_one e
      have := Q.flow_le_one e
      omega
    by_cases h2 : 2 ≤ N e
    · have hx : D ≤ x e := le_of_not_gt fun hx => (by omega : R.flow e ≠ 1) (hb e h2 hx)
      rw [show N e = 2 by omega,Int.cast_ofNat]
      linarith
    have h1n : (N e : ℝ) ≤ 1 := by exact_mod_cast (show N e ≤ 1 by omega)
    linarith [mul_le_mul_of_nonneg_left h1n h.pos.le,h.nn e]
  rw [h1,Int.cast_one,mul_one]
  refine ⟨?_,by linarith [h.au]⟩
  by_cases hx : D+b < x e
  · have hh := ht R hR e h1 hx
    have h2 : 2 ≤ N e := by
      by_contra hno
      have h1n : (N e : ℝ) ≤ 1 := by exact_mod_cast (show N e ≤ 1 by omega)
      linarith [mul_le_mul_of_nonneg_right h1n h.pos.le]
    have h2n : (2:ℝ) ≤ (N e : ℝ) := by exact_mod_cast h2
    have hrp : RedPrefix.Input tail head s u f x D b := by
      refine ⟨h.nn,h.bp,by linarith [h.au,h.an],fun S => ?_⟩
      obtain ⟨m,hm,hu,hf,_,he⟩ := h.cut S
      exact ⟨m,hm,hu,hf,he⟩
    linarith [hrp.base.bound hg e,mul_le_mul_of_nonneg_left h2n h.pos.le]
  have hle : 1 ≤ N e := h1.ge.trans (hr e)
  have h1n : (1:ℝ) ≤ (N e : ℝ) := by exact_mod_cast hle
  linarith [mul_le_mul_of_nonneg_left h1n h.pos.le]

/-- Forget the prescribed counts. -/
theorem route (h : Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Supported x q) (ht : Protects x D b a q)
    (hc : Count x D a u q N) (hn : ¬Trap tail head s u f x D N) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D := by
  obtain ⟨P,Q,R,hP,hQ,hR,hw⟩ := (hc.exact h hg hu hf hq ht).mpr hn
  exact ⟨P,Q,R,hP,hQ,hR,fun e => (hw e).2⟩

/-- A trap must allow a supported light path avoiding the entering arc.
The same cut contains the head but no supported vertex of this path
as witnessed by zero loads on all its entering arcs. -/
theorem Count.bypass (hc : Count x D a u q N) (h : Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Supported x q) (hn : Trap tail head s u f x D N) :
    ∃ (S : Finset V) (e : A) (R : DirectedPath tail head s f),
      s ∉ S ∧ u ∈ S ∧ f ∉ S ∧ e ∈ inCut tail head S ∧
      q.flow e = 1 ∧ D-a < x e ∧ x e < D ∧
      (∀ i ∈ outCut tail head S, x i + a*(q.flow i : ℝ) < D) ∧
      (∀ i ∈ inCut tail head S, i ≠ e → x i + a*(q.flow i : ℝ) < D) ∧
      Supported x R ∧ ∀ i ∈ inCut tail head S, R.flow i = 0 := by
  obtain ⟨S,e,hs,hu',hf',ho,he,hn,hx⟩ := hn
  obtain ⟨P,Q,R,hw⟩ := split_count hg hu hf (fun i => (hc.rows i).1) hc.bal
  have hr (i) : R.flow i ≤ N i := by
    have := (hw i).1
    have := P.flow_nonneg i
    have := Q.flow_nonneg i
    omega
  have hl := (hc.rows e).2.1
  rw [hn,Int.cast_ofNat] at hl
  have hq1 := (q.flow_eq_zero_or_one e).resolve_left fun h0 => by
    rw [h0,Int.cast_zero] at hl
    linarith
  rw [hq1,Int.cast_one] at hl
  have small (i : A) (hz : N i = 0) : x i + a*(q.flow i : ℝ) < D := by
    simpa [hz] using (hc.rows i).2.2
  refine ⟨S,e,R,hs,hu',hf',he,hq1,by linarith,hx,fun i hi => small i (ho i hi),?_,
    fun i h1 => hc.support h hq i (h1.ge.trans (hr i)),?_⟩
  · intro i hi hne
    apply small
    have eq := crossing_identity tail head N S
    simp only [hc.bal,B,Finset.sum_add_distrib,sum_endpointBalance,if_neg hs,if_pos hu',
      if_neg hf'] at eq
    rw [Finset.sum_eq_zero ho,← Finset.add_sum_erase _ _ he] at eq
    have := Finset.single_le_sum (f := N) (fun i _ => (hc.rows i).1)
      (Finset.mem_erase.mpr ⟨hne,hi⟩)
    have := (hc.rows i).1
    omega
  intro i hi
  have eq := crossing_identity tail head R.flow S
  simp_rw [R.div_flow] at eq
  have hz : ∑ j ∈ outCut tail head S, R.flow j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    exact (le_trans (hr j) (ho j hj).le).antisymm (R.flow_nonneg j)
  rw [sum_endpointBalance,hz,if_neg hs,if_neg hf'] at eq
  have := Finset.single_le_sum (f := R.flow) (fun i _ => R.flow_nonneg i) hi
  have := R.flow_nonneg i
  omega

/-- A usable augmentation when every arc it lifts strictly past D
from below D lies on every supported path to f. -/
theorem Input.safe (h : Input tail head s u f x D b a)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Supported x q) (ht : Protects x D b a q)
    (hs : ∀ e, q.flow e = 1 → D-a < x e → x e < D →
      ∀ R : DirectedPath tail head s f, Supported x R → R.flow e = 1) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D := by
  obtain ⟨N,hc⟩ := h.round q
  refine route h hg hu hf hq ht hc ?_
  intro hn
  obtain ⟨_,e,R,_,_,_,he,h1,hlo,hhi,_,_,hR,h0⟩ := hc.bypass h hg hu hf hq hn
  have := hs e h1 hlo hhi R hR
  have := h0 e he
  omega

/-- The full augmentation applies without any bound on the omitted
mass besides the positive residual at f. -/
theorem threaded (h : RedPrefix.Input tail head s u f x D b)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Covers x (D+b) q)
    (hs : ∀ e, q.flow e = 1 → b < x e → x e < D →
      ∀ R : DirectedPath tail head s f, Supported x R → R.flow e = 1) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D := by
  refine (full h).safe hg hu hf hq.1 ?_ (fun e h1 hl => hs e h1 (by linarith))
  intro p hp e h1 hx
  rw [hq.2 p hp e h1 hx.le,Int.cast_one]
  linarith

/-- No augmentation is needed when the ignored mass is less than b and
the light destination has no eligible arc strictly between D+b and 2D. -/
theorem plain (h : Input tail head s u f x D b 0)
    (hg : IsRankedDAG tail head) (hu : u ≠ s) (hf : f ≠ s)
    (hp : ∀ p : DirectedPath tail head s f, Supported x p →
      ∀ e, p.flow e = 1 → D+b < x e → 2*D ≤ x e) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      Supported x P ∧ Supported x Q ∧ Supported x R ∧
      ∀ e, |D*(P.flow e : ℝ) + D*(Q.flow e : ℝ) + b*(R.flow e : ℝ) - x e| ≤ D := by
  obtain ⟨q,hq⟩ := h.thread hg hf
  refine h.safe hg hu hf hq.1 ?_ (fun e _ hl hh => False.elim (by linarith))
  intro p hs e h1 hx
  simpa using hp p hs e h1 hx

end Msverify.K3.BluePrefix
