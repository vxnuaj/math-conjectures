/- A trapped heavy pair jumps past the tail of a forced final arc. -/
import Msverify.K3.Independent.BluePrefix
import Msverify.K3.Independent.FrontierSplice
import Msverify.K3.Q2.Endpoint

namespace Msverify.K3.Independent.Suffix
open Q2.Endpoint Finset
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s u f : V} {x : A → ℝ} {D b : ℝ} {ρ : V → ℕ}
  {q : DirectedPath tail head s f} {g : A}

namespace Jump

variable {e j k : A} {N : A → ℤ} {S : Finset V}

private theorem start (hr : ∀ i, ρ (tail i) < ρ (head i))
    (p : DirectedPath tail head s u) (he : p.flow e = 1) :
    ρ s < ρ (head e) := by
  let T := univ.filter fun w => ρ w < ρ (head e)
  have hm : e ∈ outCut tail head T := by simp [T,outCut,hr e]
  have hn : inCut tail head T = ∅ := by
    ext i
    simp [T,inCut]
    have := hr i
    omega
  have hh := single_le_sum (f := p.flow) (fun i _ => p.flow_nonneg i) hm
  have ht := crossing_identity tail head p.flow T
  simp_rw [p.div_flow] at ht
  rw [sum_endpointBalance,hn,sum_empty] at ht
  by_contra hs
  rw [if_neg (show s ∉ T by simpa [T] using hs)] at ht
  split at ht <;> omega

private theorem order (hr : ∀ i, ρ (tail i) < ρ (head i))
    (p : DirectedPath tail head s u) (hp : ∀ i, p.flow i = 1 → 0 < N i)
    (he : p.flow e = 1) (hj : p.flow j = 1)
    (hne : e ≠ j) (hlt : ρ (tail e) < ρ (head j)) :
    Before tail head N e j :=
  (comparable_of_supported_path ⟨ρ,hr⟩ p
    (fun i hi => hp i ((p.flow_eq_one_iff_mem i).mpr hi))
    ((p.flow_eq_one_iff_mem e).mp he) ((p.flow_eq_one_iff_mem j).mp hj) hne).resolve_right
    fun h => hlt.not_ge (rank_mono ρ hr h)

private theorem last (hr : ∀ i, ρ (tail i) < ρ (head i))
    (p : DirectedPath tail head s f) (hp : ∀ i, p.flow i = 1 → 0 < N i)
    (hg : p.flow g = 1) (hgf : head g = f)
    (he : p.flow e = 1) (hne : e ≠ g) : Before tail head N e g :=
  order hr p hp he hg hne (hgf.symm ▸ (hr e).trans_le (Frontier.head_le hr p he))

/-- Once a path reaches the trap it cannot leave on a counted arc. -/
private theorem stays (hr : ∀ i, ρ (tail i) < ρ (head i))
    (hcl : Closed tail head N Sᶜ) (heS : head e ∈ S)
    (p : DirectedPath tail head s u) (hp : ∀ i, p.flow i = 1 → 0 < N i)
    (he : p.flow e = 1) (hk : p.flow k = 1) (h : ρ (head e) ≤ ρ (tail k)) :
    head k ∈ S := by
  have hne : e ≠ k := fun hk => (hr e).not_ge (hk.symm ▸ h)
  have hb := order hr p hp he hk hne ((hr e).trans (h.trans_lt (hr k)))
  by_contra hn
  exact (mem_compl.mp (hcl.back hb (hcl k (hp k hk) (mem_compl.mpr hn)))) heS

private theorem jump (hr : ∀ i, ρ (tail i) < ρ (head i))
    (hcl : Closed tail head N Sᶜ) (heS : head e ∈ S)
    (hv : tail g ∈ Sᶜ) (hev : ρ (head e) < ρ (tail g))
    (huv : ρ (tail g) < ρ u) (huniq : ∀ w, ρ w = ρ (tail g) → w = tail g)
    (p : DirectedPath tail head s u) (hp : ∀ i, p.flow i = 1 → 0 < N i)
    (he : p.flow e = 1) :
    ∃ j, p.flow j = 1 ∧ ρ (head e) ≤ ρ (tail j) ∧
      ρ (tail j) < ρ (tail g) ∧ ρ (tail g) < ρ (head j) := by
  let T := univ.filter fun w => ρ w < ρ (tail g)
  have init : ∀ i, head i ∈ T → tail i ∈ T := by
    simp only [T,mem_filter,mem_univ,true_and]
    exact fun i h => (hr i).trans h
  have hs : s ∈ T := mem_filter.mpr ⟨mem_univ _, (start hr p he).trans hev⟩
  have hu : u ∉ T := fun h => huv.not_gt ((mem_filter.mp h).2)
  obtain ⟨j,hj,hpj⟩ := Frontier.path_exit init hs hu p
  simp only [T,outCut,mem_filter,mem_univ,true_and,not_lt] at hj
  have hne : e ≠ j := fun heq => hev.not_ge (heq.symm ▸ hj.2)
  have hle := rank_mono ρ hr
    (order hr p hp he hpj hne (((hr e).trans hev).trans_le hj.2))
  have hjs := stays hr hcl heS p hp he hpj hle
  exact ⟨j,hpj,hle,hj.1,hj.2.lt_of_ne fun h =>
    mem_compl.mp hv ((huniq _ h.symm) ▸ hjs)⟩

private theorem avoid (hr : ∀ i, ρ (tail i) < ρ (head i))
    (hs : ρ s < ρ (tail g))
    (p : DirectedPath tail head s u) (hj : p.flow j = 1)
    (hl : ρ (tail j) < ρ (tail g)) (hu : ρ (tail g) < ρ (head j)) :
    tail g ∉ s :: p.arcs.map head := by
  intro hm
  have hm' := (List.mem_cons.mp hm).resolve_left fun he => hs.ne (congrArg ρ he.symm)
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hm'
  have hi' := (p.flow_eq_one_iff_mem i).mpr hi
  have hne : i ≠ j := fun h => hu.ne (congrArg ρ (he.symm.trans (congrArg head h)))
  have hb := order hr p (N := p.flow) (fun _ h => h.symm ▸ zero_lt_one)
    hi' hj hne ((hr i).trans (he.symm ▸ hu))
  exact hl.not_ge (he ▸ rank_mono ρ hr hb)

/-- The two heavy paths leave the initial segment ending just before
the tail of g at arcs j and l. Each jumps strictly past the tail of g.
The pair takes all sufficiently late large guide arcs together. -/
structure Pair (x : A → ℝ) (D b : ℝ) (ρ : V → ℕ)
    (q : DirectedPath tail head s f) (g : A)
    (P Q : DirectedPath tail head s u) (R : DirectedPath tail head s f)
    (N : A → ℤ) (S : Finset V) (e j l : A) : Prop where
  count : BluePrefix.Count x D (D-b) u q N
  eqn : ∀ i, N i = P.flow i + Q.flow i + R.flow i
  sp : Omit.Supported x P
  sq : Omit.Supported x Q
  sr : Omit.Supported x R
  closed : Closed tail head N Sᶜ
  enters : e ∈ inCut tail head S
  outside : tail g ∈ Sᶜ
  small : x e < D
  guide : q.flow e = 1
  pe : P.flow e = 1
  qe : Q.flow e = 1
  rg : R.flow g = 1
  before : ρ (head e) < ρ (tail g)
  pj : P.flow j = 1
  ql : Q.flow l = 1
  jpos : ρ (head e) ≤ ρ (tail j) ∧ ρ (tail j) < ρ (tail g) ∧ ρ (tail g) < ρ (head j)
  lpos : ρ (head e) ≤ ρ (tail l) ∧ ρ (tail l) < ρ (tail g) ∧ ρ (tail g) < ρ (head l)
  both : ∀ k, D+b ≤ x k → ρ (head e) ≤ ρ (tail k) → q.flow k = 1 →
    P.flow k = 1 ∧ Q.flow k = 1
  either : ∀ k, D+b ≤ x k → ρ (tail g) ≤ ρ (tail k) → P.flow k = 1 ∨ Q.flow k = 1
  pavoid : tail g ∉ s :: P.arcs.map head
  qavoid : tail g ∉ s :: Q.arcs.map head

end Jump

/-- If the supported blue prefix fails, two heavy paths in an augmented
rounding jump past the tail of the forced last arc into f. -/
theorem trap_pair
    (h : BluePrefix.Input tail head s u f x D b (D-b))
    (hr : ∀ i, ρ (tail i) < ρ (head i)) (hu : u ≠ s) (hf : f ≠ s)
    (hq : Omit.Supported x q) (ht : BluePrefix.Protects x D b (D-b) q)
    (hg : q.flow g = 1) (hgf : head g = f) (hsmall : x g < D+b)
    (hforce : ∀ R : DirectedPath tail head s f, Omit.Supported x R → R.flow g = 1)
    (huv : ρ (tail g) < ρ u)
    (huniq : ∀ w, ρ w = ρ (tail g) → w = tail g)
    (hno : ¬Frontier.Blue tail head s u f x D b) :
    ∃ P Q : DirectedPath tail head s u, ∃ R : DirectedPath tail head s f,
      ∃ (N : A → ℤ) (S : Finset V) (e j l : A), Jump.Pair x D b ρ q g P Q R N S e j l := by
  have hdag : IsRankedDAG tail head := ⟨ρ,hr⟩
  obtain ⟨N,hc⟩ := h.round q
  have ht' : BluePrefix.Trap tail head s u f x D N := by
    by_contra hn
    exact hno (BluePrefix.route h hdag hu hf hq ht hc hn)
  obtain ⟨S,e,_,_,hf',ho,he,hn,hx⟩ := ht'
  have heS := (mem_filter.mp he).2.2
  have hl := (hc.rows e).2.1
  rw [hn,Int.cast_ofNat] at hl
  have hqe := (q.flow_eq_zero_or_one e).resolve_left fun h0 => by
    rw [h0,Int.cast_zero] at hl
    linarith
  have hne : e ≠ g := fun heq => hf' (hgf ▸ (heq ▸ heS : head g ∈ S))
  have heq := rank_mono ρ hr (Jump.last hr q (N := q.flow)
    (fun _ hi => hi.symm ▸ zero_lt_one) hg hgf hqe hne)
  obtain ⟨P,Q,R,hw⟩ := RedPrefix.split_count hdag hu hf (fun i => (hc.rows i).1) hc.bal
  have eqn i := (hw i).1
  have pp (i) : P.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := Q.flow_nonneg i
    have := R.flow_nonneg i
    omega
  have pq (i) : Q.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := P.flow_nonneg i
    have := R.flow_nonneg i
    omega
  have pr (i) : R.flow i = 1 → 0 < N i := by
    rw [eqn]
    have := P.flow_nonneg i
    have := Q.flow_nonneg i
    omega
  have sp : Omit.Supported x P := fun i hi => hc.support h hq i (pp i hi)
  have sq : Omit.Supported x Q := fun i hi => hc.support h hq i (pq i hi)
  have sr : Omit.Supported x R := fun i hi => hc.support h hq i (pr i hi)
  have rg := hforce R sr
  have hcl : Closed tail head N Sᶜ := by
    intro i hi hh
    refine mem_compl.mpr fun htl => ?_
    have := ho i (mem_filter.mpr ⟨mem_univ _,htl,mem_compl.mp hh⟩)
    omega
  have hv := hcl g (pr g rg) (mem_compl.mpr (hgf.symm ▸ hf'))
  have hout (k) (hk : R.flow k = 1) : head k ∈ Sᶜ := by
    by_cases hkg : k = g
    · rw [hkg,hgf]
      exact mem_compl.mpr hf'
    exact hcl.back (Jump.last hr R pr rg hgf hk hkg) hv
  have re := (R.flow_eq_zero_or_one e).resolve_right fun h => mem_compl.mp (hout e h) heS
  have pe := (hw e).2 hn.ge
  have qe : Q.flow e = 1 := by
    have := eqn e
    omega
  have hev := heq.lt_of_ne fun h => mem_compl.mp hv ((huniq _ h) ▸ heS)
  obtain ⟨j,pj,hj⟩ := Jump.jump hr hcl heS hv hev huv huniq P pp pe
  obtain ⟨l,ql,hl⟩ := Jump.jump hr hcl heS hv hev huv huniq Q pq qe
  have hs := (Jump.start hr P pe).trans hev
  refine ⟨P,Q,R,N,S,e,j,l,hc,eqn,sp,sq,sr,hcl,he,hv,hx,hqe,pe,qe,rg,hev,pj,ql,hj,hl,
    ?_,?_,Jump.avoid hr hs P pj hj.2.1 hj.2.2,Jump.avoid hr hs Q ql hl.2.1 hl.2.2⟩
  · intro k hk hle hqk
    have hnk : 2 ≤ N k := by
      by_contra! hh
      have hh' : (N k : ℝ) ≤ 1 := by exact_mod_cast (show N k ≤ 1 by omega)
      have hrow := (hc.rows k).2.2
      rw [hqk,Int.cast_one] at hrow
      linarith [mul_le_mul_of_nonneg_right hh' h.pos.le]
    have pk := (hw k).2 hnk
    have hs := Jump.stays hr hcl heS P pp pe pk hle
    have rk := (R.flow_eq_zero_or_one k).resolve_right fun h => mem_compl.mp (hout k h) hs
    have := eqn k
    have := Q.flow_le_one k
    exact ⟨pk,by omega⟩
  intro k hk hle
  have hnk : 0 < N k := by
    by_contra! hh
    have hz := hh.antisymm (hc.rows k).1
    have hrow := (hc.rows k).2.2
    rw [hz,Int.cast_zero] at hrow
    have hqn : (0:ℝ) ≤ (q.flow k : ℝ) := by exact_mod_cast q.flow_nonneg k
    linarith [h.bp,mul_nonneg h.an hqn]
  have hne : k ≠ g := fun hkg => hsmall.not_ge (hkg ▸ hk)
  have rk := (R.flow_eq_zero_or_one k).resolve_right fun h =>
    (hle.trans_lt (hr k)).not_ge (rank_mono ρ hr (Jump.last hr R pr rg hgf h hne))
  have := eqn k
  have := P.flow_le_one k
  have := Q.flow_le_one k
  omega

end Msverify.K3.Independent.Suffix
