/- A common pool of positive outlets for every failed tied instance. -/
import Msverify.K3.Independent.SuffixSlots

namespace Msverify.K3.Independent.Suffix.Slots

open Finset Frontier Omit Q2.JointFractional Region Depth

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head}
  {X : K3FractionalFlow tail head I} {C S : Finset V} {H g a : A}
  {P : DirectedPath tail head I.source (I.terminal 2)}

theorem before (h : Split X C H) (hg : g ∈ outCut tail head C) (hx : 0 < X.aggregate g) :
    ∃ p : DirectedPath tail head I.source (head g),
      (∀ a, p.flow a = 1 → tail a ∈ C ∧ 0 < X.aggregate a) ∧
      (∀ a ∈ outCut tail head C, p.flow a = if a = g then 1 else 0) := by
  let y (a : A) := if tail a ∈ C ∧ (head a ∈ C ∨ a = g) then X.aggregate a else 0
  have hy (a) : 0 ≤ y a := by unfold y; split; exact (X.isFractional tail head).1 a; exact le_rfl
  obtain ⟨_,hgt,hgh⟩ := mem_filter.mp hg
  have ht : To tail head y I.source (head g) := by
    intro S hs hsrc
    by_contra hn
    have htail : tail g ∉ S := fun h1 => hs g
      (mem_filter.mpr ⟨mem_univ _,h1,hn⟩) (by simp [y,hgt,hx])
    let T := C \ S
    have he : g ∈ outCut tail head T := by simp [outCut,T,hgt,htail,hgh]
    have hsub : 0 < ∑ a ∈ outCut tail head T, X.aggregate a :=
      hx.trans_le (single_le_sum (fun a _ => (X.isFractional tail head).1 a) he)
    have hi : ∑ a ∈ inCut tail head T, X.aggregate a = 0 := by
      refine sum_eq_zero fun a ha => le_antisymm (not_lt.mp (fun hh => ?_))
        ((X.isFractional tail head).1 a)
      obtain ⟨_,ht,hm⟩ := mem_filter.mp ha
      obtain ⟨hc,hn'⟩ := mem_sdiff.mp hm
      have hp := h.init a hc
      have hs' : tail a ∈ S := by
        by_contra ht'
        exact ht (mem_sdiff.mpr ⟨hp,ht'⟩)
      exact hs a (mem_filter.mpr ⟨mem_univ _,hs',hn'⟩) (by simp [y,hc,hp,hh])
    have hz : I.source ∉ T := by simp [T,hsrc]
    have hd (i) : I.terminal i ∉ T := by simp [T,h.dest i]
    have hb := X.aggregate_cut_identity T
    rw [hi,if_neg hz,if_neg (hd 0),if_neg (hd 1),if_neg (hd 2)] at hb
    linarith
  obtain ⟨p,hp⟩ := ht.path I.dag hy (h.ne hg)
  have hu (a) (ha : p.flow a = 1) :
      (tail a ∈ C ∧ (head a ∈ C ∨ a = g)) ∧ 0 < X.aggregate a := by
    have h0 := hp a ha
    unfold y at h0
    split at h0 <;> first | exact ⟨‹_›,h0⟩ | linarith
  refine ⟨p,fun a ha => ⟨(hu a ha).1.1,(hu a ha).2⟩,fun a ha => ?_⟩
  have hit (e) (he : e ∈ outCut tail head C) (hp : p.flow e = 1) : e = g :=
    (hu e hp).1.2.resolve_left (mem_filter.mp he).2.2
  split
  · subst a
    obtain ⟨e,he,h1⟩ := path_exit h.init h.src hgh p
    rwa [hit e he h1] at h1
  exact (p.flow_eq_zero_or_one a).resolve_right (fun h1 => ‹a ≠ g› (hit a ha h1))

theorem slot_bound (h : Split X C H) (hc : Clear X C)
    (q : Routing tail head I.source I.terminal) (hs : Supported X.aggregate (q 2))
    (a : A) (ha : tail a ∉ C)
    (hn : L X C a ≤ pathLoad q a ∧ pathLoad q a ≤ U X C a) :
    |routingLoad tail head I.demand q a - X.aggregate a| ≤ I.d1 := by
  have he : amount X C a = X.aggregate a := if_neg ha
  have hl : X.aggregate a ≤ ((pathLoad q a : ℝ)+1)*I.d2 := by
    rw [← div_le_iff₀ I.d2_pos]
    have h1 := hn.1
    rw [L,he] at h1
    have hh : ⌈X.aggregate a / I.d2⌉ ≤ pathLoad q a + 1 := by omega
    simpa using Int.ceil_le.mp hh
  have hu : ((pathLoad q a : ℝ)-1)*I.d2 ≤ X.aggregate a := by
    have h1 := hn.2
    rw [U,he] at h1
    split at h1
    · rw [← le_div_iff₀ I.d2_pos]
      have hh : pathLoad q a - 1 ≤ ⌊X.aggregate a / I.d2⌋ := by omega
      simpa using Int.le_floor.mp hh
    have hz : (pathLoad q a : ℝ) ≤ 0 := by exact_mod_cast h1
    linarith [I.d2_pos,mul_nonpos_of_nonpos_of_nonneg hz I.d2_pos.le,(X.isFractional tail head).1 a]
  have hy : routingLoad tail head I.demand q a =
      (pathLoad q a : ℝ)*I.d2 - (I.d2-I.d3)*((q 2).flow a : ℝ) := by
    rw [routingLoad,Fin.sum_univ_three,pathLoad]
    change I.d1 * ((q 0).flow a : ℝ) + I.d2 * ((q 1).flow a : ℝ) +
      I.d3 * ((q 2).flow a : ℝ) = _
    rw [h.tied]
    push_cast
    ring
  rw [hy,h.tied,abs_le]
  rcases (q 2).flow_eq_zero_or_one a with h0|h1
  · rw [h0,Int.cast_zero]
    constructor <;> linarith
  have hge : (1:ℝ) ≤ pathLoad q a := by
    have := (q 0).flow_nonneg a
    have := (q 1).flow_nonneg a
    exact_mod_cast (show (1:ℤ) ≤ pathLoad q a by unfold pathLoad; omega)
  rw [h1,Int.cast_one]
  constructor <;> linarith [hc (q 2) hs a ha h1,I.d3_le_d2,
    mul_le_mul_of_nonneg_right hge I.d2_pos.le]


theorem routes (h : Split X C H) (hc : Clear X C)
    (hg : g ∈ outCut tail head C) (hx : 0 < X.aggregate g)
    (hf : Slot X C H (head g)) :
    ∃ q : Routing tail head I.source I.terminal,
      Late X C q ∧ Cross X C q ∧
      ∀ a ∈ outCut tail head C, pathLoad q a =
        (if a = H then 2 else 0) + (if a = g then 1 else 0) := by
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hX : 0 < X.aggregate H := by linarith [h.high,I.d2_pos,I.d3_pos]
  obtain ⟨p,hp,h1⟩ := before h hH hX
  obtain ⟨r,hr,h2⟩ := before h hg hx
  obtain ⟨N,hN,hd⟩ := hf
  let z (a) := p.flow a + p.flow a + r.flow a + N a
  have hn (a) : 0 ≤ z a := by
    have := p.flow_nonneg a
    have := r.flow_nonneg a
    have := (box X C a).1.trans (hN a).1
    unfold z
    omega
  have hb (v) : div tail head z v = allBalance I.source I.terminal v := by
    have he : div tail head z v = div tail head p.flow v + div tail head p.flow v +
        div tail head r.flow v + div tail head N v := by
      simp only [div,z,sum_add_distrib]
      ring
    rw [he,p.div_flow,r.div_flow,hd]
    unfold base allBalance endpointBalance
    ring
  obtain ⟨q,hq⟩ := three_paths I.dag I.terminal_ne_source hn hb
  have hs (i) : Supported X.aggregate (q i) := by
    intro a ha
    by_contra! hz
    have hp0 := (p.flow_eq_zero_or_one a).resolve_right fun hh => (hp a hh).2.not_ge hz
    have hr0 := (r.flow_eq_zero_or_one a).resolve_right fun hh => (hr a hh).2.not_ge hz
    have h0 : amount X C a = 0 := by
      simp [amount,late,hz.antisymm ((X.isFractional tail head).1 a)]
    have hu := (hN a).2.trans (zero_of X C a h0).le
    have he := congrFun hq a
    simp only [pathLoad,z,hp0,hr0] at he
    have := (q 0).flow_nonneg a
    have := (q 1).flow_nonneg a
    have := (q 2).flow_nonneg a
    fin_cases i <;> simp at ha <;> omega
  refine ⟨q,fun a ha => slot_bound h hc q (hs 2) a ha ?_,
    fun i a _ => hs i a,fun a ha => ?_⟩
  · have hp0 := (p.flow_eq_zero_or_one a).resolve_right fun hh => ha (hp a hh).1
    have hr0 := (r.flow_eq_zero_or_one a).resolve_right fun hh => ha (hr a hh).1
    rw [hq]
    simpa [z,hp0,hr0] using hN a
  have hz : N a = 0 := le_antisymm ((hN a).2.trans
    (zero_of X C a (if_pos (mem_filter.mp ha).2.1)).le) ((box X C a).1.trans (hN a).1)
  rw [hq]
  unfold z
  rw [hz,h1 a ha,h2 a ha]
  split_ifs <;> omega


theorem blocked (h : Split X C H) (hc : Clear X C) (bad : Fails X)
    (hg : g ∈ outCut tail head C) (hx : 0 < X.aggregate g)
    (hf : Slot X C H (head g)) : Obstruction X C H g := by
  obtain ⟨q,hl,hs,hq⟩ := routes h hc hg hx hf
  have hn (p) (hl : Late X C p) (hs : Cross X C p) (hp : (p 2).flow H = 1) :
      ¬ ((p 0).flow H = 1 ∨ (p 1).flow H = 1) :=
    fun hh => bad (h.red p hl hs hp hh)
  have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
  have hh : (q 0).flow H = 1 ∧ (q 1).flow H = 1 ∧ (q 2).flow H = 0 := by
    have he := hq H hH
    rw [pathLoad,if_pos rfl] at he
    have := (q 0).flow_eq_zero_or_one H
    have := (q 1).flow_eq_zero_or_one H
    have := (q 2).flow_eq_zero_or_one H
    have := hn q hl hs
    split at he <;> omega
  have he : (q 2).flow g = 1 := by
    obtain ⟨a,ha,h1⟩ := path_exit h.init h.src (h.dest 2) (q 2)
    have hne : a ≠ H := fun he => by rw [he,hh.2.2] at h1; contradiction
    have h' := hq a ha
    rw [pathLoad,if_neg hne,h1] at h'
    have := (q 0).flow_nonneg a
    have := (q 1).flow_nonneg a
    have heq : a = g := by by_contra hn'; rw [if_neg hn'] at h'; omega
    rwa [← heq]
  have hb : ¬Blue tail head I.source (head H) (head g) (early tail C X.aggregate) I.d2 I.d3 := by
    rintro ⟨p₁,p₂,p₃,h₁,h₂,h₃,hb⟩
    exact bad (h.join q hl hH hH hg hh.1 hh.2.1 he p₁ p₂ p₃ h₁ h₂ h₃ hb)
  refine ⟨h,hg,hx,?_,hb,⟨q,hl,hs,hh.1,hh.2.1,he⟩,hn⟩
  intro heq
  apply hb
  rw [heq]
  exact same_exit (h.input hH (by linarith [h.high,I.d2_pos,I.d3_pos])) I.dag (h.ne hH)

structure Pool (X : K3FractionalFlow tail head I) (C : Finset V) (H : A) (S : Finset V)
    : Prop extends Split X C H, Tight X C H S where
  clear : Clear X C
  inside : head H ∈ S
  outside : I.terminal 2 ∉ S
  small : received X C S < 2*I.d2
  rich : I.d3 < ∑ a ∈ (outCut tail head C).filter (fun a => head a ∉ S), X.aggregate a
  slots : ∀ f, Slot X C H f ↔ f ∉ S
  obstruction : ∀ g ∈ outCut tail head C, 0 < X.aggregate g → head g ∉ S →
    Obstruction X C H g

theorem Pool.exit (h : Pool X C H S) (hp : Supported X.aggregate P) (hh : P.flow H = 1) :
    ∃ a ∈ outCut tail head S, tail a ∉ C ∧ P.flow a = 1 ∧
      I.d3 < X.aggregate a ∧ X.aggregate a < I.d2 ∧
      received X C S ≤ I.d2 + X.aggregate a :=
  h.toTight.exit h.toSplit h.inside h.clear hp hh

theorem of_clear (h : Split X C H) (hc : Clear X C) (bad : Fails X)
    (hp : Supported X.aggregate P) (hh : P.flow H = 1) :
    ∃ S, Pool X C H S := by
  obtain ⟨S,hs⟩ := tight h
  have hu : head H ∈ S := by
    by_contra hn
    have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
    have hx : 0 < X.aggregate H := by linarith [h.high,I.d2_pos,I.d3_pos]
    exact (blocked h hc bad hH hx ((hs.slot h _).mpr hn)).distinct rfl
  obtain ⟨a,_,_,_,_,ha,ht⟩ := hs.exit h hu hc hp hh
  have hl : received X C S < 2*I.d2 := by linarith
  have hf : I.d3 < ∑ a ∈ (outCut tail head C).filter (fun a => head a ∉ S), X.aggregate a := by
    rw [total_free h]
    linarith
  exact ⟨S,h,hs,hc,hu,(hs.budget h hu).1,hl,hf,hs.slot h,
    fun _ hg hx hn => blocked h hc bad hg hx ((hs.slot h _).mpr hn)⟩


/-- Choose the last strictly large arc on the given guide. Using its
head rank as the boundary also controls arbitrary supported continuations. -/
theorem exists_pool (he : I.d1 = I.d2) (hp : Covers X.aggregate (I.d2+I.d3) P)
    (bad : Fails X) :
    ∃ C H S, P.flow H = 1 ∧ Pool X C H S := by
  obtain ⟨ρ,hr⟩ := I.dag
  obtain ⟨i,hi,hx,_⟩ := bad.high he hp
  let G := univ.filter fun a => P.flow a = 1 ∧ I.d2 + I.d3 < X.aggregate a
  have hg : i ∈ G := mem_filter.mpr ⟨mem_univ _,hi,hx⟩
  obtain ⟨H,hH,hmax⟩ := exists_max_image G (fun a => ρ (head a)) ⟨i,hg⟩
  obtain ⟨_,hh,hu⟩ := mem_filter.mp hH
  let C := univ.filter fun v => ρ v < ρ (head H)
  have hl : tail H ∈ C := mem_filter.mpr ⟨mem_univ _,hr H⟩
  have hn : head H ∉ C := by simp [C]
  have init (a) (ha : head a ∈ C) : tail a ∈ C :=
    mem_filter.mpr ⟨mem_univ _,(hr a).trans (mem_filter.mp ha).2⟩
  have ht : I.terminal 2 ∉ C := fun hm =>
    (head_le hr P hh).not_gt (mem_filter.mp hm).2
  have hz : inCut tail head C = ∅ := eq_empty_of_forall_notMem fun a ha =>
    (mem_filter.mp ha).2.1 (init a (mem_filter.mp ha).2.2)
  have ha : H ∈ outCut tail head C := by simp [outCut,hl,hn]
  have hs : X.aggregate H ≤ ∑ a ∈ outCut tail head C, X.aggregate a :=
    single_le_sum (fun a _ => (X.isFractional tail head).1 a) ha
  have hb := X.aggregate_cut_identity C
  rw [hz,sum_empty,he,if_neg ht] at hb
  have hd : I.source ∈ C ∧ I.terminal 0 ∉ C ∧ I.terminal 1 ∉ C := by
    split_ifs at hb <;> first | linarith [I.d2_pos,I.d3_pos] | tauto
  have h : Split X C H := by
    refine ⟨he,init,hd.1,?_,hl,hn,hu⟩
    intro j
    fin_cases j
    · exact hd.2.1
    · exact hd.2.2
    exact ht
  have hc : Clear X C := by
    intro p hs a ha hf
    by_contra! hx'
    have hh' : a ∈ G := mem_filter.mpr ⟨mem_univ _,hp.2 p hs a hf hx'.le,hx'⟩
    exact ha (mem_filter.mpr ⟨mem_univ _,(hr a).trans_le (hmax a hh')⟩)
  obtain ⟨S,hS⟩ := of_clear h hc bad hp.1 hh
  exact ⟨C,H,S,hh,hS⟩

end Msverify.K3.Independent.Suffix.Slots
