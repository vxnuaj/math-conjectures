/- A 14-destination obstruction to the two-sided cost-free question. -/
import Msverify.Counterexample.ShareGraph
import Msverify.Counterexample.Threshold

namespace Msverify.Share
open Node Kind C1

abbrev Routes := Routing tail head source sink
variable (p : Routes)

noncomputable def load := routingLoad tail head demand p
def count := intRoutingLoad tail head (fun _ => 1) p

theorem law (v : Node) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem count_law (v : Node) : incidence (fun e => (count p e : ℝ)) v =
    multiflowBalance source sink (fun _ => 1) v := by
  rw [← divergence,← div_routingLoad tail head _ p]
  simpa only [Int.cast_one,count] using congrArg (fun y => div tail head y v)
    (funext (cast_intRoutingLoad tail head (fun _ => 1) p))

theorem total : ∑ i, count p (edge i visit) = 3 := by
  have hl (j) : (count p (last j) : ℝ) = 1 := by
    have he := count_law p (sink (center j))
    simpa [multiflowBalance,realEndpointBalance,incidence,center] using he
  have he := count_law p hub
  have hz : multiflowBalance source sink (fun _ => (1 : ℝ)) hub = 0 := by
    simp [multiflowBalance,realEndpointBalance]
  rw [hz] at he
  simp only [incidence,hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  exact_mod_cast (sub_eq_zero.mp he).symm

theorem range (e : Arc) :
    0 ≤ count p e ∧ 134 * (count p e : ℝ) ≤ load p e ∧ load p e ≤ 200 * (count p e : ℝ) := by
  refine ⟨Finset.sum_nonneg (s := Finset.univ) fun j _ => mul_nonneg zero_le_one ((p j).flow_nonneg e),?_⟩
  simp only [count,intRoutingLoad,one_mul,Int.cast_sum,Finset.mul_sum,load,routingLoad]
  exact ⟨Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (demand_bounds j).1
    (by exact_mod_cast (p j).flow_nonneg e),Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (demand_bounds j).2 (by exact_mod_cast (p j).flow_nonneg e)⟩

theorem nonneg (e) : 0 ≤ load p e := by
  obtain ⟨hc,hl,_⟩ := range p e
  exact le_trans (by positivity) hl

theorem quantum (e) : load p e = 0 ∨ 134 ≤ load p e := by
  obtain ⟨hc,hl,hu⟩ := range p e
  by_cases h : count p e = 0
  · left
    rw [h,Int.cast_zero] at hl hu
    linarith
  have h1 : (1 : ℝ) ≤ count p e := by exact_mod_cast (show 1 ≤ count p e by omega)
  right
  linarith

theorem quantum_two (e) (h : 200 < load p e) : 268 ≤ load p e := by
  obtain ⟨_,hl,hu⟩ := range p e
  have h1 : 1 < (count p e : ℝ) := by linarith
  have h2 : 1 < count p e := by exact_mod_cast h1
  have h3 : (2 : ℝ) ≤ count p e := by exact_mod_cast (show 2 ≤ count p e by omega)
  linarith

theorem sink_load (j) : incidence (load p) (sink j) = -demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

theorem pair {e f : Arc} (h : load p e + load p f = 200) :
    (load p e = 200 ∧ load p f = 0) ∨ (load p e = 0 ∧ load p f = 200) := by
  rcases quantum p e with he|he <;> rcases quantum p f with hf|hf <;> grind

theorem middle (i : Fin 4) :
    let a := load p (edge i xt)
    let b := load p (edge i yt)
    let m := M (label i)
    (a = 0 ∧ b = 0) ∨ (a = m ∧ b = 0) ∨ (a = 0 ∧ b = m) := by
  let f (k : Fin 4) := if label k = label i then load p (edge k xt) + load p (edge k yt) else 0
  have hs : ∑ k, f k = M (label i) := neg_injective (sink_load p (mid (label i)))
  have hu : load p (edge i xt) + load p (edge i yt) ≤ M (label i) := by
    rw [← hs]
    have hl (k) (_ : k ∈ Finset.univ) : 0 ≤ f k := by
      unfold f
      split
      · exact add_nonneg (nonneg p _) (nonneg p _)
      · exact le_rfl
    simpa [f] using Finset.single_le_sum hl (Finset.mem_univ i)
  have hv : M (label i) ≤ 160 := by unfold M; split <;> norm_num
  by_cases hz : load p (edge i xt) + load p (edge i yt) = M (label i)
  · rcases quantum p (edge i xt) with he|he <;> rcases quantum p (edge i yt) with hf|hf <;> grind
  have hzero : ∑ k ∈ Finset.univ.erase i, f k = 0 ∨ 134 ≤ ∑ k ∈ Finset.univ.erase i, f k := by
    by_cases h : ∀ k ∈ Finset.univ.erase i, f k = 0
    · exact Or.inl (Finset.sum_eq_zero h)
    right
    push Not at h
    obtain ⟨k,hk,hp⟩ := h
    have hl (k) (_ : k ∈ Finset.univ.erase i) : 0 ≤ f k := by
      unfold f
      split
      · exact add_nonneg (nonneg p _) (nonneg p _)
      · exact le_rfl
    refine le_trans ?_ (Finset.single_le_sum hl hk)
    unfold f at hp ⊢
    split_ifs at hp ⊢
    · rcases quantum p (edge k xt) with he|he <;> rcases quantum p (edge k yt) with hf|hf <;> grind
    contradiction
  have he := Finset.sum_erase_add (s := Finset.univ) f (Finset.mem_univ i)
  rw [hs,show f i = _ from if_pos rfl] at he
  rcases quantum p (edge i xt) with h1|h1 <;> rcases quantum p (edge i yt) with h2|h2 <;> grind


def Below : Prop := ∀ e, |load p e - x e| < 201

theorem rows (h : Below p) (i : Fin 4) :
    0 < load p (edge i left) ∧ 0 < load p (edge i trunk) ∧
    M (label i) < load p (edge i link) ∧ 200 < load p (edge i start) ∧
    load p (edge i stem) < 400 ∧ load p (edge i feed) < 200 + M (label i) := by
  have ha := (abs_lt.mp (h (edge i left))).1
  have hb := (abs_lt.mp (h (edge i trunk))).1
  have hc := (abs_lt.mp (h (edge i link))).1
  have hd := (abs_lt.mp (h (edge i start))).1
  have he := (abs_lt.mp (h (edge i stem))).2
  have hf := (abs_lt.mp (h (edge i feed))).2
  simp only [x,edge,M,split] at ha hb hc hd he hf ⊢
  split_ifs at * <;> grind

/-- Two incoming loads are controlled by the whole path
weights. If the outgoing sum is at most 360 and one input is above 200,
the other vanishes. -/
theorem alone {e f : Arc} (h : load p e + load p f ≤ 360) (h' : 200 < load p f) :
    load p e = 0 := by
  exact (quantum p e).resolve_right (fun he => by linarith [quantum_two p f h'])

theorem required (h : Below p) (i : Fin 4) : 1 ≤ count p (edge i visit) := by
  by_contra! bad
  have hz : load p (edge i visit) = 0 := by
    obtain ⟨hn,hl,hu⟩ := range p (edge i visit)
    have he : count p (edge i visit) = 0 := by omega
    rw [he,Int.cast_zero] at hl hu
    linarith
  obtain ⟨hX,hY,hR,hZ,hS,hF⟩ := rows p h i
  have hx := law p (X i)
  have hy := law p (Y i)
  have hj := law p (J i)
  have hr := law p (R i)
  have hs := law p (S i)
  have hu := law p (Z i)
  simp [incidence,multiflowBalance,realEndpointBalance] at hx hy hj hr hs hu
  have ha := pair p (e := edge i xa) (f := edge i sa)
    (neg_injective (sink_load p (outer i false)))
  have hb := pair p (e := edge i yb) (f := edge i zb)
    (neg_injective (sink_load p (outer i true)))
  have hm := middle p i
  have hp : M (label i) ≤ 160 := by unfold M; split <;> norm_num
  have hn := nonneg p (edge i bypass)
  have hq := quantum p (edge i feed)
  have hv := quantum p (edge i bypass)
  have hl : 200 < load p (edge i feed) → load p (edge i bypass) = 0 :=
    alone p (by grind)
  rcases hb with hb|hb
  · rcases ha with ha|ha
    · have hg : 200 < load p (edge i feed) := by linarith
      have := hl hg
      grind
    · grind
  · grind

theorem bound : ∃ e, 201 ≤ |load p e - x e| := by
  by_contra! h
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => required p h i)
  rw [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  omega


theorem card_index : Fintype.card Index = 14 := by
  simp [Index]

noncomputable def labels : Fin 14 ≃ Index :=
  (Fintype.equivFinOfCardEq card_index).symm

theorem distinct : Function.Injective (sink ∘ labels) :=
  fun _ _ h => labels.injective (Node.sink.inj h)

theorem off (j : Fin 14) : (sink ∘ labels) j ≠ source := by simp

theorem equation : EquationOne tail head source (sink ∘ labels) (demand ∘ labels) x := by
  rw [equationOne_iff distinct off]
  refine ⟨balanced.1,fun v => ?_⟩
  rw [balanced.2 v]
  exact (Equiv.sum_comp labels
    (fun i => realEndpointBalance source (sink i) (demand i) v)).symm

theorem maximum : largest (demand ∘ labels) = 200 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun i _ => (demand_bounds _).2)
  · have h := Finset.le_sup' (demand ∘ labels) (Finset.mem_univ (labels.symm (outer 0 true)))
    rw [Function.comp_apply,Equiv.apply_symm_apply] at h
    exact h

theorem discrepancy (r : Routing tail head source (sink ∘ labels)) :
    ∃ e, 201 ≤ |routingLoad tail head (demand ∘ labels) r e - x e| := by
  let P := fun j : Index => DirectedPath tail head source (sink j)
  let q : Routes := Equiv.piCongrLeft P labels r
  have eq (i) : q (labels i) = r i := Equiv.piCongrLeft_apply_apply P labels r i
  obtain ⟨e,h⟩ := bound q
  have he : load q e = routingLoad tail head (demand ∘ labels) r e := by
    unfold load routingLoad
    rw [← Equiv.sum_comp labels (fun j => demand j * ((q j).flow e : ℝ))]
    exact Finset.sum_congr rfl fun i _ => by rw [eq]; rfl
  exact ⟨e,he ▸ h⟩

theorem failure : Fails tail head source (sink ∘ labels) (demand ∘ labels) x := by
  intro r
  obtain ⟨e,he⟩ := discrepancy r
  refine ⟨e,?_⟩
  rw [maximum]
  by_contra! hh
  exact (not_le.mpr (lt_of_lt_of_le (by norm_num : (200:ℝ) < 201) he))
    (abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩)

theorem fourteen : CounterexampleAt 14 :=
  ⟨Node,Arc,inferInstance,inferInstance,inferInstance,inferInstance,
    tail,head,source,sink ∘ labels,demand ∘ labels,x,
    (ranked_iff_acyclic _ _).mp dag,distinct,off,
    fun i => lt_of_lt_of_le (by norm_num) (demand_bounds (labels i)).1,equation,failure⟩

theorem bounds : 3 ≤ firstFailure ∧ firstFailure ≤ 14 :=
  ⟨C1.bounds.1,(failure_iff_ge 14).mp fourteen⟩

theorem excludes {n : ℕ} [NeZero n] (hn : 14 ≤ n) : ¬ At n :=
  (counterexampleAt_iff n).mp (fourteen.mono hn)

end Msverify.Share
