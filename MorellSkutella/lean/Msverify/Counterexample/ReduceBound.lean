/- Every routing with discrepancy strictly below 138 would need three
   visitors. Only two paths end beyond the common hub. -/
import Msverify.Counterexample.ReduceGraph

namespace Msverify.Reduce

open Node BLRT.Kind Fork Letter

abbrev Routes := Routing tail head source sink
variable (p : Routes)

noncomputable def load := routingLoad tail head demand p
def count := intRoutingLoad tail head (fun _ => 1) p

theorem total :
    (∑ i, (count p (side i true visit) + count p (side i false visit))) +
    (count p (exit true) + count p (exit false)) = 2 := by
  have h (v : Node) : incidence (fun a => (count p a : ℝ)) v =
      multiflowBalance source sink (fun _ => (1 : ℝ)) v := by
    rw [← divergence,← div_routingLoad tail head _ p]
    simpa only [Int.cast_one,count] using congrArg (fun y => div tail head y v)
      (funext (cast_intRoutingLoad tail head (fun _ => 1) p))
  have hl (j : Bool) : (count p (last j) : ℝ) = 1 := by
    have he := h (sink (center j))
    simpa [multiflowBalance,realEndpointBalance,incidence,center] using he
  have he := h hub
  simp [multiflowBalance,realEndpointBalance,incidence,hl] at he
  norm_num at he
  simp only [Fintype.sum_bool]
  exact_mod_cast (sub_eq_zero.mp he).symm

theorem count_nonneg (a : Arc) : 0 ≤ count p a := by
  unfold count intRoutingLoad
  exact Finset.sum_nonneg (fun j _ => mul_nonneg zero_le_one ((p j).flow_nonneg a))

theorem missed (f : Bool → Arc) (h : count p (f true) + count p (f false) < 1)
    (b : Bool) : load p (f b) = 0 := by
  have hc : count p (f b) = 0 := by
    have ht := count_nonneg p (f true)
    have hf := count_nonneg p (f false)
    cases b <;> omega
  have hz (i : Index) : (p i).flow (f b) = 0 := by
    have hs := Finset.single_le_sum (f := fun j => (1 : ℤ) * (p j).flow (f b))
      (fun j _ => mul_nonneg zero_le_one ((p j).flow_nonneg (f b))) (Finset.mem_univ i)
    change 1 * (p i).flow (f b) ≤ count p (f b) at hs
    rw [one_mul,hc] at hs
    exact le_antisymm hs ((p i).flow_nonneg _)
  simp [load,routingLoad,hz]

theorem quantum (a : Arc) : load p a = 0 ∨ 83 ≤ load p a := by
  by_cases h : ∃ i, (p i).flow a = 1
  · right
    obtain ⟨i,hi⟩ := h
    have hs := Finset.single_le_sum (f := fun j => demand j * ((p j).flow a : ℝ))
      (fun j _ => mul_nonneg (by linarith [(demand_bounds j).1])
        (show (0:ℝ) ≤ (p j).flow a by exact_mod_cast (p j).flow_nonneg a)) (Finset.mem_univ i)
    rw [hi,Int.cast_one,mul_one] at hs
    exact (demand_bounds i).1.trans hs
  left
  unfold load routingLoad
  apply Finset.sum_eq_zero
  intro i _
  rw [((p i).flow_eq_zero_or_one a).resolve_right (fun hi => h ⟨i,hi⟩)]
  simp

theorem law (v : Node) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem sink_load (j : Index) : incidence (load p) (sink j) = -demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

theorem choice {a b : Arc} (j : Index) (hs : load p a + load p b = demand j) :
    (load p a = demand j ∧ load p b = 0) ∨ (load p a = 0 ∧ load p b = demand j) := by
  rcases quantum p a with ha|ha
  · exact Or.inr ⟨ha,by simpa [ha] using hs⟩
  rcases quantum p b with hb|hb
  · exact Or.inl ⟨by simpa [hb] using hs,hb⟩
  linarith [(demand_bounds j).2]

def Below : Prop := ∀ a, |load p a - x a| < 138

theorem outer_sum (i b : Bool) :
    load p (side i b short) + load p (side i (!b) long) = 137 :=
  neg_injective (sink_load p (outer i b))

theorem long_choice (i b : Bool) :
    load p (side i b long) = 0 ∨ load p (side i b long) = 137 := by
  have hs := outer_sum p i (!b)
  rw [Bool.not_not] at hs
  exact (choice p (outer i (!b)) hs).imp And.right And.right

theorem middle_choice (i : Bool) :
    ∃ b : Bool, load p (side i b middle) = 92 ∧ load p (side i (!b) middle) = 0 := by
  have hs : load p (side i true middle) + load p (side i false middle) = demand (mid i) :=
    neg_injective (sink_load p (mid i))
  rcases choice p (mid i) hs with h|h
  · exact ⟨true,h⟩
  · exact ⟨false,h.2,h.1⟩

theorem inner (i b : Bool) :
    load p (side i b start) = load p (side i b short) + load p (side i b stem) ∧
    load p (side i b stem) = load p (side i b cross) + load p (side i b visit) ∧
    load p (side i b cross) = load p (side i b long) + load p (side i b middle) := by
  have ht := law p (top i b)
  have hb := law p (bottom i b)
  have hq := law p (branch i b)
  simp [incidence,multiflowBalance,realEndpointBalance] at ht hb hq
  exact ⟨(sub_eq_zero.mp ht).symm,(sub_eq_zero.mp hb).symm,(sub_eq_zero.mp hq).symm⟩

theorem small_visit (h : Below p) (i : Bool) :
    1 ≤ count p (side i true visit) + count p (side i false visit) := by
  by_contra! he
  have hv (b : Bool) : load p (side i b visit) = 0 :=
    missed p (fun j => side i j visit) he b
  obtain ⟨b,hm,hz⟩ := middle_choice p i
  obtain ⟨ha,hv₁,hc₁⟩ := inner p i b
  have hl : load p (side i b long) = 0 := by
    rcases long_choice p i b with h0|h1
    · exact h0
    have hw := (abs_lt.mp (h (side i b cross))).2
    change load p _ - 91 < 138 at hw
    linarith
  obtain ⟨_,hv₂,hc₂⟩ := inner p i (!b)
  have hlong : load p (side i (!b) long) = 137 := by
    rcases long_choice p i (!b) with h0|h1
    · have hw := (abs_lt.mp (h (side i (!b) stem))).1
      change -138 < load p _ - 138 at hw
      linarith [hv (!b)]
    exact h1
  have hshort := outer_sum p i b
  have ht := (abs_lt.mp (h (side i b start))).1
  change -138 < load p _ - 230 at ht
  linarith [hv b]

theorem first_choice (j : Letter) :
    load p (leaf j true) = demand (big j) ∨ load p (leaf j true) = 0 := by
  have hs : load p (leaf j true) + load p (leaf j false) = demand (big j) :=
    neg_injective (sink_load p (big j))
  exact (choice p (big j) hs).imp And.left And.left

theorem second (j : Letter) :
    load p (leaf j false) = demand (big j) - load p (leaf j true) := by
  have hs : load p (leaf j true) + load p (leaf j false) = demand (big j) :=
    neg_injective (sink_load p (big j))
  linarith

theorem fork_law (u : Fork) : load p (trunk u) = out (load p) u := by
  have h := law p (fork u)
  simp [incidence,multiflowBalance,realEndpointBalance] at h
  exact (sub_eq_zero.mp h).symm

/-- Here a through e are the loads on the first occurrences. The two lower
    bounds on d+e and a+b and the two upper bounds force exclusive choices. -/
theorem impossible {a b c d e : ℝ}
    (ha : a = 111 ∨ a = 0) (hb : b = 137 ∨ b = 0)
    (hc : c = 137 ∨ c = 0) (hd : d = 137 ∨ d = 0)
    (he : e = 83 ∨ e = 0)
    (hab : 0 < a+b) (hr : 415 < 605-a-b)
    (hcde : 83 < c+d+e) (hdi : 0 < d+e) (hde : d+e < 220)
    (hdb : 194 < 605-a-b-c-d-e)
    (hbi : 111 < 468-a-b-c-e) (hbe : 468-a-b-c-e < 357)
    (hea : 331-a-c-e < 331) (hac : 0 < 248-a-c) : False := by
  have hc' : c = 137 := by
    rcases hc with h|h
    · exact h
    have hd' : d = 137 := hd.resolve_right (by
      intro h0
      rcases he with h1|h1 <;> linarith only [h,h0,h1,hcde])
    have he' : e = 0 := he.resolve_left (by intro h1; linarith only [hd',h1,hde])
    have ha' : a = 111 := ha.resolve_right (by intro h0; linarith only [h,h0,he',hea])
    have hb' : b = 0 := hb.resolve_left (by intro h1; linarith only [ha',h1,hr])
    linarith only [ha',hb',h,he',hbe]
  have ha' : a = 0 := ha.resolve_left (by intro h1; linarith only [hc',h1,hac])
  have hb' : b = 137 := hb.resolve_right (by intro h0; linarith only [ha',h0,hab])
  rcases he with h1|h0
  · linarith only [hbi,ha',hb',hc',h1]
  · have hd' : d = 137 := hd.resolve_right (by intro h; linarith only [hdi,h,h0])
    linarith only [hdb,ha',hb',hc',hd',h0]

theorem big_visit (h : Below p) : 1 ≤ count p (exit true) + count p (exit false) := by
  by_contra! he
  have hv := missed p exit he
  have hi (u : Fork) : branchLoad u - 138 < load p (trunk u) ∧
      load p (trunk u) < branchLoad u + 138 := by
    have hh := abs_lt.mp (h (trunk u))
    change -138 < load p _ - branchLoad u ∧ load p _ - branchLoad u < 138 at hh
    constructor <;> linarith
  have hab := (hi ab).1
  have hr := (hi rest).1
  have hcde := (hi cde).1
  have hdi := (hi deIn).1
  have hde := (hi de).2
  have hdb := (hi dbeac).1
  have hbi := (hi beacIn).1
  have hbe := (hi beac).2
  have hea := (hi eac).2
  have hac := (hi ac).1
  simp only [branchLoad,fork_law,out,hv,second,demand] at hab hr hcde hdi hde hdb hbi hbe hea hac
  apply impossible (first_choice p A) (first_choice p B) (first_choice p C)
    (first_choice p D) (first_choice p E)
  all_goals linarith only [hab,hr,hcde,hdi,hde,hdb,hbi,hbe,hea,hac]

theorem bound : ∃ a, 138 ≤ |routingLoad tail head demand p a - x a| := by
  by_contra! h
  have ht := total p
  simp only [Fintype.sum_bool] at ht
  have h₁ := small_visit p h true
  have h₂ := small_visit p h false
  have h₃ := big_visit p h
  omega

end Msverify.Reduce
