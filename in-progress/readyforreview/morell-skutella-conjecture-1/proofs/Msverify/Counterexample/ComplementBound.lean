/- Every routing sends a total of k paths to the hub. Each of the k+1
copies requires a visitor to stay strictly below the claimed radius. -/
import Msverify.Counterexample.ComplementGraph

namespace Msverify.Complement

open Node BLRT.Kind

variable {k : ℕ}

abbrev Routes (k : ℕ) := Routing tail head (source (k := k)) sink

variable (p : Routes k)
noncomputable def load := routingLoad tail head demand p
def count := intRoutingLoad tail head (fun _ => 1) p

theorem total :
    ∑ i, (count p (side i true visit) + count p (side i false visit)) = (k : ℤ) := by
  have h (v : Node k) : incidence (fun a => (count p a : ℝ)) v =
      multiflowBalance source sink (fun _ => (1 : ℝ)) v := by
    rw [← divergence,← div_routingLoad tail head _ p]
    simpa only [Int.cast_one,count] using congrArg (fun y => div tail head y v)
      (funext (cast_intRoutingLoad tail head (fun _ => 1) p))
  have hl (j : Fin k) : (count p (last j) : ℝ) = 1 := by
    have he := h (sink (center j))
    simpa [multiflowBalance,realEndpointBalance,incidence,center] using he
  have he := h hub
  simp only [incidence,hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  have hz : multiflowBalance (source (k := k)) sink (fun _ => (1 : ℝ)) hub = 0 := by
    simp [multiflowBalance,realEndpointBalance]
  rw [hz] at he
  exact_mod_cast (sub_eq_zero.mp he).symm

theorem quantum (hk : 2 ≤ k) (a : Arc k) : load p a = 0 ∨ M k ≤ load p a := by
  by_cases h : ∃ i, (p i).flow a = 1
  · right
    obtain ⟨i,hi⟩ := h
    have hs := Finset.single_le_sum (f := fun j => demand j * ((p j).flow a : ℝ))
      (fun j _ => mul_nonneg (demand_bounds hk j).1.le
        (show (0:ℝ) ≤ (p j).flow a by exact_mod_cast (p j).flow_nonneg a)) (Finset.mem_univ i)
    rw [hi,Int.cast_one,mul_one] at hs
    exact (demand_bounds hk i).2.1.trans hs
  left
  apply Finset.sum_eq_zero
  intro i _
  rw [((p i).flow_eq_zero_or_one a).resolve_right (fun hi => h ⟨i,hi⟩)]
  simp

theorem law (v : Node k) : incidence (load p) v = multiflowBalance source sink demand v := by
  rw [← divergence]
  exact div_routingLoad tail head demand p v

theorem sink_load (j : Index k) : incidence (load p) (sink j) = - demand j := by
  rw [law]
  simp [multiflowBalance,realEndpointBalance]

theorem outer_sum (i : Fin (k+1)) (b : Bool) :
    load p (side i b short) + load p (side i (!b) long) = D k :=
  neg_injective (sink_load p (outer i b))

theorem outer_choice (hk : 2 ≤ k) (i : Fin (k+1)) (b : Bool) :
    load p (side i b long) = 0 ∨ load p (side i b long) = D k := by
  have hs := outer_sum p i (!b)
  rw [Bool.not_not] at hs
  have h := (demand_bounds hk (mid i)).2.2.2
  rcases quantum p hk (side i b long) with h1|h1
  · exact Or.inl h1
  right
  rcases quantum p hk (side i (!b) short) with h2|h2 <;> linarith

theorem middle_choice (hk : 2 ≤ k) (i : Fin (k+1)) :
    ∃ b : Bool, load p (side i b middle) = M k ∧ load p (side i (!b) middle) = 0 := by
  have hs : load p (side i true middle) + load p (side i false middle) = M k :=
    neg_injective (sink_load p (mid i))
  have hp : 0 < M k := (demand_bounds hk (mid i)).1
  rcases quantum p hk (side i true middle) with ht|ht
  · exact ⟨false,by simpa [ht] using hs,ht⟩
  rcases quantum p hk (side i false middle) with hf|hf
  · exact ⟨true,by simpa [hf] using hs,hf⟩
  linarith

theorem inner (i : Fin (k+1)) (b : Bool) :
    load p (side i b start) = load p (side i b short) + load p (side i b stem) ∧
    load p (side i b stem) = load p (side i b cross) + load p (side i b visit) ∧
    load p (side i b cross) = load p (side i b long) + load p (side i b middle) := by
  have ht := law p (top i b)
  have hb := law p (bottom i b)
  have hq := law p (branch i b)
  simp [incidence,multiflowBalance,realEndpointBalance] at ht hb hq
  exact ⟨(sub_eq_zero.mp ht).symm,(sub_eq_zero.mp hb).symm,(sub_eq_zero.mp hq).symm⟩

def Below : Prop := ∀ e, |load p e - x e| < gap k

theorem count_nonneg (a : Arc k) : 0 ≤ count p a :=
  Finset.sum_nonneg (fun j _ => mul_nonneg zero_le_one ((p j).flow_nonneg a))

theorem zero_load (a : Arc k) (hc : count p a = 0) : load p a = 0 := by
  have hz (i : Index k) : (p i).flow a = 0 := by
    have h := Finset.single_le_sum (f := fun j => (1 : ℤ) * (p j).flow a)
      (fun j _ => mul_nonneg zero_le_one ((p j).flow_nonneg a)) (Finset.mem_univ i)
    change 1 * (p i).flow a ≤ count p a at h
    rw [one_mul,hc] at h
    exact le_antisymm h ((p i).flow_nonneg a)
  simp [load,routingLoad,hz]

theorem local_bound (hk : 2 ≤ k) (h : Below p) (i : Fin (k+1)) :
    1 ≤ count p (side i true visit) + count p (side i false visit) := by
  by_contra! he
  have hv (b : Bool) : load p (side i b visit) = 0 := by
    apply zero_load p
    have ht := count_nonneg p (side i true visit)
    have hf := count_nonneg p (side i false visit)
    cases b <;> omega
  obtain ⟨b,hm,hz⟩ := middle_choice p hk i
  obtain ⟨ha,hv₁,hc₁⟩ := inner p i b
  have hl : load p (side i b long) = 0 := by
    rcases outer_choice p hk i b with h0|h1
    · exact h0
    have hw := (abs_lt.mp (h (side i b cross))).2
    change load p _ - (5 * (k:ℝ) + 6) < gap k at hw
    unfold gap at hw
    unfold D at h1
    unfold M at hm
    linarith
  obtain ⟨_,hv₂,hc₂⟩ := inner p i (!b)
  have hlong : load p (side i (!b) long) = D k := by
    rcases outer_choice p hk i (!b) with h0|h1
    · have hw := (abs_lt.mp (h (side i (!b) stem))).1
      change - gap k < load p _ - gap k at hw
      linarith [hv (!b)]
    exact h1
  have hshort := outer_sum p i b
  rw [hlong] at hshort
  have ht := (abs_lt.mp (h (side i b start))).1
  change - gap k < load p _ - (15 * (k:ℝ) + 10) at ht
  unfold gap at ht
  unfold M at hm
  linarith [hv b]

theorem bound (hk : 2 ≤ k) :
    ∃ e, gap k ≤ |routingLoad tail head demand p e - x e| := by
  by_contra! h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound p hk h i)
  rw [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  omega

end Msverify.Complement
