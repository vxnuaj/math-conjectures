/- The BLRT lower bound via central path counts and terminal balances.
No restriction to a library of allowed paths. -/
import Msverify.Counterexample.Graph

namespace Msverify.BLRT

open Node Kind

variable {k : ℕ}

abbrev Routes (k : ℕ) := Routing tail head (source (k := k)) sink

def mark : Index k → ℤ
  | .inr (.inr _) => 1
  | _ => 0

variable (p : Routes k)
noncomputable def load := routingLoad tail head demand p
def count := intRoutingLoad tail head mark p

theorem total :
    ∑ i, (count p (side i true visit) + count p (side i false visit)) = (k : ℤ) + 1 := by
  have h (v : Node k) : incidence (fun a => (count p a : ℝ)) v =
      multiflowBalance source sink (fun j => (mark j : ℝ)) v := by
    rw [← divergence,← div_routingLoad tail head _ p]
    exact congrArg (fun y => div tail head y v)
      (funext (cast_intRoutingLoad tail head mark p))
  have hl (j : Fin (k+1)) : (count p (last j) : ℝ) = 1 := by
    have he := h (sink (center j))
    simpa [multiflowBalance,realEndpointBalance,incidence,center,mark] using he
  have he := h hub
  simp only [incidence,hl,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  have hz : multiflowBalance (source (k := k)) sink (fun j => (mark j : ℝ)) hub = 0 := by
    simp [multiflowBalance,realEndpointBalance]
  rw [hz] at he
  exact_mod_cast (sub_eq_zero.mp he).symm

theorem dominates (hk : 3 ≤ k) (a : Arc k) :
    D k * count p a ≤ load p a := by
  unfold count intRoutingLoad load routingLoad
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← mul_assoc]
  have he : D k * (mark i : ℝ) ≤ demand i := by
    have h := (demand_bounds hk i).1
    rcases i with _|_|_ <;> simp [mark,demand] at *
    all_goals exact h.le
  exact mul_le_mul_of_nonneg_right he (by exact_mod_cast (p i).flow_nonneg a)

theorem quantum (hk : 3 ≤ k) (a : Arc k) : load p a = 0 ∨ M k ≤ load p a := by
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

theorem outer_sum (i : Fin k) (b : Bool) :
    load p (side i b short) + load p (side i (!b) long) = D k :=
  neg_injective (sink_load p (outer i b))

theorem outer_choice (hk : 3 ≤ k) (i : Fin k) (b : Bool) :
    load p (side i b long) = 0 ∨ load p (side i b long) = D k := by
  have hs := outer_sum p i (!b)
  rw [Bool.not_not] at hs
  have h := (demand_bounds hk (mid i)).2.2.2
  rcases quantum p hk (side i b long) with h1|h1
  · exact Or.inl h1
  right
  rcases quantum p hk (side i (!b) short) with h2|h2 <;> linarith

theorem middle_choice (hk : 3 ≤ k) (i : Fin k) :
    ∃ b : Bool, load p (side i b middle) = M k ∧ load p (side i (!b) middle) = 0 := by
  have hs : load p (side i true middle) + load p (side i false middle) = M k :=
    neg_injective (sink_load p (mid i))
  have hp : 0 < M k := (demand_bounds hk (mid i)).1
  rcases quantum p hk (side i true middle) with ht|ht
  · exact ⟨false,by simpa [ht] using hs,ht⟩
  rcases quantum p hk (side i false middle) with hf|hf
  · exact ⟨true,by simpa [hf] using hs,hf⟩
  linarith

theorem inner (i : Fin k) (b : Bool) :
    load p (side i b start) = load p (side i b short) + load p (side i b stem) ∧
    load p (side i b stem) = load p (side i b cross) + load p (side i b visit) ∧
    load p (side i b cross) = load p (side i b long) + load p (side i b middle) := by
  have ht := law p (top i b)
  have hb := law p (bottom i b)
  have hq := law p (branch i b)
  simp [incidence,multiflowBalance,realEndpointBalance] at ht hb hq
  exact ⟨(sub_eq_zero.mp ht).symm,(sub_eq_zero.mp hb).symm,(sub_eq_zero.mp hq).symm⟩

def Below : Prop := ∀ e, |load p e - x e| < gap k

theorem local_bound (hk : 3 ≤ k) (h : Below p) (i : Fin k) :
    count p (side i true visit) + count p (side i false visit) ≤ 1 := by
  have hn : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have one (b : Bool) : count p (side i b visit) ≤ 1 := by
    by_contra! he
    have hg : (2:ℝ) ≤ count p (side i b visit) := by exact_mod_cast (show 2 ≤ count p _ by omega)
    have ht := (abs_lt.mp (h (side i b visit))).2
    change load p _ - (4 * (k:ℝ) + 4) < gap k at ht
    have hD : 0 < D k := (demand_bounds hk (outer i b)).1
    have hu := (mul_le_mul_of_nonneg_left hg hD.le).trans (dominates p hk _)
    unfold gap at ht
    unfold D at hu
    linarith
  by_contra! he
  have both (b : Bool) : D k ≤ load p (side i b visit) := by
    have ho : count p (side i b visit) = 1 := by
      have ht := one true
      have hf := one false
      cases b <;> omega
    simpa only [ho,Int.cast_one,mul_one] using dominates p hk (side i b visit)
  obtain ⟨b,hm,hz⟩ := middle_choice p hk i
  obtain ⟨_,hstem,hcross⟩ := inner p i b
  have hl : load p (side i b long) = 0 := by
    rcases outer_choice p hk i b with h0|h1
    · exact h0
    have hs := (abs_lt.mp (h (side i b stem))).2
    change load p _ - (13 * (k:ℝ) + 1) < gap k at hs
    have hd := both b
    unfold gap at hs
    unfold D at hd h1
    unfold M at hm
    linarith
  obtain ⟨hs,hu,hc⟩ := inner p i (!b)
  have hshort := outer_sum p i (!b)
  rw [Bool.not_not,hl,add_zero] at hshort
  have hlong : load p (side i (!b) long) = D k := by
    rcases outer_choice p hk i (!b) with h0|h1
    · have hw := (abs_lt.mp (h (side i (!b) cross))).1
      change - gap k < load p _ - gap k at hw
      linarith
    exact h1
  have ht := (abs_lt.mp (h (side i (!b) start))).2
  change load p _ - (15 * (k:ℝ) + 3) < gap k at ht
  have hd := both (!b)
  unfold gap at ht
  unfold D at hd hshort hlong
  linarith

theorem bound (hk : 3 ≤ k) :
    ∃ e, gap k ≤ |routingLoad tail head demand p e - x e| := by
  by_contra! h
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound p hk h i)
  rw [total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  omega

end Msverify.BLRT
