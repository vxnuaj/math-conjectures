/- Tightness of both one-sided constants by parallel-lane examples. -/
import Msverify.EstablishedBounds.Aggregate

namespace Msverify.OneSided.Star

variable (n m : ℕ)

abbrev Node := Option (Option (Fin n))
abbrev Arc := Fin m ⊕ Fin n
def src : Node n := none
def mid : Node n := some none
def dest (i : Fin n) : Node n := some (some i)
def u : Arc n m → Node n := Sum.elim (fun _ => src n) (fun _ => mid n)
def v : Arc n m → Node n := Sum.elim (fun _ => mid n) (dest n)
def d (_ : Fin n) : ℝ := 1
noncomputable def x : Arc n m → ℝ := Sum.elim (fun _ => (n:ℝ)/m) (fun _ => 1)

theorem ranked : IsRankedDAG (u n m) (v n m) := by
  let r : Node n → ℕ := fun z => match z with
    | none => 0
    | some none => 1
    | some (some _) => 2
  exact ⟨r,fun a => by cases a <;> simp [r,u,v,src,mid,dest]⟩

theorem distinct (i) : dest n i ≠ src n := by simp [dest,src]
theorem injective : Function.Injective (dest n) := by
  intro i j he
  simpa [dest] using he

theorem input (hm : 0 < m) : C1.EquationOne (u n m) (v n m) (src n) (dest n) (d n) (x n m) := by
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  apply (C1.equationOne_iff (injective n) (distinct n)).mpr
  constructor
  · rintro (a|a)
    · exact div_nonneg (Nat.cast_nonneg _) hpos.le
    exact zero_le_one
  rintro (_|(_|i)) <;>
    simp [div,Finset.sum_filter,Fintype.sum_sum_type,multiflowBalance,realEndpointBalance,
      u,v,x,src,dest,mid,d] <;> field_simp
  ring

abbrev Plan := Routing (u n m) (v n m) (src n) (dest n)
noncomputable def amount (P : Plan n m) (a : Fin m) :=
  routingLoad (u n m) (v n m) (d n) P (.inl a)

theorem total (P : Plan n m) : ∑ a, amount n m P a = n := by
  have h := div_routingLoad (u n m) (v n m) (d n) P (src n)
  simpa [div,Finset.sum_filter,Fintype.sum_sum_type,multiflowBalance,realEndpointBalance,
    u,v,src,dest,mid,d,amount] using h

theorem unit (P : Plan n m) (a : Fin m) (h : 0 < amount n m P a) :
    1 ≤ amount n m P a := by
  have he : amount n m P a =
      (intRoutingLoad (u n m) (v n m) (fun _ => 1) P (.inl a) : ℝ) := by
    rw [cast_intRoutingLoad]
    simp only [amount,Int.cast_one]
    rfl
  rw [he] at h ⊢
  norm_cast at h ⊢

theorem good (hm : 0 < m) [NeZero n] :
    C1.Good (u n m) (v n m) (src n) (dest n) (d n) (x n m) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    have hc : ExternalInputs.PositiveDivisibilityChain (d (k+1)) :=
      ⟨fun _ => zero_lt_one,fun _ _ _ => ⟨1,by simp [d]⟩⟩
    have hf := (C1.equationOne_iff (injective _) (distinct _)).mp (input (k+1) m hm)
    obtain ⟨p,_,herr⟩ := morellSkutella4 _ _ (ranked _ _) (distinct _) hc hf
    obtain ⟨P,_,h⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => p.nonneg i)).mp
      (show 0 < ∑ i, p.weight i by rw [p.sum_weight]; norm_num)
    refine ⟨P,fun a => ?_⟩
    rw [C1.largest_eq_of_sorted (show Antitone (d (k+1)) from fun _ _ _ => le_rfl)]
    have H := abs_le.mp (herr P h a)
    constructor <;> linarith

theorem lower {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ P : Plan n (n+1), ∃ a : Fin (n+1),
      amount n (n+1) P a < x n (n+1) (.inl a) - 1 + ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k:ℝ) := (one_div_pos.mpr he).trans hk
  refine ⟨k,by exact_mod_cast hk',fun P => ?_⟩
  have hh : (k:ℝ) / ((k:ℝ)+1) - 1 + ε > 0 := by
    have he' := (div_lt_iff₀ he).mp hk
    field_simp
    linarith
  by_contra! hall
  have H : ∑ _ : Fin (k+1), (1:ℝ) ≤ ∑ a, amount k (k+1) P a := by
    apply Finset.sum_le_sum
    intro a _
    apply unit
    exact lt_of_lt_of_le (by simpa [x] using hh) (hall a)
  rw [total] at H
  simp at H
  linarith

theorem upper {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ P : Plan 1 m, ∃ a : Fin m,
      x 1 m (.inl a) + 1 - ε < amount 1 m P a := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : 0 < (k:ℝ) := (one_div_pos.mpr he).trans hk
  refine ⟨k,by exact_mod_cast hk',fun P => ?_⟩
  have hn : ∀ a ∈ Finset.univ, 0 ≤ amount 1 k P a :=
    fun a _ => routingLoad_nonneg _ _ (fun _ => zero_le_one) P _
  obtain ⟨a,_,ha⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp
    (show 0 < ∑ a, amount 1 k P a by rw [total]; norm_num)
  have h : 1/(k:ℝ) < ε := (div_lt_iff₀ hk').mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ he).mp hk)
  refine ⟨a,lt_of_lt_of_le ?_ (unit _ _ P a ha)⟩
  simp only [x,Sum.elim_inl,Nat.cast_one]
  linarith

end Msverify.OneSided.Star
