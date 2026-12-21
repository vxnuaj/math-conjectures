/- A winning finite game routes arbitrary positive scales of integral demands. -/
import Msverify.K3.Independent.FiniteGame

namespace Msverify.K3.Game

open Finset Omit Forward Detour

namespace Transfer

variable {k n : ℕ} {t : Fin n → Fin k} {d : Fin k → ℕ} {R : ℕ}
  {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {s : V} {v : Fin k → V} {w : Fin n → V}


def event (p : Routing tail head s w) (a : A) : Finset (Fin n) :=
  univ.filter fun j => (p j).flow a = 1

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem count (p : Routing tail head s w) (a : A) :
    ((event p a).card : ℤ) = ∑ j, (p j).flow a := by
  rw [event,← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  rcases (p j).flow_eq_zero_or_one a with h|h <;> simp [h]

omit [Fintype V] in
theorem balances (hc : Copies t d) (u : ℝ) (s : V) (v : Fin k → V) (z : V) :
    multiflowBalance s v (fun i => u * d i) z =
      u * (intMultiflowBalance s (v ∘ t) (fun _ => 1) z : ℝ) := by
  unfold Copies at hc
  have hf := sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := t)
    (fun i _ => mem_univ _) (fun i => endpointBalance s (v i) 1 z)
  simp only [intMultiflowBalance,Function.comp_apply,← hf,sum_const,nsmul_eq_mul,hc,
    Int.cast_sum,mul_sum,multiflowBalance]
  refine sum_congr rfl fun i _ => ?_
  unfold endpointBalance realEndpointBalance
  split_ifs <;> push_cast <;> ring

/-- The slots are unit paths of one integral rounding of the original
aggregate after division by the common scale. -/
theorem rounded (hc : Copies t d) (dag : IsRankedDAG tail head) (hne : ∀ i, v i ≠ s)
    {u : ℝ} (hu : 0 < u) {x : A → ℝ}
    (hx : FractionalMultiflow tail head s v (fun i => u * d i) x) :
    ∃ p : Routing tail head s (v ∘ t), (∀ j, Supported x (p j)) ∧
      ∀ a, |u * ((event p a).card : ℝ) - x a| < u := by
  let B := intMultiflowBalance s (v ∘ t) (fun _ => 1)
  let z (a) := u⁻¹ * x a
  have hn (a) : 0 ≤ z a := mul_nonneg (inv_nonneg.mpr hu.le) (hx.1 a)
  have hd (y) : div tail head z y = (B y : ℝ) := by
    unfold z
    rw [div_const_mul,hx.2,balances hc u s v,inv_mul_cancel_left₀ hu.ne']
  obtain ⟨N,hN,hB⟩ := exists_integral_floor_ceil_flow tail head hn hd
    (intMultiflowBalance_sum _ _ _)
  have h0 (a) : 0 ≤ N a := (Int.floor_nonneg.mpr (hn a)).trans (hN a).1
  obtain ⟨p,hp⟩ := Eight.units dag (t := v ∘ t) (fun j => hne _) (y := N) ⟨h0,hB⟩
  refine ⟨p,fun j a ha => ?_,fun a => ?_⟩
  · have hl : 1 ≤ N a := by
      rw [hp,← ha]
      exact single_le_sum (f := fun l => (p l).flow a) (fun l _ => (p l).flow_nonneg a)
        (mem_univ j)
    by_contra hh
    have hz := (not_lt.mp hh).antisymm (hx.1 a)
    have ht := hl.trans (hN a).2
    simp [z,hz] at ht
  have hl : (⌊z a⌋ : ℝ) ≤ (N a : ℝ) := by exact_mod_cast (hN a).1
  have hh : (N a : ℝ) ≤ (⌈z a⌉ : ℝ) := by exact_mod_cast (hN a).2
  have herr : |(N a : ℝ) - z a| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Int.lt_floor_add_one (z a),Int.ceil_lt_add_one (z a)]
  have he : ((event p a).card : ℝ) = (N a : ℝ) := by
    exact_mod_cast (count p a).trans (hp a).symm
  have hmul := mul_lt_mul_of_pos_left herr hu
  rw [← abs_of_pos hu,← abs_mul,abs_of_pos hu,mul_one,mul_sub] at hmul
  have hz : u * z a = x a := by unfold z; field_simp
  rwa [hz,← he] at hmul


variable {p : Routing tail head s w} {T : Finset A} {e : A} {ρ : V → ℕ}
  {j j' : Fin n} {f g : Fin k → Fin n}

def Active (p : Routing tail head s w) (T : Finset A) (j : Fin n)
    (q : DirectedPath tail head s (w j)) : Prop :=
  (∀ a, q.flow a = 1 → (event p a).Nonempty) ∧ ∀ a ∉ T, q.flow a = (p j).flow a

def Achieved (d : Fin k → ℕ) (R : ℕ) (p : Routing tail head s w)
    (T : Finset A) (f : Fin k → Fin n) : Prop :=
  ∃ q : Routing tail head s (fun i => w (f i)), (∀ i, Active p T (f i) (q i)) ∧
    ∀ a ∈ T, |(∑ i, (d i : ℤ) * (q i).flow a) - ((event p a).card : ℤ)| < (R : ℤ)

/-- A single token takes the new slot's reference path after the event.
Earlier tested indicators stay fixed, even for ties of tail rank. -/
theorem switch (hne : ∀ j, w j ≠ s) (hr : ∀ a, ρ (tail a) < ρ (head a))
    (past : ∀ a ∈ T, ρ (tail a) ≤ ρ (tail e))
    (future : ∀ a ∉ T, ρ (tail e) ≤ ρ (tail a))
    (fresh : e ∉ T) (hx : Exchange (event p e) j j')
    {q : DirectedPath tail head s (w j)} (h : Active p T j q) :
    ∃ r : DirectedPath tail head s (w j'), Active p (insert e T) j' r ∧
      ∀ a ∈ insert e T, r.flow a = q.flow a := by
  rcases hx with rfl|⟨hi,hi'⟩
  · exact ⟨q,⟨h.1,fun a ha => h.2 a fun hm => ha (mem_insert_of_mem hm)⟩,fun _ _ => rfl⟩
  have hq : q.flow e = 1 := (h.2 e fresh).trans (mem_filter.mp hi).2
  have hw : (p j').flow e = 1 := (mem_filter.mp hi').2
  obtain ⟨r,he⟩ := change hr (p j') q hw hq (hne j')
  refine ⟨r,⟨fun a ha => ?_,fun a ha => ?_⟩,fun a ha => ?_⟩
  · rw [he] at ha
    split at ha
    · exact h.1 a ha
    exact ⟨j',mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  · rw [he]
    split
    · rename_i hl
      have ne : e ≠ a := fun hn => ha (mem_insert.mpr (Or.inl hn.symm))
      have zero {u} (Q : DirectedPath tail head s u) (hp : Q.flow e = 1) :
          Q.flow a = 0 := by
        refine (Q.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
        rcases arranged hr Q hp h1 ne with h'|h'
        · exact hl.not_ge h'
        exact ((future a (fun hm => ha (mem_insert_of_mem hm))).trans_lt (hr a)).not_ge h'
      rw [zero q hq,zero (p j') hw]
    rfl
  have hh : ρ (tail a) ≤ ρ (tail e) := by
    rcases mem_insert.mp ha with rfl|hm
    · exact le_rfl
    exact past _ hm
  rw [he,if_pos (hh.trans_lt (hr e))]

theorem extend (hne : ∀ j, w j ≠ s) (hr : ∀ a, ρ (tail a) < ρ (head a))
    (past : ∀ a ∈ T, ρ (tail a) ≤ ρ (tail e))
    (future : ∀ a ∉ T, ρ (tail e) ≤ ρ (tail a))
    (fresh : e ∉ T) (h : Achieved d R p T f)
    (fit : |weight d (event p e) f - ((event p e).card : ℤ)| < (R : ℤ))
    (move : ∀ i, Exchange (event p e) (f i) (g i)) :
    Achieved d R p (insert e T) g := by
  obtain ⟨q,hq,hb⟩ := h
  choose r hr' he using fun i => switch hne hr past future fresh (move i) (hq i)
  refine ⟨r,hr',fun a ha => ?_⟩
  have eq : (∑ i, (d i : ℤ) * (r i).flow a) = ∑ i, (d i : ℤ) * (q i).flow a :=
    sum_congr rfl fun i _ => congrArg (fun z => (d i : ℤ) * z) (he i a ha)
  rw [eq]
  rcases mem_insert.mp ha with rfl|ha'
  · have hw : (∑ i, (d i : ℤ) * (q i).flow a) = weight d (event p a) f := by
      refine sum_congr rfl fun i _ => ?_
      rw [(hq i).2 _ fresh]
      rcases (p (f i)).flow_eq_zero_or_one a with he|he <;> simp [event,he]
    rwa [hw]
  exact hb a ha'


theorem sequence (p : Routing tail head s w) (d : Fin k → ℕ) (R : ℕ)
    (hne : ∀ j, w j ≠ s) (hr : ∀ a, ρ (tail a) < ρ (head a))
    (T : Finset A) (order : ∀ a ∈ T, ∀ e ∉ T, ρ (tail a) ≤ ρ (tail e)) :
    ∃ L : List (Finset (Fin n)), ∀ f, Run d R L f → Achieved d R p T f := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      refine ⟨[],fun f _ => ⟨fun i => p (f i),fun i => ?_,by simp⟩⟩
      exact ⟨fun a ha => ⟨f i,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,fun _ _ => rfl⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image T (fun a => ρ (tail a)) h
    have past (a) (ha : a ∈ T.erase e) : ρ (tail a) ≤ ρ (tail e) :=
      hmax a (mem_erase.mp ha).2
    have future (a) (ha : a ∉ T.erase e) : ρ (tail e) ≤ ρ (tail a) := by
      by_cases eq : a = e
      · rw [eq]
      exact order e he a (fun hm => ha (mem_erase.mpr ⟨eq,hm⟩))
    obtain ⟨L,ok⟩ := ih (T.erase e) (erase_ssubset he)
      (fun a ha b hb => (past a ha).trans (future b hb))
    refine ⟨event p e :: L,fun f hist => ?_⟩
    cases hist with
    | step prior fit move =>
      have hp := extend hne hr past future (notMem_erase e T) (ok _ prior) fit move
      rwa [insert_erase he] at hp

omit [Fintype V] [Fintype A] [DecidableEq V] in
theorem retarget {y z : V} (q : DirectedPath tail head s y) (h : y = z) :
    ∃ q' : DirectedPath tail head s z, q'.flow = q.flow := by
  subst z
  exact ⟨q,rfl⟩

theorem select (win : Wins t d R) (dag : IsRankedDAG tail head)
    (hne : ∀ i, v i ≠ s) (p : Routing tail head s (v ∘ t)) :
    ∃ q : Routing tail head s v, (∀ i a, (q i).flow a = 1 → (event p a).Nonempty) ∧
      ∀ a, |(∑ i, (d i : ℤ) * (q i).flow a) - ((event p a).card : ℤ)| < (R : ℤ) := by
  obtain ⟨ρ,hr⟩ := dag
  obtain ⟨L,hL⟩ := sequence p d R (fun j => hne _) hr univ (by simp)
  obtain ⟨f,hf,run⟩ := win L
  obtain ⟨q,hq,good⟩ := hL f run
  choose r hr' using fun i => retarget (q i) (congrArg v (hf i))
  refine ⟨r,fun i a ha => (hq i).1 a ?_,fun a => ?_⟩
  · rwa [hr' i] at ha
  simpa only [hr'] using good a (mem_univ a)


/-- The strict integer inequality leaves one whole unit for rounding. -/
theorem scaled {u x : ℝ} {m : ℤ} {c : ℕ} (hu : 0 < u)
    (hm : |m - (c : ℤ)| < (R : ℤ)) (hc : |u * (c : ℝ) - x| < u) :
    |u * (m : ℝ) - x| < u * R := by
  have h1 : |(m : ℝ) - c| + 1 ≤ R := by
    exact_mod_cast (show |m - (c : ℤ)| + 1 ≤ (R : ℤ) by omega)
  have he := mul_le_mul_of_nonneg_left h1 hu.le
  have ht := abs_add_le (u * ((m : ℝ) - c)) (u * (c : ℝ) - x)
  rw [abs_mul,abs_of_pos hu,mul_sub,sub_add_sub_cancel] at ht
  linarith

end Transfer

theorem route {k n : ℕ} {t : Fin n → Fin k} {d : Fin k → ℕ} {R : ℕ}
    (hc : Copies t d) (win : Wins t d R)
    {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {tail head : A → V} {s : V} {v : Fin k → V}
    (dag : IsRankedDAG tail head) (hne : ∀ i, v i ≠ s)
    {u : ℝ} (hu : 0 < u) {x : A → ℝ}
    (hx : FractionalMultiflow tail head s v (fun i => u * d i) x) :
    ∃ p : Routing tail head s v, (∀ i, Omit.Supported x (p i)) ∧
      ∀ a, |routingLoad tail head (fun i => u * d i) p a - x a| < u * R := by
  obtain ⟨p,hp,he⟩ := Transfer.rounded hc dag hne hu hx
  obtain ⟨q,hq,fit⟩ := Transfer.select win dag hne p
  refine ⟨q,fun i a ha => ?_,fun a => ?_⟩
  · obtain ⟨j,hj⟩ := hq i a ha
    exact hp j a (mem_filter.mp hj).2
  have hh := Transfer.scaled hu (fit a) (he a)
  simpa only [routingLoad,Int.cast_sum,Int.cast_mul,Int.cast_natCast,mul_sum,mul_assoc] using hh

end Msverify.K3.Game
