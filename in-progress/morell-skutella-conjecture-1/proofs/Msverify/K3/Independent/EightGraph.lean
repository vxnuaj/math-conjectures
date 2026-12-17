import Msverify.K3.Independent.EightTypes
import Msverify.K3.Independent.History
import Msverify.K3.Live.EqualTop
import Msverify.Shared.IntegralFlowDecomposition

/-! Reduce the 3:3:2 case to a strict event problem on eight positions. -/

namespace Msverify.K3.Eight

open Finset Forward Omit Detour

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {I : K3Instance tail head} {X : K3FractionalFlow tail head I}

/-- Unit demands at a list of terminals may include repeated destinations. -/
theorem units {n : ℕ} {s : V} {t : Fin n → V} {y : A → ℤ}
    (dag : IsRankedDAG tail head) (nt : ∀ i, t i ≠ s)
    (hy : IntegralMultiflow tail head s t (fun _ => 1) y) :
    ∃ p : Routing tail head s t, ∀ a, y a = ∑ i, (p i).flow a := by
  induction n generalizing y with
  | zero =>
    have hz := nonnegative_zero_div_eq_zero tail head dag hy.1
      (fun v => by simpa [intMultiflowBalance] using hy.2 v)
    exact ⟨fun i => Fin.elim0 i,fun a => by simp [hz]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := exists_positive_directedPath tail head dag
      (fun _ => by decide) nt hy 0
    let z := subtractPath tail head y q
    have hz : IntegralMultiflow tail head s (fun i : Fin n => t i.succ) (fun _ => 1) z := by
      refine ⟨subtractPath_nonneg tail head hy.1 q hq,fun v => ?_⟩
      unfold z
      rw [div_subtractPath,hy.2,intMultiflowBalance,Fin.sum_univ_succ]
      simp only [intMultiflowBalance,add_sub_cancel_left]
    obtain ⟨p,hp⟩ := ih (fun i => nt i.succ) hz
    let r : Routing tail head s t := Fin.cons q p
    refine ⟨r,fun a => ?_⟩
    have he := hp a
    change y a - q.flow a = _ at he
    rw [Fin.sum_univ_succ]
    simp only [r,Fin.cons_zero,Fin.cons_succ]
    omega

def label (i : Fin 8) : Fin 3 := if i.val < 3 then 0 else if i.val < 6 then 1 else 2

abbrev Paths (I : K3Instance tail head) :=
  Routing tail head I.source (fun i : Fin 8 => I.terminal (label i))

def event (p : Paths I) (a : A) := univ.filter (fun i => (p i).flow a = 1)

omit [Fintype V] [Fintype A] [DecidableEq V] in
private theorem count (p : Paths I) (a : A) :
    ((event p a).card : ℤ) = ∑ i, (p i).flow a := by
  rw [event,← sum_boole]
  refine sum_congr rfl (fun i _ => ?_)
  rcases (p i).flow_eq_zero_or_one a with h|h <;> simp [h]

omit [Fintype V] [Fintype A] [DecidableEq A] in
private theorem balances {u : ℝ} (h₁ : I.d1 = 3*u) (h₂ : I.d2 = 3*u) (h₃ : I.d3 = 2*u)
    (v : V) :
    multiflowBalance I.source I.terminal I.demand v =
      u * (intMultiflowBalance I.source (fun i => I.terminal (label i)) (fun _ => 1) v : ℝ) := by
  rw [multiflowBalance,Fin.sum_univ_three]
  change realEndpointBalance I.source (I.terminal 0) I.d1 v +
    realEndpointBalance I.source (I.terminal 1) I.d2 v +
    realEndpointBalance I.source (I.terminal 2) I.d3 v = _
  rw [h₁,h₂,h₃,intMultiflowBalance]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num [label,realEndpointBalance,endpointBalance]
  split_ifs <;> ring

/-- Round the scaled aggregate in its floor/ceiling box and split it into
eight paths. The support inclusion is one-way. -/
theorem rounded (X : K3FractionalFlow tail head I) {u : ℝ} (hu : 0 < u)
    (h₁ : I.d1 = 3*u) (h₂ : I.d2 = 3*u) (h₃ : I.d3 = 2*u) :
    ∃ p : Paths I, (∀ i, Supported X.aggregate (p i)) ∧
      ∀ a, |((event p a).card : ℝ) * u - X.aggregate a| < u := by
  let t (i : Fin 8) := I.terminal (label i)
  let B := intMultiflowBalance I.source t (fun _ => 1)
  let x (a : A) := u⁻¹ * X.aggregate a
  have nn (a) : 0 ≤ x a := mul_nonneg (inv_nonneg.mpr hu.le) ((X.isFractional tail head).1 a)
  have bal (v) : div tail head x v = (B v : ℝ) := by
    unfold x
    rw [div_const_mul,(X.isFractional tail head).2,balances h₁ h₂ h₃,inv_mul_cancel_left₀ hu.ne']
  obtain ⟨y,box,dy⟩ := exists_integral_floor_ceil_flow tail head nn bal
    (intMultiflowBalance_sum _ _ _)
  have y0 (a) : 0 ≤ y a := (Int.floor_nonneg.mpr (nn a)).trans (box a).1
  obtain ⟨p,hp⟩ := units I.dag (t := t) (fun i => I.terminal_ne_source _) (y := y) ⟨y0,dy⟩
  refine ⟨p,fun i a ha => ?_,fun a => ?_⟩
  · have hl : 1 ≤ y a := by
      rw [hp,← ha]
      exact single_le_sum (f := fun j => (p j).flow a) (fun j _ => (p j).flow_nonneg a)
        (mem_univ i)
    by_contra hn
    have hzero := (not_lt.mp hn).antisymm ((X.isFractional tail head).1 a)
    have ht := hl.trans (box a).2
    simp [x,hzero] at ht
  have hfl : (⌊x a⌋ : ℝ) ≤ (y a : ℝ) := by exact_mod_cast (box a).1
  have hce : (y a : ℝ) ≤ (⌈x a⌉ : ℝ) := by exact_mod_cast (box a).2
  have err : |(y a : ℝ) - x a| < 1 := by
    rw [abs_lt]
    constructor <;> linarith [Int.lt_floor_add_one (x a),Int.ceil_lt_add_one (x a)]
  have key : ((event (I := I) p a).card : ℝ) = (y a : ℝ) := by
    exact_mod_cast (count (I := I) p a).trans (hp a).symm
  have ht := mul_lt_mul_of_pos_right err hu
  have eq : x a * u = X.aggregate a := by unfold x; field_simp
  rw [key,← eq]
  rw [← sub_mul,abs_mul,abs_of_pos hu]
  exact ht.trans_eq (one_mul u)


variable {p : Paths I} {i j k i' : Fin 8} {T : Finset A} {ρ : V → ℕ} {e : A}

private def Active (p : Paths I) (T : Finset A) {i : Fin 8}
    (q : DirectedPath tail head I.source (I.terminal (label i))) : Prop :=
  (∀ a, q.flow a = 1 → (event p a).Nonempty) ∧ ∀ a ∉ T, q.flow a = (p i).flow a

private def Achieved (p : Paths I) (T : Finset A) (i j k : Fin 8) : Prop :=
  ∃ (q : DirectedPath tail head I.source (I.terminal (label i)))
    (r : DirectedPath tail head I.source (I.terminal (label j)))
    (z : DirectedPath tail head I.source (I.terminal (label k))),
    Active p T q ∧ Active p T r ∧ Active p T z ∧
    ∀ a ∈ T, |3*q.flow a + 3*r.flow a + 2*z.flow a - ((event p a).card : ℤ)| < 3

/- The rank switch of Forward.switch, retaining support as well as agreement
on every unprocessed arc. -/
private theorem switch (hr : ∀ a, ρ (tail a) < ρ (head a))
    (past : ∀ a ∈ T, ρ (tail a) ≤ ρ (tail e))
    (future : ∀ a ∉ T, ρ (tail e) ≤ ρ (tail a))
    (hne : e ∉ T) (hx : Exchange (event p e) i i')
    {q : DirectedPath tail head I.source (I.terminal (label i))} (h : Active p T q) :
    ∃ r : DirectedPath tail head I.source (I.terminal (label i')),
      Active p (insert e T) r ∧ ∀ a ∈ insert e T, r.flow a = q.flow a := by
  rcases hx with rfl|⟨hi,hi'⟩
  · exact ⟨q,⟨h.1,fun a ha => h.2 a (fun hm => ha (mem_insert_of_mem hm))⟩,fun _ _ => rfl⟩
  have hq : q.flow e = 1 := (h.2 e hne).trans (mem_filter.mp hi).2
  have hw : (p i').flow e = 1 := (mem_filter.mp hi').2
  obtain ⟨r,he⟩ := change hr (p i') q hw hq (I.terminal_ne_source _)
  refine ⟨r,⟨fun a ha => ?_,fun a ha => ?_⟩,fun a ha => ?_⟩
  · rw [he] at ha
    split at ha
    · exact h.1 a ha
    exact ⟨i',mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  · rw [he]
    split
    · rename_i hl
      have ne : e ≠ a := fun hn => ha (mem_insert.mpr (Or.inl hn.symm))
      have zero {t} (P : DirectedPath tail head I.source t) (hp : P.flow e = 1) :
          P.flow a = 0 := by
        refine (P.flow_eq_zero_or_one a).resolve_right fun h1 => ?_
        rcases arranged hr P hp h1 ne with h'|h'
        · exact hl.not_ge h'
        exact ((future a (fun hm => ha (mem_insert_of_mem hm))).trans_lt (hr a)).not_ge h'
      rw [zero q hq,zero (p i') hw]
    rfl
  have hh : ρ (tail a) ≤ ρ (tail e) := by
    rcases mem_insert.mp ha with rfl|hm
    · exact le_rfl
    exact past _ hm
  rw [he,if_pos (hh.trans_lt (hr e))]

private theorem extend (hr : ∀ a, ρ (tail a) < ρ (head a))
    (past : ∀ a ∈ T, ρ (tail a) ≤ ρ (tail e))
    (future : ∀ a ∉ T, ρ (tail e) ≤ ρ (tail a))
    (hne : e ∉ T) (h : Achieved p T i j k)
    (hf : |weight (event p e) i j k - ((event p e).card : ℤ)| < 3)
    {j' k'} (hl : Exchange (event p e) i i') (hm : Exchange (event p e) j j')
    (hn : Exchange (event p e) k k') :
    Achieved p (insert e T) i' j' k' := by
  obtain ⟨q,r,z,hq,hr',hz,hb⟩ := h
  obtain ⟨q',hq',he₁⟩ := switch hr past future hne hl hq
  obtain ⟨r',hr'',he₂⟩ := switch hr past future hne hm hr'
  obtain ⟨z',hz',he₃⟩ := switch hr past future hne hn hz
  refine ⟨q',r',z',hq',hr'',hz',fun a ha => ?_⟩
  rw [he₁ _ ha,he₂ _ ha,he₃ _ ha]
  rcases mem_insert.mp ha with rfl|ha'
  · rw [hq.2 _ hne,hr'.2 _ hne,hz.2 _ hne]
    have ind (i : Fin 8) (d : ℤ) :
        (if i ∈ event p a then d else 0) = d * (p i).flow a := by
      rcases (p i).flow_eq_zero_or_one a with hh|hh <;> simp [event,hh]
    rw [weight,ind,ind,ind] at hf
    exact hf
  exact hb a ha'

private theorem sequence (p : Paths I) (hr : ∀ a, ρ (tail a) < ρ (head a))
    (T : Finset A) (order : ∀ a ∈ T, ∀ e ∉ T, ρ (tail a) ≤ ρ (tail e)) :
    ∃ L : List (Finset (Fin 8)), ∀ i j k, Run L i j k → Achieved p T i j k := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h : T.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp h]
      have active (i : Fin 8) : Active p ∅ (p i) :=
        ⟨fun a ha => ⟨i,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,fun _ _ => rfl⟩
      exact ⟨[],fun i j k _ => ⟨p i,p j,p k,active i,active j,active k,by simp⟩⟩
    obtain ⟨e,he,hmax⟩ := exists_max_image T (fun a => ρ (tail a)) h
    have past (a) (ha : a ∈ T.erase e) : ρ (tail a) ≤ ρ (tail e) :=
      hmax a (mem_erase.mp ha).2
    have future (a) (ha : a ∉ T.erase e) : ρ (tail e) ≤ ρ (tail a) := by
      by_cases eq : a = e
      · rw [eq]
      exact order e he a (fun hm => ha (mem_erase.mpr ⟨eq,hm⟩))
    obtain ⟨L,ok⟩ := ih (T.erase e) (erase_ssubset he)
      (fun a ha b hb => (past a ha).trans (future b hb))
    refine ⟨event p e :: L,fun i j k hist => ?_⟩
    cases hist with
    | step prior fit left right light =>
      have hp := extend hr past future (notMem_erase e T) (ok _ _ _ prior) fit left right light
      rwa [insert_erase he] at hp

/-- A winning run yields three paths in the support of the original
eight paths. The event count approximation is strict on every arc. -/
theorem select (win : Wins) (p : Paths I) :
    ∃ r : Routing tail head I.source I.terminal,
      (∀ i a, (r i).flow a = 1 → (event p a).Nonempty) ∧
      ∀ a, |3*(r 0).flow a + 3*(r 1).flow a + 2*(r 2).flow a -
        ((event p a).card : ℤ)| < 3 := by
  obtain ⟨ρ,hr⟩ := I.dag
  obtain ⟨L,hs⟩ := sequence p hr univ (by simp)
  obtain ⟨i,j,k,hi,hj1,hj2,hk,hw⟩ := win L
  obtain ⟨q,r,z,hq,hr',hz,hf⟩ := hs i j k hw
  have hq' := hq.1
  have hr'' := hr'.1
  have hz' := hz.1
  clear hq hr' hz
  have h0 : label i = 0 := by simp [label,hi]
  have h1 : label j = 1 := by simp [label,not_lt.mpr hj1,hj2]
  have h2 : label k = 2 := by simp [label,not_lt.mpr hk,show ¬k.val < 3 by omega]
  generalize label i = a at h0 q hf hq'
  generalize label j = b at h1 r hf hr''
  generalize label k = c at h2 z hf hz'
  subst a b c
  refine ⟨Q2.JointFractional.triple (t := I.terminal) q r z,?_,fun a => hf a (mem_univ a)⟩
  intro l
  fin_cases l
  · exact hq'
  · exact hr''
  exact hz'


private theorem load_strict {u x : ℝ} (hu : 0 < u) {m : ℤ} {n : ℕ}
    (hm : |m - (n : ℤ)| < 3) (hn : |(n : ℝ) * u - x| < u) :
    |(m : ℝ) * u - x| < 3*u := by
  have h : |(m : ℝ) - (n : ℝ)| ≤ 2 := by
    exact_mod_cast (show |m - (n : ℤ)| ≤ 2 from by omega)
  have he := mul_le_mul_of_nonneg_right h hu.le
  rw [← abs_of_pos hu] at he
  rw [← abs_mul,sub_mul,abs_of_pos hu,abs_le] at he
  rw [abs_lt] at hn ⊢
  constructor <;> linarith

/-- The strict event theorem suffices for every tied instance of ratio
3:3:2, at arbitrary positive scale and with no terminal distinctness assumption. -/
theorem of_wins (win : Wins) (X : K3FractionalFlow tail head I)
    (tied : I.d1 = I.d2) (ratio : 2*I.d2 = 3*I.d3) :
    ∃ r : Routing tail head I.source I.terminal,
      (∀ i, Supported X.aggregate (r i)) ∧
      ∀ a, |routingLoad tail head I.demand r a - X.aggregate a| < I.d1 := by
  let u := I.d2 / 3
  have hu : 0 < u := div_pos I.d2_pos (by norm_num)
  have h₁ : I.d1 = 3*u := by unfold u; linarith
  have h₂ : I.d2 = 3*u := tied.symm.trans h₁
  have h₃ : I.d3 = 2*u := by unfold u; linarith
  obtain ⟨p,hp,err⟩ := rounded X hu h₁ h₂ h₃
  obtain ⟨r,hr,good⟩ := select win p
  refine ⟨r,fun i a ha => ?_,fun a => ?_⟩
  · obtain ⟨j,hj⟩ := hr i a ha
    exact hp j a (mem_filter.mp hj).2
  have h := load_strict hu (good a) (err a)
  push_cast at h
  rw [routingLoad,Fin.sum_univ_three]
  change |I.d1*((r 0).flow a : ℝ) + I.d2*((r 1).flow a : ℝ) +
    I.d3*((r 2).flow a : ℝ) - _| < _
  rw [h₁,h₂,h₃]
  convert h using 2
  ring

theorem final_good (win : Wins) (X : K3FractionalFlow tail head I)
    (tied : I.d1 = I.d2) (ratio : 2*I.d2 = 3*I.d3) : ∃ r, FinalGood tail head X r := by
  obtain ⟨r,_,h⟩ := of_wins win X tied ratio
  exact ⟨r,fun a => (h a).le⟩

/-- The larger first demand contributes at most its increase to the error.
Strictness and support therefore survive the transfer. -/
theorem larger (win : Wins) (X : K3FractionalFlow tail head I)
    (ratio : 2*I.d2 = 3*I.d3) :
    ∃ r : Routing tail head I.source I.terminal,
      (∀ i, Supported X.aggregate (r i)) ∧
      ∀ a, |routingLoad tail head I.demand r a - X.aggregate a| < I.d1 := by
  obtain ⟨r,hs,good⟩ := of_wins win (EqualTop.reduced X) rfl ratio
  refine ⟨r,fun i a ha => ?_,fun a => ?_⟩
  · have hh := hs i a ha
    rw [EqualTop.mass,ForcedFull.mass] at hh
    exact hh.trans_le (sub_le_self _ (mul_nonneg (sub_nonneg.mpr I.d2_le_d1)
      (X.normalized_nonneg 0 a)))
  have H := abs_lt.mp (good a)
  rw [EqualTop.mass,ForcedFull.mass,routingLoad,Fin.sum_univ_three] at H
  change -I.d2 < I.d2 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) +
      I.d3 * ((r 2).flow a : ℝ) - _ ∧
    I.d2 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) +
      I.d3 * ((r 2).flow a : ℝ) - _ < I.d2 at H
  have hl := mul_nonneg (sub_nonneg.mpr I.d2_le_d1) (X.normalized_nonneg 0 a)
  have hu := mul_le_mul_of_nonneg_left (X.windows.normalized_bounds 0 a).2
    (sub_nonneg.mpr I.d2_le_d1)
  rw [abs_lt,routingLoad,Fin.sum_univ_three]
  change -I.d1 < I.d1 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) +
      I.d3 * ((r 2).flow a : ℝ) - _ ∧
    I.d1 * ((r 0).flow a : ℝ) + I.d2 * ((r 1).flow a : ℝ) +
      I.d3 * ((r 2).flow a : ℝ) - _ < I.d1
  rcases (r 0).flow_eq_zero_or_one a with hq|hq <;> rw [hq] at H ⊢ <;>
    push_cast at H ⊢ <;> constructor <;> linarith [I.d2_le_d1]

theorem ratio_good (win : Wins) (X : K3FractionalFlow tail head I)
    (ratio : 2*I.d2 = 3*I.d3) : ∃ r, FinalGood tail head X r := by
  obtain ⟨r,_,h⟩ := larger win X ratio
  exact ⟨r,fun a => (h a).le⟩

end Msverify.K3.Eight
