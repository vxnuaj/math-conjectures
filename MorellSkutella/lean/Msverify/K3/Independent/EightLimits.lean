import Msverify.K3.Independent.EightGraph
import Msverify.Foundations.RealDecomposition

/-! Limits of the eight-position reduction with independent arc guarantees. -/

namespace Msverify.K3.Eight.Limits

open Finset Forward

variable {b x : ℝ} {E : Finset (Fin 8)}

/-- Every locally permissible triple on a single event would also satisfy
the actual discrepancy at demands 3,3,b. No restriction from other events. -/
def Safe (b x : ℝ) (E : Finset (Fin 8)) : Prop :=
  ∀ i j k, |weight E i j k - (E.card : ℤ)| < 3 →
    |load 3 b E i j k - x| ≤ 3

private theorem inside (h : 0 < E.card) : ∃ i, i ∈ E := card_pos.mp h

private theorem outside (h : E.card < 8) : ∃ i, i ∉ E := by
  by_contra! hn
  have he : E = univ := eq_univ_of_forall hn
  simp [he] at h

theorem Safe.low_three (h : Safe b x E) (hx : 3 < x) : 3 ≤ (E.card : ℝ) := by
  suffices 3 ≤ E.card by exact_mod_cast this
  by_contra! hlt
  obtain ⟨i,hi⟩ := outside (show E.card < 8 by omega)
  have hm := h i i i (by simp [weight,hi]; omega)
  simp only [load,hi,if_false,zero_add,abs_le] at hm
  linarith

theorem Safe.low_five (h : Safe b x E) (hb : 0 < b) (hx : 3+b < x) :
    5 ≤ (E.card : ℝ) := by
  have low : 3 ≤ E.card := by exact_mod_cast h.low_three (by linarith)
  suffices 5 ≤ E.card by exact_mod_cast this
  by_contra! hlt
  obtain ⟨i,hi⟩ := outside (show E.card < 8 by omega)
  obtain ⟨k,hk⟩ := inside (show 0 < E.card by omega)
  have hm := h i i k (by simp [weight,hi,hk,abs_lt]; omega)
  simp only [load,hi,hk,if_false,if_true,zero_add,abs_le] at hm
  linarith

theorem Safe.high_three (h : Safe b x E) (hb : 0 < b) (hx : x < 3) :
    (E.card : ℝ) ≤ 3 := by
  suffices E.card ≤ 3 by exact_mod_cast this
  by_contra! hlt
  obtain ⟨i,hi⟩ := inside (show 0 < E.card by omega)
  have bd : E.card ≤ 8 := by simpa using card_le_univ E
  by_cases hs : E.card < 8
  · obtain ⟨k,hk⟩ := outside hs
    have hm := h i i k (by simp [weight,hi,hk,abs_lt]; omega)
    simp only [load,hi,hk,if_true,if_false,add_zero,abs_le] at hm
    linarith
  have hm := h i i i (by simp [weight,hi,abs_lt]; omega)
  simp only [load,hi,if_true,abs_le] at hm
  linarith

theorem Safe.high_two (h : Safe b x E) (hb : b ≤ 3) (hx : x < b) (hp : 0 < b) :
    (E.card : ℝ) ≤ 2 := by
  have bd : E.card ≤ 3 := by exact_mod_cast h.high_three hp (hx.trans_le hb)
  suffices E.card ≤ 2 by exact_mod_cast this
  by_contra! hlt
  obtain ⟨i,hi⟩ := inside (show 0 < E.card by omega)
  obtain ⟨k,hk⟩ := outside (show E.card < 8 by omega)
  have hm := h i k i (by simp [weight,hi,hk,abs_lt]; omega)
  simp only [load,hi,hk,if_true,if_false,add_zero,abs_le] at hm
  linarith

/-- Each transfer has size n*h into the inner chain or m*h out of it.
The permitted slot counts have lower and upper bounds l,r, respectively. -/
structure Schedule (b : ℝ) where
  m : ℕ
  n : ℕ
  h : ℝ
  l : ℝ
  r : ℝ
  mp : 0 < m
  np : 0 < n
  hp : 0 < h
  cap : ((m : ℝ) + n - 1) * h ≤ 6+b
  gap : r * n < l * m
  lower : ∀ E, Safe b (n*h) E → l ≤ (E.card : ℝ)
  upper : ∀ E, Safe b (m*h) E → (E.card : ℝ) ≤ r

private theorem above (hb : 2 < b) (ht : b ≤ 3) : Nonempty (Schedule b) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(b-2))
  have big := (div_lt_iff₀ (by linarith : 0 < b-2)).mp hk
  let n := 3*k+1
  let m := 2*k+1
  have np : 0 < n := by unfold n; omega
  have mp : 0 < m := by unfold m; omega
  have nr : 0 < (n : ℝ) := by exact_mod_cast np
  have mr : 0 < (m : ℝ) := by exact_mod_cast mp
  have L : (3:ℝ) * m = 2 * n + 1 := by unfold m n; push_cast; ring
  have gap : (3:ℝ)*m < b*n := by
    rw [L]
    have nk : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by unfold n; omega)
    linarith [mul_le_mul_of_nonneg_right nk (show 0 ≤ b-2 by linarith)]
  have pos : 0 < (m : ℝ) + n - 1 := by
    have : 1 ≤ (m : ℝ) := by exact_mod_cast mp
    linarith
  have cap : 3*((m : ℝ)+n-1) < (6+b)*n := by linarith
  obtain ⟨h,h₁,h₂⟩ := exists_between (lt_min
    ((div_lt_div_iff₀ nr mr).mpr gap) ((div_lt_div_iff₀ nr pos).mpr cap))
  obtain ⟨hh,hc⟩ := lt_min_iff.mp h₂
  refine ⟨m,n,h,3,2,mp,np,(div_pos (by norm_num) nr).trans h₁,?_,by linarith,?_,?_⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ pos).mp hc).le
  · exact fun E he => he.low_three (by rw [mul_comm]; exact (div_lt_iff₀ nr).mp h₁)
  exact fun E he => he.high_two ht (by rw [mul_comm]; exact (lt_div_iff₀ mr).mp hh) (by linarith)

private theorem below (hb : 0 < b) (ht : b < 2) : Nonempty (Schedule b) := by
  let d := 2-b
  have dp : 0 < d := by unfold d; linarith
  have small : d < 2 := by unfold d; linarith
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 1 < (3*(k:ℝ)+2)*d :=
    (exists_nat_gt (1/d)).imp fun k h => by
      have := (div_lt_iff₀ dp).mp h
      nlinarith
  let i := Nat.find (show ∃ k : ℕ, 1 < (3*(k:ℝ)+2)*d from ⟨k,hk⟩)
  have lo : 1 < (3*(i:ℝ)+2)*d :=
    Nat.find_spec (show ∃ k : ℕ, 1 < (3*(k:ℝ)+2)*d from ⟨k,hk⟩)
  have hi : (3*(i:ℝ)+2)*d ≤ 4 := by
    by_cases h : i = 0
    · rw [h]; push_cast; linarith
    have hm := Nat.find_min (show ∃ k : ℕ, 1 < (3*(k:ℝ)+2)*d from ⟨k,hk⟩)
      (show i-1 < i by omega)
    push Not at hm
    rw [Nat.cast_sub (show 1 ≤ i by omega)] at hm
    push_cast at hm
    have : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
    nlinarith
  let m := 3*i+2
  let n := 5*i+3
  have np : 0 < n := by unfold n; omega
  have mp : 0 < m := by unfold m; omega
  have nr : 0 < (n : ℝ) := by exact_mod_cast np
  have mr : 0 < (m : ℝ) := by exact_mod_cast mp
  have L : (3:ℝ) * n = 5 * m - 1 := by unfold m n; push_cast; ring
  have ml : 1 < m*d := by unfold m; push_cast; exact lo
  have mh : m*d ≤ 4 := by unfold m; push_cast; exact hi
  unfold d at ml mh
  have gap : (3+b)*m < 3*n := by linarith
  obtain ⟨h,h₁,h₂⟩ := exists_between ((div_lt_div_iff₀ nr mr).mpr gap)
  refine ⟨m,n,h,5,3,mp,np,(div_pos (by linarith) nr).trans h₁,?_,by linarith,?_,?_⟩
  · have pos : 0 < (m : ℝ) + n - 1 := by
      have : 1 ≤ (m : ℝ) := by exact_mod_cast mp
      linarith
    apply le_trans (mul_le_mul_of_nonneg_left h₂.le pos.le)
    rw [← mul_div_assoc,div_le_iff₀ mr]
    linarith
  · exact fun E he => he.low_five hb (by rw [mul_comm]; exact (div_lt_iff₀ nr).mp h₁)
  exact fun E he => he.high_three hb (by rw [mul_comm]; exact (lt_div_iff₀ mr).mp h₂)

theorem schedule (hb : 0 < b) (ht : b ≤ 3) (ne : b ≠ 2) : Nonempty (Schedule b) := by
  rcases lt_or_gt_of_ne ne with h|h
  · exact below hb h
  exact above h ht


namespace Schedule

variable (P : Schedule b)

def len := P.m + P.n

theorem len_pos : 0 < P.len := Nat.add_pos_right _ P.np

def stock (i : ℕ) : ℕ := (i*P.n) % P.len

theorem stock_zero : P.stock 0 = 0 := by simp [stock]

theorem stock_end : P.stock P.len = 0 := by simp [stock]

theorem stock_lt (i) : P.stock i < P.len := Nat.mod_lt _ P.len_pos

theorem stock_step (i) :
    (P.stock (i+1) : ℝ) = if P.stock i < P.m then P.stock i + (P.n:ℝ)
      else P.stock i - (P.m:ℝ) := by
  have h : P.stock (i+1) = (P.stock i + P.n) % P.len := by
    simp [stock,add_mul,Nat.mod_add_mod]
  rw [h]
  have hi := P.stock_lt i
  unfold len at hi ⊢
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    push_cast
    rfl
  rename_i hn
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [show P.stock i + P.n - (P.m + P.n) = P.stock i - P.m by omega,
    Nat.cast_sub (not_lt.mp hn)]

theorem stock_cap (i) : P.stock i * P.h ≤ 6+b := by
  apply le_trans _ P.cap
  apply mul_le_mul_of_nonneg_right _ P.hp.le
  have hi : P.stock i + 1 ≤ P.m + P.n := P.stock_lt i
  have hr : (P.stock i : ℝ) + 1 ≤ P.m + (P.n : ℝ) := by exact_mod_cast hi
  linarith

abbrev Vertex := (Fin (P.len + 1) × Bool) ⊕ Fin 3
abbrev Arc := (Fin P.len × Fin 3) ⊕ Fin 3

def inner (j : Fin (P.len+1)) : P.Vertex := .inl (j,true)
def outer (j : Fin (P.len+1)) : P.Vertex := .inl (j,false)
def sink (k : Fin 3) : P.Vertex := .inr k

/-- Arc 0 transfers at the current stage. Arcs 1 and 2 carry the
post-transfer amounts to the next stage inside and outside the cut. -/
def tail : P.Arc → P.Vertex
  | .inl (j,k) => if k = 0 then
        (if P.stock j < P.m then P.outer j.castSucc else P.inner j.castSucc)
      else if k = 1 then P.inner j.castSucc else P.outer j.castSucc
  | .inr _ => P.outer (Fin.last _)

def head : P.Arc → P.Vertex
  | .inl (j,k) => if k = 0 then
        (if P.stock j < P.m then P.inner j.castSucc else P.outer j.castSucc)
      else if k = 1 then P.inner j.succ else P.outer j.succ
  | .inr k => P.sink k

def rank : P.Vertex → ℕ
  | .inl (j,t) => 2*j.val + if (P.stock j < P.m ↔ t = true) then 1 else 0
  | .inr _ => 2*P.len + 2

theorem dag : IsRankedDAG P.tail P.head := by
  refine ⟨P.rank,?_⟩
  rintro (⟨j,k⟩|k)
  · fin_cases k <;> simp [tail,head,inner,outer,rank] <;> split_ifs <;> simp [*]
      <;> omega
  simp [tail,head,outer,sink,rank]
  split <;> omega

def demand (b : ℝ) (k : Fin 3) : ℝ := if k = 2 then b else 3

def instanceOf (hb : 0 < b) (ht : b ≤ 3) : K3Instance P.tail P.head where
  source := P.outer 0
  terminal := P.sink
  demand := demand b
  dag := P.dag
  terminal_ne_source := by intro i; simp [sink,outer]
  demand_pos := by intro i; unfold demand; split <;> linarith
  demand_order₁₂ := le_rfl
  demand_order₂₃ := ht

noncomputable def mass : P.Arc → ℝ
  | .inl (j,k) => if k = 0 then
        (if P.stock j < P.m then P.n*P.h else P.m*P.h)
      else if k = 1 then P.stock (j.val+1)*P.h else 6+b-P.stock (j.val+1)*P.h
  | .inr k => demand b k

private theorem nn (hb : 0 < b) (a) : 0 ≤ P.mass a := by
  rcases a with ⟨j,k⟩|k
  · simp only [mass]
    split_ifs <;> first | exact sub_nonneg.mpr (P.stock_cap _) |
      exact mul_nonneg (Nat.cast_nonneg _) P.hp.le
  simp only [mass,demand]
  split <;> linarith

private noncomputable def value (v : P.Vertex) (j : Fin (P.len+1)) : ℝ :=
  (if v = P.inner j then P.stock j*P.h else 0) +
  (if v = P.outer j then 6+b-P.stock j*P.h else 0)

private theorem stage (v : P.Vertex) (j : Fin P.len) :
    (∑ k : Fin 3, realEndpointBalance (P.tail (.inl (j,k))) (P.head (.inl (j,k)))
      (P.mass (.inl (j,k))) v) = P.value v j.castSucc - P.value v j.succ := by
  simp [Fin.sum_univ_three,tail,head,mass,value,realEndpointBalance,P.stock_step]
  split_ifs <;> ring

private theorem telescope {N : ℕ} (f : Fin (N+1) → ℝ) :
    (∑ j : Fin N, (f j.castSucc - f j.succ)) = f 0 - f (Fin.last N) := by
  rw [sum_sub_distrib]
  linarith [Fin.sum_univ_castSucc f,Fin.sum_univ_succ f]

theorem valid (hb : 0 < b) :
    FractionalMultiflow P.tail P.head (P.outer 0) P.sink (demand b) P.mass := by
  refine ⟨P.nn hb,fun v => ?_⟩
  have eq : div P.tail P.head P.mass v =
      ∑ a, realEndpointBalance (P.tail a) (P.head a) (P.mass a) v := by
    simp only [div,sum_filter,realEndpointBalance,sum_sub_distrib,eq_comm]
  rw [eq,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp_rw [P.stage]
  rw [telescope]
  simp [value,P.stock_zero,P.stock_end,multiflowBalance,Fin.sum_univ_three,
    tail,head,mass,demand,realEndpointBalance]
  split_ifs <;> ring


def region : Finset P.Vertex :=
  univ.filter fun v => (match v with
    | .inl (_,t) => t
    | .inr _ => false) = true

abbrev transfer (j : Fin P.len) : P.Arc := .inl (j,0)

private theorem crossing (y : P.Arc → ℤ) :
    (∑ j : Fin P.len, if P.stock j < P.m then y (P.transfer j) else -y (P.transfer j)) =
      (∑ a ∈ inCut P.tail P.head P.region, y a) -
      (∑ a ∈ outCut P.tail P.head P.region, y a) := by
  simp only [inCut,outCut,sum_filter,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have irrelevant (k : Fin 3) : P.head (.inr k) ∉ P.region ∧ P.tail (.inr k) ∉ P.region := by
    simp [head,tail,region,outer,sink]
  simp only [fun k => (irrelevant k).1,fun k => (irrelevant k).2,
    and_false,false_and,if_false,sum_const_zero,add_zero,← sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  by_cases h : P.stock j < P.m <;>
    simp [Fin.sum_univ_three,transfer,tail,head,h,region,inner,outer]

private theorem through {k : Fin 3}
    (p : DirectedPath P.tail P.head (P.outer 0) (P.sink k)) :
    (∑ j : Fin P.len, if P.stock j < P.m then p.flow (P.transfer j)
      else -p.flow (P.transfer j)) = 0 := by
  rw [P.crossing]
  have h := crossing_identity P.tail P.head p.flow P.region
  simp only [p.div_flow,sum_endpointBalance] at h
  have ho : P.outer 0 ∉ P.region := by simp [region,outer]
  have hk : P.sink k ∉ P.region := by simp [region,sink]
  rw [if_neg ho,if_neg hk] at h
  omega

variable {P}

private theorem balance {hb : 0 < b} {ht : b ≤ 3} (p : Paths (P.instanceOf hb ht)) :
    (∑ j : Fin P.len, if P.stock j < P.m then ((event p (P.transfer j)).card : ℝ)
      else -((event p (P.transfer j)).card : ℝ)) = 0 := by
  have count (a) : ((event p a).card : ℝ) = ∑ i, ((p i).flow a : ℝ) := by
    rw [event,← sum_boole]
    refine sum_congr rfl (fun i _ => ?_)
    rcases (p i).flow_eq_zero_or_one a with h|h <;> simp [h]
  have signed (j : Fin P.len) :
      (if P.stock j < P.m then ((event p (P.transfer j)).card : ℝ)
        else -((event p (P.transfer j)).card : ℝ)) =
      ∑ i, (if P.stock j < P.m then ((p i).flow (P.transfer j) : ℝ)
        else -((p i).flow (P.transfer j) : ℝ)) := by
    rw [count]
    split <;> simp [*]
  simp_rw [signed]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have h := P.through (k := label i) (p i)
  exact_mod_cast h

theorem impossible {hb : 0 < b} {ht : b ≤ 3} (p : Paths (P.instanceOf hb ht)) :
    ¬ ∀ a, Safe b (P.mass a) (event p a) := by
  intro all
  let y (j : Fin P.len) := ((event p (P.transfer j)).card : ℝ)
  let step (j : Fin P.len) := if P.stock j < P.m then y j else -y j
  let z (i : Fin (P.len+1)) := (P.stock i : ℝ)
  have pos (j : Fin P.len) : (P.l+P.r)*(z j.succ-z j.castSucc) <
      ((P.m:ℝ)+P.n)*step j := by
    have hv := all (P.transfer j)
    simp only [transfer,mass,if_true] at hv
    simp only [z,Fin.val_succ,Fin.val_castSucc,P.stock_step,step]
    have nn : 0 ≤ (P.m:ℝ) + P.n := by positivity
    split
    · rename_i h
      rw [if_pos h] at hv
      have hl : P.l ≤ y j := P.lower _ hv
      linarith only [P.gap,mul_le_mul_of_nonneg_left hl nn]
    rename_i h
    rw [if_neg h] at hv
    have hu : y j ≤ P.r := P.upper _ hv
    linarith only [P.gap,mul_le_mul_of_nonneg_left hu nn]
  have ex : Nonempty (Fin P.len) := ⟨⟨0,P.len_pos⟩⟩
  have hsum := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun j _ => pos j
  have net : ∑ j, step j = 0 := balance p
  have tel : ∑ j : Fin P.len, (z j.succ - z j.castSucc) = z (Fin.last _) - z 0 := by
    rw [sum_sub_distrib]
    linarith [Fin.sum_univ_castSucc z,Fin.sum_univ_succ z]
  rw [← mul_sum,← mul_sum,net,tel] at hsum
  simp [z,P.stock_zero,P.stock_end] at hsum


variable (P)

theorem example_flow (hb : 0 < b) (ht : b ≤ 3) :
    ∃ X : K3FractionalFlow P.tail P.head (P.instanceOf hb ht),
      X.aggregate = P.mass := by
  obtain ⟨f,hf,he⟩ := FractionalMultiflow.exists_pathDecomposition P.tail P.head
    (P.valid hb) P.dag (P.instanceOf hb ht).terminal_ne_source
    (fun i => ((P.instanceOf hb ht).demand_pos i).le)
  have flow (i) := PathDecomposition.realSTFlow P.tail P.head (hf i)
  exact ⟨⟨f,fun i => (flow i).1,fun i => (flow i).2⟩,funext he⟩

end Schedule

/-- Only the single-event implication is tested. There is no requirement
that the reference paths preserve the support of X. -/
def Universal (b : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (I : K3Instance u v) (X : K3FractionalFlow u v I),
    Function.Injective I.terminal → I.d1 = 3 → I.d2 = 3 → I.d3 = b →
    ∃ p : Paths I, ∀ a, Safe b (X.aggregate a) (event p a)

theorem negative (hb : 0 < b) (ht : b ≤ 3) (ne : b ≠ 2) : ¬ Universal b := by
  intro H
  obtain ⟨P⟩ := schedule hb ht ne
  obtain ⟨X,eq⟩ := P.example_flow hb ht
  have hi : Function.Injective (P.instanceOf hb ht).terminal :=
    fun _ _ h => Sum.inr.inj h
  obtain ⟨p,hp⟩ := H P.Vertex P.Arc P.tail P.head (P.instanceOf hb ht) X hi rfl rfl rfl
  rw [eq] at hp
  exact Schedule.impossible p hp

private theorem safe_two (hx : |(E.card : ℝ) - x| < 1) : Safe 2 x E := by
  intro i j k h
  have eq : load 3 2 E i j k = (weight E i j k : ℝ) := by
    unfold load weight
    split_ifs <;> norm_num
  have hle : |(weight E i j k : ℝ) - (E.card : ℝ)| ≤ 2 := by
    exact_mod_cast (show |weight E i j k - (E.card : ℤ)| ≤ 2 from by omega)
  rw [eq,abs_le]
  rw [abs_le] at hle
  rw [abs_lt] at hx
  constructor <;> linarith

theorem positive : Universal 2 := by
  intro V A _ _ _ _ u v I X _ h₁ h₂ h₃
  obtain ⟨p,_,hp⟩ := rounded X (u := 1) (by norm_num)
    (by simpa using h₁) (by simpa using h₂) (by simpa using h₃)
  exact ⟨p,fun a => safe_two (by simpa using hp a)⟩

theorem sharp (hb : 0 < b) (ht : b ≤ 3) : Universal b ↔ b = 2 := by
  exact ⟨fun h => Classical.byContradiction fun ne => negative hb ht ne h,fun h => h.symm ▸ positive⟩

end Msverify.K3.Eight.Limits
