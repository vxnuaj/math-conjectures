/- Real reduced receipts D,w,b with w+b≤D and 2b≤D. -/
import Msverify.K3.Price.Sweep
import Msverify.K3.Price.Potential
import Msverify.K3.Price.Round

namespace Msverify.K3.Price
open Finset

variable {D b w : ℝ} {m h : ℤ} {F : ℝ → ℤ}

noncomputable def low (D b : ℝ) (m : ℤ) (x : ℝ) : ℤ :=
  if 2*D ≤ x then 2*m else if D+b ≤ x then m+1 else if D ≤ x then m else 0

noncomputable def high (D b : ℝ) (m : ℤ) (x : ℝ) : ℤ :=
  if x = 0 then 0 else if x ≤ b then 1 else if x ≤ D then m else
    if x ≤ D+b then m+1 else 2*m

theorem Potential.both (p : Potential D b w m h F) (hb : 0 < b) (hd : 2*b ≤ D)
    (hs : w+b ≤ D) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hn : z+x ≤ D+w+b) :
    low D b m x ≤ F (z+x) - F z ∧ F (z+x) - F z ≤ high D b m x := by
  have mono {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) : F a ≤ F c :=
    p.mono (show 0 ≤ a from ha) (show 0 ≤ c from ha.trans hac) hac
  have d := p.period z hz
  have dd : F (z+2*D) = F z + m + m := by
    rw [show z+2*D=z+D+D by ring,p.period (z+D) (by linarith),d]
  have db : F (z+(D+b)) = F (z+b) + m := by
    rw [show z+(D+b)=z+b+D by ring,p.period (z+b) (by linarith)]
  constructor
  · unfold low
    split
    · have := mono (a:=z+2*D) (c:=z+x) (by linarith) (by linarith)
      omega
    split
    · have := mono (a:=z+(D+b)) (c:=z+x) (by linarith) (by linarith)
      have := p.exact_step z hz (by linarith)
      omega
    split
    · have := mono (a:=z+D) (c:=z+x) (by linarith) (by linarith)
      omega
    exact sub_nonneg.mpr (mono hz (by linarith))
  have up {r : ℝ} (le : x ≤ r) : F (z+x) ≤ F (z+r) :=
    mono (by linarith) (by linarith)
  have step := p.small z hz
  unfold high
  split
  · rename_i e; rw [e,add_zero,sub_self]
  split
  · have := up (r:=b) (by assumption)
    omega
  split
  · have := up (r:=D) (by assumption)
    omega
  split
  · have := up (r:=D+b) (by assumption)
    omega
  have := up (r:=2*D) (by linarith)
  omega

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {s : V} {t : Fin 3 → V} {x : A → ℝ}

omit [Fintype V] [DecidableEq A] in
theorem supply_le (hx : FractionalMultiflow u v s t ![D,w,b] x)
    (hb : 0 < b) (hw : 0 < w) (hd : 2*b ≤ D) (y : V) :
    div u v x y ≤ if s = y then D+w+b else 0 := by
  rw [hx.2]
  simp [multiflowBalance,Fin.sum_univ_three,realEndpointBalance,eq_comm (a:=s)]
  split_ifs <;> linarith

omit [Fintype V] [DecidableEq A] in
theorem Potential.cuts (p : Potential D b w m h F)
    (hx : FractionalMultiflow u v s t ![D,w,b] x) (S : Finset V) :
    (∑ y ∈ S, intMultiflowBalance s t ![m,h,1] y) =
      F (if s ∈ S then D+w+b else 0) -
        F ((if s ∈ S then D+w+b else 0) - ∑ y ∈ S, div u v x y) := by
  have r (i j k : Prop) [Decidable i] [Decidable j] [Decidable k] :
      F ((if i then D else 0)+(if j then w else 0)+(if k then b else 0)) =
        (if i then m else 0)+(if j then h else 0)+(if k then 1 else 0) := by
    simpa using p.receipt (decide i) (decide j) (decide k)
  have rr : F (if s ∈ S then D+w+b else 0) = if s ∈ S then m+h+1 else 0 := by
    split
    · simpa using p.receipt true true true
    simpa using p.receipt false false false
  have a : (if s ∈ S then D+w+b else 0) - ∑ y ∈ S, div u v x y =
      (if t 0 ∈ S then D else 0)+(if t 1 ∈ S then w else 0)+(if t 2 ∈ S then b else 0) := by
    simp [hx.2,multiflowBalance,Fin.sum_univ_three,realEndpointBalance,
      sum_add_distrib,sum_sub_distrib]
  rw [a,rr,r]
  simp [intMultiflowBalance,Fin.sum_univ_three,endpointBalance,
    sum_add_distrib,sum_sub_distrib]

theorem properties (hm : 2 ≤ m)
    {y : ℝ} {a : ℤ} (p : low D b m y ≤ a ∧ a ≤ high D b m y) :
    0 ≤ a ∧ (y = 0 → a = 0) ∧ (y ≤ b → a ≤ 1) ∧ (y ≤ D → a ≤ m) ∧
    (y ≤ D+b → a ≤ m+1) ∧ (D ≤ y → m ≤ a) ∧
    (D+b ≤ y → m+1 ≤ a) ∧ (2*D ≤ y → 2*m ≤ a) := by
  obtain ⟨l,u⟩ := p
  unfold low at l
  unfold high at u
  have nn : 0 ≤ a := by split_ifs at l <;> omega
  refine ⟨nn,?_,?_,?_,?_,?_,?_,?_⟩
  · intro z; rw [if_pos z] at u; omega
  · intro z; split_ifs at u <;> omega
  · intro z; split_ifs at u <;> omega
  · intro z; split_ifs at u <;> omega
  · intro z; split_ifs at l <;> omega
  · intro z; split_ifs at l <;> omega
  intro z; rw [if_pos z] at l; exact l

theorem counts (dag : IsRankedDAG u v) (hb : 0 < b) (hw : 0 < w)
    (hd : 2*b ≤ D) (hs : w+b ≤ D) (hx : FractionalMultiflow u v s t ![D,w,b] x) :
    ∃ m h a, 2 ≤ m ∧ 1 ≤ h ∧ h < m ∧ Counts m h D b u v s t x a := by
  obtain ⟨m,h,F,p⟩ := potential hb hw hd hs
  have hn : 0 ≤ D+w+b := by linarith
  have le := supply_le hx hb hw hd
  let L e := low D b m (x e)
  let U e := high D b m (x e)
  have same (e) : L e ≤ U e := by
    have e0 := p.both hb hd hs (hx.1 e) (le_refl (0:ℝ))
      (by rw [zero_add]; exact max_entry hn hx.1 le dag e)
    exact e0.1.trans e0.2
  obtain ⟨a,box,bal⟩ := boundedTransshipment_of_cut u v same
    (intMultiflowBalance_sum s t ![m,h,1]) (by
      intro S
      rw [p.cuts hx S]
      exact sweep hn hx.1 le dag (fun e _ => p.both hb hd hs (hx.1 e)) S)
  have cond (e) := properties p.two (y:=x e) (a:=a e) (box e)
  exact ⟨m,h,a,p.two,p.lo,p.hi,bal,fun e => (cond e).1,fun e => (cond e).2.1,
    fun e => (cond e).2.2.1,fun e => (cond e).2.2.2.1,fun e => (cond e).2.2.2.2.1,
    fun e => (cond e).2.2.2.2.2.1,fun e => (cond e).2.2.2.2.2.2.1,fun e => (cond e).2.2.2.2.2.2.2⟩

theorem small (dag : IsRankedDAG u v) (nt : ∀ i, t i ≠ s)
    (hb : 0 < b) (hw : 0 < w) (hd : 2*b ≤ D) (hs : w+b ≤ D)
    (hx : FractionalMultiflow u v s t ![D,w,b] x) :
    ∃ p : Routing u v s t, (∀ i, Omit.Supported x (p i)) ∧
      ∀ e, |routingLoad u v ![D,D,b] p e - x e| < D := by
  obtain ⟨m,h,a,hm,lo,hi,C⟩ := counts dag hb hw hd hs hx
  apply C.route dag nt hm lo hi hb hd hx.1
  exact fun e => (max_entry (show 0 ≤ D+w+b by linarith) hx.1
    (supply_le hx hb hw hd) dag e).trans (by linarith)

end Msverify.K3.Price
