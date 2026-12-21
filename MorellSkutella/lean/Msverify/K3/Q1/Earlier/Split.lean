/-
Q1-12. Several disjoint blocks share exactly one full skeleton.
Splitting changes the right side even though the upgrades stay fixed.
-/
import Msverify.K3.Q1.Earlier.Master
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {l : Fin n} {xs : List (Finset (Fin n))}

def multi (p : Parameters) (w : Fin n → Letter) (l : Fin n) :
    List (Finset (Fin n)) → Table n
  | [] => t0 p w l
  | s :: rest => plus (multi p w l rest) (inc p w s)

theorem multi_rows (hl : LastEntry w l) (hs : ∀ s ∈ xs, Span w s) :
    Rows p w (multi p w l xs) := by
  induction xs with
  | nil => exact t0_rows hl
  | cons s xs ih =>
    exact .add (ih fun r hr => hs r (List.mem_cons_of_mem _ hr))
      (inc_rows (hs s (List.mem_cons_self ..)))

theorem multi_rhs :
    (multi p w l xs).rhs = R0 p w univ + (xs.map fun s => (inc p w s).rhs).sum := by
  induction xs with
  | nil => simp [multi,t0_rhs]
  | cons s xs ih => simp [multi,ih]; ring

theorem multi_outside {i : Fin n} (hs : ∀ s ∈ xs, i ∉ s) :
    (multi p w l xs).atSlot i = (t0 p w l).atSlot i := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have hi := hs s (List.mem_cons_self ..)
    have hx := ih fun r hr => hs r (List.mem_cons_of_mem _ hr)
    simp only [multi,plus,hx]
    simp [inc,plus,frame,slots,hi]

theorem multi_cols (hl : LastEntry w l) (hd : xs.Pairwise Disjoint) :
    (multi p w l xs).cols := by
  induction xs with
  | nil => exact t0_cols hl
  | cons s xs ih =>
    obtain ⟨hs,hx⟩ := List.pairwise_cons.mp hd
    intro i
    simp only [multi,plus]
    by_cases hi : i ∈ s
    · have hm : ∀ r ∈ xs, i ∉ r := fun r hr => disjoint_left.mp (hs r hr) hi
      rw [multi_outside hm]
      exact master_cols (p := p) (s := s) hl i
    simpa [(inc_outside hi).1,(inc_outside hi).2] using ih hx i

/-- Remove everything after the left upgrade through a gap exit e.
The retained pieces have the same entry upgrades if the omitted
interval has none. Zero entries and A1/A2 are allowed there. -/
theorem split_rhs (p : Parameters) (l : Fin n) {r : Finset (Fin n)} {i e b : Fin n}
    (hr : r ⊆ Iic i) (hi : i < e) (hb : e < b)
    (hgap : ∀ j ∈ Ioc i e, active (w j) = false) :
    (multi p w l [Iic i \ r,Iic b \ Iic e]).rhs - (master p w l (Iic b \ r)).rhs =
      p.beta*(1-cnt w (Ioc i e) ex) := by
  have he : Iic e ⊆ Iic b := Iic_subset_Iic.mpr hb.le
  have hi' : Iic i ⊆ Iic e := Iic_subset_Iic.mpr hi.le
  have hbr := hr.trans (hi'.trans he)
  have hprice : (∑ j ∈ Ioc i e, charge p (w j)) = p.beta * cnt w (Ioc i e) ex := by
    rw [cnt,mul_sum]
    apply sum_congr rfl
    intro j hj
    have h := hgap j hj
    cases hx : w j <;> simp [hx,charge,active,ex,n3,tf,bit,B] at h ⊢
  have hsid : Ioc i e = Iic e \ Iic i := by
    ext j
    simp [and_comm]
  rw [hsid,sum_sdiff_eq_sub hi'] at hprice
  rw [hsid,multi_rhs,master,plus_rhs,t0_rhs]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,inc_sum,
    sum_sdiff_eq_sub hr,sum_sdiff_eq_sub he,sum_sdiff_eq_sub hbr]
  linarith

/-- Two consecutive active entries in a span. Choose the actual last
exit in their open gap. No length, adjacency or purity of the gap
apart from these assumptions is required. -/
theorem split_gap (p : Parameters) (hl : LastEntry w l)
    {r : Finset (Fin n)} {i j b : Fin n}
    (hr : Restart w r) (hi : i ∉ r) (hb : out (w b) = false)
    (hli : active (w i) = true) (_hrj : active (w j) = true) (hj : j ≤ b)
    (hgap : ∀ k ∈ Ioo i j, active (w k) = false)
    (hex : ∃ k ∈ Ioo i j, out (w k) = true) :
    ∃ e ∈ Ioo i j, out (w e) = true ∧ (∀ k ∈ Ioo i j, out (w k) = true → k ≤ e) ∧
      Rows p w (master p w l (Iic b \ r)) ∧ (master p w l (Iic b \ r)).cols ∧
      Rows p w (multi p w l [Iic i \ r,Iic b \ Iic e]) ∧
      (multi p w l [Iic i \ r,Iic b \ Iic e]).cols ∧
      (multi p w l [Iic i \ r,Iic b \ Iic e]).rhs - (master p w l (Iic b \ r)).rhs =
        p.beta*(1-cnt w (Ioo i j) ex) := by
  let exits := (Ioo i j).filter fun k => out (w k) = true
  have hn : exits.Nonempty := by
    obtain ⟨k,hk,ho⟩ := hex
    exact ⟨k,mem_filter.mpr ⟨hk,ho⟩⟩
  let e := exits.max' hn
  obtain ⟨he,hx⟩ : e ∈ Ioo i j ∧ out (w e) = true := mem_filter.mp (max'_mem exits hn)
  obtain ⟨hie,hej⟩ := mem_Ioo.mp he
  have heb := hej.trans_le hj
  have hm (k) (hk : k ∈ Ioo i j) (ho : out (w k) = true) : k ≤ e :=
    le_max' exits k (mem_filter.mpr ⟨hk,ho⟩)
  have hs : Ioc i e ⊆ Ioo i j := by
    intro k hk
    rw [mem_Ioc] at hk
    exact mem_Ioo.mpr ⟨hk.1,hk.2.trans_lt hej⟩
  have hc : cnt w (Ioc i e) ex = cnt w (Ioo i j) ex := by
    apply sum_subset hs
    intro k hk hno
    have ho : out (w k) = false := Bool.eq_false_iff.mpr fun h =>
      hno (mem_Ioc.mpr ⟨(mem_Ioo.mp hk).1,hm k hk h⟩)
    simp [ex,bit,ho]
  have hr' : r ⊆ Iic i := by
    rcases hr with rfl | ⟨u,_,rfl⟩
    · exact empty_subset _
    exact Iic_subset_Iic.mpr (lt_of_not_ge fun h => hi (mem_Iic.mpr h)).le
  have he' : Iic e ⊆ Iic b := Iic_subset_Iic.mpr heb.le
  have hh := hr'.trans ((Iic_subset_Iic.mpr hie.le).trans he')
  have ho : out (w i) = false := by
    cases hw : w i <;> simp [hw,active,B,out] at hli ⊢
  have hleft : Span w (Iic i \ r) := ⟨i,r,ho,hr,hr',rfl⟩
  have hright : Span w (Iic b \ Iic e) := ⟨b,Iic e,hb,.inr ⟨e,hx,rfl⟩,he',rfl⟩
  have hfull : Span w (Iic b \ r) := ⟨b,r,hb,hr,hh,rfl⟩
  have hd : Disjoint (Iic i \ r) (Iic b \ Iic e) := by
    apply disjoint_left.mpr
    intro k hk hk'
    exact (mem_sdiff.mp hk').2 (mem_Iic.mpr ((mem_Iic.mp (mem_sdiff.mp hk).1).trans hie.le))
  refine ⟨e,he,hx,hm,master_rows hl hfull,master_cols hl,multi_rows hl ?_,
    multi_cols hl ?_,?_⟩
  · simp [hleft,hright]
  · simp [hd]
  rw [split_rhs p l hr' hie heb (fun k hk => hgap k (hs hk)),hc]

theorem split_sign (p : Parameters) {g : ℝ} :
    (p.beta*(1-g) < 0 ↔ 1 < g) ∧ (p.beta*(1-g) = 0 ↔ g = 1) := by
  constructor
  · rw [← mul_zero p.beta, mul_lt_mul_iff_right₀ p.beta_pos,sub_neg]
  rw [mul_eq_zero,or_iff_right p.beta_pos.ne',sub_eq_zero,eq_comm]

end
end Msverify.K3.Q1.Earlier
