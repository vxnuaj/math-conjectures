/-
Historical S2X words as the placement-specific fragment of FullWord.
Independent columns at the ordered positions are retained even if
the comparison shape reuses a variable name.
-/
import Msverify.K3.Q1.Earlier.Rows
import Msverify.K3.Q1.FullWord
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}

variable {ι : Type*} {key : Fin n → ι}

def slot (a : ι) : Letter → Word.Slot ι
  | z => .inl a
  | a1 => .inr (.entry (a,.a1))
  | a2 => .inr (.entry (a,.a2))
  | a3 => .inr (.entry (a,.a3))
  | b1 => .inr (.entry (a,.b1))
  | b2 => .inr (.entry (a,.b2))
  | thin => .inr (.exit (a,.thin))
  | mid => .inr (.exit (a,.mid))

def shape (p : Parameters) (w : Fin n → Letter) (key : Fin n → ι) : Word.Shape ι :=
  ⟨p,false,false,fun _ => true,List.ofFn fun i => slot (key i) (w i)⟩

def decode : Word.Slot ι → Letter
  | .inl _ => z
  | .inr (.entry (_,.a1)) => a1
  | .inr (.entry (_,.a2)) => a2
  | .inr (.entry (_,.a3)) => a3
  | .inr (.entry (_,.b1)) => b1
  | .inr (.entry (_,.b2)) => b2
  | .inr (.exit (_,.thin)) => thin
  | .inr (.exit (_,.mid)) => mid
  | .inr (.exit (_,.star)) => z

theorem reconstruction {q : Word.Shape ι} (hv : q.valid) (hpc : q.pc = false)
    (hs : q.src = false) (ht : ∀ i, q.term i = true) :
    q = shape q.p (fun i => decode (q.word.get i)) (fun i => Word.key (q.word.get i)) := by
  have hn : (q.word.map Word.stars).sum = 0 := by
    simpa [Word.Shape.valid,hpc,Word.Shape.nstar] using hv
  have hw : List.ofFn (fun i => slot (Word.key (q.word.get i)) (decode (q.word.get i))) =
      q.word := by
    have he (i : Fin q.word.length) :
        slot (Word.key (q.word.get i)) (decode (q.word.get i)) = q.word.get i := by
      have hmem : Word.stars (q.word.get i) ∈ q.word.map Word.stars :=
        List.mem_map.mpr ⟨_,List.get_mem _ i,rfl⟩
      have hz := List.single_le_sum (fun a _ => Nat.zero_le a) _ hmem
      rw [hn] at hz
      cases hi : q.word.get i with
      | inl a => rfl
      | inr atom =>
        cases atom with
        | entry pair => rcases pair with ⟨a,k⟩; cases k <;> rfl
        | exit pair =>
          rcases pair with ⟨a,k⟩
          cases k <;> first | rfl | (rw [hi] at hz; exact (by decide : ¬ (1 : ℕ) ≤ 0) hz |>.elim)
    rw [show (fun i => slot (Word.key (q.word.get i)) (decode (q.word.get i))) =
      q.word.get from funext he,List.ofFn_get]
  have ht' : q.term = fun _ => true := funext ht
  unfold shape
  rw [hw,← ht']
  cases q
  simp only at hpc hs ⊢
  rw [hpc,hs]

theorem shape_count :
    (shape p w key).valid ∧ ((shape p w key).balance : ℝ) = bal w univ := by
  constructor
  · simp only [shape,Word.Shape.valid,Word.Shape.nstar,Bool.false_eq_true,if_false,List.map_ofFn,
      List.sum_ofFn,Function.comp_apply]
    apply sum_eq_zero
    intro i _
    cases w i <;> rfl
  simp only [shape,Word.Shape.balance,List.map_ofFn,List.sum_ofFn,Function.comp_apply,Int.cast_sum,
    bal,cnt,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  cases w i <;> norm_num [slot,Word.raw,Word.atomRaw,Word.ExitKind.units,
    EntryKind.target,ta,tf,t,ex,km,A,B,out,bit]

theorem violation :
    (shape p w key).violation ↔ 4 ≤ bal w univ := by
  rw [← (shape_count (p := p) (key := key) (w := w)).2,Word.Shape.violation]
  have hi : (shape p w key).I = 3 := by rfl
  have hs : sourceBalance (shape p w key).src = 0 := by rfl
  rw [hi,hs,zero_add]
  norm_num
  norm_cast

theorem take_sum {α : Type*} (f : Fin n → α) (g : α → ℝ) (k : ℕ) :
    (((List.ofFn f).take k).map g).sum =
      ∑ i, if i.val < k then g (f i) else 0 := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [List.ofFn_succ,List.take_succ_cons,List.map_cons,List.sum_cons,ih,
        Fin.sum_univ_succ]
      simp

theorem signed_slot (a : ι) (x : Letter) (u : ι → ℝ) :
    Word.signed u (slot a x) = sign x*u a := by
  cases x <;> simp [Word.signed,slot,sign,out]

theorem take_net (e : Fin n) (u : ι → ℝ) :
    Word.net ((shape p w key).word.take (e.val+1)) u =
      net w (Iic e) (fun i => u (key i)) := by
  have hs : Iic e = univ.filter (fun i => i.val < e.val+1) := by
    ext i
    simp only [mem_Iic,mem_filter,mem_univ,true_and]
    omega
  simp only [shape,Word.net,take_sum,net,hs,sum_filter,signed_slot]

theorem total_net (u : ι → ℝ) :
    Word.net (shape p w key).word u = net w univ (fun i => u (key i)) := by
  simp [shape,Word.net,net,List.map_ofFn,List.sum_ofFn,Function.comp_def,signed_slot]

theorem relaxation {y : Word.Shape.Values ι} (hy : (shape p w key).Grouped y) :
    Feasible p w (fun i => y .pair (key i)) (fun i => y .third (key i)) := by
  have hm (i) : slot (key i) (w i) ∈ (shape p w key).word :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  have hp (i : Fin n) (g : Word.Shape.Group) :
      0 ≤ net w (Iic i) (fun j => y g (key j)) ∧
        net w (Iic i) (fun j => y g (key j)) ≤ (shape p w key).width g := by
    have h := hy.pre _ _ (List.take_append_drop (i.val+1) _).symm g
    rw [take_net,show (shape p w key).start g = 0 by rfl,neg_zero,sub_zero] at h
    exact h
  constructor
  · intro i
    have he : Word.key (slot (key i) (w i)) = key i := by cases w i <;> rfl
    have h1 := hy.boxes _ (hm i) .pair
    have h2 := hy.boxes _ (hm i) .third
    rw [he] at h1 h2
    exact ⟨h1.1,h1.2,h2⟩
  · intro i
    have h := hm i
    cases hx : w i <;> rw [hx,slot] at h
    · simp [localRow,A,B,out]
    all_goals first
      | have hh := hy.entry _ _ h
        simp [shape,Word.Shape.slack,EntryKind.isAnchor,EntryKind.target,div_eq_mul_inv] at hh
        simp [localRow,A,B,t,d,div_eq_mul_inv]
        linarith
      | have hh := hy.exit _ _ h
        simp [shape,Word.ExitKind.cost] at hh
        simp [localRow,A,B,out,km,bit,d]
        linarith
  · exact fun i _ => ⟨(hp i .pair).2,(hp i .third).2⟩
  · exact fun i _ => ⟨(hp i .pair).1,(hp i .third).1⟩
  have h1 := hy.last .pair
  have h2 := hy.last .third
  rw [total_net] at h1 h2
  simp [shape,Word.Shape.finish,Word.Shape.start,Word.Shape.credit,
    Word.Shape.demand] at h1 h2
  exact ⟨by unfold D; linarith,h2⟩

theorem Rows.excludes_full {q} (h : Rows p w q) (hx : q.pass) (x : Word.Shape.Flows ι) :
    ¬ (shape p w key).Full x := fun hf => h.excludes hx (relaxation hf.group)

end
end Msverify.K3.Q1.Earlier
