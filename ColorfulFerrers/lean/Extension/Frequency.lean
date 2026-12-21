import Extension.PairBound
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

def coeff (d : ℕ) : ℝ := 3 * 2^(d-1) - 2

theorem coeff_nn (d : ℕ) : 1 ≤ coeff d := by
  unfold coeff
  linarith [one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := d-1)]

theorem coeff_succ {d : ℕ} (hd : 1 ≤ d) :
    coeff (d+1) = 2*(coeff d+1) := by
  unfold coeff
  rw [Nat.add_sub_cancel,show (2:ℝ)^d = 2^(d-1)*2 from by rw [← pow_succ,Nat.sub_add_cancel hd]]
  ring

theorem frequency (hw : full w) (s : Finset I) (P : Rel V)
    (hs : Supported s P) (hp : 0 < minor w o s P) :
    failure w s P ≤ coeff s.card * deficit w o s P := by
  induction s using Finset.strongInductionOn generalizing P with
  | _ s ih =>
    by_cases small : s.card ≤ 1
    · rw [failed_zero _ small]
      exact mul_nonneg (zero_le_one.trans (coeff_nn _)) (deficit_nn _ _ hp)
    obtain ⟨k,hk⟩ := card_pos.mp (by omega : 0 < s.card)
    let t := s.erase k
    let C := coeff t.card
    have n : s.card = t.card + 1 := by simp only [t,card_erase_of_mem hk];omega
    have ht : 1 ≤ t.card := by omega
    have hc : 1 ≤ C := coeff_nn _
    let A := fun a => atLabel k a P
    let L := fun a => deficit w o t (A a)
    let b := fun a b => prob w (fun x y => failed s P (update x k a) (update y k b))
    have ha (a) : 0 < minor w o t (A a) := slice_pos w o hk hp _
    have ll (a) : 0 ≤ L a := deficit_nn w o (ha a)
    have su (a) : Supported t (A a) := sup_at hs k a
    have ind : ∀ Q, Supported t Q → 0 < minor w o t Q → failure w t Q ≤ C * deficit w o t Q :=
      ih t (erase_ssubset hk)
    have sub (a) : failure w t (A a) ≤ C * L a := ind _ (su a) (ha a)
    unfold failure
    rw [cond w hw k,n,coeff_succ ht]
    refine aggregate (w.p k) L b (excess w o s P k) C _ (zero_le_one.trans hc)
      (fun a => (w.pos k a).le) (hw k) ll ?_ ?_ ?_ (budget w o hk hp)
    · intro a
      have h := (mul_pos (ha a) (ha a)).ne'
      unfold excess charge
      rw [repeat_step,repeat_step,div_self h,sub_self]
    · intro a
      refine le_trans ?_ (sub a)
      unfold b failure prob
      refine sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg (wt_nn w _) (wt_nn w _))
      have := repeat_fail hs hk a x y
      split_ifs <;> norm_num
      tauto
    intro a c _
    have u := union_bound w (fun x y => failed s P (update x k a) (update y k c))
      (fun x y => failed t (A a) x y ∨ failed t (A c) x y)
      (folded o t (A a) (A c)) (split_fail o hs hk a c)
    have v := union_bound w (fun x y => failed t (A a) x y ∨ failed t (A c) x y)
      (failed t (A a)) (failed t (A c)) (fun _ _ h => h)
    have g : prob w (folded o t (A a) (A c)) ≤
        (C+1) * (L a + L c + unionCost w o t (A a) (A c)) := by
      rcases ht.eq_or_lt with e|e
      · have eq : C = 1 := by unfold C coeff;rw [← e];norm_num
        rw [eq,show (1:ℝ)+1 = 2 by norm_num]
        apply (folded_one w o hw _ _ e.symm (ha a) (ha c) (su a) (su c)).trans
        linarith [ll a,ll c]
      have hh : 2 ≤ C := by
        unfold C
        rw [← Nat.sub_add_cancel (show 1 ≤ t.card by omega),coeff_succ (by omega)]
        linarith [coeff_nn (t.card-1)]
      exact folded_bound w o hw _ _ (ha a) (ha c) C hh ind (su a) (su c)
    apply (u.trans (add_le_add (v.trans (add_le_add (sub a) (sub c))) g)).trans_eq
    change C*L a + C*L c + (C+1)*(L a+L c+unionCost w o t (A a) (A c)) =
      (2*C+1)*(L a+L c) + (C+1)*unionCost w o t (A a) (A c)
    ring

theorem linear (hw : full w) (P : Rel V) (h : 0 < Hbox w o univ P) :
    failure w univ P ≤ (coeff (Fintype.card I)+1) * (1 - minor w o univ P / Hbox w o univ P) := by
  have b := cap w hw (failed univ P)
  have hc := coeff_nn (Fintype.card I)
  rcases (D_nn w o univ P).eq_or_lt with e|e
  · rw [← e,zero_div,sub_zero,mul_one]
    exact b.trans (by linarith)
  have su : Supported univ P := fun x y g => by
    rw [show x = y from funext fun j => g j (mem_univ _)]
  apply capped b (zero_le_one.trans hc) (div_pos e h) ((div_le_one h).mpr (kernel_bound o _ _ _))
  simpa only [card_univ,failure,deficit] using frequency w o hw univ P su e

variable [∀ i, Nonempty (V i)]
theorem random_box (z : ∀ i, V i → ℝ) (hz : ∀ i a, 0 < z i a) (P : Rel V)
    (h : 0 < density (normal z hz) o univ P) :
    failure (normal z hz) univ P ≤
      (3 * 2^(Fintype.card I-1) - 1) * (1 - ratio z P / density (normal z hz) o univ P) := by
  have hw : full (normal z hz) := by
    intro j
    simp only [normal,← sum_div,div_self (sum_pos (fun a _ => hz j a) univ_nonempty).ne']
  have le := linear (normal z hz) o hw P (by rw [Hbox_eq];exact h)
  rw [← bridge z hz o,Hbox_eq,coeff,show (3:ℝ)*2^(Fintype.card I-1)-2+1 =
    3*2^(Fintype.card I-1)-1 by ring] at le
  exact le


def edits (p : Law V) (S T : Rel V) :=
  ∑ x, if S x ↔ T x then (0:ℝ) else wt p x

def Removal (d : ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ {V : Fin d → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a) (P : Rel V),
      failure (normal w hw) univ P < η →
        ∃ T : Rel V, Ample univ T ∧ edits (normal w hw) P T < ε

theorem stability_of_removal {d : ℕ} (rem : Removal d) (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ {V : Fin d → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Nonempty (V i)] (w : ∀ i, V i → ℝ) (hw : ∀ i a, 0 < w i a)
    (o : Point V) (P : Rel V), 0 < density (normal w hw) o univ P →
      1 - ratio w P / density (normal w hw) o univ P < δ →
        ∃ T : Rel V, Ample univ T ∧ edits (normal w hw) P T < ε := by
  obtain ⟨η,hη,repair⟩ := rem ε he
  have g : 0 < (3:ℝ)*2^(d-1)-1 := by
    have h := coeff_nn d
    unfold coeff at h
    linarith
  refine ⟨_,div_pos hη g,?_⟩
  intro V _ _ _ z hz o P hp h
  have le := random_box o z hz P hp
  rw [Fintype.card_fin] at le
  exact repair z hz P (le.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ g).mp h)))

end Ferrers.Stab
