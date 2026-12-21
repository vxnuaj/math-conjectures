import Ferrers.Assembly
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

theorem empty_values (s : Finset I) :
    minor w o s (fun _ => False) = 1 ∧ Hbox w o s (fun _ => False) = 1 := by
  constructor
  · have aux (Q : Rel V) (h : ∀ x, ¬Q x) : minor w o s Q = 1 := by
      letI : IsEmpty ↥((grid o s).filter Q) := ⟨fun x => h _ (mem_filter.mp x.property).2⟩
      exact det_isEmpty
    exact aux _ (fun _ h => h)
  · simp [Hbox,lineMass]

theorem keep_labels (hi : i ∈ s) (hp : 0 < Hbox w o s P) (L : Finset (V i)) :
    let F : Rel V := fun x => x i ∈ L ∧ P x
    0 < Hbox w o s F ∧ minor w o s P / Hbox w o s P ≤ minor w o s F / Hbox w o s F := by
  let dec : DecidableEq (V i) := inferInstance
  let lo := LinearOrder.lift' (Fintype.equivFin (V i)) (Fintype.equivFin _).injective
  letI ord : LinearOrder (V i) := { lo with
    toDecidableEq := dec
    compare_eq_compareOfLessAndEq := by
      intro a b
      have h := @LinearOrder.compare_eq_compareOfLessAndEq _ lo a b
      convert h using 2 }
  let F : Rel V := fun x => x i ∈ L ∧ P x
  let t := s.erase i
  let S := pieces o t i
  let D := fun Q a => minor w o t (atLabel i a Q)
  let H := fun Q a => Hbox w o t (atLabel i a Q)
  let p := w.p i
  let q := fun j => if j ∈ L then p j else 0
  let G := w.gram t id
  have hg : G.PosSemidef := w.gram_psd t id
  have hn : i ∉ t := notMem_erase _ _
  have ed (Q : Rel V) : minor w o s Q = (stack p (S Q) G).det := by
    let e := glueEquiv o t i hn Q
    let sub := fun x : ((grid o (insert i t)).filter Q) => x.val
    have eq : stack p (S Q) G = (w.gram (insert i t) sub).submatrix e e := by
      ext ⟨a,x⟩ ⟨b,y⟩
      exact (kernel_insert t i w hn x.val y.val a b).symm
    rw [eq,det_submatrix_equiv_self]
    change minor w o s Q = minor w o (insert i t) Q
    rw [show insert i t = s from insert_erase hi]
  have eh (Q) : Hbox w o s Q = (∏ a, H Q a) * vert (S Q) p := by
    conv_lhs => rw [← insert_erase hi]
    exact H_split o t i w hn Q
  have same (a) (h : a ∈ L) : atLabel i a F = atLabel i a P := by
    funext x; simp [atLabel,F,h]
  have gone (a) (h : a ∉ L) : atLabel i a F = fun _ => False := by
    funext x; simp [atLabel,F,h]
  have es (a) (h : a ∈ L) : S F a = S P a := by unfold S pieces;rw [same a h]
  have ez (a) (h : a ∉ L) : S F a = ∅ := by unfold S pieces;rw [gone a h];simp
  have ef (a) (h : a ∉ L) : D F a = 1 ∧ H F a = 1 := by
    unfold D H;rw [gone a h];exact empty_values w o t
  have el (x) : load (S P) q x = load (S F) p x := by
    refine sum_congr rfl fun a _ => ?_
    by_cases m : a ∈ L
    · simp [es a m,q,m]
    · simp [ez a m,q,m]
  have ev : vert (S P) q = vert (S F) p := prod_congr rfl fun x _ => by rw [el]
  obtain ⟨hh,hl⟩ := split_pos w o hi hp
  have hq (a) : 0 ≤ q a := by unfold q;split <;> [exact (w.pos _ _).le;exact le_rfl]
  have le (a) : q a ≤ p a := by unfold q;split <;> [exact le_rfl;exact (w.pos _ _).le]
  have hv : 0 < vert (S F) p := ev ▸ vert_pos (S P) q fun x => (load_le _ le x).trans_lt (hl x)
  have hf (a) : 0 < H F a := by
    by_cases m : a ∈ L
    · unfold H;rw [same a m];exact hh _
    rw [(ef a m).2];exact one_pos
  have pos : 0 < Hbox w o s F := by rw [eh];exact mul_pos (prod_pos fun a _ => hf a) hv
  refine ⟨pos,?_⟩
  by_cases z : minor w o s P = 0
  · rw [z,zero_div];exact div_nonneg (D_nn w o s F) pos.le
  have ps := stack_psd _ hg (S P) p (fun a => (w.pos i a).le) (w.total i)
  have hd : 0 < ∏ a, D P a := by
    have ep := (D_nn w o s P).lt_of_ne (Ne.symm z)
    rw [ed] at ep
    exact pos_of_mul_pos_left (ep.trans_le (stack_bound (S P) p (fun a => (w.pos i a).le)
      (w.total i) G hg ps)) (vert_pos _ _ hl).le
  obtain ⟨W,hw⟩ := gram_root G hg
  have volD (Q a) : vol W (S Q a) = D Q a := by rw [vol,hw];rfl
  have fr (Q) (h : ∀ a, D Q a ≠ 0) (a) : Free W (S Q a) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    change vol W (S Q a) ≠ 0
    rw [volD];exact h _
  have nz (a) : D P a ≠ 0 := fun he => hd.ne' (prod_eq_zero (mem_univ a) he)
  have nf (a) : D F a ≠ 0 := by
    by_cases m : a ∈ L
    · unfold D;rw [same a m];exact nz _
    rw [(ef a m).1];exact one_ne_zero
  have mixeq : mix (fun a => spanP W (S P a)) q = mix (fun a => spanP W (S F a)) p := by
    refine sum_congr rfl fun a _ => ?_
    by_cases m : a ∈ L
    · simp [es a m,q,m]
    dsimp only
    rw [ez a m,show q a = 0 by simp [q,m],zero_smul]
    have e : spanP W ∅ = 0 := by ext;simp [spanP,proj,Matrix.mul_apply]
    rw [e,smul_zero]
  let Z := (1 - mix (fun a => spanP W (S F a)) p).det
  have d1 : (stack q (S P) G).det = (∏ a, D P a) * Z := by
    rw [← hw,stack_factor W _ (fr P nz) _ hq,mixeq]
    simp only [volD,Z,p]
  have d2 : (stack p (S F) G).det = (∏ a, D F a) * Z := by
    rw [← hw,stack_factor W _ (fr F nf) _ (fun a => (w.pos i a).le)]
    simp only [volD,Z,p]
  have bound := thin G hg (S P) q p hq le (w.total i) hl
  have nn := (stack_psd G hg (S P) q hq ((sum_le_sum fun a _ => le a).trans (w.total i))).det_nonneg
  rw [d1] at nn
  have zn := nonneg_of_mul_nonneg_right nn hd
  rw [d1,ev] at bound
  change _ ≤ minor w o s F / Hbox w o s F
  rw [ed,ed,eh,eh,d2,mul_comm (∏ a, H P a),← div_div]
  refine (div_le_div_of_nonneg_right bound (prod_pos fun a _ => hh a).le).trans ?_
  have rel : (∏ a, D P a) * (∏ a, H F a) ≤ (∏ a, D F a) * (∏ a, H P a) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    refine prod_le_prod (fun a _ => mul_nonneg (D_nn _ _ _ _) (hf a).le) fun a _ => ?_
    by_cases m : a ∈ L
    · unfold D H;rw [same a m]
    rw [(ef a m).1,(ef a m).2,mul_one,one_mul]; exact kernel_bound o t w _
  rw [div_div,div_le_div_iff₀ (mul_pos hv (prod_pos fun a _ => hh a))
    (mul_pos (prod_pos fun a _ => hf a) hv)]
  linarith only [mul_le_mul_of_nonneg_right rel (mul_nonneg zn hv.le)]
end Ferrers
