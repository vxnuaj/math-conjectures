import Extension.Clash
import Extension.Scalar
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab
variable {I : Type} [Fintype I] [DecidableEq I] {V : I → Type} [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (V i)] (w : Law V) (o : Point V) {s : Finset I}
  {P : Rel V} {i : I}

def failure (s : Finset I) (P : Rel V) := prob w (failed s P)
def folded (o : Point V) (s : Finset I) (A B : Rel V) (x y : Point V) :=
  (failed s (fun z => A z ∨ B z) x y ∨ failed s (fun z => A z ∧ B z) x y) ∨
    clash o s A B x y

theorem det_pair (A B : Rel V) (ha : 0 < minor w o s A) (hb : 0 < minor w o s B) :
    minor w o s (fun x => A x ∨ B x) * minor w o s (fun x => A x ∧ B x) ≤
    minor w o s A * minor w o s B := by
  let F := fun Q => (grid o s).filter Q
  let G := w.gram s id
  obtain ⟨W,hW⟩ := gram_root G (w.gram_psd _ _)
  have e (Q : Rel V) : minor w o s Q = vol W (F Q) := by rw [vol,hW];rfl
  have u : F (fun x => A x ∨ B x) = F A ∪ F B := by ext; simp [F];tauto
  have t : F (fun x => A x ∧ B x) = F A ∩ F B := by ext; simp [F];tauto
  have fr (Q : Rel V) (h : 0 < minor w o s Q) : Free W (F Q) := by
    apply (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr
    exact ((e Q) ▸ h : 0 < vol W (F Q)).ne'
  obtain ⟨l,r⟩ := compression (residual_proj W (fr A ha)
    (show F A ∩ F B ⊆ F A from inter_subset_left)) (proj_cut W (fr B hb)).1
  obtain ⟨z,_,hz,_,_,_,_,ed,_⟩ := spectrum_data (overlap W (F A) (F B)) l r
  rw [e,e,e,e,u,t,← overlap_eq W (fr A ha) (fr B hb),ed]
  rw [e] at ha hb
  exact mul_le_of_le_one_right (mul_pos ha hb).le (prod_le_one
    (fun j _ => sub_nonneg.mpr (hz j).2) (fun j _ => sub_le_self _ (hz j).1))

omit [∀ i, DecidableEq (V i)] in
theorem failed_zero (hc : s.card ≤ 1) (P : Rel V) : failure w s P = 0 := by
  simp [failure,prob,trivial_test hc]

def unionCost (s : Finset I) (A B : Rel V) :=
  charge (minor w o s A) (minor w o s B) (minor w o s (fun x => A x ∨ B x))
    (minor w o s (fun x => A x ∧ B x))

theorem folded_bound (hw : full w) (A B : Rel V)
    (ha : 0 < minor w o s A) (hb : 0 < minor w o s B)
    (C : ℝ) (hc : 2 ≤ C)
    (ind : ∀ Q, Supported s Q → 0 < minor w o s Q → failure w s Q ≤ C * deficit w o s Q)
    (sa : Supported s A) (sb : Supported s B) :
    prob w (folded o s A B) ≤ (C+1) *
      (deficit w o s A + deficit w o s B + unionCost w o s A B) := by
  let U := fun x => A x ∨ B x
  let T := fun x => A x ∧ B x
  let D := minor w o s
  let H := Hbox w o s
  let L := deficit w o s
  let v := D U * D T / (D A * D B)
  have hn := add_nonneg (deficit_nn w o ha) (deficit_nn w o hb)
  have c : 0 ≤ C := by linarith
  have one := cap w hw (folded o s A B)
  change _ ≤ (C+1)*(L A+L B+(1-v))
  by_cases pos : 0 < v
  · have pu : 0 < D U * D T := by simpa using (lt_div_iff₀ (mul_pos ha hb)).mp pos
    have x := pos_of_mul_pos_left pu (D_nn w o s T)
    have y := pos_of_mul_pos_right pu (D_nn w o s U)
    apply cap_loss c hn one pos ((div_le_one (mul_pos ha hb)).mpr (det_pair w o A B ha hb))
    have co : L U + L T + crossMass w o A B s ≤ L A + L B - Real.log v :=
      cost ha hb (ha.trans_le (kernel_bound o s w A)) (hb.trans_le (kernel_bound o s w B))
        (x.trans_le (kernel_bound o s w U)) (y.trans_le (kernel_bound o s w T)) x y (joint w o A B s)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left co c)
    have iu := ind U (fun p q e => or_congr (sa p q e) (sb p q e)) x
    have it := ind T (fun p q e => and_congr (sa p q e) (sb p q e)) y
    have n : 0 ≤ crossMass w o A B s := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (diff_nn _ _ _ _ _) (diff_nn _ _ _ _ _)
    have uf := union_bound w (fun x y => failed s U x y ∨ failed s T x y) (failed s U)
      (failed s T) (fun _ _ h => h)
    apply (union_bound w (folded o s A B) (fun x y => failed s U x y ∨ failed s T x y)
      (clash o s A B) (fun _ _ h => h)).trans
    rw [mul_add,mul_add]
    exact add_le_add (uf.trans (add_le_add iu it))
      ((cross_bound w o A B hw s).trans (mul_le_mul_of_nonneg_right hc n))
  apply one.trans
  have e : 1 ≤ L A + L B + (1-v) := by change 0 ≤ L A + L B at hn;linarith
  exact one_le_mul_of_one_le_of_one_le (by linarith) e


theorem unary_eq (Q : Rel V) (hs : Supported s Q) (one : s.card ≤ 1) :
    minor w o s Q = Hbox w o s Q := by
  have good : Ample s Q := by
    intro t u A B ha hb ht hu hd
    cases ha with
    | nil => exact le_rfl
    | snoc ha j a b hj =>
      cases hb with
      | nil => exact le_rfl
      | snoc hb k c d hk =>
        have e : j = k := card_le_one.mp one _ (ht (mem_insert_self ..)) _ (hu (mem_insert_self ..))
        subst k
        exact (disjoint_left.mp hd (mem_insert_self ..) (mem_insert_self ..)).elim
  by_cases hp : 0 < Hbox w o s Q
  · obtain ⟨g,hg⟩ := rates_exist w
    exact ((from_slices _ _ _ (all_slices w o g hg) (fun j => (hg j).1) _ _ hs hp).resolve_right
      (fun r => r.1 good)).2
  exact (kernel_bound o s w Q).antisymm ((not_lt.mp hp).trans (D_nn _ _ _ _))

theorem folded_one (hw : full w) (A B : Rel V) (one : s.card = 1)
    (ha : 0 < minor w o s A) (hb : 0 < minor w o s B)
    (sa : Supported s A) (sb : Supported s B) :
    prob w (folded o s A B) ≤ 2 * unionCost w o s A B := by
  have h := one.le
  have e : folded o s A B = clash o s A B := by
    funext x y; simp [folded,trivial_test h]
  rw [e]
  refine (cross_bound w o A B hw s).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold unionCost charge
  have en := mul_pos ha hb
  rw [le_sub_comm,div_le_iff₀ en]
  rw [unary_eq w o _ (fun p q t => or_congr (sa p q t) (sb p q t)) h,
      unary_eq w o _ (fun p q t => and_congr (sa p q t) (sb p q t)) h,
      unary_eq w o A sa h,unary_eq w o B sb h]
  obtain ⟨j,rfl⟩ := card_eq_one.mp one
  have grid0 : grid o ∅ = {o} := by
    ext x
    rw [on_grid,mem_singleton]
    exact ⟨fun a => funext fun k => a k (by simp), fun h _ _ => by rw [h]⟩
  simp only [crossMass,Hbox,prod_singleton,sum_singleton,erase_singleton,grid0,line_saving]
  have aux := mul_le_one₀ (line_le w A j o) (lm_nn w B j o) (line_le w B j o)
  linarith only [mul_le_mul_of_nonneg_left aux
    (mul_nonneg (diff_nn w A B j o) (diff_nn w B A j o))]

end Ferrers.Stab
