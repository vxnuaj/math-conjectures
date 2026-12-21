/-
Entry point for the earlier Q1 templates. Explicitly negate the
withdrawn tests in the original domains and compose the surviving
assignments with the full-word relaxation.
-/
import Msverify.K3.Q1.Earlier.Transfer
import Msverify.K3.Q1.Earlier.Modes
import Msverify.K3.Q1.Earlier.Prices
import Msverify.K3.Q1.Earlier.Limit
import Msverify.K3.Q1.Earlier.Spans
import Msverify.K3.Q1.Earlier.Realization
import Msverify.K3.Q1.Earlier.Extremal
namespace Msverify.K3.Q1.Earlier
noncomputable section
open Finset Letter
variable {n : ℕ} {w : Fin n → Letter} {p : Parameters}


def On (w : Fin n → Letter) := (∃ i, w i = mid) ∧ (∃ i, B (w i) = true)

theorem pivots (h : On w) (hv : 4 ≤ bal w univ) : ∃ l e f g, Ends w l e f g := by
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  obtain ⟨l,hl⟩ := exists_last hv
  let exits := univ.filter fun k => out (w k) = true
  let ferries := univ.filter fun k => B (w k) = true
  have he : exits.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [hi,out]⟩⟩
  have hf : ferries.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  refine ⟨l,exits.min' he,ferries.min' hf,ferries.max' hf,hl,
    (mem_filter.mp (min'_mem exits he)).2,?_,(mem_filter.mp (min'_mem ferries hf)).2,
    (mem_filter.mp (max'_mem ferries hf)).2,?_⟩
  · exact fun k hk => min'_le exits k (mem_filter.mpr ⟨mem_univ k,hk⟩)
  intro k hk
  have hmem : k ∈ ferries := mem_filter.mpr ⟨mem_univ _,hk⟩
  exact ⟨min'_le _ _ hmem,le_max' _ _ hmem⟩

theorem boundary_excludes {ι : Type*} (key : Fin n → ι) (p : Parameters)
    (right : Bool) (ht : 4 ≤ cnt w (side w right) t) (x : Word.Shape.Flows ι) :
    ¬ (shape p w key).Full x := by
  obtain ⟨_,_,_,_,hr,hc⟩ := boundary p right ht
  exact hr.excludes_full hc x

/-- Deleting the required third box on an internal exit leaves a
strictly negative coefficient, irrespective of the remaining word. -/
def unboxed (p : Parameters) (w : Fin n → Letter) (l i : Fin n) (s : Finset (Fin n)) :=
  plus (t0 p w l)
    (plus (slots p w s fun j =>
      if j = i then { upgrade p (w j) with third := 0 } else upgrade p (w j))
      (frame w s 0 p.beta (0*D p+p.beta)))

theorem missing_box {l i : Fin n} {s : Finset (Fin n)} (hi : i ∈ s) (hx : out (w i) = true)
    (hb : i ≤ l) : ((unboxed p w l i s).atSlot i).v = -p.beta ∧
      ¬ (unboxed p w l i s).pass := by
  have he : ((unboxed p w l i s).atSlot i).v = -p.beta := by
    simp only [unboxed,plus,slots,frame,if_pos hi,t0_exit hx hb]
    cases h : w i <;> simp [h,out,sign,Buy.cell,upgrade,active,B] at hx ⊢
  refine ⟨he,fun h => ?_⟩
  have hc := (h.1 i).2
  rw [he] at hc
  linarith [p.beta_pos]

namespace Withdrawn
open Control

def T1Only :=
  ∀ {n} (p : Parameters) (w : Fin n → Letter) l e f g, On w → 4 ≤ bal w univ →
    Ends w l e f g → ((t1 p w l e f g).pass ↔ C1 w e ∧ C2 w e g ∧ star p w f g)

/-- Q1-05. -/
theorem old_t1 : ¬ T1Only := by
  intro h
  obtain ⟨hv,_,h1,h2,_,hs,_,_,_,hn⟩ := d1
  exact hn ((h half hole 4 1 3 3 ⟨⟨1,rfl⟩,⟨3,rfl⟩⟩ hv.le hole_ends).2 ⟨h1,h2,hs⟩)

def AllHighSuffix :=
  ∀ {n} (p : Parameters) (w : Fin n → Letter), 4 ≤ bal w univ →
    4 ≤ cnt w (side w true) t → ∀ b ∈ side w true, 0 < t (w b) →
    (∀ i ∈ side w true, 0 < t (w i) → i ≤ b) →
    (allHigh p w (clipped w true b)).pass

/-- Q1-09. The suffix endpoint in the example is unique. -/
theorem old_suffix : ¬ AllHighSuffix := by
  intro h
  obtain ⟨hv,he,ht,_,_,_,hn,_⟩ := d2
  have hf := h near tailWord (by linarith) (by rw [he,ht]) 6
    (by decide) (by decide) (by decide)
  rw [show clipped tailWord true 6 = tailRange by decide] at hf
  exact hn hf

def SplitThreshold :=
  ∀ {n} (p : Parameters) (w : Fin n → Letter) (l i j b e : Fin n) (r : Finset (Fin n))
    (c : ℝ), 0 < c → 4 ≤ bal w univ → LastEntry w l → Restart w r → i ∉ r →
    out (w b) = false → active (w i) = true → active (w j) = true → j ≤ b →
    Covers w (Iic b \ r) → (∀ k ∈ Ioo i j, active (w k) = false) →
    e ∈ Ioo i j → out (w e) = true → (∀ k ∈ Ioo i j, out (w k) = true → k ≤ e) →
    ((multi p w l [Iic i \ r,Iic b \ Iic e]).rhs < (master p w l (Iic b \ r)).rhs ↔
      oldThreshold c (p.alpha*c) (p.beta*c) (cnt w (Ioo i j) ex))

/-- Q1-13. The old threshold already fails for one all-ferry block. -/
theorem old_split : ¬ SplitThreshold := by
  intro h
  obtain ⟨hv,hc,_,_,_,_,_,_,_,_,_,hn⟩ := d3
  obtain ⟨hl,ha,hx,hm,_,hb,hp⟩ := gap_indices
  have hf := h fifths gapWord 7 1 4 4 3 (Iic 0) 5 (by norm_num) hv.ge hl.last
    (.inr ⟨0,rfl,rfl⟩) (by decide) rfl rfl rfl le_rfl (hb ▸ hc) ha (by decide) hx
    (fun i hi _ => hm i hi)
  rw [← hb,← hp,show fifths.alpha * 5 = 3 by norm_num [fifths],
    show fifths.beta * 5 = 3 by norm_num [fifths]] at hf
  exact hn hf

def Concentration :=
  ∀ {n} (w : Fin n → Letter) l e f g s, Ends w l e f g → 4 ≤ bal w univ →
    cnt w (side w false) t ≤ 3 → cnt w (side w true) t ≤ 3 →
    Span w s → Covers w s → (∀ i ∈ s, i ≤ g) →
    (∀ i ∈ s, i < f → out (w i) = false) →
    cnt w univ n3-1 ≤ cnt w s n3

/-- Q1-13a. Even choosing the interval from just after the last
exit before the first ferry through the last ferry does not help. -/
theorem old_concentration : ¬ Concentration := by
  intro h
  obtain ⟨hv,hl,hr,hs,hc,_,_,hn,_⟩ := concentration
  exact hn (h balanced 4 1 2 2 {2} balanced_ends hv.ge hl.le hr.le hs hc
    (by decide) (by decide))

def ReplaceThread :=
  ∀ {n} (p : Parameters) (w : Fin n → Letter) l e f g, On w → 4 ≤ bal w univ →
    Ends w l e f g → (t1 p w l e f g).pass →
    ∃ s h m, Span w s ∧ (window p w s h m).pass

/-- Q1-13c. Even the weaker requirement of a *different* successful
single-window choice is untenable. -/
theorem no_replacement : ¬ ReplaceThread := by
  intro h
  obtain ⟨hv,_,he,_,hp⟩ := alternation_thread near
  obtain ⟨s,hb,m,hs,hp'⟩ :=
    h near alternation 5 1 2 3 ⟨⟨1,rfl⟩,⟨2,rfl⟩⟩ hv.ge he hp
  exact alternation_no_window near rfl (by norm_num [near]) s hs hb m hp'

end Withdrawn

end
end Msverify.K3.Q1.Earlier
