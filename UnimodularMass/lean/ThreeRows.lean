import LabelCoupling
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {z : Param (h*m)} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}
variable {A : Finset (Labels h m)} {p : Labels h m → ℝ}

theorem diagonal (hz : z ∈ boxFiber (marginMatrix h m) l u b) (hc : Cuts S w)
    (av : prefixMeans S w z) (hp : Matching z S w A p L)
    (marg : ∀ x ∈ A, p x ≠ 0 → marginMatrix h m *ᵥ table z x = b) :
    ∃ q, Leaf (outcomes l u b) q z S w L 0 := by
  let Y (x : Labels h m) := (table z x,table z x)
  let U := outcomes l u b
  let q := push A p Y
  have close (x) (hx : x ∈ A) (n : p x ≠ 0) := colNear hc (optionsOn hp hx n)
  have hq : OnSet U q := by
    apply pushOn hp.law
    intro x hx n
    have mem := inBoxOfNear hz.1 (close x hx n)
    exact mem_product.mpr ⟨mem,mem_filter.mpr ⟨mem,marg x hx n⟩⟩
  have ex (y) (n : q y ≠ 0) : ∃ x ∈ A, p x ≠ 0 ∧ Y x = y := by
    obtain ⟨x,hx,pos,e⟩ := pushPiece hp.law ((hq.nn _).lt_of_ne n.symm)
    exact ⟨x,hx,pos.ne',e⟩
  have eq : push U q Prod.fst = push A p (table z) :=
    (pushVia hp.law hq (f := Y) rfl Prod.fst).symm
  have col := preliminary hc hp hq eq
  refine ⟨q,hq,col,?_,?_,⟨?_,?_⟩,preliminaryEntropy hc hp hq eq⟩
  · rw [← preliminaryMean hc av hq col]
    funext i
    refine sum_congr rfl fun y _ => ?_
    by_cases n : q y = 0
    · simp [n]
    obtain ⟨x,_,_,rfl⟩ := ex y n
    rfl
  · intro y _ n
    obtain ⟨x,hx,nx,rfl⟩ := ex y n
    exact close x hx nx
  · intro y _ n i
    obtain ⟨x,_,_,rfl⟩ := ex y n
    simp [Y]
  · apply le_of_eq
    apply sum_eq_zero
    intro y _
    by_cases n : q y = 0
    · simp [n]
    obtain ⟨x,_,_,rfl⟩ := ex y n
    simp [Y,changed,Edits.edits]

theorem threeProcedure (mp : 0 < m) : Procedure 3 m (log (2*(m:ℝ))) 0 := by
  intro l u b z hz S w hc av
  have d (j : Fin m) (a : Label 3) (_ : a ∈ options z S j) (i) :
      incidences 3 m j a i ≤ 1 := bitSmall _ _
  have stable (j : Fin m) : Assignment.everyWeight (options z S j) (incidences 3 m j) :=
    Assignment.three (Fintype.card_fin _) (lawMember (slots hc z j)) (slotTotal hz hc j) (d j)
  obtain ⟨p,hp,marg,ent⟩ := Assignment.couple (by simpa using mp) (slots hc z)
    (slotTotal hz hc) d stable (labelAverages hz hc av)
  have matchP : Matching z S w
      (Assignment.exactSet (options z S) (incidences 3 m) (rowTarget z b)) p
      (log (2*(m:ℝ))) := by
    refine ⟨hp,marg,?_⟩
    norm_num at ent
    exact sub_le_iff_le_add.mpr ent
  exact diagonal hz hc av matchP (fun _ hx _ => exactMargins hz hc hx)

theorem threeBalance (mp : 0 < m) {l u : Vec (3*m)} {b : Vec (3+m)} {p : Vec (3*m) → ℝ}
    (hp : OnSet (Icc l u) p) (hm : meanOutput (marginMatrix 3 m) (Icc l u) p b) :
    balanceAt (marginMatrix 3 m) (Icc l u) b p (log (2*(m:ℝ))) := by
  simpa only [fee,if_true,add_zero] using balance (by decide) mp (threeProcedure mp) hp hm
end Mass.Tables
