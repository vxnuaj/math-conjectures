import TableFrame
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α β : Type} [DecidableEq β] {B : Finset α} {X : α → Vec (h*m)}
  {f : α → β} {μ : β → ℝ} {p : α → ℝ} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}

theorem transport (hp' : 0 < h) (mp : 0 < m) (proc : Procedure h m L E)
    (inj : ∀ x ∈ B, ∀ y ∈ B, f x = f y → X x = X y → x = y)
    (hp : Block.Valid B p f μ)
    (hm : ∀ r, Block.Valid B r f μ → expected B r X ∈
      boxFiber (marginMatrix h m) l u b) :
    Counting.transport B f X (fiber (marginMatrix h m) (Icc l u) b) p (L + fee (h*m) E) := by
  obtain ⟨q,hq,ob,he⟩ := joint proc inj hp hm
  let U := outcomes l u b
  let A := fiber (marginMatrix h m) (Icc l u) b
  let Q := push U q Prod.snd
  have hQ : OnSet A Q := pushOn hq fun _ hx _ => (mem_product.mp hx).2
  refine ⟨Q,hQ,fun i g hg => ?_,?_⟩
  · have eq := sumLaw hq hQ (f := Prod.snd) rfl (fun x => g (x i))
    calc
      _ = ∑ y ∈ A, Q y * g (y i) := sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ x ∈ U, q x * g (x.2 i) := eq
      _ = ∑ x ∈ U, g (x.2 i) * q x := sum_congr rfl fun _ _ => mul_comm _ _
      _ ≤ _ := ob.2 i g hg
  have e : H (outcomes l u b) q Prod.snd = Hfin A Q :=
    entOn (pushLaw hq _).off hQ.off
  have bnd := sparse (Nat.mul_pos hp' mp) hq ob.1
  rw [e] at bnd
  change Block.cond B p f - _ ≤ Hfin A Q
  linarith only [bnd,he]

theorem fromTransport {n r : ℕ} {A : Mat r n} {a : ℝ} {b : Vec r}
    {C : Finset (Vec n)} {p : Vec n → ℝ}
    (h : Counting.transport C A.mulVec id (fiber A C b) p a) :
    balanceAt A C b p a := by
  obtain ⟨q,hq,ord,ent⟩ := h
  have off (x) (hx : x ∉ C) := hq.off x (fun h => hx (mem_filter.mp h).1)
  refine ⟨q,lawOn hq off,fun x hx => hq.off x (fun h => hx (mem_filter.mp h).2),?_,?_⟩
  · intro i g hg
    rw [← sum_subset (filter_subset (fun x => A *ᵥ x = b) C)
      (fun x _ hx => by rw [hq.off x hx,mul_zero] :
        ∀ x ∈ C, x ∉ fiber A C b → g (x i)*q x = 0)]
    exact ord i g hg
  rw [← entOn hq.off off]
  exact ent

theorem balance (hp' : 0 < h) (mp : 0 < m) (proc : Procedure h m L E)
    {p : Vec (h*m) → ℝ} (hp : OnSet (Icc l u) p)
    (hm : meanOutput (marginMatrix h m) (Icc l u) p b) :
    balanceAt (marginMatrix h m) (Icc l u) b p (L + fee (h*m) E) := by
  apply fromTransport
  apply transport hp' mp proc (fun _ _ _ _ _ e => e) (μ := push _ p _)
    ⟨hp,rfl⟩
  intro r hr
  have e : expected (Icc l u) r (fun x => x) = bary (Icc l u) r :=
    funext fun i => sum_congr rfl fun x _ => mul_comm _ _
  rw [e]
  exact baryMem hr.law (sameMean hm hr.demand)
end Mass.Tables
