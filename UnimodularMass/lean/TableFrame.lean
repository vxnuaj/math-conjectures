import TableLaw
noncomputable section
open Finset Matrix Real
open scoped Matrix
namespace Mass.Tables
variable {h m : ℕ}

open Info
variable {α β : Type} [DecidableEq β] {B : Finset α} {X : α → Vec (h*m)}
  {f : α → β} {μ : β → ℝ} {p : α → ℝ} {S : Finset ℝ} {w : ℝ → ℝ}
  {l u : Vec (h*m)} {b : Vec (h+m)} {L E : ℝ}

def data (X : α → Vec (h*m)) (j : Fin m) (i : Fin (h+1)) (x : α) :=
  prefixes j (X x) i

def model (B : Finset α) (X : α → Vec (h*m)) (f : α → β) (μ : β → ℝ)
    (S : Finset ℝ) (w : ℝ → ℝ) (l u : Vec (h*m)) (b : Vec (h+m)) (E : ℝ) :
    Block.Frame α β (Pair (h*m)) (Vec (h*m)) (Fin (h+1)) (Fin m) :=
  ⟨B,f,μ,data X,S,w,outcomes l u b,Prod.fst,prefixes,obey B X (outcomes l u b) E⟩

omit [DecidableEq β] in
theorem closed : (model B X f μ S w l u b E).closed := by
  intro T r P Q hr hq
  refine ⟨mixBudget hr (fun t ht => (hq t ht).1),fun i g hg => ?_⟩
  rw [mix_expect,mix_expect]
  exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ((hq t ht).2 i g hg) (hr.nn t)

theorem decodes
    (inj : ∀ x ∈ B, ∀ y ∈ B, f x = f y → X x = X y → x = y)
    (hp : Block.Valid B p f μ) (d : ∀ j, (model B X f μ S w l u b E).full p j) :
    fixed p f id := by
  intro x hx y hy e
  apply inj x (by by_contra h; exact hx (hp.law.off x h)) y
    (by by_contra h; exact hy (hp.law.off y h)) e
  apply gridExt
  intro i j
  have eq : pre (columns (X x) j) = pre (columns (X y) j) :=
    funext fun a => d j a x hx y hy e
  exact congrFun (preInj eq) i

theorem leaves (proc : Procedure h m L E)
    (hf : Block.Offsets B f μ (data X) S w)
    (hp : Block.Valid B p f μ)
    (hz : expected B p X ∈ boxFiber (marginMatrix h m) l u b)
    (d : ∀ j, (model B X f μ S w l u b E).full p j) :
    ∃ q, (model B X f μ S w l u b E).Safe p q ∧
      (∑ j, (model B X f μ S w l u b E).charge q j) ≤
        (model B X f μ S w l u b E).score q + L := by
  have eq (j i) : Block.mean B p (data X j i) = pre (columns (expected B p X) j) i :=
    preMean B p X j i
  have av : prefixMeans S w (expected B p X) := by
    intro j i
    rw [← eq j i]
    exact hf.exactMean hp j i (d j i)
  obtain ⟨q,hq⟩ := proc hz hf.cuts av
  refine ⟨q,⟨hq.law,leafObey hp.law hq,?_⟩,?_⟩
  · intro j _
    change push (outcomes l u b) q (prefixes j ∘ Prod.fst) =
      push S w (fun s i => bump s (Block.mean B p (data X j i)))
    simp_rw [eq]
    exact leafPrefixes hf.cuts hq j
  change (∑ j, H (outcomes l u b) q (prefixes j ∘ Prod.fst)) ≤ _
  simp_rw [prefixEnt hq.law]
  exact hq.ent

theorem joint (proc : Procedure h m L E)
    (inj : ∀ x ∈ B, ∀ y ∈ B, f x = f y → X x = X y → x = y)
    (hp : Block.Valid B p f μ)
    (hm : ∀ r, Block.Valid B r f μ → expected B r X ∈
      boxFiber (marginMatrix h m) l u b) :
    ∃ q, OnSet (outcomes l u b) q ∧ obey B X (outcomes l u b) E p q ∧
      Block.cond B p f - L ≤ H (outcomes l u b) q Prod.fst := by
  obtain ⟨S,w,hf⟩ := Block.offsets B f μ (data X)
  let F := model B X f μ S w l u b E
  obtain ⟨q,hq,ent⟩ := Block.Frame.blocks (F := F) (L := L) hf closed hp
    (fun _ hr => decodes inj hr) (fun r hr => leaves proc hf hr (hm r hr))
  exact ⟨q,hq.law,hq.relation,ent⟩
end Mass.Tables
