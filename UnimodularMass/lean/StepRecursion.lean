import StepCharge

noncomputable section
open Finset Real
namespace Mass.Step.System
open Info Block
variable {α β γ J : Type} [DecidableEq β]
  {F : System α β γ J} {p : α → ℝ} {q : γ → ℝ} {j : J}
  {S T : Finset ℝ} {w u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}
variable {K : Finset J} {L : ℝ}

def done (F : System α β γ J) (p : α → ℝ) (K : Finset J) :=
  K ⊆ F.edges ∧ ∀ j ∈ K, F.know p j

def cost (F : System α β γ J) (q : γ → ℝ) (K : Finset J) := ∑ j ∈ K, F.fee q j

theorem sameCost (hp : F.valid p) (h : JointCuts F.B p F.f a T u k) (d : F.done p K)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p a k t) (v t)) (hq : F.Safe S w p q) :
    ∑ t ∈ T, u t * F.cost (v t) K = F.cost q K := by
  have e (t : ℝ) (ht : t ∈ T) : F.cost (v t) K = F.cost q K := by
    refine sum_congr rfl fun i hi => chargeEq (hv t ht).law i ?_
    exact (viaPair hp h hv (d.1 hi) (d.2 i hi) ht).trans (hq.keeps i (d.1 hi) (d.2 i hi)).symm
  rw [sum_congr rfl (fun t ht => congrArg (u t * ·) (e t ht)),← sum_mul,h.cuts.law.norm,one_mul]

theorem nextCost [DecidableEq J] (hc : F.closed) (he : F.Exact S w) (hp : F.valid p)
    (d : F.done p K) (hj : j ∈ F.edges) (n : j ∉ K) (r : fixed p F.f (F.parent j))
    (h : JointCuts F.B p F.f (F.child j) T u k)
    (hv : ∀ t ∈ T, F.Safe S w (F.via p (F.child j) k t) (v t))
    (bound : ∀ t ∈ T, cond F.B (F.via p (F.child j) k t) F.f + F.cost (v t) (insert j K) ≤
      Hfin F.U (v t) + L) :
    cond F.B p F.f + F.cost (mix T u v) K ≤ Hfin F.U (mix T u v) + L := by
  have e := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (bound t ht) (h.cuts.law.nn t)
  have step (q) : F.cost q (insert j K) = F.fee q j + F.cost q K := sum_insert n
  simp only [step,mul_add,sum_add_distrib] at e
  rw [sameCost hp h d hv (combine hc hp h hv),← sum_mul,h.cuts.law.norm,one_mul] at e
  rw [Block.split hp.law h]
  unfold via at e
  linarith only [e,scalarStep he hp hj r h hv,chargeGain hp hj r h hv]

theorem ready (hr : F.resolves) (hp : F.valid p) (d : F.done p K) (ne : K ≠ F.edges) :
    ∃ j ∈ F.edges, j ∉ K ∧ fixed p F.f (F.parent j) := by
  by_contra! e
  have g : ∀ j ∈ F.edges, fixed p F.f (F.parent j) → F.know p j := by
    intro j hj h
    exact d.2 j (by_contra fun n => e j hj n h)
  have all := (hr p hp (fun j hj h => (g j hj h).2)).2
  exact ne (Subset.antisymm d.1 (fun j hj => by_contra fun n => e j hj n (all j hj).1))

theorem viaDone [DecidableEq J] (d : F.done p K) (hj : j ∈ F.edges)
    (r : fixed p F.f (F.parent j)) (k : β → ℝ → ℤ) (t : ℝ) :
    F.done (F.via p (F.child j) k t) (insert j K) := by
  refine ⟨insert_subset hj d.1,?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl|m
  · exact ⟨fixedInherit r (fun _ e => (branchSupport e).1),branchFixed _ _ _ _ _ _⟩
  exact inheritKnow (d.2 i m) _ _ _

theorem transport (hr : F.resolves) (hc : F.closed) (he : F.Exact S w) (hp : F.valid p)
    (leaf : ∀ r, F.valid r → fixed r F.f id → (∀ j ∈ F.edges, F.know r j) →
      ∃ q, F.Safe S w r q ∧ F.cost q F.edges ≤ Hfin F.U q + L) :
    ∃ q, F.Safe S w p q ∧ cond F.B p F.f - L ≤ Hfin F.U q := by
  classical
  have aux (k' : ℕ) (K : Finset J) (r) (v : F.valid r) (d : F.done r K)
      (len : F.edges.card ≤ K.card + k') :
      ∃ q, F.Safe S w r q ∧ cond F.B r F.f + F.cost q K ≤ Hfin F.U q + L := by
    by_cases ne : K = F.edges
    · subst K
      have all := hr r v (fun j hj _ => (d.2 j hj).2)
      obtain ⟨q,hq,g⟩ := leaf r v all.1 all.2
      exact ⟨q,hq,by rwa [defined v.law all.1,zero_add]⟩
    induction k' generalizing r K with
    | zero =>
      exact (ne (eq_of_subset_of_card_le d.1 (by simpa using len))).elim
    | succ k' ih =>
      obtain ⟨j,hj,fresh,known⟩ := ready hr v d ne
      obtain ⟨T,u,k,h⟩ := jointCuts v.law F.f (F.child j)
      have step (t) (ht : t ∈ T) : ∃ q, F.Safe S w (F.via r (F.child j) k t) q ∧
          cond F.B (F.via r (F.child j) k t) F.f + F.cost q (insert j K) ≤ Hfin F.U q + L := by
        have done' := viaDone d hj known k t
        have valid' : F.valid (F.via r (F.child j) k t) := validBranch v h ht
        by_cases eq : insert j K = F.edges
        · rw [eq] at done' ⊢
          have all := hr _ valid' (fun i hi _ => (done'.2 i hi).2)
          obtain ⟨q,hq,g⟩ := leaf _ valid' all.1 all.2
          exact ⟨q,hq,by rwa [defined valid'.law all.1,zero_add]⟩
        exact ih _ _ valid' done' (by rw [card_insert_of_notMem fresh]; omega) eq
      choose! v' hv hv' using step
      exact ⟨mix T u v',combine hc v h hv,nextCost hc he v d hj fresh known h hv hv'⟩
  obtain ⟨q,hq,b⟩ := aux F.edges.card ∅ p hp ⟨empty_subset _,by simp⟩ (by simp)
  simp only [cost,sum_empty,add_zero] at b
  exact ⟨q,hq,by linarith only [b]⟩

end Mass.Step.System
