import ColumnLaws
noncomputable section
open Finset Real
namespace Mass.Block
open Info
namespace Frame
variable {α β γ η I J : Type} [DecidableEq β] [DecidableEq η] [Fintype I]
  {F : Frame α β γ η I J} {p : α → ℝ} {q : γ → ℝ} {j : J} {i : I}
  {T : Finset ℝ} {u : ℝ → ℝ} {k : β → ℝ → ℤ} {a : α → ℤ} {v : ℝ → γ → ℝ}

variable {V : ℝ → Kernel I} {K : Finset J} {L : ℝ}

def bank (F : Frame α β γ η I J) (q : γ → ℝ) (K : Finset J) :=
  ∑ j ∈ K, F.charge q j

def done (F : Frame α β γ η I J) (p : α → ℝ) (K : Finset J) :=
  ∀ j ∈ K, F.full p j

omit [DecidableEq η] [Fintype I] in
theorem viaDone (d : F.done p K) (a : α → ℤ) (k : β → ℝ → ℤ) (t : ℝ) :
    F.done (F.via p a k t) K :=
  fun j hj => viaFull (d j hj) a k t

omit [DecidableEq η] in
theorem bankSame (hp : F.ok p) (d : F.done p K) (h : JointCuts F.B p F.f a T u k)
    (hv : ∀ t ∈ T, F.Safe (F.via p a k t) (v t)) (hm : F.Safe p q) :
    ∑ t ∈ T, u t * F.bank (v t) K = F.bank q K := by
  have e (t) (ht : t ∈ T) : F.bank (v t) K = F.bank q K :=
    sum_congr rfl fun j hj => viaCharge hp h hv (d _ hj) ht hm
  rw [sum_congr rfl (fun t ht => congrArg (u t * ·) (e t ht)),← sum_mul,h.cuts.law.norm,one_mul]

theorem innerStep (hf : F.fine) (hc : F.closed) (hp : F.ok p) (d : F.done p K)
    (h : JointCuts F.B p F.f (F.g j i) T u k)
    (hv : ∀ t ∈ T, F.Safe (F.via p (F.g j i) k t) (v t))
    (hV : ∀ t ∈ T, F.ColumnLaw (F.via p (F.g j i) k t) (v t) j (V t))
    (e : ∀ t ∈ T, cond F.B (F.via p (F.g j i) k t) F.f + F.bank (v t) K ≤
      F.score (v t) - F.charge (v t) j + F.avg j (V t) + L) :
    cond F.B p F.f + F.bank (mix T u v) K ≤
      F.score (mix T u v) - F.charge (mix T u v) j + F.avg j (fused T u V) + L := by
  have g : F.charge (mix T u v) j - ∑ t ∈ T, u t * F.charge (v t) j ≤
      F.score (mix T u v) - ∑ t ∈ T, u t * F.score (v t) :=
    projectionGain h.cuts.law (fun t ht => (hv t ht).law) F.Y (F.Z j)
  have a' := offsetGain hf hp h hV
  have b := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (e t ht) (h.cuts.law.nn t)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at b
  rw [bankSame hp d h hv (safeMix hc hp h hv),← sum_mul,h.cuts.law.norm,one_mul] at b
  rw [Block.split hp.law h]
  unfold via at b
  linarith only [b,g,a']

/-- Run a block of scalar quantiles. A completed column has a known
offset law. The other completed column laws remain unchanged. -/
theorem runColumn [DecidableEq J] (hf : F.fine) (hc : F.closed)
    (hp : F.ok p) (d : F.done p K) (fresh : j ∉ K)
    (next : ∀ r, F.ok r → F.done r (insert j K) →
      ∃ z, F.Safe r z ∧ cond F.B r F.f + F.bank z (insert j K) ≤ F.score z + L) :
    ∃ q, F.Safe p q ∧ cond F.B p F.f + F.bank q K ≤ F.score q + L := by
  classical
  have aux (A : Finset I) (r) (hr : F.ok r) (dr : F.done r K)
      (ha : ∀ i ∉ A, fixed r F.f (F.g j i)) :
      ∃ z W, F.Safe r z ∧ F.ColumnLaw r z j W ∧
        cond F.B r F.f + F.bank z K ≤ F.score z - F.charge z j + F.avg j W + L := by
    induction A using Finset.induction_on generalizing r with
    | empty =>
      have fj : F.full r j := fun i => ha i (notMem_empty _)
      have dn : F.done r (insert j K) := by
        intro y hy
        rcases mem_insert.mp hy with rfl|h
        · exact fj
        exact dr y h
      obtain ⟨z,hz,e⟩ := next r hr dn
      let W := fun s => point (F.rounded r j s)
      have hw : F.ColumnLaw r z j W := completed hf fj hz
      refine ⟨z,W,hz,hw,?_⟩
      have b : 0 ≤ F.avg j W := sum_nonneg fun s hs =>
        mul_nonneg (hf.cuts.law.nn _) (hfinNonneg (hw.law s hs))
      rw [bank,sum_insert fresh] at e
      unfold bank
      linarith only [e,b]
    | @insert i A no ih =>
      obtain ⟨T,u,k,h⟩ := jointCuts hr.law F.f (F.g j i)
      have step (t : ℝ) (ht : t ∈ T) := ih (F.via r (F.g j i) k t)
        (validBranch hr h ht) (viaDone dr _ _ _) (by
          intro l hl
          by_cases e : l = i
          · subst l; exact branchFixed _ _ _ _ _ _
          exact viaFixed (F := F) (ha l (by simp [e,hl])) _ _ _)
      choose! v V hv hV he using step
      exact ⟨mix T u v,fused T u V,safeMix hc hr h hv,fuse hr h hV,innerStep hf hc hr dr h hv hV he⟩
  obtain ⟨q,W,hq,hw,e⟩ := aux univ p hp d (by simp)
  exact ⟨q,hq,by linarith only [e,dropOffset hf hw]⟩
end Frame
end Mass.Block
