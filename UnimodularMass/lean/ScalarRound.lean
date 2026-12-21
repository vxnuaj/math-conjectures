import OffsetEntropy

noncomputable section
open Finset Real
namespace Mass.Info
variable {α β ι : Type} {B : Finset β} {q : β → ℝ} {T : Finset α} {u : α → ℝ}
    {f : β → ℤ} {z : ℝ}

/-- Support and first moment characterize the law of one rounded entry. -/
structure Near (B : Finset β) (q : β → ℝ) (f : β → ℤ) (z : ℝ) : Prop where
  mean : ∑ x ∈ B, q x * (f x:ℝ) = z
  small : ∀ x ∈ B, q x ≠ 0 → ⌊z⌋ ≤ f x ∧ f x ≤ ⌈z⌉

theorem nearIntegral (hq : OnSet B q) (h : Near B q f z) (g : ℤ → ℝ) :
    ∑ x ∈ B, q x * g (f x) =
      g ⌊z⌋ + (g (⌊z⌋+1) - g ⌊z⌋) * (z - (⌊z⌋:ℝ)) := by
  let a := g (⌊z⌋+1) - g ⌊z⌋
  have e (x) (hx : x ∈ B) : q x * g (f x) =
      q x * g ⌊z⌋ + a * (q x * (f x:ℝ) - q x * (⌊z⌋:ℝ)) := by
    by_cases n : q x = 0
    · simp [n]
    have b := h.small x hx n
    have l := Int.ceil_le_floor_add_one z
    rcases (show f x = ⌊z⌋ ∨ f x = ⌊z⌋+1 by omega) with d|d
    · rw [d]; ring
    rw [d]; unfold a; push_cast; ring
  rw [sum_congr rfl e,sum_add_distrib,← sum_mul,hq.norm,one_mul,← mul_sum,sum_sub_distrib,
    h.mean,← sum_mul,hq.norm,one_mul]

theorem nearUnique {g : α → ℤ} (hq : OnSet B q) (h : Near B q f z)
    (hu : OnSet T u) (d : Near T u g z) :
    push B q f = push T u g := by
  funext y
  simpa only [push,sum_filter,mul_ite,mul_one,mul_zero] using
    (nearIntegral hq h (fun i => if i = y then 1 else 0)).trans
      (nearIntegral hu d (fun i => if i = y then 1 else 0)).symm

theorem nearEntropy (hq : OnSet B q) (h : Near B q f z) :
    H B q f ≤ log 2 := by
  let U : Finset ℤ := {⌊z⌋,⌊z⌋+1}
  have sub (y) (_ : y ∈ B.image f) (e : push B q f y ≠ 0) : y ∈ U := by
    obtain ⟨x,hx,pos,rfl⟩ := pushPiece hq (((pushLaw hq f).nn y).lt_of_ne (Ne.symm e))
    have a := h.small _ hx pos.ne'
    have l := Int.ceil_le_floor_add_one z
    simp only [U,mem_insert,mem_singleton]; omega
  have c : U.card = 2 := by simp [U]
  simpa only [H,c,Nat.cast_ofNat] using cardBound (pushLaw hq f) U sub

theorem mixNear {v : α → β → ℝ} (hu : OnSet T u) (_hv : ∀ i ∈ T, OnSet B (v i))
    (h : ∀ i ∈ T, Near B (v i) f z) : Near B (mix T u v) f z := by
  constructor
  · simp only [mix,sum_mul,mul_assoc]
    rw [sum_comm]
    rw [sum_congr rfl (g := fun i => u i * z) (fun i hi => by rw [← mul_sum,(h i hi).mean]),
      ← sum_mul,hu.norm,one_mul]
  intro x hx nz
  by_contra bad
  apply nz
  exact sum_eq_zero fun i hi => by
    have e : v i x = 0 := Classical.byContradiction fun t => bad ((h i hi).small _ hx t)
    rw [e,mul_zero]

theorem meanOffsetLaw {S : Finset ℝ} {p : ℝ → ℝ} {v : α → β → ℝ}
    (_hu : OnSet T u) (hv : ∀ i ∈ T, OnSet B (v i)) (c : Cuts S p)
    {m : α → ℝ} (h : ∀ i ∈ T, Near B (v i) f (m i))
    (e : ∀ i ∈ T, ∑ s ∈ S, p s * (bump s (m i):ℝ) = m i) :
    push B (mix T u v) f = mix S p (fun s => push T u (fun i => bump s (m i))) := by
  rw [mix_push]
  funext y
  unfold mix
  rw [sum_congr rfl (g := fun i => u i * push S p (fun s => bump s (m i)) y)
    (fun i hi => by
      dsimp only; rw [nearUnique (hv i hi) (h i hi) (g := fun s => bump s (m i)) c.law
        ⟨e i hi,fun s hs _ => bumpNear (c.range s hs) _⟩])]
  simp only [push,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by rw [mul_comm (u i)]

theorem scalarRound [LinearOrder α] {A : Finset ι} {w : ι → ℝ} {k : ι → α → ℤ}
    {v : α → β → ℝ} (hu : OnSet T u) (hw : OnSet A w)
    (mono : ∀ a ∈ A, MonotoneOn (k a) T) (hv : ∀ i ∈ T, OnSet B (v i))
    (h : ∀ i ∈ T, Near B (v i) f (average A w k i)) :
    ∑ a ∈ A, w a * H T u (k a) ≤ H B (mix T u v) f := by
  classical
  let m := average A w k
  obtain ⟨S,p,c,g⟩ := bumpLaw (T.image m)
  have e (i) (hi : i ∈ T) := g _ (mem_image_of_mem m hi)
  refine (offsetEntropy hu hw mono c e).trans ?_
  let Y (s) := fun i => bump s (m i)
  let P (s) := push T u (Y s)
  let D := S.biUnion fun s => T.image (Y s)
  have law (s) (hs : s ∈ S) : OnSet D (P s) := by
    have a := pushLaw hu (Y s)
    have sub : T.image (Y s) ⊆ D := fun y hy => mem_biUnion.mpr ⟨s,hs,hy⟩
    exact ⟨a.nn,fun y hy => a.off _ (mt (@sub y) hy),
      (sum_subset sub (fun y _ no => a.off _ no)).symm.trans a.norm⟩
  have eq : push B (mix T u v) f = mix S p P := meanOffsetLaw hu hv c h e
  calc
    _ = ∑ s ∈ S, p s * Hfin D (P s) := sum_congr rfl fun s hs =>
      congrArg (p s * ·) (entOn (pushOff T u (Y s)) (law _ hs).off)
    _ ≤ Hfin D (mix S p P) := entropyConcave c.law law
    _ = H B (mix T u v) f := by
      rw [H,← eq]
      apply entOn _ (pushOff _ _ _)
      rw [eq]
      exact (mixLaw c.law law).off
end Mass.Info
