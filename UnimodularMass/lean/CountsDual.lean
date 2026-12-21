import Partition
noncomputable section
open Finset Real Matrix
open scoped Matrix
namespace Mass.Counting
open Info
variable {α β : Type} [DecidableEq β] {r n : ℕ} {B : Finset α} {T : Finset (Vec n)}
    {S : Finset β} {m : β → ℝ} {f : α → β} {X : α → Vec n} {w : Fin n → ℤ → ℝ}
    {l u : Vec n} {a : ℝ} {A : Mat r n} {b : Vec r}

def transport (B : Finset α) (f : α → β) (X : α → Vec n) (T : Finset (Vec n))
    (p : α → ℝ) (a : ℝ) : Prop :=
  ∃ q, OnSet T q ∧ (∀ i (g : ℝ → ℝ), ConvexOn ℝ Set.univ g →
    ∑ x ∈ T, g (x i) * q x ≤ ∑ x ∈ B, g (X x i) * p x) ∧
    Hfin B p - H B p f - a ≤ Hfin T q

theorem countsOfTransport (hm : OnSet S m) (sub : S ⊆ B.image f)
    (hX : ∀ x ∈ B, X x ∈ Icc l u) (hT : T ⊆ Icc l u)
    (h : ∀ p, OnSet B p → push B p f = m → transport B f X T p a)
    (s : ∀ i, Site (w i) (l i) (u i)) :
    0 < ∑ x ∈ T, wt w x ∧
    ∑ y ∈ S, m y * log (push B (wt w ∘ X) f y) ≤ log (∑ x ∈ T, wt w x) + a := by
  obtain ⟨g,c,e⟩ := Dual.extend s
  have pos (x) (hx : x ∈ Icc l u) : 0 < wt w x := (e x hx).symm ▸ exp_pos _
  obtain ⟨p,hp,hf,eq⟩ := condGibbs (W := wt w ∘ X) hm sub (fun x hx => pos _ (hX x hx))
  obtain ⟨q,hq,order,he⟩ := h p hp hf
  have gcomp : (∑ x ∈ T, log (wt w x) * q x) ≥ ∑ x ∈ B, log ((wt w ∘ X) x) * p x := by
    rw [sum_congr rfl (fun x hx => by rw [e _ (hT hx),log_exp]),
      sum_congr (rfl : B = B) (fun x hx => by rw [Function.comp_apply,e _ (hX _ hx),log_exp])]
    simp only [Dual.V,neg_mul,sum_neg_distrib,sum_mul]
    rw [sum_comm,sum_comm (s := B)]
    exact neg_le_neg (sum_le_sum fun i _ => order i (g i) (c i))
  have vb := variational hq (fun x hx => pos _ (hT hx))
  exact ⟨sum_pos (fun x hx => pos _ (hT hx)) (lawMember hq),by linarith⟩

theorem ofBalance {C : Finset (Vec n)} {p : Vec n → ℝ}
    (h : balanceAt A C b p a) : transport C A.mulVec id (fiber A C b) p a := by
  obtain ⟨q,hq,off,order,he⟩ := h
  have supp (x) (hx : x ∉ fiber A C b) : q x = 0 := by
    by_cases mem : x ∈ C
    · exact off x fun e => hx (mem_filter.mpr ⟨mem,e⟩)
    exact hq.off x mem
  have restrict (g : Vec n → ℝ) : ∑ x ∈ fiber A C b, g x * q x = ∑ x ∈ C, g x * q x :=
    sum_subset (filter_subset _ _) (fun x _ hx => by rw [supp _ hx,mul_zero])
  refine ⟨q,⟨hq.nn,supp,(sum_subset (filter_subset _ _) (fun x _ hx => supp _ hx)).trans
    hq.norm⟩,fun i g hg => ?_,?_⟩
  · rw [restrict (fun x => g (x i))]
    exact order i g hg
  rw [entOn supp hq.off]
  exact he

theorem finiteDual {Y : Finset (Vec r)} {μ : Vec r → ℝ}
    (hm : OnSet Y μ) (sub : Y ⊆ (Icc l u).image A.mulVec) :
    (∀ p, OnSet (Icc l u) p → pushed A (Icc l u) p = μ → balanceAt A (Icc l u) b p a) ↔
    (∀ w, (∀ i, Site (w i) (l i) (u i)) → 0 < count A l u w b ∧
      ∑ y ∈ Y, μ y * log (count A l u w y) ≤ log (count A l u w b) + a) := by
  constructor
  · intro h w s
    exact countsOfTransport (T := fiber A (Icc l u) b) (X := id) hm sub (fun _ h => h)
      (filter_subset _ _) (fun p hp e => ofBalance (h p hp e)) s
  intro h p hp he
  apply Dual.force
  intro g hg
  obtain ⟨pos,le⟩ := h _ (Dual.siteOk hg l u)
  obtain ⟨q,hq,eq⟩ := Dual.gibbs g pos
  refine ⟨q,hq,?_⟩
  have eb : Hcond A (Icc l u) p + ∑ x ∈ Icc l u, log (wt (Dual.site g) x) * p x ≤
      ∑ y ∈ Y, μ y * log (count A l u (Dual.site g) y) :=
    condBound (f := A.mulVec) hp hm he (W := wt (Dual.site g))
      (fun x _ => by rw [Dual.productSite]; exact exp_pos _)
  simp only [Dual.productSite,log_exp,neg_mul,sum_neg_distrib] at eb
  unfold Dual.loss
  unfold Dual.E at *
  linarith
end Mass.Counting
