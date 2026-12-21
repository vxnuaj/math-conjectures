import PeakLimit
noncomputable section
open Finset Real Matrix Filter
open scoped Matrix Topology
namespace Mass.Rays
open Discrete Counting
variable {n r : ℕ} {A : Mat r n} {b : Vec r} {I : Fin n → Set ℤ}
    {l u : ℕ → Vec n} {P : ℕ → Fin n → Law} {q : Vec n → ℝ}

theorem globalMax (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite)
    (E : Exhausts I (points A I b) l u) (h : ∀ k, Peak A I b (l k) (u k) (P k))
    (hq : q ∈ projectClass A I b)
    (lim : ∀ x, Tendsto (fun k => joint (P k) x) atTop (𝓝 (q x))) :
    IsMaxOn entropy (projectClass A I b) q := by
  intro v hv
  obtain ⟨ψ,C,co,cl,le⟩ := compareSequence box E h hv
  obtain ⟨M,bd⟩ := uniformMoment tu box fin
  have hg (k) := (h (ψ k)).mem.1
  have lo (k) : C k ≤ Hfin (Icc (l (ψ k)) (u (ψ k))) (joint (P (ψ k))) :=
    (le k).trans_eq (entOnSet (hg _))
  exact upperEntropy hg hq.1 (fun k => bd _ _ (E.sub _) _ (h (ψ k)).mem)
    (fun x => (lim x).comp co) lo cl

theorem flatAtLimit (box : ∀ i, allowed (I i)) (E : Exhausts I (points A I b) l u)
    (h : ∀ k, Peak A I b (l k) (u k) (P k))
    (hq : q ∈ projectClass A I b) (m : IsMaxOn entropy (projectClass A I b) q)
    (lim : ∀ x, Tendsto (fun k => joint (P k) x) atTop (𝓝 (q x)))
    (x) (hx : x ∈ points A I b) : q x = exp (-entropy q) := by
  obtain ⟨ψ,C,co,cl,le⟩ := compareSequence box E h hq
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto ((lim x).comp co) (continuous_exp.continuousAt.tendsto.comp cl.neg)
    filter_upwards with k
    change joint (P (ψ k)) x ≤ exp (-C k)
    rw [(h _).flat x hx]
    exact exp_le_exp.mpr (neg_le_neg (le _))
  apply ge_of_tendsto (lim x)
  filter_upwards with k
  rw [(h k).flat x hx]
  exact exp_le_exp.mpr (neg_le_neg (m (peakIn k E h)))

theorem existence (tu : A.IsTotallyUnimodular) (box : ∀ i, allowed (I i))
    (fin : (points A I b).Finite) (ne : (points A I b).Nonempty) :
    ∃ p : Fin n → Law, joint p ∈ projectClass A I b ∧
      IsMaxOn entropy (projectClass A I b) (joint p) ∧
      ∀ x ∈ points A I b, joint p x = exp (-entropy (joint p)) := by
  obtain ⟨l,u,P,q,E,h,hq,lim⟩ := limitExists tu box fin ne
  have m := globalMax tu box fin E h hq lim
  obtain ⟨p,_,_,_,d,_,un⟩ := productMaximum box (avgBracket hq.1 hq.2.1)
  have v : joint p ∈ projectClass A I b := ⟨d.1,d.2.1,by rw [d.2.2,hq.2.2]⟩
  have eq := un q ⟨hq.1,hq.2.1,rfl⟩ (m v)
  subst q
  exact ⟨p,v,m,flatAtLimit box E h hq m lim⟩

end Mass.Rays
