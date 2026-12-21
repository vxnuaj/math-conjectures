import CorrectSequence
noncomputable section
open Finset Real Matrix Filter
open scoped Topology Matrix
namespace Mass.Discrete
variable {n r : ℕ} {p : Vec n → ℝ} {A : Mat r n} {b : Vec r}
    {I : Fin n → Set ℤ} {B : Finset (Vec n)}

theorem firstMean (hp : First p) : HasSum (fun x => p x • liftV x) (avg p) := by
  change Tendsto (fun s : Finset (Vec n) => ∑ y ∈ s, p y • liftV y) atTop (𝓝 (avg p))
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,liftV,smul_eq_mul,mul_comm (p _)]
  exact (hp.coord i).hasSum

theorem finiteMean (hp : OnSet B p) (hm : liftA A *ᵥ avg p = liftV b) :
    meanOutput A B p b := by
  intro j
  have e := (finiteFirst hp).imageMean A j
  rw [hm] at e
  exact (tsum_eq_sum (f := fun x => ((A *ᵥ x) j:ℝ)*p x) (s := B)
    (fun x hx => by rw [hp.off _ hx,mul_zero])).symm.trans e.tsum_eq

theorem finiteBox (box : ∀ i, (I i).OrdConnected) (hp : OnSet B p)
    (hs : ∀ x ∈ B, ∀ i, x i ∈ I i) :
    ∃ l u, inside I l u ∧ OnSet (Icc l u) p := by
  choose L hl low using fun i : Fin n => exists_min_image B (fun x => x i) (Info.lawMember hp)
  choose R hr high using fun i : Fin n => exists_max_image B (fun x => x i) (Info.lawMember hp)
  let l i := L i i
  let u i := R i i
  have sub : B ⊆ Icc l u :=
    fun x hx => mem_Icc.mpr ⟨fun i => low i x hx,fun i => high i x hx⟩
  exact ⟨l,u,fun i => (box i).out (hs _ (hl i) _) (hs _ (hr i) _),
    hp.nn,fun x hx => hp.off _ (fun e => hx (sub e)),
    (sum_subset sub (fun x _ h => hp.off _ h)).symm.trans hp.norm⟩

theorem inputSequence (box : ∀ i, (I i).OrdConnected) (hp : First p) (hs : inBox p I) :
    ∃ (l u : ℕ → Vec n) (f : ℕ → Vec n → ℝ),
      (∀ k, inside I (l k) (u k)) ∧ (∀ k, OnSet (Icc (l k) (u k)) (f k)) ∧
      (∀ k, avg (f k) = avg p) ∧ (∀ k x, f k x ≤ 2*p x) ∧
      ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (p x)) := by
  let w (y) := ((1:ℝ),liftV (n := n) y)
  have h : HasSum (fun x => p x • w x) ((1:ℝ),avg p) := by
    simpa only [w,Prod.smul_mk,smul_eq_mul,mul_one] using hp.norm.prodMk (firstMean hp)
  obtain ⟨Y,q,hy,off,dom,eq,lim⟩ := repairSequence w p hp.nn h
  have hq (k) : OnSet (Y k) (q k) := by
    refine ⟨fun x => ?_,off k,?_⟩
    · by_cases mem : x ∈ Y k
      · exact (hy _ _ mem).2.le
      exact (off k x mem).ge
    have e := congrArg Prod.fst (eq k)
    simpa only [Prod.fst_sum,Prod.smul_fst,w,smul_eq_mul,mul_one] using e
  choose l u sub hbox using fun k => finiteBox box (hq k) (fun x hx => hs x (hy _ _ hx).1.ne')
  refine ⟨l,u,q,sub,hbox,fun k => ?_,dom,lim⟩
  have e := congrArg Prod.snd (eq k)
  simp only [Prod.snd_sum,Prod.smul_snd,w] at e
  have t := firstMean (finiteFirst (hq k))
  rw [← t.tsum_eq,tsum_eq_sum (s := Y k) (fun x hx => by rw [off _ _ hx,zero_smul])]
  exact e

end Mass.Discrete
