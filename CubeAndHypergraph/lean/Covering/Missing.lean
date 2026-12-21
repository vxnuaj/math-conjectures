import Covering.Model

/-! Transfer conditional on a single missing edge. This yields an integral
and a weighted local bound, with one probe omitted from the denominator. -/
open Finset
noncomputable section
namespace Covers.Lower
open Law Classical

variable {Z W C I : Type} [Fintype Z] [Fintype W] [DecidableEq W]
    [Fintype C] [Nonempty C]

lemma omit_bound (Q : Law Z) (a : Z → ℝ) (F : I → Z → ℝ)
    (p : ℝ) (ha : Q.avg a = p) (hf : ∀ i, Q.avg (F i) = p)
    (hp : ∀ i, p^2 ≤ Q.avg (fun z => a z * F i z))
    (T : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (u : ℝ) :
    (1-p)*(u - p * ∑ i ∈ T, w i) ≤
    Q.avg (fun z => (1-a z) * (u - ∑ i ∈ T, w i * F i z)) := by
  have lo (i) : Q.avg (fun z => (1-a z)*(w i*F i z)) ≤ (1-p)*p * w i := by
    have e (z) : (1-a z)*(w i*F i z) = (F i z-a z*F i z)*w i := by ring
    simp_rw [e]
    rw [Q.mul,Q.sub,hf]
    exact mul_le_mul_of_nonneg_right (by linarith [hp i]) (hw i)
  have hi : Q.avg (fun z => (1-a z) * ∑ i ∈ T, w i*F i z) ≤
      (1-p)*p * ∑ i ∈ T, w i := by
    simp_rw [mul_sum]
    have e : ∀ (f : I → Z → ℝ), Q.avg (fun z => ∑ i ∈ T, f i z) =
        ∑ i ∈ T, Q.avg (f i) := by
      intro f
      simp only [avg,mul_sum]
      rw [sum_comm]
    rw [e (fun i z => (1-a z)*(w i*F i z))]
    exact sum_le_sum fun i _ => lo i
  have e (z) : (1-a z) * (u - ∑ i ∈ T, w i*F i z) =
      (1-a z)*u - (1-a z)*(∑ i ∈ T, w i*F i z) := mul_sub _ _ _
  simp_rw [e]
  rw [Q.sub,Q.mul,Q.sub,Q.const,ha]
  linarith

lemma omit_cost (e : Finset W) (x : I → Finset W)
    (rank : ∀ i, (x i).card = e.card)
    (P : Multiset C → Prop) (T : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {u : ℝ}
    (hu : 0 < u) (high : ∀ g : W ↪ C, ¬P (e.val.map g) →
      u ≤ ∑ i ∈ T, w i * flag (P ((x i).val.map g)))
    {k : ℕ} (hk : 0 < k) (big : k*(Fintype.card W * Fintype.card W) < Fintype.card C) :
    let p := (flat (W → C)).avg (fun g => flag (P (e.val.map g)))
    (1-p)*(u-p*∑ i ∈ T, w i) ≤ u/(k:ℝ) := by
  intro p
  let a (g : W → C) := flag (P (e.val.map g))
  let F (i : I) (g : W → C) := flag (P ((x i).val.map g))
  let Q := flat (W → C)
  have b := omit_bound Q a F p rfl (fun i => same_mean (rank i) (fun m => flag (P m)))
    (fun i => overlap (rank i).symm (fun m => flag (P m))) T w hw u
  apply b.trans
  let bad (g : W → C) := ¬Function.Injective g
  have hi (g : W → C) :
      (1-a g)*(u-∑ i ∈ T, w i*F i g) ≤ u*flag (bad g) := by
    by_cases he : P (e.val.map g)
    · simpa [a,flag,he] using mul_nonneg hu.le (flag_nn (bad g))
    by_cases hg : Function.Injective g
    · have h := high ⟨g,hg⟩ he
      simp only [a,flag,he,if_false,sub_zero,one_mul,bad,hg,not_true_eq_false,mul_zero]
      exact sub_nonpos.mpr h
    have nn : 0 ≤ ∑ i ∈ T, w i*F i g :=
      sum_nonneg fun i _ => mul_nonneg (hw i) (flag_nn _)
    simpa [a,flag,he,bad,hg] using sub_le_self u nn
  apply (Q.mono hi).trans
  rw [Q.smul,flat_flag,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_assoc,mul_comm _ (k:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (almost_injective k big).le) hu.le

variable {D Y : Type} [Fintype D] [Fintype Y] [Nonempty Y]

/-- The omitted probe may carry positive weight in the unconditional test.
The bound remains meaningful with no remaining weight. -/
theorem missing (R : Finset (Finset D)) {r t : ℕ}
    (hr : ∀ x ∈ R, x.card = r) (ht : t ≤ R.card)
    (φ : Y → D → W) (proper : ∀ y, ∀ a ∈ R, (a.val.map (φ y)).Nodup)
    (e : Finset W) (x : I → Finset W) (rank : ∀ i, (x i).card = e.card)
    (T : Finset I) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {u : ℝ} (hu : 0 < u)
    (high : ∀ P : Multiset W → Prop, (∀ y, accepted R t (φ y) P) → ¬P e.val →
      u ≤ ∑ i ∈ T, w i * flag (P (x i).val)) :
    density R r t = 1 ∨ u ≤ density R r t * ∑ i ∈ T, w i := by
  let c := density R r t
  let M := ∑ i ∈ T, w i
  have nn : 0 ≤ M := sum_nonneg (fun i _ => hw i)
  by_contra! bad
  have h : c < 1 := lt_of_le_of_ne (density_one ..) bad.1
  have b : 0 < (1-c)*(u-c*M) := mul_pos (sub_pos.mpr h) (sub_pos.mpr bad.2)
  obtain ⟨k,hk⟩ := exists_nat_gt (u/((1-c)*(u-c*M)))
  have kp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp ((div_pos hu b).trans hk)
  let n := Fintype.card D + Fintype.card W + k*(Fintype.card W*Fintype.card W) + 1
  haveI : Nonempty (Fin n) := ⟨⟨0,by unfold n; omega⟩⟩
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := D) (β := Fin n)
    (by rw [Fintype.card_fin]; unfold n; omega)
  haveI := Function.Embedding.nonempty_of_card_le (α := W) (β := Fin n)
    (by rw [Fintype.card_fin]; unfold n; omega)
  let f (z : (W ↪ Fin n) × Y) := z.1 ∘ φ z.2
  have ok (z) (a : Finset D) (ha : a ∈ R) : (a.val.map (f z)).Nodup := by
    rw [show f z = z.1 ∘ φ z.2 from rfl,← Multiset.map_map]
    exact Multiset.Nodup.map z.1.injective (proper z.2 a ha)
  obtain ⟨P,hit,pay⟩ := model R f (fun g : W → Fin n => e.val.map g) i ok hr ht
  have high' (g : W ↪ Fin n) (he : ¬P (e.val.map g)) :
      u ≤ ∑ j ∈ T, w j * flag (P ((x j).val.map g)) := by
    apply high (fun a => P (a.map g)) _ he
    intro y
    simpa only [accepted,Multiset.map_map,f] using hit (g,y)
  have z := omit_cost e x rank P T w hw hu high' kp
    (by rw [Fintype.card_fin]; unfold n; omega)
  have strict : u/(k:ℝ) < (1-c)*(u-c*M) := by
    rw [div_lt_iff₀ (by positivity),mul_comm]
    exact (div_lt_iff₀ b).mp hk
  apply strict.not_ge
  apply le_trans _ z
  apply mul_le_mul (sub_le_sub_left pay 1)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right pay nn) u)
    (sub_nonneg.mpr bad.2.le) (sub_nonneg.mpr (pay.trans h.le))

/-- Distinct probes, one of which must be absent in the test. -/
theorem local_gap (R : Finset (Finset D)) {r t : ℕ} (hr : ∀ x ∈ R, x.card = r) (ht : t ≤ R.card)
    (φ : Y → D → W) (proper : ∀ y, ∀ a ∈ R, (a.val.map (φ y)).Nodup)
    (A : Finset (Finset W)) (e : Finset W) (he : e ∈ A)
    (rank : ∀ a ∈ A, a.card = e.card) {u : ℕ} (hu : 0 < u)
    (high : ∀ P : Multiset W → Prop, (∀ y, accepted R t (φ y) P) → ¬P e.val →
      u ≤ (A.filter fun x => P x.val).card) :
    density R r t = 1 ∨ (u:ℝ) ≤ density R r t * ((A.card:ℝ)-1) := by
  haveI : Nonempty ↥A := ⟨⟨e,he⟩⟩
  let T := (univ : Finset ↥A).erase ⟨e,he⟩
  have hT : (∑ _ ∈ T, (1:ℝ)) = (A.card:ℝ)-1 := by
    have hp : 0 < A.card := card_pos.mpr ⟨e,he⟩
    simp [T,card_erase_of_mem, Nat.cast_sub hp]
  rw [← hT]
  apply missing R hr ht φ proper e Subtype.val (fun a => rank a a.property)
    T (fun _ => 1) (by simp) (by positivity)
  intro P hP h
  have eq : ∑ a ∈ T, (1:ℝ) * flag (P a.val.val) = ((A.filter fun a => P a.val).card:ℝ) := by
    simp only [T,one_mul]
    have aux := sum_erase_add univ (fun a : ↥A => flag (P a.val.val)) (mem_univ (⟨e,he⟩ : ↥A))
    rw [show flag (P (⟨e,he⟩ : ↥A).val.val) = 0 by simp [flag,h], add_zero] at aux
    rw [aux,sum_coe_sort A (fun a => flag (P a.val)),
      card_filter,Nat.cast_sum]
    simp [flag]
  rw [eq]
  exact_mod_cast high P hP h
end Covers.Lower
