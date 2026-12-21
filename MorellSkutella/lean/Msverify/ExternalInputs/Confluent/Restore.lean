/- A terminal slide and a source contraction each restore one arc. -/
import Msverify.ExternalInputs.Confluent.State
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}


noncomputable def put (g : I → A → ℝ) (p : I → ℝ) (a : A) (i : I) (e : A) :=
  g i e + if e = a then p i else 0

omit [Fintype V] in
theorem peel_div (u v : A → V) (f : A → ℝ) (a : A) (q : ℝ) (w : V) :
    div u v (peel f a q) w = div u v f w -
      ((if u a = w then q else 0) - if v a = w then q else 0) := by
  simp [div,peel,Finset.sum_sub_distrib]
  ring

omit [Fintype V] [Fintype I] [DecidableEq I] in
theorem put_div (u v : A → V) (g : I → A → ℝ) (a : A) (p : I → ℝ) (i : I) (w : V) :
    div u v (put g p a i) w = div u v (g i) w +
      ((if u a = w then p i else 0) - if v a = w then p i else 0) := by
  simp [div,put,Finset.sum_add_distrib]
  ring

omit [Fintype V] [Fintype I] [DecidableEq I] [DecidableEq V] [Fintype A] in
theorem put_unary {g : I → A → ℝ} {p : I → ℝ}
    (hg : ∀ i w, OneOut u (g i) w)
    (tail : ∀ i, p i ≠ 0 → ∀ b, u b = u a → g i b = 0)
    (i w) : OneOut u (put g p a i) w := by
  intro b c hb hc hp hq
  by_cases he : w = u a ∧ p i ≠ 0
  · have h1 := tail i he.2 b (hb.trans he.1)
    have h2 := tail i he.2 c (hc.trans he.1)
    have hba : b = a := by by_contra hn; simp [put,h1,hn] at hp
    have hca : c = a := by by_contra hn; simp [put,h2,hn] at hq
    exact hba.trans hca.symm
  have z (e) (h : u e = w) : put g p a i e = g i e := by
    by_cases e' : e = a
    · subst e
      have hz : p i = 0 := by by_contra hn; exact he ⟨h.symm,hn⟩
      simp [put,hz]
    simp [put,e']
  rw [z _ hb] at hp
  rw [z _ hc] at hq
  exact hg i w b c hb hc hp hq

omit [Fintype V] [DecidableEq I] in
theorem restore {t' : I → V} {p : I → ℝ} {g : I → A → ℝ} {q : ℝ}
    (hs : Sol u v t' d D (peel f a q) U upper g) (ha : 0 < f a)
    (hp : ∀ i, 0 ≤ p i) (sum : ∑ i, p i = q)
    (tail : ∀ i, p i ≠ 0 → ∀ b, u b = u a → g i b = 0)
    (hsup : ∀ i w, 0 ≤ div u v (g i) w +
      ((if u a = w then p i else 0) - if v a = w then p i else 0) + Need t d i w)
    (cap : U (v a) → f a = q ∧ q ≤ D) :
    Result u v t d D f U upper := by
  have ht (b) : total (put g p a) b = total g b + if b = a then q else 0 := by
    by_cases he : b = a <;> simp [total,put,he,Finset.sum_add_distrib,sum]
  refine ⟨_,⟨?_,put_unary hs.confluent tail,?_,?_,?_,?_,?_,?_⟩⟩
  · intro i b
    unfold put
    exact add_nonneg (hs.nonneg _ _) (by split <;> simp [hp])
  · intro i w
    rw [put_div]
    exact hsup i w
  · intro w
    simp only [put_div,Finset.sum_add_distrib,Finset.sum_sub_distrib,hs.div_eq,peel_div]
    split_ifs <;> simp [sum]
  · intro i b hb
    have hne : b ≠ a := by rintro rfl; exact ha.ne' hb
    simp [put,hne,hs.zero i b (by simp [peel,hne,hb])]
  · intro hu b
    rw [ht]
    have h := hs.above hu b
    unfold peel at h
    linarith
  · intro hu b hb
    rw [ht]
    by_cases he : b = a
    · subst b
      obtain ⟨he,hle⟩ := cap hb
      have hz (i) := hs.zero i a (by simp [peel,he])
      simpa [total,hz] using hle
    simpa [he] using hs.cap hu b hb
  · intro hl b
    rw [ht]
    have h := hs.below hl b
    unfold peel at h
    linarith

end Msverify.Confluent

