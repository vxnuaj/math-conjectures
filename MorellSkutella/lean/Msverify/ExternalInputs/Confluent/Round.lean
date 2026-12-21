/- The two directions have separate witnesses. -/
import Msverify.ExternalInputs.Confluent.Trim
import Msverify.ExternalInputs.Confluent.Strip
import Msverify.ExternalInputs.Confluent.Perturb
namespace Msverify.Confluent
open DGG
variable {V A I : Type*} [Fintype V] [Fintype A] [Fintype I]
    [DecidableEq V] [DecidableEq A] [DecidableEq I]
    {u v : A → V} {t : I → V} {f : A → ℝ} {d : I → ℝ} {U : V → Prop}
    {ρ : V → ℕ} {D : ℝ} {upper : Bool} {i : I} {a : A}

omit [Fintype V] [DecidableEq A] [DecidableEq I] in
theorem weaken {P : V → Prop} (hp : ∀ w, P w → U w) (h : Result u v t d D f U upper) :
    Result u v t d D f P upper := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,hg.nonneg,hg.confluent,hg.localSupply,hg.div_eq,hg.zero,hg.above,
    fun hu a ha => hg.cap hu a (hp _ ha),hg.below⟩

theorem stuck_result (hr : ∀ a, ρ (u a) < ρ (v a))
    (h : State u v t d D f (Marked u v f)) (no : Stuck v t d f (Marked u v f))
    (ex : ∃ a, 0 < f a) (ih : Smaller u v I D ρ upper (size ρ t f)) :
    Result u v t d D f (Marked u v f) upper := by
  have low := protected_bound hr h no
  by_contra failed
  apply failed
  apply perturb hr h no low ex _ ih (fun _ _ _ _ hn hs => slide hr ih hn hs)
  intro a w z k ht
  have ne : u a ≠ v a := fun he => (hr a).ne (congrArg ρ he)
  rcases ht with ⟨ha,⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,hm⟩⟩
  · by_cases out : ∃ b, u b = v a ∧ 0 < f b
    · obtain ⟨b,hb,hp⟩ := out
      exact ⟨b,v b,1,fun he => ne (he ▸ hb),hp,Or.inl ⟨hb.symm,rfl,rfl⟩⟩
    push Not at out
    have hu := DGG.mark (u := u) (v := v) (f := f) (v a)
      (fun b _ hb _ hp _ => ((out b hb).not_gt hp).elim)
      (fun b hb hp => ((out b hb).not_gt hp).elim)
    by_cases other : ∃ b, b ≠ a ∧ v b = v a ∧ 0 < f b
    · obtain ⟨b,hne,hb,hp⟩ := other
      exact ⟨b,u b,-1,hne,hp,Or.inr ⟨hb.symm,rfl,rfl,hb.symm ▸ hu⟩⟩
    push Not at other
    exact (failed (trim hr ih le_rfl h no ha hu out other)).elim
  by_cases out : ∃ b, b ≠ a ∧ u b = u a ∧ 0 < f b
  · obtain ⟨b,hne,hb,hp⟩ := out
    exact ⟨b,v b,1,hne,hp,Or.inl ⟨hb.symm,rfl,rfl⟩⟩
  have only (b) (hb : u b = u a) (hp : 0 < f b) : b = a :=
    Classical.byContradiction fun hn => out ⟨b,hn,hb,hp⟩
  have one : OneOut u f (u a) :=
    fun b c hb hc hp hq => (only _ hb hp).trans (only _ hc hq).symm
  have hu := DGG.mark (u := u) (v := v) (f := f) (u a) one
    (fun b hb hp => (only _ hb hp).symm ▸ hm)
  by_cases incoming : ∃ b, v b = u a ∧ 0 < f b
  · obtain ⟨b,hb,hp⟩ := incoming
    exact ⟨b,u b,-1,fun e => ne (by subst b; exact hb.symm),hp,
      Or.inr ⟨hb.symm,rfl,rfl,hb.symm ▸ hu⟩⟩
  push Not at incoming
  exact (failed (strip hr ih h ha (low a ha hm) one incoming)).elim

theorem rounding (hr : ∀ a, ρ (u a) < ρ (v a)) (hp : 0 < D)
    (h : State u v t d D f U) (upper : Bool) : Result u v t d D f U upper := by
  induction hn : size ρ t f using Nat.strong_induction_on generalizing t d f U with
  | h n ih =>
    subst n
    have hs : Smaller u v I D ρ upper (size ρ t f) := fun _ _ _ _ hlt hh => ih _ hlt hh rfl
    by_cases ex : ∃ a, 0 < f a
    · by_cases no : Stuck v t d f U
      · obtain ⟨h',hsub,no'⟩ := protect h no
        exact weaken hsub (stuck_result hr h' no' ex hs)
      unfold Stuck at no
      push Not at no
      obtain ⟨i,a,ha⟩ := no
      exact slide hr hs le_rfl h i a ha
    push Not at ex
    have hz : ∀ a, f a = 0 := fun e => le_antisymm (ex e) (h.nonneg e)
    refine ⟨fun _ _ => 0,by simp,by simp [OneOut],?_,by simp [div,hz],by simp,
      by simp [total,hz,hp],by simp [total,hp.le],by simp [total,hz,hp]⟩
    intro i w
    simp [div,Need]
    split
    · exact (h.pos _).le
    exact le_rfl

end Msverify.Confluent

