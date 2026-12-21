import Extension.Pairs
open Finset Matrix Function
open scoped Classical
noncomputable section
namespace Ferrers.Stab

namespace Layer
abbrev V (I : Type) (n : ℕ) := fun _ : I => Fin n × Fin 2
def rank {I : Type} {n : ℕ} (_ : I) (a : Fin n × Fin 2) := a.1.val
def level {I : Type} {n : ℕ} (_ : I) (a : Fin n × Fin 2) := 2*a.1.val + a.2.val
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} (k : J → I → Fin n)

def Anti := ∀ a b : J, a ≠ b → ∃ i, k b i < k a i
def below (x : Point (V I n)) :=
  ∃ a, (∀ i, (x i).1 ≤ k a i) ∧ (∃ i, (x i).1 < k a i)
def site (a : Fin 2 × J) : Point (V I n) := fun i => (k a.2 i,a.1)
def family (x : Point (V I n)) := below k x ∨ ∃ a, site k a = x
def repair (x : Point (V I n)) := below k x ∨ ∃ a, site k (0,a) = x

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem earlier (h : Anti k) (a : J) {x : Point (V I n)} (lo : below k x) :
    ∃ i, (x i).1 < k a i := by
  obtain ⟨b,le,i,lt⟩ := lo
  by_cases ne : a = b
  · subst b;exact ⟨i,lt⟩
  obtain ⟨j,l⟩ := h a b ne
  exact ⟨j,(le j).trans_lt l⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem fr (h : Anti k) (a) : edge rank (below k) (site k a) :=
  ⟨fun _ hz => earlier k h _ hz,fun _ le lt => ⟨a.2,le,lt⟩⟩

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem code [Nontrivial I] (h : Anti k) : Law.Code (site k) := by
  intro i
  rintro ⟨a,j⟩ ⟨b,l⟩ eq
  have e (m : I) (ne : m ≠ i) : (k j m,a) = (k l m,b) := congrFun eq ⟨m,ne⟩
  obtain ⟨m,hm⟩ := exists_ne i
  have ab := (Prod.mk.inj (e m hm)).2
  have jl : j = l := by
    by_contra ne
    obtain ⟨u,hu⟩ := h j l ne
    obtain ⟨v,hv⟩ := h l j (Ne.symm ne)
    have ui : u = i := by
      by_contra d
      exact hu.ne ((Prod.mk.inj (e u d)).1.symm)
    have vi : v = i := by
      by_contra d
      exact hv.ne ((Prod.mk.inj (e v d)).1)
    subst u;subst v;exact (not_lt.mpr hu.le) hv
  rw [ab,jl]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem close {x y : Point (V I n)} (le : ∀ i, (y i).1 ≤ (x i).1)
    (hx : below k x) : below k y := by
  obtain ⟨a,h,i,l⟩ := hx
  exact ⟨a,fun j => (le j).trans (h j),i,(le i).trans_lt l⟩

omit [Fintype J] [DecidableEq J] in
theorem base_ok : Ample univ (below k) := by
  apply down_ample rank
  intro i a b e x h
  apply close k _ h
  intro j
  by_cases eq : j = i
  · subst j;simpa only [update_self] using (show a.1 ≤ b.1 from e)
  simp [eq]

omit [Fintype J] [DecidableEq J] in
theorem repair_ok : Ample univ (repair k) := by
  apply down_ample level
  intro i a b e x h
  unfold level at e
  have le (j : I) : (update x i a j).1 ≤ (update x i b j).1 := by
    by_cases eq : j = i
    · subst j;simp;omega
    simp [eq]
  rcases h with h | ⟨j,hj⟩
  · exact .inl (close k le h)
  have bi : (k j i, (0:Fin 2)) = b := by simpa [site] using congrFun hj i
  by_cases eq : a = b
  · subst a;exact .inr ⟨j,hj⟩
  left
  refine ⟨j,fun m => (le m).trans_eq ?_,i,?_⟩
  · rw [← hj];rfl
  simp
  subst b
  have ne : a.1 ≠ k j i ∨ a.2 ≠ 0 := by
    by_contra! h;exact eq (Prod.ext h.1 h.2)
  simp at e
  omega

theorem layer_formula [Nontrivial I]
    (h : Anti k) (p : Law (V I n)) (o : Point (V I n)) (pos : 0 < Hbox p o univ (family k)) :
    minor p o univ (family k) / Hbox p o univ (family k) =
      ∏ j, (1 - ∏ i, odds p rank i (k j i,0) (k j i,1)) := by
  apply pairs p rank o (below k) _ (site k) (code k h) (fr k h) (fun _ => Iff.rfl) (base_ok k)
  · exact fun j l ne _ _ => h j l ne
  · exact fun _ _ => rfl
  · exact fun _ _ e => zero_ne_one (congrArg Prod.snd e)
  exact pos
end Layer
end Ferrers.Stab
