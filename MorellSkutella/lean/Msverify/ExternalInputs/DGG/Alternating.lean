/- A non-backtracking continuation produces a nonzero signed circulation. -/
import Msverify.Shared.SSUF

namespace Msverify.DGG
variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {u v : A → V} {f : A → ℝ} {U : V → Prop}

/-- Traverse any positive arc forward, or one with a protected head in reverse. -/
def Turn (u v : A → V) (f : A → ℝ) (U : V → Prop) (a : A) (r t : V) (z : ℤ) : Prop :=
  0 < f a ∧ ((r = u a ∧ t = v a ∧ z = 1) ∨ (r = v a ∧ t = u a ∧ z = -1 ∧ U (v a)))

def Legal (v : A → V) (f : A → ℝ) (U : V → Prop) (g : A → ℤ) : Prop :=
  ∀ e, g e = 0 ∨ (g e = 1 ∧ 0 < f e) ∨ (g e = -1 ∧ 0 < f e ∧ U (v e))

def Trail (u v : A → V) (f : A → ℝ) (U : V → Prop) (S : Finset V)
    (a : A) (r t : V) (z : ℤ) : Prop :=
  Turn u v f U a r t z ∧ t ∈ S ∧ ∀ w ∈ S, ∃ g,
    Legal v f U g ∧ (∀ i, div u v g i = endpointBalance w t 1 i) ∧
    ∀ e, g e ≠ 0 → u e ∈ S ∧ v e ∈ S ∧ ((u e = t ∨ v e = t) → e = a)

omit [Fintype V] in
theorem extend {a : A} {r t w : V} {z : ℤ} {g : A → ℤ}
    (ht : Turn u v f U a r t z) (h : Legal v f U g) (ha : g a = 0)
    (hd : ∀ i, div u v g i = endpointBalance w r 1 i) :
    Legal v f U (addOnArc g a z) ∧
    (∀ i, div u v (addOnArc g a z) i = endpointBalance w t 1 i) ∧
    addOnArc g a z a ≠ 0 := by
  refine ⟨fun e => ?_,fun i => ?_,?_⟩
  · by_cases he : e = a
    · subst e
      rw [addOnArc,if_pos rfl,ha,zero_add]
      rcases ht with ⟨hp,⟨_,_,hz⟩|⟨_,_,hz,hu⟩⟩
      · exact Or.inr (Or.inl ⟨hz,hp⟩)
      exact Or.inr (Or.inr ⟨hz,hp,hu⟩)
    simpa [addOnArc,he] using h e
  · rw [div_addOnArc,hd]
    rcases ht.2 with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,_⟩ <;>
      simp only [endpointBalance,eq_comm (a := i)] <;> split_ifs <;> omega
  · rcases ht.2 with ⟨_,_,hz⟩|⟨_,_,hz,_⟩ <;> simp [addOnArc,ha,hz]

theorem alternating
    (start : ∃ a, 0 < f a)
    (next : ∀ a r t z, Turn u v f U a r t z →
      ∃ b w k, b ≠ a ∧ Turn u v f U b t w k) :
    ∃ g, Legal v f U g ∧ (∀ i, div u v g i = 0) ∧ ∃ a, g a ≠ 0 := by
  classical
  let F := Finset.univ.filter fun S => ∃ a r t z, Trail u v f U S a r t z
  have hF : F.Nonempty := by
    obtain ⟨a,ha⟩ := start
    refine ⟨{v a},Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,u a,v a,1,
      ⟨ha,Or.inl ⟨rfl,rfl,rfl⟩⟩,Finset.mem_singleton_self _,?_⟩⟩
    intro w hw
    rw [Finset.mem_singleton] at hw
    subst w
    exact ⟨0,fun _ => Or.inl rfl,by simp [div,endpointBalance],by simp⟩
  obtain ⟨S,hS,hm⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨_,a,r,t,z,ht,hmem,hpaths⟩ := Finset.mem_filter.mp hS
  obtain ⟨b,w,k,hba,hb⟩ := next _ _ _ _ ht
  have hbe : (u b = t ∧ v b = w) ∨ (v b = t ∧ u b = w) := by
    rcases hb.2 with ⟨h1,h2,_⟩|⟨h1,h2,_⟩
    · exact Or.inl ⟨h1.symm,h2.symm⟩
    exact Or.inr ⟨h1.symm,h2.symm⟩
  have hn (g : A → ℤ)
      (h : ∀ e, g e ≠ 0 → u e ∈ S ∧ v e ∈ S ∧ ((u e = t ∨ v e = t) → e = a)) :
      g b = 0 := by
    by_contra h'
    exact hba ((h _ h').2.2 (hbe.imp And.left And.left))
  by_cases hw : w ∈ S
  · obtain ⟨g,hg,hd,hs⟩ := hpaths _ hw
    obtain ⟨h1,h2,h3⟩ := extend hb hg (hn _ hs) hd
    exact ⟨_,h1,fun i => by rw [h2]; simp [endpointBalance],b,h3⟩
  have hnew : insert w S ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,t,w,k,hb,Finset.mem_insert_self _ _,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact ⟨0,fun _ => Or.inl rfl,by simp [div,endpointBalance],by simp⟩
    obtain ⟨g,hg,hd,hs⟩ := hpaths _ hi
    obtain ⟨h1,h2,_⟩ := extend hb hg (hn _ hs) hd
    refine ⟨_,h1,h2,fun e he => ?_⟩
    by_cases h : e = b
    · subst e
      rcases hbe with ⟨h3,h4⟩|⟨h3,h4⟩ <;> simp [h3,h4,hmem]
    have he' : g e ≠ 0 := by simpa [addOnArc,h] using he
    obtain ⟨h3,h4,_⟩ := hs _ he'
    refine ⟨Finset.mem_insert_of_mem h3,Finset.mem_insert_of_mem h4,?_⟩
    rintro (heq|heq)
    · exact (hw (heq ▸ h3)).elim
    exact (hw (heq ▸ h4)).elim
  have hc := hm _ hnew
  rw [Finset.card_insert_of_notMem hw] at hc
  omega

end Msverify.DGG
