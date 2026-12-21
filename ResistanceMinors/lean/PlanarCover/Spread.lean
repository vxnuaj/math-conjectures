module
public import PlanarCover.Stairs
@[expose] public section
namespace Cover.Voltage
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : V → Finset V)
variable (sym : ∀ u v, v ∈ G u ↔ u ∈ G v)
variable {k : ℕ} (thin : Thin G k) {M : ℚ} (hm : 0 ≤ M) (bd : Budget G M)

include sym thin hm bd in
lemma stairs (b : V) (B : ℕ → Finset V)
    (has : ∀ i, b ∈ B i) (co : ∀ i, conn G (B i))
    (nest : ∀ i, B i ⊆ B (i+1))
    (thick : ∀ i, ∀ v ∈ B i, v ≠ b → G v ⊆ B (i+1))
    (w : ℚ) (hw : 0 ≤ w)
    (n : ℕ) (small : ∀ j < n, ∀ u ∈ G b, u ∉ B (j+1) → (j:ℚ)^2 ≤ w)
    (A F : Finset V) (ca : conn G A) (fr : Front G b A F) (fk : F.card ≤ k)
    (dis : Disjoint A (B n))
    (avoid : ∀ u ∈ A, ∀ v ∈ G u, v ∈ B n → v = b) :
    ∃ f, f b = 0 ∧ (∀ u ∈ A, f u = (n:ℚ)) ∧
      E (cut G b) f ≤ n*((k:ℚ)^2*M) ∧
      ∑ u ∈ G b \ A, (f u)^2 ≤ n*k*w := by
  classical
  induction n generalizing A F with
  | zero => exact ⟨fun _ => 0,by simp,by simp,by simp [E],by simp⟩
  | succ j ih =>
    obtain ⟨C,hac,hc,cd,hmark,hmax⟩ := expand G A (B (j+1)) ca dis
    have bc : b ∉ C := fun h => disjoint_left.mp cd h (has _)
    have far (u) (hu : u ∈ C) (v) (hv : v ∈ G u) (hv' : v ∈ B (j+1)) : v = b :=
      avoid u (hmark u hu ⟨v,hv',(sym u v).mp hv⟩) v hv hv'
    let T := univ.filter fun v => v ∉ C ∧ v ∉ B (j+1) ∧ adj G C v
    have out (u) (hu : u ∈ C) (v) (hv : v ∈ G u) (hn : v ∉ C) (hne : v ≠ b) :
        v ∈ T := mem_filter.mpr ⟨mem_univ _,hn,fun he => hne (far u hu v hv he),u,hu,hv⟩
    have tt (v) (hv : v ∈ T) := (mem_filter.mp hv).2
    have tk : T.card ≤ k := thin C (B (j+1)) T hc (co _) cd (by
      intro v hv
      obtain ⟨h1,h2,h3⟩ := tt v hv
      exact ⟨h1,h2,h3,hmax v h3 h1 h2⟩)
    have ct := grow G C T hc (fun v hv => (tt v hv).2.2)
    have ft : Front G b (C ∪ T) T := by
      refine ⟨subset_union_right,?_⟩
      intro u hu v hv hn hne
      rcases mem_union.mp hu with h|h
      · exact (hn (mem_union_right _ (out u h v hv (fun e => hn (mem_union_left _ e)) hne))).elim
      · exact h
    have notB (u) (hu : u ∈ C ∪ T) : u ∉ B (j+1) :=
      (mem_union.mp hu).elim (fun h => disjoint_left.mp cd h) (fun h => (tt u h).2.1)
    obtain ⟨g,hb,flat,eg,sg⟩ := ih (fun i hi => small i (by omega)) (C ∪ T) T ct ft tk
      (disjoint_left.mpr fun u hu hv => notB u hu (nest j hv))
      (fun u hu v hv he => by
        by_contra hn
        exact notB u hu (thick j v he hn ((sym u v).mp hv)))
    have dft : Disjoint F T :=
      disjoint_left.mpr fun u hu hv => (tt u hv).1 (hac (fr.1 hu))
    obtain ⟨f,h1,h0,ef⟩ := terminals G hm bd F T dft fk tk
    refine ⟨layer A C f g,?_,?_,?_,?_⟩
    · simp [layer,hb,bc,show b ∉ A from fun h => bc (hac h)]
    · intro u hu
      simp [layer,hu,flat u (mem_union_left _ (hac hu))]
    · have hg := glue G sym fr hac bc out h1 h0 flat
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact hg.trans (add_le_add ((cut_le G b f).trans ef) eg)
    · have mk (u) (hu : u ∈ C) (hm' : u ∈ G b) : u ∈ A := hmark u hu ⟨b,has _,hm'⟩
      have sm (u) (hu : u ∈ T) (he : u ∈ G b) : (g u)^2 ≤ w := by
        rw [flat u (mem_union_right _ hu)]
        exact small j (by omega) u he (tt u hu).2.1
      refine (charge G b hac mk f g hw sm).trans ?_
      have ht : (T.card:ℚ) ≤ k := by exact_mod_cast tk
      rw [Nat.cast_succ]
      linarith [mul_le_mul_of_nonneg_right ht hw]

include sym thin hm bd in
lemma profile (hk : 1 ≤ k) (a b : V) (B : ℕ → Finset V)
    (has : ∀ i, b ∈ B i) (co : ∀ i, conn G (B i))
    (nest : ∀ i, B i ⊆ B (i+1))
    (thick : ∀ i, ∀ v ∈ B i, v ≠ b → G v ⊆ B (i+1))
    (w : ℚ) (hw : 0 ≤ w) (n : ℕ)
    (small : ∀ j < n, ∀ u ∈ G b, u ∉ B (j+1) → (j:ℚ)^2 ≤ w)
    (ha : a ∉ B n) (avoid : ∀ v ∈ G a, v ∈ B n → v = b)
    (single : a ∈ G b → (n:ℚ)^2 ≤ w) :
    ∃ f, f a = (n:ℚ) ∧ f b = 0 ∧ E G f ≤
      n*((k:ℚ)^2*M) + 2*(n*k+1)*w := by
  obtain ⟨f,hb,hf,ef,sf⟩ := stairs G sym thin hm bd b B has co nest thick w hw n small
    {a} {a} (one G a) ⟨Subset.rfl,fun _ h _ _ _ _ => h⟩ (by simpa using hk)
    (by simpa using ha) (by simpa using avoid)
  have fa := hf a (mem_singleton_self _)
  refine ⟨f,fa,hb,?_⟩
  rw [restore G sym b f hb]
  have su : ∑ u ∈ G b, (f u)^2 ≤ n*k*w+w := by
    by_cases h : a ∈ G b
    · rw [← sum_erase_add _ _ h]
      rw [sdiff_singleton_eq_erase] at sf
      exact add_le_add sf (fa.symm ▸ single h)
    · rw [sdiff_singleton_eq_erase,erase_eq_of_notMem h] at sf
      exact sf.trans (le_add_of_nonneg_right hw)
  linarith
end Cover.Voltage
