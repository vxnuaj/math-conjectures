import Msverify.K3.Independent.FiniteScore
import Msverify.K3.Independent.FiniteLimit

namespace Msverify.K3.Game

open C1 Finset

/-- The original guarantee with a variable factor. -/
def Factor (k : ℕ) [NeZero k] (c : ℝ) : Prop :=
  ∀ (V A : Type) [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (u v : A → V) (s : V) (t : Fin k → V) (d : Fin k → ℝ) (x : A → ℝ),
    Acyclic u v → Function.Injective t → (∀ i, t i ≠ s) →
    (∀ i, 0 < d i) → EquationOne u v s t d x →
    ∃ p : Routing u v s t, ∀ a, |routingLoad u v d p a - x a| ≤ c * largest d

noncomputable def optimum (k : ℕ) [NeZero k] : ℝ := sInf {c | Factor k c}

variable {k N R : ℕ} [NeZero k]

theorem original (k : ℕ) [NeZero k] : At k ↔ Factor k 1 := by
  unfold At Factor Good
  simp only [one_mul,abs_le]
  constructor
  · intro h V A fv fa ev ea u v s t d x ac hi hn hd hx
    obtain ⟨p,hp⟩ := h V A u v s t d x ac hi hn hd hx
    refine ⟨p,fun a => ?_⟩
    specialize hp a
    constructor <;> linarith
  intro h V A fv fa ev ea u v s t d x ac hi hn hd hx
  obtain ⟨p,hp⟩ := h V A u v s t d x ac hi hn hd hx
  refine ⟨p,fun a => ?_⟩
  specialize hp a
  constructor <;> linarith

theorem scale_max (z : Fin k → ℕ) :
    largest (fun i => (z i : ℝ)) = (univ.sup z : ℕ) := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup univ univ_nonempty z
  apply le_antisymm
  · apply sup'_le
    intro j hj
    exact_mod_cast (le_sup (f := z) hj)
  rw [he]
  exact le_sup' (fun i => (z i : ℝ)) hi

theorem test_of_factor {c : ℝ} (h : Factor k c) (hR : c * N < (R : ℝ)) :
    passes k N R = true := by
  apply (passes_iff ..).mpr
  intro z hz hm V A fv fa ev ea u v s t x ac hi hn hx
  obtain ⟨p,hp⟩ := h V A u v s t _ x ac hi hn (fun i => by exact_mod_cast hz i) hx
  refine ⟨p,fun a => (hp a).trans_lt ?_⟩
  rw [scale_max,hm]
  exact hR

theorem lower (hN : 0 < N) {c : ℝ} (h : Factor k c) :
    (score k N : ℝ) / N ≤ c := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
  by_contra! hl
  exact Bool.false_ne_true ((below hN).symm.trans (test_of_factor h hl))

theorem upper (k : ℕ) [NeZero k] (hN : 0 < N) :
    Factor k (((score k N : ℝ)+k)/N) := by
  intro V A fv fa ev ea u v s t d x ac hi hn hd hx
  obtain ⟨p,hp⟩ := grid_sharp hN ((passes_iff ..).mp (above k N))
    V A u v s t d x ac hi hn hd hx
  refine ⟨p,fun a => (hp a).le.trans ?_⟩
  push_cast
  exact le_of_eq (by ring)

theorem brackets (k : ℕ) [NeZero k] (hN : 0 < N) :
    (score k N : ℝ) / N ≤ optimum k ∧ optimum k ≤ ((score k N : ℝ)+k)/N := by
  have hm : (((score k N : ℝ)+k)/N) ∈ {c | Factor k c} := upper k hN
  have hl : ∀ y ∈ {c | Factor k c}, (score k N : ℝ) / N ≤ y :=
    fun _ h => lower hN h
  exact ⟨le_csInf ⟨_,hm⟩ hl,csInf_le ⟨_,hl⟩ hm⟩

theorem approximation (k : ℕ) [NeZero k] (hN : 0 < N) :
    |optimum k - (score k N : ℝ)/N| ≤ (k : ℝ)/N := by
  obtain ⟨h1,h2⟩ := brackets k hN
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  rw [add_div] at h2
  linarith

theorem all_grids (k : ℕ) [NeZero k] :
    At k ↔ ∀ N : ℕ, 0 < N → passes k N (N+1) = true := by
  constructor
  · intro h N _
    apply test_of_factor ((original k).mp h)
    push_cast
    linarith
  intro h
  apply real_of_all
  intro z hz
  have hm : 0 < univ.sup z := (hz 0).trans_le (le_sup (f := z) (mem_univ _))
  exact (passes_iff ..).mp (h _ hm) z hz rfl

end Msverify.K3.Game
