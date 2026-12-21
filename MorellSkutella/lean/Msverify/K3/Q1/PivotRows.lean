/-
Conversion to pivot-only PRE rows. The source LP lists an upper
prefix row only at entries and a lower row only at exits. The third
box is tightened in place at the PC1 star.
-/
import Msverify.K3.Q1.PC1Certificates

namespace Msverify.K3.Q1.Word.Shape
noncomputable section

variable {A : Type*} (w : Shape A)

def entering : Slot A → Bool
  | .inr (.exit _) => false
  | _ => true

/-- A subset of the source LP rows, plus the lower boxes implicit
in its nonnegative variable convention. EB1 is never required. -/
inductive Pivot : Form A → Prop where
  | low {t} : t ∈ w.word → (g : Group) → Pivot (fun y => y g (key t))
  | pair {t} : t ∈ w.word → Pivot (fun y => w.width .pair - y .pair (key t))
  | third {t} : t ∈ w.word → stars t = 0 → Pivot (fun y => 1 - y .third (key t))
  | entry {a k} : .inr (.entry (a,k)) ∈ w.word →
      Pivot (fun y => slack w.p k (y .pair a) (y .third a))
  | exit {a e} : .inr (.exit (a,e)) ∈ w.word →
      Pivot (fun y => e.cost w.p w.pc - (y .pair a + y .third a))
  | star {a} : .inr (.exit (a,.star)) ∈ w.word → Pivot (fun y => -y .third a)
  | upper {l t r} : w.word = l ++ t :: r → entering t = true → (g : Group) →
      Pivot (fun y => w.width g - w.start g - net (l ++ [t]) (y g))
  | lower {l t r} : w.word = l ++ t :: r → entering t = false → (g : Group) →
      Pivot (fun y => w.start g + net (l ++ [t]) (y g))
  | endRow (g : Group) : Pivot (fun y => w.finish g - w.start g - net w.word (y g))

def Weighted (f : Form A) : Prop :=
  ∃ L : List (ℝ × Form A), (∀ a ∈ L, 0 ≤ a.1 ∧ w.Pivot a.2) ∧
    ∀ y, (L.map (fun a => a.1 * a.2 y)).sum = f y

variable {w} {f g : Form A}

theorem Weighted.zero : w.Weighted (fun _ => 0) := ⟨[], by simp⟩

theorem Weighted.single (hr : w.Pivot f) : w.Weighted f :=
  ⟨[(1,f)], by simp [hr]⟩

theorem Weighted.congr (hf : w.Weighted f) (hfg : ∀ y, f y = g y) : w.Weighted g :=
  funext hfg ▸ hf

theorem Weighted.add (hf : w.Weighted f) (hg : w.Weighted g) :
    w.Weighted (fun y => f y + g y) := by
  obtain ⟨l,hl,el⟩ := hf
  obtain ⟨r,hr,er⟩ := hg
  refine ⟨l ++ r, ?_, fun y => by simp [el,er]⟩
  intro a ha
  exact (List.mem_append.mp ha).elim (hl a) (hr a)

theorem Weighted.scale (hf : w.Weighted f) {c : ℝ} (hc : 0 ≤ c) :
    w.Weighted (fun y => c * f y) := by
  obtain ⟨l,hl,el⟩ := hf
  refine ⟨l.map (fun a => (c * a.1, a.2)), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨mul_nonneg hc (hl b hb).1, (hl b hb).2⟩
  · intro y
    simp only [List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left, el]

theorem Weighted.constant (hne : w.word ≠ []) {c : ℝ} (hc : 0 ≤ c) :
    w.Weighted (fun _ => c) := by
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hne
  have h := (Weighted.single (Pivot.pair ht)).add (.single (.low ht .pair))
  have hp : 0 < w.width .pair := by
    unfold width
    linarith [w.p.alpha_pos, w.p.beta_pos]
  apply (h.scale (div_nonneg hc hp.le)).congr
  intro y
  rw [sub_add_cancel,div_mul_cancel₀ _ hp.ne']

theorem width_nonneg (w : Shape A) (g : Group) : 0 ≤ w.width g := by
  cases g <;> simp [width]
  linarith [w.p.alpha_pos, w.p.beta_pos]

theorem pivot_prefixes (hne : w.word ≠ []) {l r : List (Slot A)}
    (h : w.word = l ++ r) (g : Group) :
    w.Weighted (fun y => w.width g - w.start g - net l (y g)) ∧
    w.Weighted (fun y => w.start g + net l (y g)) := by
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    have hp := w.width_nonneg g
    simp only [net, List.map_nil, List.sum_nil, sub_zero, add_zero]
    constructor <;> apply Weighted.constant hne <;>
      unfold start <;> split <;> linarith
  | append_singleton l t ih =>
    have hs : w.word = l ++ t::r := by simpa [List.append_assoc] using h
    have ht : t ∈ w.word := by simp [hs]
    have hn := Weighted.single (Pivot.low ht g)
    have ⟨hu,hd⟩ := ih hs
    cases he : entering t
    · refine ⟨?_, .single (.lower hs he g)⟩
      apply (hu.add hn).congr
      intro y
      have ht' : signed (y g) t = - y g (key t) := by
        rcases t with a | (⟨a,k⟩ | ⟨a,e⟩) <;> simp [entering,signed,key] at he ⊢
      rw [net_append]
      simp only [net, List.map_singleton, List.sum_singleton, ht']
      ring
    · refine ⟨.single (.upper hs he g), ?_⟩
      apply (hd.add hn).congr
      intro y
      have ht' : signed (y g) t = y g (key t) := by
        rcases t with a | (⟨a,k⟩ | ⟨a,e⟩) <;> simp [entering,signed,key] at he ⊢
      rw [net_append]
      simp only [net, List.map_singleton, List.sum_singleton, ht']
      ring

theorem Row.pivots (hn : w.word ≠ []) (h : w.Row f) : w.Weighted f := by
  cases h with
  | low ht g => exact .single (.low ht g)
  | high ht g =>
    cases g with
    | pair => exact .single (.pair ht)
    | third =>
      rename_i t
      by_cases hz : stars t = 0
      · exact .single (.third ht hz)
      · rcases t with a | (⟨a,k⟩ | ⟨a,e⟩)
        · exact (hz rfl).elim
        · exact (hz rfl).elim
        cases e with
        | thin | mid => exact (hz rfl).elim
        | star =>
          apply ((Weighted.constant hn (show (0 : ℝ) ≤ 1 by norm_num)).add
            (.single (.star ht))).congr
          intro y
          simp [width,key,sub_eq_add_neg]
  | entry ht => exact .single (.entry ht)
  | exit ht => exact .single (.exit ht)
  | star ht => exact .single (.star ht)
  | upper hs g => exact (pivot_prefixes hn hs g).1
  | lower hs g => exact (pivot_prefixes hn hs g).2
  | endRow g => exact .single (.endRow g)

theorem Mix.pivots (h : w.Mix f) (hn : w.word ≠ []) : w.Weighted f := by
  induction h with
  | zero => exact .zero
  | single hr => exact hr.pivots hn
  | add _ _ ih jh => exact ih.add jh
  | scale _ hc ih => exact ih.scale hc

/-- The empty word has no box rows. Under a violation the two
conservation equations alone give negative RHS. -/
theorem empty_certificate (he : w.word = []) (hc : w.violation) :
    ∃ b : ℝ, b < 0 ∧ w.Weighted (fun _ => b) := by
  refine ⟨w.H - sourceLevel w.p w.src, ?_, ?_⟩
  · simp only [violation, balance, he, I, terminalCount, List.map_nil,
      List.sum_nil, sourceBalance] at hc
    have hp := w.p.alpha_pos
    have hq := w.p.beta_pos
    cases hs : w.src <;> cases h1 : w.term 0 <;> cases h2 : w.term 1 <;>
      cases h3 : w.term 2 <;>
      norm_num [hs,h1,h2,h3] at hc <;>
      norm_num [hs,h1,h2,h3,H,terminalWeight,sourceLevel,Parameters.C] <;>
      linarith
  · apply ((Weighted.single (Pivot.endRow .pair)).add (.single (.endRow .third))).congr
    intro y
    rw [← w.terminal_finish, ← w.start_sum]
    simp only [he,net,List.map_nil,List.sum_nil]
    ring

theorem pivot_certificate (hv : w.valid) (hc : w.violation) :
    ∃ b : ℝ, b < 0 ∧ w.Weighted (fun _ => b) := by
  by_cases hn : w.word = []
  · exact empty_certificate hn hc
  obtain ⟨b,hb,hm⟩ := certificate_of_violation hv hc
  exact ⟨b,hb,hm.pivots hn⟩

/-- Dimensional row slack. Evaluate the normalized row at physical
masses divided by the unit c, then multiply the row by c. -/
def physical (c : ℝ) (f : Form A) : Form A :=
  fun y => c * f (fun g a => y g a / c)

/-- Restoring the original units multiplies every normalized row
weight by c. A frame surplus S gives exact RHS -c² S. -/
theorem Weighted.physical_weights {s c : ℝ} (h : w.Weighted (fun _ => -s)) (hc : 0 < c) :
    ∃ L : List (ℝ × Form A), (∀ a ∈ L, 0 ≤ a.1 ∧ w.Pivot a.2) ∧
      ∀ y, (L.map (fun a => a.1 * physical c a.2 y)).sum = -c^2 * s := by
  obtain ⟨l,hl,el⟩ := h
  refine ⟨l.map (fun a => (c * a.1, a.2)), ?_, ?_⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨mul_nonneg hc.le (hl b hb).1, (hl b hb).2⟩
  · intro y
    let y' : Values A := fun g a => y g a / c
    rw [List.map_map]
    calc
      _ = (l.map (fun a => c^2 * (a.1 * a.2 y'))).sum := by
        congr 1
        apply List.map_congr_left
        intro a _
        simp only [Function.comp_apply,physical,y']
        ring
      _ = _ := by rw [List.sum_map_mul_left,el]; ring

theorem physical_certificate (hv : w.valid) (hv' : w.violation) {c : ℝ} (hc : 0 < c) :
    ∃ s : ℝ, 0 < s ∧ ∃ L : List (ℝ × Form A),
      (∀ a ∈ L, 0 ≤ a.1 ∧ w.Pivot a.2) ∧
      ∀ y, (L.map (fun a => a.1 * physical c a.2 y)).sum = -c^2 * s := by
  obtain ⟨b,hb,hw⟩ := pivot_certificate hv hv'
  have hs : w.Weighted (fun _ => -(-b)) := by simpa using hw
  exact ⟨-b, neg_pos.mpr hb, hs.physical_weights hc⟩

end
end Msverify.K3.Q1.Word.Shape
