/- A sufficient condition for universal event histories from nonempty target
families, using one slot permutation per pair of family and event. -/
import Msverify.K3.Independent.FiniteGame

namespace Msverify.K3.Game.Stable

open Forward

variable {n k : ℕ} {ι : Type}
abbrev Pattern (k n : ℕ) := Fin k → Fin n

/-- Each target is nonempty. For every event, the entire permuted successor
target has valid moves into the current target. -/
def ClosedOn (allowed : Finset (Fin n) → Prop) (d : Fin k → ℕ) (D : ℕ) (S : ι → Pattern k n → Prop) : Prop :=
  (∀ i, ∃ f, S i f) ∧
  ∀ i (E : Finset (Fin n)), allowed E → ∃ j, ∃ p : Equiv.Perm (Fin n), ∀ f, S j f →
    |weight d E (p ∘ f) - (E.card : ℤ)| < (D : ℤ) ∧
    ∃ g, S i g ∧ ∀ a, Exchange E (p (f a)) (g a)

abbrev Closed (d : Fin k → ℕ) (D : ℕ) (S : ι → Pattern k n → Prop) :=
  ClosedOn (fun _ => True) d D S

/-- Labels may be reordered within their weight classes. -/
def Goal (d : Fin k → ℕ) (t : Fin n → Fin k) (S : Pattern k n → Prop) : Prop :=
  ∀ f, S f → ∃ p : Equiv.Perm (Fin k), (∀ i, d (p i) = d i) ∧ ∀ i, t (f (p i)) = i

variable {d : Fin k → ℕ} {D : ℕ} {S : ι → Pattern k n → Prop}

theorem reorder {L : List (Finset (Fin n))} {f : Pattern k n} (h : Run d D L f)
    (p : Equiv.Perm (Fin k)) (same : ∀ i, d (p i) = d i) : Run d D L (f ∘ p) := by
  induction h with
  | free => exact Run.free _
  | @step L E f g _ fit move ih =>
    have eq : weight d E (f ∘ p) = weight d E f := by
      simpa only [weight, Function.comp_apply, same] using!
        (Equiv.sum_comp p (fun i => if f i ∈ E then (d i : ℤ) else 0))
    exact Run.step ih (by rw [eq]; exact fit) (fun i => move (p i))

variable {allowed : Finset (Fin n) → Prop}

theorem reachableOn (h : ClosedOn allowed d D S)
    (stable : ∀ E, allowed E → ∀ q : Equiv.Perm (Fin n), allowed (E.map q.toEmbedding))
    (L : List (Finset (Fin n))) (law : ∀ E ∈ L, allowed E) (i : ι)
    (q : Equiv.Perm (Fin n)) : ∃ f, S i f ∧ Run d D L (q ∘ f) := by
  induction L generalizing i q with
  | nil =>
    obtain ⟨f,hf⟩ := h.1 i
    exact ⟨f,hf,Run.free _⟩
  | cons E L ih =>
    let J := E.map q.symm.toEmbedding
    have mem (a : Fin n) : q a ∈ E ↔ a ∈ J := by
      constructor
      · exact fun ha => Finset.mem_map.mpr ⟨q a,ha,q.symm_apply_apply a⟩
      intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      simpa using hb
    obtain ⟨j,p,step⟩ := h.2 i J (stable E (law E (by simp)) q.symm)
    obtain ⟨f,hf,run⟩ := ih (fun F hF => law F (List.mem_cons_of_mem _ hF)) j (p.trans q)
    obtain ⟨fit,g,hg,move⟩ := step f hf
    refine ⟨g,hg,Run.step run ?_ ?_⟩
    · have eq : weight d E ((p.trans q) ∘ f) = weight d J (p ∘ f) := by
        simp only [weight, Function.comp_apply, Equiv.trans_apply, mem]
        rfl
      rw [eq]
      simpa only [J, Finset.card_map] using fit
    intro a
    change Exchange E (q (p (f a))) (q (g a))
    rcases move a with ha|⟨ha,hb⟩
    · exact Or.inl (congrArg q ha)
    exact Or.inr ⟨(mem _).mpr ha,(mem _).mpr hb⟩

theorem reachable (h : Closed d D S) (L : List (Finset (Fin n))) (i : ι)
    (q : Equiv.Perm (Fin n)) : ∃ f, S i f ∧ Run d D L (q ∘ f) :=
  reachableOn h (by simp) L (by simp) i q

theorem wins (h : Closed d D S) {t : Fin n → Fin k} {i : ι}
    (goal : Goal d t (S i)) : Wins t d D := by
  intro L
  obtain ⟨f,hf,run⟩ := reachable h L i (Equiv.refl _)
  obtain ⟨p,hp,ht⟩ := goal f hf
  exact ⟨f ∘ p,ht,reorder run p hp⟩

/-- The relation used by a checker that stores the two heavy slots without
their order. Each represented row includes both label orders. -/
def Exterior (E : Finset (Fin n)) (f g : Pattern 3 n) : Prop :=
  (∀ z, z ∉ E → ((f 0 = z ∨ f 1 = z) ↔ (g 0 = z ∨ g 1 = z))) ∧
  (∀ z, z ∉ E → (f 2 = z ↔ g 2 = z))

theorem single {E : Finset (Fin n)} {a b : Fin n}
    (h : ∀ z, z ∉ E → (a = z ↔ b = z)) : Exchange E a b := by
  by_cases ha : a ∈ E
  · by_cases hb : b ∈ E
    · exact Or.inr ⟨ha,hb⟩
    exact Or.inl ((h b hb).mpr rfl)
  exact Or.inl ((h a ha).mp rfl).symm

theorem pair {a b c e : Fin n} {E : Finset (Fin n)}
    (ab : a ≠ b) (ce : c ≠ e)
    (h : ∀ z, z ∉ E → ((a = z ∨ b = z) ↔ (c = z ∨ e = z))) :
    (Exchange E a c ∧ Exchange E b e) ∨ (Exchange E a e ∧ Exchange E b c) := by
  have both {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z)
      (eq : ∀ w, w ∉ E → ((x = w ∨ y = w) ↔ (x = w ∨ z = w))) :
      Exchange E y z := by
    apply single
    intro w hw
    by_cases hx : x = w
    · subst w
      simp [Ne.symm xy,Ne.symm xz]
    simpa [hx] using eq w hw
  by_cases ac : a = c
  · subst c
    exact Or.inl ⟨Or.inl rfl,both ab ce h⟩
  by_cases ae : a = e
  · subst e
    exact Or.inr ⟨Or.inl rfl,both ab ce.symm (fun w hw => (h w hw).trans or_comm)⟩
  by_cases bc : b = c
  · subst c
    exact Or.inr ⟨both ab.symm ce (fun w hw => or_comm.trans (h w hw)),Or.inl rfl⟩
  by_cases be : b = e
  · subst e
    exact Or.inl ⟨both ab.symm ce.symm (fun w hw => or_comm.trans ((h w hw).trans or_comm)),Or.inl rfl⟩
  have ha : a ∈ E := by
    by_contra hn
    exact ((h a hn).mp (Or.inl rfl)).elim (Ne.symm ac) (Ne.symm ae)
  have hb : b ∈ E := by
    by_contra hn
    exact ((h b hn).mp (Or.inr rfl)).elim (Ne.symm bc) (Ne.symm be)
  have hc : c ∈ E := by
    by_contra hn
    exact ((h c hn).mpr (Or.inl rfl)).elim ac bc
  have he : e ∈ E := by
    by_contra hn
    exact ((h e hn).mpr (Or.inr rfl)).elim ae be
  exact Or.inl ⟨Or.inr ⟨ha,hc⟩,Or.inr ⟨hb,he⟩⟩

/-- It suffices for a slot table to check the exterior comparison on
distinct heavy positions. The test is on the relabeled predecessor. -/
theorem of_exterior_on {d : Fin 3 → ℕ} {S : ι → Pattern 3 n → Prop}
    (inhabited : ∀ i, ∃ f, S i f)
    (distinct : ∀ i f, S i f → f 0 ≠ f 1)
    (symmetric : ∀ i f, S i f → S i ![f 1,f 0,f 2])
    (step : ∀ i (E : Finset (Fin n)), allowed E → ∃ j, ∃ p : Equiv.Perm (Fin n), ∀ f, S j f →
      |weight d E (p ∘ f) - (E.card : ℤ)| < (D : ℤ) ∧
      ∃ g, S i g ∧ Exterior E (p ∘ f) g) :
    ClosedOn allowed d D S := by
  refine ⟨inhabited,fun i E hE => ?_⟩
  obtain ⟨j,p,hp⟩ := step i E hE
  refine ⟨j,p,fun f hf => ?_⟩
  obtain ⟨fit,g,hg,hx,hy⟩ := hp f hf
  refine ⟨fit,?_⟩
  have light := single hy
  rcases pair (p.injective.ne (distinct j f hf)) (distinct i g hg) hx with h|h
  · refine ⟨g,hg,fun a => ?_⟩
    fin_cases a
    · exact h.1
    · exact h.2
    · exact light
  refine ⟨_,symmetric i g hg,fun a => ?_⟩
  fin_cases a
  · exact h.1
  · exact h.2
  · exact light

theorem of_exterior {d : Fin 3 → ℕ} {S : ι → Pattern 3 n → Prop}
    (inhabited : ∀ i, ∃ f, S i f)
    (distinct : ∀ i f, S i f → f 0 ≠ f 1)
    (symmetric : ∀ i f, S i f → S i ![f 1,f 0,f 2])
    (step : ∀ i (E : Finset (Fin n)), ∃ j, ∃ p : Equiv.Perm (Fin n), ∀ f, S j f →
      |weight d E (p ∘ f) - (E.card : ℤ)| < (D : ℤ) ∧
      ∃ g, S i g ∧ Exterior E (p ∘ f) g) :
    Closed d D S :=
  of_exterior_on inhabited distinct symmetric (fun i E _ => step i E)

end Msverify.K3.Game.Stable
