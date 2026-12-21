import SmallCaps.Endpoint
import SmallCaps.Sign
import SmallCaps.Boolean
import SmallCaps.Approximation
import SmallCaps.Stop
import SmallCaps.Window

noncomputable section
namespace SmallCaps

/-- Exact target. The quantified functions in the upper bound and rigidity
statement even include all real functions with values in [-1,1]. -/
def KClaim (m : ℕ) (b : ℝ) : Prop :=
  IsLUB (Kset b) (max (M (m+2)) (G m b)) ∧
  (max (M (m+2)) (G m b) ∈ Kset b ↔ G m b ≤ M (m+2)) ∧
  ∀ {n : ℕ} (a : Vec n), unitCap a b →
    (moment a = max (M (m+2)) (G m b) ↔ flat (m+2) a ∧ G m b ≤ M (m+2))

def FClaim (m : ℕ) (θ t : ℝ) : Prop :=
  IsLUB (Fset θ) (max (V (m+2)) (J m θ t)) ∧
  (max (V (m+2)) (J m θ t) ∈ Fset θ ↔ J m θ t ≤ V (m+2)) ∧
  (∀ S : Set ℝ, GoodSet θ ⊆ S → S ⊆ RelaxSet θ →
    IsLUB S (max (V (m+2)) (J m θ t)) ∧
    (max (V (m+2)) (J m θ t) ∈ S ↔ J m θ t ≤ V (m+2))) ∧
  ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
    W f ≤ max (V (m+2)) (J m θ t) ∧
    (W f = max (V (m+2)) (J m θ t) ↔ majority (m+2) f ∧ J m θ t ≤ V (m+2))

def Envelopes : Prop :=
  ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → Odd m →
    (∀ b : ℝ, Kinterval m b → KClaim m b) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      ∀ t : ℝ, slope m θ t → FClaim m θ t)

def Approx (S : Set ℝ) (y : ℝ) := ∀ z < y, ∃ v ∈ S, z < v

theorem two_values {S : Set ℝ} {p q : ℝ} (h : p ∈ S) (hq : Approx S q)
    (upper : ∀ v ∈ S, v ≤ p ∨ v < q) :
    IsLUB S (max p q) ∧ (max p q ∈ S ↔ q ≤ p) := by
  constructor
  · constructor
    · intro v hv
      rcases upper v hv with h'|h'
      · exact h'.trans (le_max_left _ _)
      · exact h'.le.trans (le_max_right _ _)
    · intro z hz
      apply max_le (hz h)
      apply le_of_not_gt
      intro h'
      obtain ⟨v,hv,hl⟩ := hq z h'
      exact hl.not_ge (hz hv)
  · constructor
    · intro he
      exact (le_max_right p q).trans ((upper _ he).resolve_right (not_lt.mpr (le_max_right p q)))
    · intro he
      rwa [max_eq_left he]

theorem classify {P : Prop} {v p q : ℝ}
    (hd : p ≤ v → (P ∧ v = p) ∨ v < q) (he : P → v = p) :
    v ≤ max p q ∧ (v = max p q ↔ P ∧ q ≤ p) := by
  constructor
  · rcases le_total v p with h|h
    · exact h.trans (le_max_left _ _)
    rcases hd h with ⟨_,e⟩|h'
    · exact e.le.trans (le_max_left _ _)
    · exact h'.le.trans (le_max_right _ _)
  · constructor
    · intro h
      have hq := (le_max_right p q).trans h.ge
      obtain ⟨a,e⟩ := (hd ((le_max_left p q).trans h.ge)).resolve_right hq.not_gt
      exact ⟨a, hq.trans e.le⟩
    · rintro ⟨a,h⟩
      exact (he a).trans (max_eq_left h).symm

theorem odd_two {m : ℕ} (ho : Odd m) : Odd (m+2) := by
  obtain ⟨l,rfl⟩ := ho
  exact ⟨l+1, by omega⟩

theorem flatValue {n k : ℕ} (ho : Odd k) (a : Vec n) (he : flat k a) : moment a = M k := by
  obtain ⟨s,hs,h⟩ := he
  exact (flat_stats (f := fun x => sg (lin a x)) ho hs h (fun _ => rfl)).1

theorem majorValue {n k : ℕ} (ho : Odd k) (f : Cube n → ℝ) (he : majority k f) : W f = V k := by
  obtain ⟨a,⟨s,hs,h⟩,hf⟩ := he
  exact (flat_stats ho hs h hf).2.1

theorem flatExists {m : ℕ} (ho : Odd m) {b : ℝ} (hb : Kinterval m b) : M (m+2) ∈ Kset b := by
  obtain ⟨a,ha,he,hc⟩ := canonical (odd_two ho)
  exact ⟨_,a,⟨ha,fun i => (hc i).trans hb.1⟩,flatValue (odd_two ho) _ he⟩

theorem majorExists {m : ℕ} (ho : Odd m) {θ : ℝ} (hb : Finterval m θ) : V (m+2) ∈ Fset θ := by
  obtain ⟨a,_,⟨s,hs,h⟩,_⟩ := canonical (odd_two ho)
  obtain ⟨_,hw,hc⟩ := flat_stats (f := fun x => sg (lin a x)) (odd_two ho) hs h (fun _ => rfl)
  refine ⟨_,_,?_,fun i => (hc i).trans hb.1,hw⟩
  intro x
  dsimp only [sg]
  split <;> simp

variable {Λ : ℝ}

theorem K_of_localization {m : ℕ} (h : Locate m) (ho : Odd m) (hw : Window m Λ) (stop : Stop Λ) {b : ℝ} (hb : Kinterval m b) : KClaim m b := by
  have upper : ∀ v ∈ Kset b, v ≤ M (m+2) ∨ v < G m b := by
    rintro _ ⟨n,a,ha,rfl⟩
    rcases le_total (moment a) (M (m+2)) with hv|hv
    · exact Or.inl hv
    exact (K_dichotomy ho hb h (decrease ho) hw stop ha hv).imp_left
      (fun he => he.2.le)
  obtain ⟨hl,hm⟩ := two_values (flatExists ho hb) (fun _ hv => lower_K ho hb hv) upper
  exact ⟨hl,hm,fun a ha => (classify (K_dichotomy ho hb h (decrease ho)
    hw stop ha) (flatValue (odd_two ho) a)).2⟩

theorem F_of_localization {m : ℕ} (h : Locate m) (ho : Odd m) (hw : Window m Λ) (stop : Stop Λ) {θ t : ℝ} (hb : Finterval m θ)
    (ht : slope m θ t) : FClaim m θ t := by
  have upper : ∀ v ∈ RelaxSet θ, v ≤ V (m+2) ∨ v < J m θ t := by
    rintro _ ⟨n,f,hf,hc,rfl⟩
    rcases le_total (W f) (V (m+2)) with hv|hv
    · exact Or.inl hv
    exact (F_dichotomy ho h (decrease ho) hw stop ht hb
      hf hc hv).imp_left (fun he => he.2.le)
  have sandwich : ∀ S : Set ℝ, GoodSet θ ⊆ S → S ⊆ RelaxSet θ →
      IsLUB S (max (V (m+2)) (J m θ t)) ∧
      (max (V (m+2)) (J m θ t) ∈ S ↔ J m θ t ≤ V (m+2)) := by
    intro S hlo hhi
    apply two_values (hlo (good_flat (odd_two ho) hb.1)) _ (fun v hv => upper v (hhi hv))
    intro v hv
    obtain ⟨w,hw',hle⟩ := good_lower ho ht hv
    exact ⟨w,hlo hw',hle⟩
  obtain ⟨hl,hm⟩ := sandwich _ (good_inclusions θ).1 (good_inclusions θ).2.1
  exact ⟨hl,hm,sandwich,fun f hf hc => classify (F_dichotomy ho h (decrease ho)
    hw stop ht hb hf hc) (majorValue (odd_two ho) f)⟩

theorem influence_corollary {m : ℕ} {θ t : ℝ} (h : FClaim m θ t) :
    IsLUB (influenceSet θ) (max (V (m+2)) (J m θ t)) ∧
    IsLUB (monotoneSet θ) (max (V (m+2)) (J m θ t)) := by
  obtain ⟨_,hF,hG,hM,hI⟩ := good_inclusions θ
  exact ⟨(h.2.2.1 _ (hG.trans hM) (hI.trans hF)).1,
    (h.2.2.1 _ hG (hM.trans (hI.trans hF))).1⟩

theorem reduction (hsum : YuComparison)
    (h : Rigidity) : Envelopes := by
  obtain ⟨m₀, hm⟩ := locate_of_rigidity h
  obtain ⟨Λ,hΛ,stop⟩ := scaled_stop hsum
  obtain ⟨m₁, hs⟩ := eventual_window hΛ
  refine ⟨max m₀ m₁, fun m hle ho => ?_⟩
  have hi : Locate m := hm m ((le_max_left _ _).trans hle) ho
  have hw := hs m ((le_max_right _ _).trans hle) ho
  exact ⟨fun _ hb => K_of_localization hi ho hw stop hb, fun θ hθ =>
    ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hθ.1) hθ.2,
      fun _ ht => F_of_localization hi ho hw stop hθ ht⟩⟩

theorem from_endpoint (hsum : YuComparison) (hep : PositiveEndpoint) : Envelopes :=
  reduction hsum (rigidity_of_endpoint hep)

end SmallCaps
