import SmallCaps.LargeCap
import SmallCaps.SaddleStop
import SmallCaps.ResponseThreshold
import SmallCaps.Expansions

/-! Specialization of the sufficient ranges. A common cutoff for all classes. -/
noncomputable section
namespace SmallCaps
open Finset Real
variable {m r : ℕ} {b : ℝ}

theorem unconditional_expansions :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, Odd m →
      (∀ b, Kinterval m b →
        |sSup (Kset b) - √(2/Real.pi)*(1+b^2/4)| ≤ 9*b^4) ∧
      (∀ θ, Finterval m θ →
        |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) :=
  expansions_of_rigidity rigidity

theorem capPeak_wide : CapPeak (1/14000) := capPeak_of_small le_rfl

theorem explicit_errors (ho : Odd m) (hsize : 28000 ≤ m) :
    (∀ b, Kinterval m b →
      |sSup (Kset b) - √(2/Real.pi)*(1+b^2/4)| ≤ 9*b^4) ∧
    (∀ θ, Finterval m θ →
      |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) := by
  have h : (28000:ℝ) ≤ m := by exact_mod_cast hsize
  have w : Band m (m+2) (1/14000) :=
    band_of_span ho (by norm_num) (by norm_num) 0 (by push_cast; linarith only [h])
  have hl : Locate m := by
    intro n a ha hc hv
    obtain ⟨s,r,hn⟩ := w.cap_localize capPeak_wide le_rfl a ha hc hv
    exact ⟨s,s.card,r,near_test ha hn,near_size ho ha hc hn⟩
  exact ⟨fun _ => K_error ho hl,fun _ => F_error ho hl⟩

theorem envelopes_of_stop (hsum : YuComparison) :
    Envelopes ∧ WidthExclusion ∧ ExactWidth :=
  envelopes_and_widths hsum (by norm_num) capPeak_wide

theorem explicit_band (ho : Odd m)
    (hsize : 28000*(1+r) ≤ m) :
    WidthData m (m+2+2*r) (1/14000) (263/60) := by
  have h : (28000:ℝ)*(1+r) ≤ m := by exact_mod_cast hsize
  have w : Band m (m+2+2*r) (1/14000) :=
    band_of_span ho (by norm_num) (by norm_num) r (by push_cast; linarith only [h])
  have hC : max (263/60) large = (263/60 : ℝ) := by norm_num [large,max_def]
  have hg : BandWindow (1/14000) (263/60) := by
    refine ⟨by norm_num,by rw [hC]; norm_num,?_⟩
    rw [hC]
    linarith only [response_at_shift]
  exact ⟨w,hg,stopSaddle,w.cap_localize capPeak_wide le_rfl⟩

theorem explicit_signed (ho : Odd m)
    (hsize : 28000*(1+r) ≤ m) (hb : Kinterval m b) :
    let j := m+2+2*r
    IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
    (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
    ∀ {n : ℕ} (a : Vec n), unitCap a b → outsideK m j a →
      (moment a = max (M j) (G m b) ↔ flat j a ∧ G m b ≤ M j) := by
  exact (explicit_band ho hsize).outside_K hb

theorem explicit_K
    (ho : Odd m) (hsize : 28000 ≤ m) (hb : Kinterval m b) : KClaim m b := by
  have h := explicit_signed (r := 0) ho (by simpa) hb
  dsimp only [Nat.mul_zero, Nat.add_zero] at h
  rw [(no_exclusions m b 0).1] at h
  refine ⟨h.1,h.2.1,fun a ha => h.2.2 a ha ?_⟩
  intro s hs
  exact (hs.2.1.not_ge hs.1).elim

theorem explicit_F {θ t : ℝ} (ho : Odd m) (hsize : 28000 ≤ m)
    (hb : Finterval m θ) (ht : slope m θ t) : FClaim m θ t := by
  have d : WidthData m (m+2) (1/14000) (263/60) :=
    explicit_band (r := 0) ho (by simpa)
  have hd : ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ → V (m+2) ≤ W f →
      (majority (m+2) f ∧ W f = V (m+2)) ∨ W f < J m θ t := by
    intro n f hf hc hp
    exact d.dichotomy_F hb ht hf hc (fun _ h => (h.2.1.not_ge h.1).elim) hp
  have upper : ∀ v ∈ RelaxSet θ, v ≤ V (m+2) ∨ v < J m θ t := by
    rintro _ ⟨n,f,hf,hc,rfl⟩
    rcases le_total (W f) (V (m+2)) with hv|hv
    · exact .inl hv
    exact (hd f hf hc hv).imp_left (fun he => he.2.le)
  have sandwich : ∀ S : Set ℝ, GoodSet θ ⊆ S → S ⊆ RelaxSet θ →
      IsLUB S (max (V (m+2)) (J m θ t)) ∧
      (max (V (m+2)) (J m θ t) ∈ S ↔ J m θ t ≤ V (m+2)) := by
    intro S hlo hhi
    apply two_values (hlo (good_flat (odd_two ho) hb.1)) _ (fun v hv => upper v (hhi hv))
    intro v hv
    obtain ⟨w,hw',hle⟩ := good_lower ho ht hv
    exact ⟨w,hlo hw',hle⟩
  obtain ⟨hl,hm⟩ := sandwich _ (good_inclusions θ).1 (good_inclusions θ).2.1
  exact ⟨hl,hm,sandwich,fun f hf hc => classify (hd f hf hc) (majorValue (odd_two ho) f)⟩

theorem explicit_both (ho : Odd m) (hsize : 28000 ≤ m) :
    (∀ b : ℝ, Kinterval m b → KClaim m b ∧
        |sSup (Kset b) - c₀*(1+b^2/4)| ≤ 9*b^4) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      (∀ t : ℝ, slope m θ t → FClaim m θ t) ∧
        |sSup (Fset θ) - (2/Real.pi + θ^2/2)| ≤ 36*θ^4) := by
  have h := explicit_errors ho hsize
  exact ⟨fun b hb => ⟨explicit_K ho hsize hb,h.1 b hb⟩,
    fun θ hθ => ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hθ.1) hθ.2,
      fun _ ht => explicit_F ho hsize hθ ht,h.2 θ hθ⟩⟩

theorem explicit_recovery (ho : Odd m) (hsize : 56000 ≤ m) :
  let N := m+2
    let j := m+4
    (∀ b : ℝ, Kinterval m b →
      IsLUB (outsideKset m j b) (max (M j) (G m b)) ∧
      (max (M j) (G m b) ∈ outsideKset m j b ↔ G m b ≤ M j) ∧
      (∀ δ : ℝ, (∀ v ∈ outsideKset m j b, δ ≤ M N - v) ↔
        δ ≤ min (M N - M j) (M N - G m b)) ∧
      ∀ {n : ℕ} (a : Vec n), unitCap a b → max (M j) (G m b) < moment a →
        ∃ s : Finset (Fin n), s.card = N ∧ flatDistanceSq a s ≤ 4*(M N-moment a)/M N) ∧
    (∀ θ : ℝ, Finterval m θ → (∃! t : ℝ, slope m θ t) ∧
      ∀ t : ℝ, slope m θ t →
      IsLUB (outsideFset m j θ) (max (V j) (J m θ t)) ∧
      (max (V j) (J m θ t) ∈ outsideFset m j θ ↔ J m θ t ≤ V j) ∧
      (∀ δ : ℝ, (∀ v ∈ outsideFset m j θ, δ ≤ V N - v) ↔
        δ ≤ min (V N - V j) (V N - J m θ t)) ∧
      ∀ {n : ℕ} (f : Cube n → ℝ), bounded f → cap (coeff f) θ →
        max (V j) (J m θ t) < W f → ∃ g : Cube n → ℝ, majority N g ∧
          E (fun x => |f x - g x|) ≤ 4*(V N-W f)/u N) := by
  have d : WidthData m (m+4) (1/14000) (263/60) :=
    explicit_band (r := 1) ho (by norm_num; exact hsize)
  constructor
  · intro b hb
    obtain ⟨hs,ha,_⟩ := d.outside_K hb
    exact ⟨hs,ha,sharp_gap hs _,fun _ hc => d.recover_K hb hc⟩
  intro θ hb
  refine ⟨solve_slope ho ((u_pos (by omega : 0 < m+2)).trans_le hb.1) hb.2,?_⟩
  intro t ht
  obtain ⟨hs,ha,_⟩ := d.outside_F hb ht
  exact ⟨hs,ha,sharp_gap hs _,fun _ hf hc => d.recover_F hb ht hf hc⟩

end SmallCaps
