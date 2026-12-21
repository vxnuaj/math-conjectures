import SmallCaps.BoundaryTrial

noncomputable section
namespace SmallCaps.Grid
open Real Finset Filter Topology MeasureTheory
variable {n k j m l : ℕ} {x y z t a b r h s u v B c : ℝ} {o : Bool} {f g : ℝ → ℝ} {A d e w : Vec n} {i : Fin n} {p : Fin n → ℤ}
variable {β : Fin n → ℕ} {S T : Finset (Fin n)}
open Asymptotics

variable {ι : Type*} {F : Filter ι} {N : ι → ℕ}
    {bq : (i : ι) → Fin (N i) → ℕ} {W : (i : ι) → Vec (N i)}
variable {aₙ rₙ tₙ yₙ zₙ : ι → ℝ} {D : (i : ι) → Vec (N i)}
variable {xₙ sₙ uₙ vₙ Bₙ : ι → ℝ} {kₙ : ι → ℕ}

theorem boundary_upper [F.IsCountablyGenerated] (hw : Close o xₙ kₙ h F) (hc : 0 < c) :
    ∀ᶠ i in F, Offers o (xₙ i) ((1+c)*nearLaw o (xₙ i) (kₙ i)) := by
  have hm : boundary o h < (1+c)*boundary o h := by
    linarith only [mul_pos hc (show 0 < boundary o h by linarith only [boundary_floor o h])]
  obtain ⟨_,⟨n,β,w,hp,rfl⟩,he⟩ := exists_lt_of_csInf_lt (tariffs_nonempty o h) hm
  obtain ⟨z,hz,hu⟩ := hp.limit hw
  have ht := hz.eventually_lt ((boundary_cont o hw.drift).const_mul (1+c)) he
  filter_upwards [ht,hu,hw.tied_offer hc] with i hi hh hf
  unfold nearLaw
  rcases min_choice (tiedCost o (xₙ i) (xₙ i-kₙ i))
      (boundary o (gain o (xₙ i)*(xₙ i-kₙ i))) with he|he
  · rw [he]; exact hf
  rw [he]
  exact ⟨z i,hh,hi.le⟩

theorem bounded_subfilter [F.IsCountablyGenerated] {p : ι → Prop}
    (hb : ∀ᶠ i in F, |yₙ i| ≤ B)
    (he : ∀ (G : Filter ι) [G.IsCountablyGenerated], G ≤ F →
      ∀ y, Tendsto yₙ G (𝓝 y) → ∀ᶠ i in G, p i) : ∀ᶠ i in F, p i := by
  by_contra hn
  let G := F ⊓ 𝓟 {i | ¬p i}
  haveI : G.NeBot := frequently_iff_neBot.mp (not_eventually.mp hn)
  have h1 : map yₙ G ≤ 𝓟 (Set.Icc (-B) B) :=
    le_principal_iff.mpr ((hb.filter_mono (show G ≤ F from inf_le_left)).mono
      fun _ h => abs_le.mp h)
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_mapClusterPt h1
  let L := comap yₙ (𝓝 y) ⊓ G
  haveI : L.NeBot := neBot_inf_comap_iff_map'.mpr hy
  have hh : ∀ᶠ i in G, ¬p i :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
  have hq := he L (inf_le_right.trans inf_le_left) y (tendsto_iff_comap.mpr inf_le_left)
  obtain ⟨_,hp,hp'⟩ := (hq.and (hh.filter_mono inf_le_right)).exists
  exact hp' hp

/-- The two inequalities include the exact contact, even if it occurs
infinitely often. Hence no division by the predicted cost is needed. -/
theorem fixed_near [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, QI.parity o (kₙ i))
    (hb : ∀ᶠ i in F, |gain o (xₙ i)*(xₙ i-kₙ i)| ≤ B)
    (hc : 0 < c) (hu : c ≤ 1) :
    ∀ᶠ i in F, (∀ z ∈ costsAt o (xₙ i), (1-c)*nearLaw o (xₙ i) (kₙ i) ≤ z) ∧
      Offers o (xₙ i) ((1+c)*nearLaw o (xₙ i) (kₙ i)) := by
  apply bounded_subfilter hb
  intro G _ hg y hy
  have hw := close_walk (ht.mono_left hg) (hk.filter_mono hg) hy
  exact (boundary_lower hw hc hu).and (boundary_upper hw hc)

theorem fixed_boundary [F.IsCountablyGenerated] (ht : Tendsto xₙ F atTop)
    (hk : ∀ᶠ i in F, QI.parity o (kₙ i))
    (hb : ∀ᶠ i in F, |gain o (xₙ i)*(xₙ i-kₙ i)| ≤ B)
    (hn : ∀ᶠ i in F, xₙ i ≠ (kₙ i:ℝ)) :
    Envelope o xₙ (fun i => nearLaw o (xₙ i) (kₙ i)) F := by
  have hp : ∀ᶠ i in F, 0 < nearLaw o (xₙ i) (kₙ i) := by
    filter_upwards [ht.eventually (eventually_gt_atTop 0),hn] with i hi hh
    exact lt_min (tied_pos o hi (sub_ne_zero.mpr hh))
      (lt_of_lt_of_le (by norm_num : (0:ℝ)<8) (boundary_floor _ _))
  refine ⟨hp,fun _ hc hu => (fixed_near ht hk hb hc hu).mono fun _ h => h.1,?_⟩
  intro c hc
  filter_upwards [hp,fixed_near ht hk hb (lt_min hc zero_lt_one) (min_le_right _ _)]
    with i hi hh
  obtain ⟨z,hz,hu⟩ := hh.2
  exact ⟨z,hz,hu.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (min_le_left _ _)) hi.le)⟩

end SmallCaps.Grid

