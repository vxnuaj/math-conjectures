/- A bad two-exit prefix forces a detour missing the light feeder's tail. -/
import Msverify.K3.Independent.PrefixHigh

namespace Msverify.K3.Detour

open Finset Frontier Omit Independent.Suffix

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
  {tail head : A → V} {ρ : V → ℕ} {C : Finset V} {H g e k : A}
  {I : K3Instance tail head} {X : K3FractionalFlow tail head I}
  {P : DirectedPath tail head I.source (I.terminal 2)}

theorem Ahead.prepare (h : Obstruction X C H g) (hp : Ahead X C H P)
    (hr : ∀ a, ρ (tail a) < ρ (head a))
    (ho : ∀ a ∈ C, ∀ b ∉ C, ρ a < ρ b)
    (hv : tail g ∈ I.source :: P.arcs.map head) :
    ∃ q : DirectedPath tail head I.source (head g),
      Supported (trim X C H g) q ∧
      BluePrefix.Protects (trim X C H g) I.d2 I.d3 (I.d2-I.d3) q ∧
      q.flow g = 1 ∧ ∀ a, a ≠ g → q.flow a =
        if ρ (tail a) < ρ (tail g) then P.flow a else 0 := by
  obtain ⟨q,hg,hq⟩ := branch hr P hv (h.ne h.crossing)
  have hc := (mem_filter.mp h.crossing).2.1
  have hq' (a) (ha : q.flow a = 1) (hne : a ≠ g) :
      P.flow a = 1 ∧ ρ (head a) ≤ ρ (tail g) := by
    rw [hq a hne] at ha
    split at ha
    · exact ⟨ha,(apart hr P hv ha).resolve_right (not_le.mpr ‹_›)⟩
    contradiction
  refine ⟨q,?_,?_,hg,hq⟩
  · intro a ha
    by_cases hn : a = g
    · subst a
      simpa [trim,hc] using h.positive
    obtain ⟨ha',hle⟩ := hq' a ha hn
    have hh : head a ∈ C := Classical.byContradiction fun hn => hle.not_gt (ho _ hc _ hn)
    simpa [trim,hh,h.init a hh] using hp.1 a ha'
  intro r hs a ha hx
  have hg' := h.forced r hs
  have hl := h.small_cross h.crossing (show g ≠ H from fun he => h.distinct (congrArg head he))
  have hne : a ≠ g := by
    rintro rfl
    linarith [(trim_le X C H a a).2.1.trans (trim_le X C H a a).2.2,I.d3_pos]
  have hle : ρ (head a) ≤ ρ (tail g) :=
    (arranged hr r ha hg' hne).resolve_right fun hn =>
      (hr a).not_ge ((head_le hr r ha).trans hn)
  have hl' := hx.le.trans ((trim_le X C H g a).2.1.trans (trim_le X C H g a).2.2)
  have hc' : head a ∈ C := Classical.byContradiction fun hn => hle.not_gt (ho _ hc _ hn)
  rw [hq a hne,if_pos ((hr a).trans_le hle),hp.2.2 a hc' hl',Int.cast_one]
  linarith

theorem Ahead.bypass (h : Obstruction X C H g) (hp : Ahead X C H P) :
    ∃ p : DirectedPath tail head I.source (I.terminal 2),
      Supported X.aggregate p ∧ (∀ a, P.flow a = 1 → I.d2+I.d3 ≤ X.aggregate a → p.flow a = 1) ∧
      tail g ∉ I.source :: p.arcs.map head := by
  by_cases hv : tail g ∈ I.source :: P.arcs.map head
  · obtain ⟨r,hr,ho,hu⟩ := ranked I.dag h.init (tail g)
    obtain ⟨q,hq,ht,hg,hflow⟩ := Ahead.prepare h hp hr ho hv
    have hH : H ∈ outCut tail head C := by simp [outCut,h.left,h.right]
    have hl := h.small_cross h.crossing
      (show g ≠ H from fun he => h.distinct (congrArg head he))
    have hs : trim X C H g g < I.d2+I.d3 := by
      linarith [(trim_le X C H g g).2.1.trans (trim_le X C H g g).2.2,I.d3_pos]
    have huv := ho _ (mem_filter.mp h.crossing).2.1 _ h.right
    obtain ⟨A₁,A₂,R,N,S,e,j,l,w⟩ :=
      trap_pair (h.trim_input h.crossing h.positive) hr (h.ne hH) (h.ne h.crossing)
        hq ht hg rfl hs h.forced huv hu h.no_trim
    have he : P.flow e = 1 := by
      have hne : e ≠ g := fun h' => (hr g).asymm (h' ▸ w.before)
      have := w.guide
      rwa [hflow e hne,if_pos ((hr e).trans w.before)] at this
    obtain ⟨k,hk,hkg,hkx,hmin⟩ := Ahead.first_after h hp hr ho hv
    have select : ∃ T : DirectedPath tail head I.source (head H),
        Supported (trim X C H g) T ∧ T.flow e = 1 ∧ T.flow k = 1 ∧
        tail g ∉ I.source :: T.arcs.map head ∧
        ∀ a, I.d2+I.d3 ≤ trim X C H g a → r (head e) ≤ r (tail a) →
          q.flow a = 1 → T.flow a = 1 := by
      rcases w.either k hkx hkg with h1|h2
      · exact ⟨A₁,w.sp,w.pe,h1,w.pavoid,fun a ha hb hc => (w.both a ha hb hc).1⟩
      exact ⟨A₂,w.sq,w.qe,h2,w.qavoid,fun a ha hb hc => (w.both a ha hb hc).2⟩
    obtain ⟨T,hT,hTe,hTk,hTv,hboth⟩ := select
    obtain ⟨p,hv',hp'⟩ := segment hr P T he hTe hk hTk w.before hkg hTv
      (I.terminal_ne_source 2)
    refine ⟨p,?_,?_,hv'⟩
    · intro a ha
      rw [hp'] at ha
      split at ha
      · exact (hT a ha).trans_le ((trim_le X C H g a).2.1.trans (trim_le X C H g a).2.2)
      exact hp.1 a ha
    intro a hpa ha
    rw [hp']
    split
    · rename_i hb
      by_cases hne : a = k
      · rwa [hne]
      have hlt : r (head a) ≤ r (tail k) :=
        (arranged hr P hpa hk hne).resolve_right (not_le.mpr hb.2)
      have hbefore : r (tail a) < r (tail g) :=
        lt_of_not_ge fun hn => (hr a).not_ge (hlt.trans (hmin a hpa ha hn))
      have hle := (apart hr P hv hpa).resolve_right hbefore.not_ge
      have hc : head a ∈ C := Classical.byContradiction fun hn =>
        hle.not_gt (ho _ (mem_filter.mp h.crossing).2.1 _ hn)
      have hag : a ≠ g := fun h' => hbefore.ne (congrArg (r ∘ tail) h')
      apply hboth a _ hb.1
      · rw [hflow a hag,if_pos hbefore,hpa]
      simpa [trim,hc,h.init a hc] using ha
    exact hpa
  exact ⟨P,hp.1,fun _ he _ => he,hv⟩

end Msverify.K3.Detour
