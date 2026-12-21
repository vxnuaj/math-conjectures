/- Consequences of the unrestricted three-demand theorem.
   See RankUse.md for the precise differences between the targets. -/
import Msverify.K3.Independent.RankThree
import Msverify.K3.Independent.ForwardEarlier
import Msverify.K3.Independent.WordEquivalence
import Msverify.K3.Independent.LightPriceFamily
import Msverify.K3.Independent.Compress
import Msverify.K3.Live.RedCuts
import Msverify.K3.Live.Composition

namespace Msverify.K3.LastEvent

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {u v : A → V} {I : K3Instance u v}

theorem split_good (X : K3FractionalFlow u v I) :
    ∃ p : Routing u v I.source I.terminal, (∀ j, Omit.Supported X.aggregate (p j)) ∧
      FinalGood u v X p := by
  obtain ⟨p,hp,h⟩ := supported ((C1.ranked_iff_acyclic u v).mp I.dag)
    I.terminal_ne_source I.demand_pos (X.isFractional u v)
  rw [C1.largest_eq_of_sorted (EqualTop.order I)] at h
  exact ⟨p,hp,h⟩

/-- A single supported light path can meet all cuts together. -/
theorem one_path (X : K3FractionalFlow u v I) (eq : I.d1 = I.d2) :
    ∃ P : DirectedPath u v I.source (I.terminal 2), Omit.Supported X.aggregate P ∧
      ∀ S, RedCuts.Pass X (fun a => (P.flow a : ℝ)) S := by
  obtain ⟨p,hp,h⟩ := split_good X
  exact ⟨p 2,hp 2,(RedCuts.fixed X eq (p 2)).mp ⟨p,rfl,h⟩⟩

theorem tied : EqualTop.Tied := EqualTop.iff_tied.mp three
theorem band : EqualTop.Band := EqualTop.iff_band.mp three
theorem both : Forward.Both := Forward.exact_target.mp three
theorem ordered : ForwardOrder.Target := ForwardOrder.exact_target.mp three
theorem earlier : ForwardEarlier.Target := ForwardEarlier.exact_target.mp three
theorem cuts : RedCuts.Selection := RedCuts.exact_target.mp three
theorem words : Word.Selection := Word.equivalent.mp three
theorem compressed : Compress.Tests := Compress.three.mp three
theorem odd (m : ℕ) : Game.Ratio.oddTests m = true := Game.Ratio.true_of_three three m

theorem no_family : ¬ LightPrice.Family :=
  fun h => LightPrice.sharp.mpr h three

/-- A possible native failure at a fixed split always has a good routing.
    Native feasibility is not asserted. -/
theorem separation (X : K3FractionalFlow u v I) (ho : I.OpenRegime) :
    (¬ T3NoGapAt X) ↔
      ((∃ p : Routing u v I.source I.terminal, (∀ j, Omit.Supported X.aggregate (p j)) ∧
        FinalGood u v X p) ∧ JS.Fails X) := by
  rw [JS.fails_iff,JS.iff_noGap X ho]
  exact ⟨fun h => ⟨split_good X,h⟩,And.right⟩

theorem native_converse : (C1.ThreeDemands → JS.Native) ↔ JS.Conjecture :=
  ⟨fun h => JS.native_iff.mp (h three),fun h _ => JS.native_iff.mpr h⟩

end Msverify.K3.LastEvent
