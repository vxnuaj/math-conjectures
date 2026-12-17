/- Ordinary suffix geometries for the last-large-event splice. -/
import Msverify.K3.Independent.RankGeoFrame
import Msverify.K3.Independent.RankGeoMiddle

namespace Msverify.K3.LastEvent

/-- Every terminal target admits an ordinary frame for all short suffixes. -/
theorem geometry {D b n : ℕ} (hn : n = 2*D+b) (hb : 1 < b) (hd : b < D) :
    Geometry D b n := by
  intro T ht
  obtain ⟨r,init⟩ := Geo.terminal hn hb hd ht
  apply Geo.frame hd init
  intro a g E hi
  by_cases sm : E.card ≤ D
  · exact Geo.small hd g sm
  exact Geo.middle hn hb hd g (lt_of_not_ge sm) hi

end Msverify.K3.LastEvent
