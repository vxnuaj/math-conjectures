import IntervalCover.Checker
import Heft.Weight

namespace Heft
open IntervalCover

-- The length-26 row of small_seeds, before any reflection.
def example26 : Classes := [(0,3),(1,16),(2,6),(4,9),(5,11),(7,12),(10,13),(11,14)]

theorem comparison : Cover 26 example26 ∧
    (example26.map (fun c => 1/(c.2:ℝ))).sum = 143597/144144 := by
  refine ⟨sound (by decide +kernel),?_⟩
  norm_num [example26]

end Heft
