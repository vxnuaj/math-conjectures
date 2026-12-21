import Covering.TripleStep

/-! Explicit consequences. -/
namespace Covers.Product.Triangle

theorem three_one : lower 3 1 1 :=
  step (start 0) (by decide)

theorem six_three : lower 6 2 3 :=
  pair_step (r := 6) three_one (by decide) (by decide)
    (by decide +kernel) (by decide)

theorem nine_seven : lower 9 3 7 :=
  pair_step (r := 22) six_three (by decide) (by decide)
    (by decide +kernel) (by decide)

theorem twelve_fifteen : lower 12 4 15 :=
  pair_step (r := 54) nine_seven (by decide) (by decide)
    (by decide +kernel) (by decide)

theorem fifteen_thirtyone : lower 15 5 31 :=
  step twelve_fifteen (by decide)

end Covers.Product.Triangle
