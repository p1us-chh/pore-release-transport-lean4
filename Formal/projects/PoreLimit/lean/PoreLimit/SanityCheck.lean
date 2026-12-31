module

import PoreLimit.Defs
import Mathlib.Tactic

namespace PoreLimit.Sanity
open PorePath

example : threshold 3 0 = 1/3 := by
  norm_num [threshold, rim, ratio, base, tip, cost, gap, force, profile, shrink, alpha]

example : threshold 5 1 = 5/17 := by
  norm_num [threshold, rim, ratio, base, tip, cost, gap, force, profile, shrink, alpha]

example : threshold 7 2 = 7/25 := by
  norm_num [threshold, rim, ratio, base, tip, cost, gap, force, profile, shrink, alpha]

example : plateau 4 1 0 = 1/4 ∧ correction 4 1 0 = -3/4 ∧
    correction 4 1 1 = 3/4 ∧ plateau 5 1 0 = 1/8 := by
  norm_num [plateau, correction]

end PoreLimit.Sanity
