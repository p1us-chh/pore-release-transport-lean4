module

import PorePath.Defs
import Mathlib.Tactic

namespace PorePath.Sanity

example : critical 3 = 1/3 := by
  norm_num [critical, tip, alpha, profile, shrink]

example : critical 4 = 4/5 := by
  norm_num [critical, tip, alpha, profile, shrink]

example : design 3 3 0 1 = 7/5 := by
  norm_num [design, core, rim, tip, profile, shrink, loss, ratio, cost, gap,
    force, base, alpha, ends, spike]

example : design 5 (1/10) 2 2 = 1/10 := by
  norm_num [design, core, rim, tip, profile, shrink, loss, ratio, cost, gap,
    force, base, alpha, ends, spike]

end PorePath.Sanity
