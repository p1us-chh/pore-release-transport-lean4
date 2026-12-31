module

import PoreReturn.Target
import Mathlib.Tactic

namespace PoreReturn.Sanity

example : six 2 3 = 8 ∧ six 3 2 = 8 ∧ six 1 4 = 0 := by
  norm_num [six,sixEdge,edgeWeight]
example : broom.Adj 0 1 ∧ broom.Adj 4 11 ∧ ¬ broom.Adj 5 6 := by decide
example : Active unitRule (1/10) 0 ∧ ¬ Active unitRule (2/5) 0 ∧ Active unitRule 1 0 := by
  norm_num [Active,unitRule,cut]
example : Active sixRule (9/2) 4 ∧ ¬ Active sixRule (9/2) 3 := by
  norm_num [Active,sixRule,cut]
example : Active shiftedRule (1/5) 0 ∧ ¬ Active shiftedRule (3/8) 0 ∧
    Active shiftedRule (2/5) 0 := by
  norm_num [Active,shiftedRule,cut]

end PoreReturn.Sanity
