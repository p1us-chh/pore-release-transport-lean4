module

import SurfacePath.Defs
import Mathlib.Tactic

namespace SurfacePath.Sanity
open BoundaryBands

def single : Channel 5 5 := ⟨1,by decide,by decide⟩
def both : Channel 5 3 := ⟨2,by decide,by decide⟩

example : threshold (grid single 0) 3 = 7/16 := by
  norm_num [threshold,grid,clock,span,order,single]

example : (2:ℝ) * threshold (grid both 0) 1 = 14/3 := by
  norm_num [threshold,grid,clock,span,order,both]

example : weight both 2 = 1/2 := by
  norm_num [weight,both,order]

end SurfacePath.Sanity
