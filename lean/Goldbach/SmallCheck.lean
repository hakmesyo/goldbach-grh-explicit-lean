import Goldbach.Basic

/-!
# Small sanity check of `E` (no `native_decide`)
-/

namespace Goldbach

theorem E_100 : E 100 = 0 := by decide +kernel

end Goldbach

#print axioms Goldbach.E_100
