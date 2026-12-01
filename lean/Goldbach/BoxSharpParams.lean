import Goldbach.Cert.BoxLemmaU
import Goldbach.Cert.SharpDefs

/-!
# Box ↔ Sharp: the parameters of the Lemma U certificate are those of the `K⁺_*` formula

The box certificate of Lemma `lem:U` (`Goldbach/Cert/BoxLemmaU.lean`, namespace `Goldbach.Cert.Box`) and the closed
formula for `K⁺_*` and the constant (`Goldbach/Cert/SharpDefs.lean`, namespace `Goldbach.Cert.Sharp`) are generated
by two different scripts and define the parameters `κ`, `λ`, `N_*`, `κ₋ = κ − N_*^{−1/2}`, `c̄ = 2πλ/κ₋²` separately.
The equalities below are proved directly from the two definitions (`rfl` after unfolding for the rational
parameters; `norm_num` for `κ₋` and `c̄`), independently of the bridge lemmas `Goldbach.Cert.Box.kapU_eq`, …,
`Goldbach.Cert.Box.cbarU_eq` of `Goldbach/Cert/Close2d.lean`. Table `tab:params`: `κ = 3773/10000`, `λ = 667/1250`,
`N_* = 64670000000000`.
-/

namespace Goldbach.BoxSharpParams

open Goldbach.Cert

/-- `κ`: `Box.kapU = Sharp.kap` (`= 3773/10000`). -/
theorem kapU_eq_kap : Box.kapU = Sharp.kap := by
  unfold Box.kapU Sharp.kap; rfl

/-- `λ`: `Box.lamU = Sharp.lam` (`= 667/1250`). -/
theorem lamU_eq_lam : Box.lamU = Sharp.lam := by
  unfold Box.lamU Sharp.lam; rfl

/-- `N_*`: `Box.NstarU = Sharp.Nst` (`= 64670000000000`). -/
theorem NstarU_eq_Nst : Box.NstarU = Sharp.Nst := by
  unfold Box.NstarU Sharp.Nst; rfl

/-- `κ₋ = κ − N_*^{−1/2}`: `Box.kapmU = Sharp.kapm`. -/
theorem kapmU_eq_kapm : Box.kapmU = Sharp.kapm := by
  unfold Box.kapmU Sharp.kapm Sharp.iNs Sharp.sqN Box.kapU Box.NstarU Sharp.kap Sharp.Nst
  norm_num

/-- `c̄ = 2πλ/κ₋²`: `Box.cbarU = Sharp.cbar`. -/
theorem cbarU_eq_cbar : Box.cbarU = Sharp.cbar := by
  unfold Box.cbarU Sharp.cbar Box.kapmU Sharp.kapm Sharp.iNs Sharp.sqN Box.lamU Sharp.lam Box.kapU Box.NstarU
    Sharp.kap Sharp.Nst
  norm_num [sq]

end Goldbach.BoxSharpParams
