import Goldbach.Cert.Compose

namespace L34Neg
noncomputable def C_A : ℝ :=  310 / 100
end L34Neg

namespace Goldbach.Cert.Sharp
open Goldbach.Cert Real
theorem L34Neg_C_le_C_A : C_formula (F1 (207 / 50)) F2 eta (1 / m_b (207 / 50) (667 / 1250))
    (Kp (inputsOf Box.n0D1 Box.n0Zeta a0Val Box.z0 (Box.J10 cL11))) Nterm ≤ L34Neg.C_A :=  by
  refine C_le_C_I.trans ?_
  unfold L34Neg.C_A
  norm_num
end Goldbach.Cert.Sharp
