import Goldbach.Cert.BoxN0
import Goldbach.Cert.BoxLemmaU
import Goldbach.Cert.BoxEstar
import Goldbach.Cert.Quadrature

/-!
# Axiom audit of the step-2b certificates (Phase 5, step 2b)

`#print axioms` for the main statements of N07, N08, N10, N22, N23, N26. Expected output: only
`propext`, `Classical.choice`, `Quot.sound` (definitions.md, iddia kuralı 1).
-/

-- N07, N08
#print axioms Goldbach.Cert.Box.G_D1
#print axioms Goldbach.Cert.Box.G_zeta
-- N26
#print axioms Goldbach.Cert.Box.a0_segment_le
#print axioms Goldbach.Cert.Box.a0_curve_le
#print axioms Goldbach.Cert.Box.cbar_le
-- N10
#print axioms Goldbach.Cert.Box.A7_antitone
#print axioms Goldbach.Cert.Box.A7_of_lower
#print axioms Goldbach.Cert.Box.Lstar_lo_le
#print axioms Goldbach.Cert.Box.mono0_A7
#print axioms Goldbach.Cert.Box.mono45_A7
-- N22, N23
#print axioms Goldbach.Cert.Box.z0_integrable
#print axioms Goldbach.Cert.Box.z0_le
#print axioms Goldbach.Cert.Box.jInt_integrable
#print axioms Goldbach.Cert.Box.J10_le
#print axioms Goldbach.Cert.Box.estar_all
