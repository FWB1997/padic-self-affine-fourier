import PadicFourier.FiniteRingHarmonic
import PadicFourier.BridgeAndPolarization

/-!
# Root Module and Axiom Verification

Exports all finite-ring harmonic analysis, fourth-moment bridge, terminal bound,
multilinear polarization, and Hensel lifting theorems, and prints the axioms used
by every exported theorem.
-/

-- FiniteRingHarmonic.lean
#print axioms PadicFourier.dft_mulPush
#print axioms PadicFourier.l1_mulPush_nonneg
#print axioms PadicFourier.l2_mulPush_fiber_bound
#print axioms PadicFourier.zmod_primePow_fiber_card
#print axioms PadicFourier.l2_mulPush_primePow_bound
#print axioms PadicFourier.dft_addConv
#print axioms PadicFourier.parseval_zmod
#print axioms PadicFourier.parseval_conv_mulPush

-- BridgeAndPolarization.lean
#print axioms PadicFourier.fourth_moment_bridge_lower_upper
#print axioms PadicFourier.fourth_moment_bridge_const32
#print axioms PadicFourier.terminal_bound_one_line
#print axioms PadicFourier.multilinear_polarization_01_unnorm
#print axioms PadicFourier.multilinear_polarization_01
#print axioms PadicFourier.hensel_lifting_induction
