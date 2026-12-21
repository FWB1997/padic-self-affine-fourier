import PadicFourier.FiniteRingHarmonic
import PadicFourier.BridgeAndPolarization
import PadicFourier.CombinatorialCore

/-!
# Root Module and Axiom Verification

Exports all finite-ring harmonic analysis, fourth-moment bridge, terminal bound,
multilinear polarization, linear set lifting, and Lemma 3.2 (`SP-p`) combinatorial core
theorems, and prints the axioms used by every exported theorem.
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
#print axioms PadicFourier.dft_eq_mathlib_dft

-- BridgeAndPolarization.lean
#print axioms PadicFourier.fourth_moment_bridge_lower_upper
#print axioms PadicFourier.fourth_moment_bridge_const32
#print axioms PadicFourier.terminal_bound_one_line
#print axioms PadicFourier.multilinear_polarization_01_unnorm
#print axioms PadicFourier.multilinear_polarization_01
#print axioms PadicFourier.linear_set_lifting_induction

-- CombinatorialCore.lean
#print axioms PadicFourier.ruzsa_triangle_dense_subset
#print axioms PadicFourier.smallDoubling_mul_closed
#print axioms PadicFourier.smallDoubling_add_sub_closed
#print axioms PadicFourier.fubini_ideal_energy_bound
