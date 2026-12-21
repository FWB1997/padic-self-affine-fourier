import PadicFourier.FiniteRingHarmonic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Int.GCD

/-!
# Fourth-Moment Bridge, Terminal Bound, Multilinear Polarization, and Hensel Lifting

This module formalizes the core algebraic and harmonic-analytic inequalities of
Lemma 5.0A, Lemma 5.2b, and Theorem 5.2:
* `fourth_moment_bridge_lower_upper`: Exact Lemma 5.2b eq. (17).
* `fourth_moment_bridge_const32`: Exact Lemma 5.2b eq. (18) with constant `32`.
* `terminal_bound_one_line`: Exact one-line terminal bound at unit frequencies.
* `multilinear_polarization_01`: Exact `{0, 1}^k` polarization identity.
* `hensel_lifting_induction`: Exact algebraic Hensel lifting induction in `ℤ` (Lemma 5.0A Step 3).
-/

open scoped BigOperators
open Finset

namespace PadicFourier

section BridgeAndTerminal

variable {N : ℕ} [NeZero N]

/-- Lift a real-valued function on `ZMod N` to `ℂ`. -/
def toComplex (f : ZMod N → ℝ) : ZMod N → ℂ := fun x => (f x : ℂ)

/-- Reflection `x ↦ f (-x)` on `ZMod N`. -/
def reflect {α : Type*} (f : ZMod N → α) : ZMod N → α := fun x => f (-x)

/-- Multiplicative convolution `(f ⋆ g)(z) = ∑_x f(x) (x · g)(z)` on `ZMod N`. -/
def mulConv {α : Type*} [Semiring α] (f g : ZMod N → α) (z : ZMod N) : α :=
  ∑ x : ZMod N, f x * mulPush x g z

/-- Dirac probability mass at `0 : ZMod N`. -/
def dirac0 : ZMod N → ℝ := fun x => if x = 0 then 1 else 0

/-- `s`-fold iterated additive convolution on `ZMod N`. -/
def iterAddConv (f : ZMod N → ℝ) : ℕ → (ZMod N → ℝ)
  | 0 => dirac0
  | n + 1 => addConv (iterAddConv f n) f

/-- `s`-fold symmetrized additive convolution `(f * f̃)^{*s}` on `ZMod N`. -/
def symmPow (f : ZMod N → ℝ) (s : ℕ) : ZMod N → ℝ :=
  iterAddConv (addConv f (reflect f)) s

lemma toComplex_addConv (f g : ZMod N → ℝ) :
    toComplex (addConv f g) = addConv (toComplex f) (toComplex g) := by
  funext z
  simp [toComplex, addConv]

lemma toComplex_mulPush (y : ZMod N) (f : ZMod N → ℝ) :
    toComplex (mulPush y f) = mulPush y (toComplex f) := by
  funext z
  simp [toComplex, mulPush]

lemma dft_toComplex_dirac0 (ξ : ZMod N) :
    dft (toComplex (dirac0 : ZMod N → ℝ)) ξ = 1 := by
  unfold dft toComplex dirac0
  rw [Finset.sum_eq_single (0 : ZMod N)]
  · simp [eChar_zero]
  · intro x _ hx
    simp [hx]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

lemma dft_toComplex_reflect (f : ZMod N → ℝ) (ξ : ZMod N) :
    dft (toComplex (reflect f)) ξ = starRingEnd ℂ (dft (toComplex f) ξ) := by
  unfold dft toComplex reflect
  rw [map_sum]
  refine (Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun x => ?_)
  simp [eChar_conj, mul_neg]

lemma dft_toComplex_addConv_reflect (f : ZMod N → ℝ) (ξ : ZMod N) :
    dft (toComplex (addConv f (reflect f))) ξ = ((‖dft (toComplex f) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [toComplex_addConv, dft_addConv, dft_toComplex_reflect, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

lemma dft_toComplex_symmPow (f : ZMod N → ℝ) (s : ℕ) (ξ : ZMod N) :
    dft (toComplex (symmPow f s)) ξ = ((‖dft (toComplex f) ξ‖ ^ (2 * s) : ℝ) : ℂ) := by
  unfold symmPow
  induction s with
  | zero =>
    simp [iterAddConv, dft_toComplex_dirac0]
  | succ s ih =>
    rw [iterAddConv, toComplex_addConv, dft_addConv, ih, dft_toComplex_addConv_reflect]
    push_cast
    rw [← pow_add, show 2 * s + 2 = 2 * (s + 1) by omega]

lemma dft_toComplex_mulConv (f g : ZMod N → ℝ) (ξ : ZMod N) :
    dft (toComplex (mulConv f g)) ξ = ∑ x : ZMod N, (f x : ℂ) * dft (toComplex g) (x * ξ) := by
  unfold dft toComplex mulConv
  calc
    ∑ z : ZMod N, ((∑ x : ZMod N, f x * mulPush x g z : ℝ) : ℂ) * eChar N (ξ * z)
      = ∑ z : ZMod N, ∑ x : ZMod N, (f x : ℂ) * ((mulPush x g z : ℝ) : ℂ) * eChar N (ξ * z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        push_cast
        rw [Finset.sum_mul]
    _ = ∑ x : ZMod N, ∑ z : ZMod N, (f x : ℂ) * ((mulPush x g z : ℝ) : ℂ) * eChar N (ξ * z) :=
        Finset.sum_comm
    _ = ∑ x : ZMod N, (f x : ℂ) * dft (mulPush x (toComplex g)) ξ := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold dft
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← toComplex_mulPush, toComplex]
        ring
    _ = ∑ x : ZMod N, (f x : ℂ) * dft (toComplex g) (x * ξ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dft_mulPush]

omit [NeZero N] in
lemma dirac0_nonneg (x : ZMod N) : 0 ≤ (dirac0 : ZMod N → ℝ) x := by
  unfold dirac0
  split_ifs <;> norm_num

lemma sum_dirac0 : ∑ x : ZMod N, (dirac0 : ZMod N → ℝ) x = 1 := by
  unfold dirac0
  rw [Finset.sum_eq_single (0 : ZMod N)]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

lemma addConv_nonneg {f g : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : ZMod N) :
    0 ≤ addConv f g z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (hg (z - x))

lemma sum_addConv {f g : ZMod N → ℝ} (hf : ∑ x : ZMod N, f x = 1) (hg : ∑ x : ZMod N, g x = 1) :
    ∑ z : ZMod N, addConv f g z = 1 := by
  unfold addConv
  rw [Finset.sum_comm]
  calc
    ∑ x : ZMod N, ∑ z : ZMod N, f x * g (z - x)
      = ∑ x : ZMod N, f x * ∑ z : ZMod N, g (z - x) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : ZMod N, f x * ∑ w : ZMod N, g w := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
    _ = 1 := by rw [hg, ← Finset.sum_mul, hf, one_mul]

lemma mulPush_nonneg {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (y z : ZMod N) :
    0 ≤ mulPush y f z :=
  Finset.sum_nonneg fun x _ => hf x

lemma mulConv_nonneg {f g : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (z : ZMod N) :
    0 ≤ mulConv f g z :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hf x) (mulPush_nonneg hg x z)

lemma sum_mulConv {f g : ZMod N → ℝ} (hf : ∑ x : ZMod N, f x = 1) (hg : ∑ x : ZMod N, g x = 1) :
    ∑ z : ZMod N, mulConv f g z = 1 := by
  unfold mulConv
  rw [Finset.sum_comm]
  calc
    ∑ x : ZMod N, ∑ z : ZMod N, f x * mulPush x g z
      = ∑ x : ZMod N, f x * ∑ z : ZMod N, mulPush x g z := by
        refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ x : ZMod N, f x * ∑ w : ZMod N, g w := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [l1_mulPush_nonneg]
    _ = 1 := by rw [hg, ← Finset.sum_mul, hf, one_mul]

lemma symmPow_nonneg {f : ZMod N → ℝ} (hf : ∀ x, 0 ≤ f x) (s : ℕ) (x : ZMod N) :
    0 ≤ symmPow f s x := by
  unfold symmPow
  induction s generalizing x with
  | zero => exact dirac0_nonneg x
  | succ s ih =>
    exact addConv_nonneg ih (addConv_nonneg hf (fun y => hf (-y))) x

lemma sum_symmPow {f : ZMod N → ℝ} (hf_sum : ∑ x : ZMod N, f x = 1) (s : ℕ) :
    ∑ x : ZMod N, symmPow f s x = 1 := by
  unfold symmPow
  have href : ∑ x : ZMod N, reflect f x = 1 := by
    unfold reflect
    exact (Fintype.sum_equiv (Equiv.neg (ZMod N)) (fun x => f (-x)) f (fun _ => rfl)).trans hf_sum
  have hbase : ∑ x : ZMod N, addConv f (reflect f) x = 1 := sum_addConv hf_sum href
  induction s with
  | zero => exact sum_dirac0
  | succ s ih => exact sum_addConv ih hbase

lemma pow_sum_mul_le {ι : Type*} (S : Finset ι) (w a : ι → ℝ) (m : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum : ∑ i ∈ S, w i = 1) (ha : ∀ i ∈ S, 0 ≤ a i) :
    (∑ i ∈ S, w i * a i) ^ m ≤ ∑ i ∈ S, w i * (a i) ^ m := by
  induction m with
  | zero =>
    simp [hsum]
  | succ m ih =>
    have havg_nonneg : 0 ≤ ∑ i ∈ S, w i * a i :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (ha i hi)
    have h1 : (∑ i ∈ S, w i * a i) ^ (m + 1) ≤
        (∑ i ∈ S, w i * a i) * (∑ j ∈ S, w j * (a j) ^ m) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih havg_nonneg
    have hcheb : (∑ i ∈ S, w i * a i) * (∑ j ∈ S, w j * (a j) ^ m) ≤
        ∑ i ∈ S, w i * (a i) ^ (m + 1) := by
      have hnonneg : (0 : ℝ) ≤
          ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m) := by
        refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
        have hww : 0 ≤ w i * w j := mul_nonneg (hw i hi) (hw j hj)
        have hprod : 0 ≤ (a i - a j) * ((a i) ^ m - (a j) ^ m) := by
          rcases le_total (a i) (a j) with hle | hle
          · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
              (sub_nonpos.mpr (pow_le_pow_left₀ (ha i hi) hle m))
          · exact mul_nonneg (sub_nonneg.mpr hle)
              (sub_nonneg.mpr (pow_le_pow_left₀ (ha j hj) hle m))
        rw [mul_assoc]
        exact mul_nonneg hww hprod
      have hexp :
          ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m) =
            2 * ((∑ i ∈ S, w i) * (∑ j ∈ S, w j * (a j) ^ (m + 1)) -
              (∑ i ∈ S, w i * a i) * (∑ j ∈ S, w j * (a j) ^ m)) := by
        have hterm : ∀ i j : ι,
            w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m) =
              w i * (a i) ^ (m + 1) * w j - w i * a i * (w j * (a j) ^ m) -
              w i * (a i) ^ m * (w j * a j) + w i * (w j * (a j) ^ (m + 1)) := by
          intro i j
          rw [pow_succ]
          ring
        have hinner_exp : ∀ i : ι,
            ∑ j ∈ S, w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m) =
              w i * (a i) ^ (m + 1) * (∑ j ∈ S, w j) -
              w i * a i * (∑ j ∈ S, w j * (a j) ^ m) -
              w i * (a i) ^ m * (∑ j ∈ S, w j * a j) +
              w i * (∑ j ∈ S, w j * (a j) ^ (m + 1)) := by
          intro i
          calc
            ∑ j ∈ S, w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m)
              = ∑ j ∈ S, (w i * (a i) ^ (m + 1) * w j - w i * a i * (w j * (a j) ^ m) -
                  w i * (a i) ^ m * (w j * a j) + w i * (w j * (a j) ^ (m + 1))) :=
                Finset.sum_congr rfl fun j _ => hterm i j
            _ = (∑ j ∈ S, w i * (a i) ^ (m + 1) * w j) -
                (∑ j ∈ S, w i * a i * (w j * (a j) ^ m)) -
                (∑ j ∈ S, w i * (a i) ^ m * (w j * a j)) +
                (∑ j ∈ S, w i * (w j * (a j) ^ (m + 1))) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            _ = w i * (a i) ^ (m + 1) * (∑ j ∈ S, w j) -
                w i * a i * (∑ j ∈ S, w j * (a j) ^ m) -
                w i * (a i) ^ m * (∑ j ∈ S, w j * a j) +
                w i * (∑ j ∈ S, w j * (a j) ^ (m + 1)) := by
                rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        calc
          ∑ i ∈ S, ∑ j ∈ S, w i * w j * (a i - a j) * ((a i) ^ m - (a j) ^ m)
            = ∑ i ∈ S, (w i * (a i) ^ (m + 1) * (∑ j ∈ S, w j) -
                w i * a i * (∑ j ∈ S, w j * (a j) ^ m) -
                w i * (a i) ^ m * (∑ j ∈ S, w j * a j) +
                w i * (∑ j ∈ S, w j * (a j) ^ (m + 1))) :=
              Finset.sum_congr rfl fun i _ => hinner_exp i
          _ = (∑ i ∈ S, w i * (a i) ^ (m + 1) * (∑ j ∈ S, w j)) -
              (∑ i ∈ S, w i * a i * (∑ j ∈ S, w j * (a j) ^ m)) -
              (∑ i ∈ S, w i * (a i) ^ m * (∑ j ∈ S, w j * a j)) +
              (∑ i ∈ S, w i * (∑ j ∈ S, w j * (a j) ^ (m + 1))) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          _ = (∑ i ∈ S, w i * (a i) ^ (m + 1)) * (∑ j ∈ S, w j) -
              (∑ i ∈ S, w i * a i) * (∑ j ∈ S, w j * (a j) ^ m) -
              (∑ i ∈ S, w i * (a i) ^ m) * (∑ j ∈ S, w j * a j) +
              (∑ i ∈ S, w i) * (∑ j ∈ S, w j * (a j) ^ (m + 1)) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
          _ = 2 * ((∑ i ∈ S, w i) * (∑ j ∈ S, w j * (a j) ^ (m + 1)) -
                (∑ i ∈ S, w i * a i) * (∑ j ∈ S, w j * (a j) ^ m)) := by ring
      rw [hexp, hsum, one_mul] at hnonneg
      linarith
    exact h1.trans hcheb

lemma norm_sum_mul_pow_le {ι : Type*} (S : Finset ι) (w : ι → ℝ) (z : ι → ℂ) (m : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hsum : ∑ i ∈ S, w i = 1) :
    ‖∑ i ∈ S, (w i : ℂ) * z i‖ ^ m ≤ ∑ i ∈ S, w i * ‖z i‖ ^ m := by
  have h1 : ‖∑ i ∈ S, (w i : ℂ) * z i‖ ≤ ∑ i ∈ S, w i * ‖z i‖ := by
    calc
      ‖∑ i ∈ S, (w i : ℂ) * z i‖ ≤ ∑ i ∈ S, ‖(w i : ℂ) * z i‖ := norm_sum_le _ _
      _ = ∑ i ∈ S, w i * ‖z i‖ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
  have h2 : ‖∑ i ∈ S, (w i : ℂ) * z i‖ ^ m ≤ (∑ i ∈ S, w i * ‖z i‖) ^ m :=
    pow_le_pow_left₀ (norm_nonneg _) h1 m
  exact h2.trans (pow_sum_mul_le S w (fun i => ‖z i‖) m hw hsum (fun i _ => norm_nonneg _))

lemma dft_bridge_mix (η : ZMod N → ℝ) (s : ℕ) (ξ : ZMod N) :
    let η2 := mulConv η η
    let ν : ZMod N → ℝ := fun x => (1 / 2 : ℝ) * (symmPow η2 s x + symmPow η s x)
    dft (toComplex ν) ξ =
      (((1 / 2 : ℝ) * (‖dft (toComplex η2) ξ‖ ^ (2 * s) + ‖dft (toComplex η) ξ‖ ^ (2 * s)) : ℝ) : ℂ) := by
  intro η2 ν
  have hlin : dft (toComplex ν) ξ =
      ((1 / 2 : ℝ) : ℂ) * (dft (toComplex (symmPow η2 s)) ξ + dft (toComplex (symmPow η s)) ξ) := by
    unfold dft toComplex ν
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast
    ring
  rw [hlin, dft_toComplex_symmPow, dft_toComplex_symmPow]
  push_cast
  rfl

/-! ### Theorem 1: Exact Lemma 5.2b eq. (17) -/

theorem fourth_moment_bridge_lower_upper
    (η : ZMod N → ℝ)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_sum : ∑ x : ZMod N, η x = 1)
    (hη_units : ∀ x, η x ≠ 0 → IsUnit x)
    (s : ℕ) :
    let η2 := mulConv η η
    let ν : ZMod N → ℝ := fun x => (1 / 2 : ℝ) * (symmPow η2 s x + symmPow η s x)
    (1 / 4 : ℝ) * ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) ≤
      ∑ ξ : ZMod N, ‖dft (toComplex ν) ξ‖ ^ 2 ∧
    ∑ ξ : ZMod N, ‖dft (toComplex ν) ξ‖ ^ 2 ≤
      ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) := by
  intro η2 ν
  have hν_norm : ∀ ξ : ZMod N,
      ‖dft (toComplex ν) ξ‖ =
        (1 / 2 : ℝ) * (‖dft (toComplex η2) ξ‖ ^ (2 * s) + ‖dft (toComplex η) ξ‖ ^ (2 * s)) := by
    intro ξ
    rw [dft_bridge_mix, Complex.norm_real]
    apply Real.norm_of_nonneg
    positivity
  have hpow4 : ∀ r : ℝ, (r ^ (2 * s)) ^ 2 = r ^ (4 * s) := by
    intro r
    rw [← pow_mul]
    congr 1
    omega
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    rw [hν_norm ξ]
    have ha : 0 ≤ ‖dft (toComplex η2) ξ‖ ^ (2 * s) := by positivity
    have hb : 0 ≤ ‖dft (toComplex η) ξ‖ ^ (2 * s) := by positivity
    rw [← hpow4]
    nlinarith
  · have hη2_le :
        ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (4 * s) ≤
          ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) := by
      calc
        ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (4 * s)
          = ∑ ξ : ZMod N, ‖∑ x : ZMod N, (η x : ℂ) * dft (toComplex η) (x * ξ)‖ ^ (4 * s) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [dft_toComplex_mulConv]
        _ ≤ ∑ ξ : ZMod N, ∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (4 * s) := by
            refine Finset.sum_le_sum fun ξ _ => ?_
            exact norm_sum_mul_pow_le Finset.univ η (fun x => dft (toComplex η) (x * ξ)) (4 * s)
              (fun x _ => hη_nonneg x) hη_sum
        _ = ∑ x : ZMod N, η x * ∑ ξ : ZMod N, ‖dft (toComplex η) (x * ξ)‖ ^ (4 * s) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : ZMod N, η x * ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : η x = 0
            · simp [hx]
            · rcases hη_units x hx with ⟨u, rfl⟩
              have hshift :
                  ∑ ξ : ZMod N, ‖dft (toComplex η) ((u : ZMod N) * ξ)‖ ^ (4 * s) =
                    ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) :=
                Finset.sum_bij (fun ξ _ => (u : ZMod N) * ξ) (fun _ _ => Finset.mem_univ _)
                  (fun ξ₁ _ ξ₂ _ h => by
                    have h' := congrArg (fun z => ((u⁻¹ : (ZMod N)ˣ) : ZMod N) * z) h
                    simpa [← mul_assoc] using h')
                  (fun ζ _ => ⟨((u⁻¹ : (ZMod N)ˣ) : ZMod N) * ζ, Finset.mem_univ _, by
                    rw [← mul_assoc, Units.mul_inv, one_mul]⟩)
                  (fun _ _ => rfl)
              rw [hshift]
        _ = ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) := by
            rw [← Finset.sum_mul, hη_sum, one_mul]
    have hpt : ∀ ξ : ZMod N,
        ‖dft (toComplex ν) ξ‖ ^ 2 ≤
          (1 / 2 : ℝ) * (‖dft (toComplex η2) ξ‖ ^ (4 * s) + ‖dft (toComplex η) ξ‖ ^ (4 * s)) := by
      intro ξ
      rw [hν_norm ξ, ← hpow4 ‖dft (toComplex η2) ξ‖, ← hpow4 ‖dft (toComplex η) ξ‖]
      nlinarith [sq_nonneg (‖dft (toComplex η2) ξ‖ ^ (2 * s) - ‖dft (toComplex η) ξ‖ ^ (2 * s))]
    calc
      ∑ ξ : ZMod N, ‖dft (toComplex ν) ξ‖ ^ 2
        ≤ ∑ ξ : ZMod N,
            (1 / 2 : ℝ) * (‖dft (toComplex η2) ξ‖ ^ (4 * s) + ‖dft (toComplex η) ξ‖ ^ (4 * s)) :=
          Finset.sum_le_sum fun ξ _ => hpt ξ
      _ = (1 / 2 : ℝ) * (∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (4 * s) +
            ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ ξ : ZMod N, ‖dft (toComplex η) ξ‖ ^ (4 * s) := by linarith

/-! ### Theorem 2: Exact Lemma 5.2b eq. (18) with constant `32` -/

theorem fourth_moment_bridge_const32
    (η : ZMod N → ℝ)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_sum : ∑ x : ZMod N, η x = 1)
    (s : ℕ) :
    let η2 := mulConv η η
    let ν : ZMod N → ℝ := fun x => (1 / 2 : ℝ) * (symmPow η2 s x + symmPow η s x)
    ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (8 * s ^ 2 + 4 * s) ≤
      32 * ∑ y : ZMod N, ν y *
        ∑ ξ : ZMod N, ‖dft (toComplex ν) ξ‖ ^ 2 * ‖dft (toComplex ν) (y * ξ)‖ ^ 2 := by
  intro η2 ν
  have hη2_nonneg : ∀ x, 0 ≤ η2 x := mulConv_nonneg hη_nonneg hη_nonneg
  have hη_s_nonneg : ∀ x, 0 ≤ symmPow η s x := symmPow_nonneg hη_nonneg s
  have hη_s_sum : ∑ x : ZMod N, symmPow η s x = 1 := sum_symmPow hη_sum s
  have hη2_s_nonneg : ∀ x, 0 ≤ symmPow η2 s x := symmPow_nonneg hη2_nonneg s
  have hν_ge : ∀ y : ZMod N, (1 / 2 : ℝ) * symmPow η s y ≤ ν y := by
    intro y
    dsimp [ν]
    linarith [hη2_s_nonneg y]
  have hν_norm : ∀ ζ : ZMod N,
      ‖dft (toComplex ν) ζ‖ =
        (1 / 2 : ℝ) * (‖dft (toComplex η2) ζ‖ ^ (2 * s) + ‖dft (toComplex η) ζ‖ ^ (2 * s)) := by
    intro ζ
    rw [dft_bridge_mix, Complex.norm_real]
    apply Real.norm_of_nonneg
    positivity
  have hpow4 : ∀ r : ℝ, (r ^ (2 * s)) ^ 2 = r ^ (4 * s) := by
    intro r
    rw [← pow_mul]
    congr 1
    omega
  have hν_sq_η2 : ∀ ζ : ZMod N,
      (1 / 4 : ℝ) * ‖dft (toComplex η2) ζ‖ ^ (4 * s) ≤ ‖dft (toComplex ν) ζ‖ ^ 2 := by
    intro ζ
    rw [hν_norm ζ, ← hpow4]
    have ha : 0 ≤ ‖dft (toComplex η2) ζ‖ ^ (2 * s) := by positivity
    have hb : 0 ≤ ‖dft (toComplex η) ζ‖ ^ (2 * s) := by positivity
    nlinarith
  have hν_sq_η : ∀ ζ : ZMod N,
      (1 / 4 : ℝ) * ‖dft (toComplex η) ζ‖ ^ (4 * s) ≤ ‖dft (toComplex ν) ζ‖ ^ 2 := by
    intro ζ
    rw [hν_norm ζ, ← hpow4]
    have ha : 0 ≤ ‖dft (toComplex η2) ζ‖ ^ (2 * s) := by positivity
    have hb : 0 ≤ ‖dft (toComplex η) ζ‖ ^ (2 * s) := by positivity
    nlinarith
  have hinner : ∀ ξ : ZMod N,
      ‖dft (toComplex η2) ξ‖ ^ (8 * s ^ 2) ≤
        ∑ y : ZMod N, symmPow η s y * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s) := by
    intro ξ
    have hswap :
        ∑ y : ZMod N, (symmPow η s y : ℂ) * dft (toComplex η) (y * ξ) =
          ((∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (2 * s) : ℝ) : ℂ) := by
      calc
        ∑ y : ZMod N, (symmPow η s y : ℂ) * dft (toComplex η) (y * ξ)
          = ∑ y : ZMod N, ∑ x : ZMod N,
              (symmPow η s y : ℂ) * ((η x : ℂ) * eChar N ((y * ξ) * x)) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold dft toComplex
            rw [Finset.mul_sum]
        _ = ∑ x : ZMod N, ∑ y : ZMod N,
              (η x : ℂ) * ((symmPow η s y : ℂ) * eChar N ((x * ξ) * y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            have hmul : y * ξ * x = x * ξ * y := by ring
            rw [hmul]
            ring
        _ = ∑ x : ZMod N, (η x : ℂ) * dft (toComplex (symmPow η s)) (x * ξ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.mul_sum]
            rfl
        _ = ∑ x : ZMod N, (η x : ℂ) * ((‖dft (toComplex η) (x * ξ)‖ ^ (2 * s) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [dft_toComplex_symmPow]
        _ = ((∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (2 * s) : ℝ) : ℂ) := by
            push_cast
            rfl
    have hstep1 :
        ‖dft (toComplex η2) ξ‖ ^ (2 * s) ≤
          ∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (2 * s) := by
      rw [dft_toComplex_mulConv]
      exact norm_sum_mul_pow_le Finset.univ η (fun x => dft (toComplex η) (x * ξ)) (2 * s)
        (fun x _ => hη_nonneg x) hη_sum
    have hstep2 :
        (‖dft (toComplex η2) ξ‖ ^ (2 * s)) ^ (4 * s) ≤
          (∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (2 * s)) ^ (4 * s) :=
      pow_le_pow_left₀ (by positivity) hstep1 (4 * s)
    have hstep3 :
        (∑ x : ZMod N, η x * ‖dft (toComplex η) (x * ξ)‖ ^ (2 * s)) ^ (4 * s) =
          ‖∑ y : ZMod N, (symmPow η s y : ℂ) * dft (toComplex η) (y * ξ)‖ ^ (4 * s) := by
      rw [hswap, Complex.norm_real, Real.norm_of_nonneg]
      exact Finset.sum_nonneg fun x _ => mul_nonneg (hη_nonneg x) (by positivity)
    have hstep4 :
        ‖∑ y : ZMod N, (symmPow η s y : ℂ) * dft (toComplex η) (y * ξ)‖ ^ (4 * s) ≤
          ∑ y : ZMod N, symmPow η s y * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s) :=
      norm_sum_mul_pow_le Finset.univ (symmPow η s) (fun y => dft (toComplex η) (y * ξ)) (4 * s)
        (fun y _ => hη_s_nonneg y) hη_s_sum
    have hexp : (‖dft (toComplex η2) ξ‖ ^ (2 * s)) ^ (4 * s) = ‖dft (toComplex η2) ξ‖ ^ (8 * s ^ 2) := by
      rw [← pow_mul]
      congr 1
      ring
    rw [← hexp]
    exact hstep2.trans (hstep3.le.trans hstep4)
  calc
    ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (8 * s ^ 2 + 4 * s)
      = ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (4 * s) * ‖dft (toComplex η2) ξ‖ ^ (8 * s ^ 2) := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [← pow_add, add_comm]
    _ ≤ ∑ ξ : ZMod N, ‖dft (toComplex η2) ξ‖ ^ (4 * s) *
          ∑ y : ZMod N, symmPow η s y * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s) := by
        refine Finset.sum_le_sum fun ξ _ => ?_
        exact mul_le_mul_of_nonneg_left (hinner ξ) (by positivity)
    _ = ∑ y : ZMod N, ∑ ξ : ZMod N,
          symmPow η s y * (‖dft (toComplex η2) ξ‖ ^ (4 * s) * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s)) := by
        trans ∑ ξ : ZMod N, ∑ y : ZMod N,
            symmPow η s y * (‖dft (toComplex η2) ξ‖ ^ (4 * s) * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s))
        · refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
        · exact Finset.sum_comm
    _ ≤ ∑ y : ZMod N, ∑ ξ : ZMod N,
          32 * (ν y * (‖dft (toComplex ν) ξ‖ ^ 2 * ‖dft (toComplex ν) (y * ξ)‖ ^ 2)) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun ξ _ => ?_
        have h1 : (1 / 2 : ℝ) * symmPow η s y ≤ ν y := hν_ge y
        have h2 : (1 / 4 : ℝ) * ‖dft (toComplex η2) ξ‖ ^ (4 * s) ≤ ‖dft (toComplex ν) ξ‖ ^ 2 :=
          hν_sq_η2 ξ
        have h3 : (1 / 4 : ℝ) * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s) ≤ ‖dft (toComplex ν) (y * ξ)‖ ^ 2 :=
          hν_sq_η (y * ξ)
        have hprod1 :
            ((1 / 4 : ℝ) * ‖dft (toComplex η2) ξ‖ ^ (4 * s)) *
              ((1 / 4 : ℝ) * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s)) ≤
            ‖dft (toComplex ν) ξ‖ ^ 2 * ‖dft (toComplex ν) (y * ξ)‖ ^ 2 :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
        have hprod2 :
            ((1 / 2 : ℝ) * symmPow η s y) *
              (((1 / 4 : ℝ) * ‖dft (toComplex η2) ξ‖ ^ (4 * s)) *
                ((1 / 4 : ℝ) * ‖dft (toComplex η) (y * ξ)‖ ^ (4 * s))) ≤
            ν y * (‖dft (toComplex ν) ξ‖ ^ 2 * ‖dft (toComplex ν) (y * ξ)‖ ^ 2) :=
          mul_le_mul h1 hprod1 (by positivity) (by linarith [hη_s_nonneg y])
        linarith
    _ = 32 * ∑ y : ZMod N, ν y *
          ∑ ξ : ZMod N, ‖dft (toComplex ν) ξ‖ ^ 2 * ‖dft (toComplex ν) (y * ξ)‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum]

/-! ### Theorem 3: One-line terminal bound at unit frequencies -/

theorem terminal_bound_one_line
    (ξ : (ZMod N)ˣ) (μ μ_k : ZMod N → ℝ) (M : ℝ) (s : ℕ)
    (hμ_nonneg : ∀ x, 0 ≤ μ x)
    (hμ_sum : ∑ x : ZMod N, μ x = 1)
    (hμ_le : ∀ x, μ x ≤ M) :
    ‖dft (toComplex (mulConv μ μ_k)) (ξ : ZMod N)‖ ^ (4 * s) ≤
      M * ∑ ζ : ZMod N, ‖dft (toComplex μ_k) ζ‖ ^ (4 * s) := by
  have h1 :
      ‖dft (toComplex (mulConv μ μ_k)) (ξ : ZMod N)‖ ^ (4 * s) ≤
        ∑ x : ZMod N, μ x * ‖dft (toComplex μ_k) (x * (ξ : ZMod N))‖ ^ (4 * s) := by
    rw [dft_toComplex_mulConv]
    exact norm_sum_mul_pow_le Finset.univ μ (fun x => dft (toComplex μ_k) (x * (ξ : ZMod N)))
      (4 * s) (fun x _ => hμ_nonneg x) hμ_sum
  have h2 :
      ∑ x : ZMod N, μ x * ‖dft (toComplex μ_k) (x * (ξ : ZMod N))‖ ^ (4 * s) ≤
        M * ∑ x : ZMod N, ‖dft (toComplex μ_k) (x * (ξ : ZMod N))‖ ^ (4 * s) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hμ_le x) (by positivity)
  have h3 :
      ∑ x : ZMod N, ‖dft (toComplex μ_k) (x * (ξ : ZMod N))‖ ^ (4 * s) =
        ∑ ζ : ZMod N, ‖dft (toComplex μ_k) ζ‖ ^ (4 * s) :=
    Fintype.sum_equiv (Units.mulRight ξ) _ _ (fun _ => rfl)
  rw [h3] at h2
  exact h1.trans h2

end BridgeAndTerminal

section MultilinearPolarization

/-- Symmetric multilinear product form `G(τ_1, ..., τ_k) = ∑_x (∏_i τ_i(x_i)) Φ(∏_i x_i)`. -/
def prodForm {α : Type*} [Fintype α] [CommMonoid α] {k : ℕ}
    (Φ : α → ℂ) (τ : Fin k → α → ℂ) : ℂ :=
  ∑ x : Fin k → α, (∏ i : Fin k, τ i (x i)) * Φ (∏ i : Fin k, x i)

private lemma sum_powerset_neg_one_pow {β : Type*} [DecidableEq β]
    (U R : Finset β) (hRU : R ⊆ U) :
    ∑ I ∈ U.powerset.filter (fun I => R ⊆ I), (-1 : ℂ) ^ (U.card - I.card) =
      if R = U then 1 else 0 := by
  by_cases hEq : R = U
  · rw [hEq]
    simp only [↓reduceIte]
    have hfilt : U.powerset.filter (fun I => U ⊆ I) = {U} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Subset.rfl, Subset.rfl⟩⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self, pow_zero]
  · simp only [hEq, ↓reduceIte]
    have hne : (U \ R).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hEq (Finset.Subset.antisymm hRU h))
    rcases hne with ⟨a, ha⟩
    have haU : a ∈ U := (Finset.mem_sdiff.mp ha).1
    have haR : a ∉ R := (Finset.mem_sdiff.mp ha).2
    set S := U.powerset.filter (fun I => R ⊆ I)
    set S₀ := S.filter (fun I => a ∉ I)
    set S₁ := S.filter (fun I => a ∈ I)
    have hsplit : ∑ I ∈ S, (-1 : ℂ) ^ (U.card - I.card) =
        ∑ I ∈ S₀, (-1 : ℂ) ^ (U.card - I.card) + ∑ I ∈ S₁, (-1 : ℂ) ^ (U.card - I.card) := by
      rw [← Finset.sum_filter_not_add_sum_filter S (fun I => a ∈ I)]
    rw [hsplit]
    have hbij : ∑ I ∈ S₁, (-1 : ℂ) ^ (U.card - I.card) =
        ∑ I ∈ S₀, -((-1 : ℂ) ^ (U.card - I.card)) := by
      refine Finset.sum_bij (fun I _ => I.erase a) ?_ ?_ ?_ ?_
      · intro I hI
        have hIS : I ∈ S := (Finset.mem_filter.mp hI).1
        have hIU : I ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hIS).1
        have hRI : R ⊆ I := (Finset.mem_filter.mp hIS).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.notMem_erase a I⟩
        · exact (Finset.erase_subset a I).trans hIU
        · intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxa => haR (hxa ▸ hx), hRI hx⟩
      · intro I₁ hI₁ I₂ hI₂ heq
        have ha1 : a ∈ I₁ := (Finset.mem_filter.mp hI₁).2
        have ha2 : a ∈ I₂ := (Finset.mem_filter.mp hI₂).2
        rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      · intro J hJ
        have hJS : J ∈ S := (Finset.mem_filter.mp hJ).1
        have haJ : a ∉ J := (Finset.mem_filter.mp hJ).2
        have hJU : J ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hJS).1
        have hRJ : R ⊆ J := (Finset.mem_filter.mp hJS).2
        refine ⟨insert a J, ?_, Finset.erase_insert haJ⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
          Finset.mem_insert_self a J⟩
        · exact Finset.insert_subset haU hJU
        · exact hRJ.trans (Finset.subset_insert a J)
      · intro I hI
        have hIS : I ∈ S := (Finset.mem_filter.mp hI).1
        have hIU : I ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hIS).1
        have haI : a ∈ I := (Finset.mem_filter.mp hI).2
        have hle : I.card ≤ U.card := Finset.card_le_card hIU
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨a, haI⟩
        have hcard : U.card - (I.erase a).card = (U.card - I.card) + 1 := by
          rw [Finset.card_erase_of_mem haI]
          omega
        rw [hcard, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- Unnormalized `{0, 1}^k` multilinear polarization identity. -/
theorem multilinear_polarization_01_unnorm {α : Type*} [Fintype α] [CommMonoid α] {k : ℕ}
    (Φ : α → ℂ) (σ : Fin k → α → ℂ) :
    (k.factorial : ℂ) * prodForm Φ σ =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
        (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) := by
  have hexpand : ∀ I : Finset (Fin k),
      prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) =
        ∑ f ∈ (Finset.univ : Finset (Fin k → Fin k)).filter (fun f => ∀ i, f i ∈ I),
          prodForm Φ (fun i => σ (f i)) := by
    intro I
    unfold prodForm
    calc
      ∑ x : Fin k → α, (∏ i : Fin k, ∑ j ∈ I, σ j (x i)) * Φ (∏ i : Fin k, x i)
        = ∑ x : Fin k → α,
            (∑ f ∈ Fintype.piFinset (fun _ : Fin k => I), ∏ i : Fin k, σ (f i) (x i)) *
              Φ (∏ i : Fin k, x i) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.prod_univ_sum]
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => I),
            ∑ x : Fin k → α, (∏ i : Fin k, σ (f i) (x i)) * Φ (∏ i : Fin k, x i) := by
          simp_rw [Finset.sum_mul]
          exact Finset.sum_comm
      _ = ∑ f ∈ (Finset.univ : Finset (Fin k → Fin k)).filter (fun f => ∀ i, f i ∈ I),
            ∑ x : Fin k → α, (∏ i : Fin k, σ (f i) (x i)) * Φ (∏ i : Fin k, x i) := by
          congr 1
          ext f
          simp [Fintype.mem_piFinset]
  have hrhs :
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) =
        ∑ f : Fin k → Fin k,
          (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter
              (fun I => Finset.image f Finset.univ ⊆ I), (-1 : ℂ) ^ (k - I.card)) *
            prodForm Φ (fun i => σ (f i)) := by
    calc
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x)
        = ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
            ∑ f ∈ (Finset.univ : Finset (Fin k → Fin k)).filter (fun f => ∀ i, f i ∈ I),
              (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun i => σ (f i)) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [hexpand I, Finset.mul_sum]
      _ = ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
            ∑ f : Fin k → Fin k,
              if Finset.image f Finset.univ ⊆ I then
                (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun i => σ (f i))
              else 0 := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hiff : (∀ i, f i ∈ I) ↔ Finset.image f Finset.univ ⊆ I := by
            simp [Finset.image_subset_iff]
          simp [hiff]
      _ = ∑ f : Fin k → Fin k,
            ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
              if Finset.image f Finset.univ ⊆ I then
                (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun i => σ (f i))
              else 0 := Finset.sum_comm
      _ = ∑ f : Fin k → Fin k,
            (∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter
                (fun I => Finset.image f Finset.univ ⊆ I), (-1 : ℂ) ^ (k - I.card)) *
              prodForm Φ (fun i => σ (f i)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hrhs]
  have hcoeff : ∀ f : Fin k → Fin k,
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter
          (fun I => Finset.image f Finset.univ ⊆ I), (-1 : ℂ) ^ (k - I.card) =
        if Finset.image f Finset.univ = Finset.univ then 1 else 0 := by
    intro f
    have hcardU : (Finset.univ : Finset (Fin k)).card = k := Finset.card_fin k
    simpa [hcardU] using
      sum_powerset_neg_one_pow (Finset.univ : Finset (Fin k)) (Finset.image f Finset.univ)
        (Finset.subset_univ _)
  simp_rw [hcoeff]
  have hperm : ∀ e : Equiv.Perm (Fin k), prodForm Φ (fun i => σ (e i)) = prodForm Φ σ := by
    intro e
    unfold prodForm
    refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl α)) _ _ fun x => ?_
    have hprod1 : ∏ i : Fin k, σ (e i) (x i) =
        ∏ j : Fin k, σ j ((Equiv.arrowCongr e (Equiv.refl α) x) j) :=
      Fintype.prod_equiv e (fun i => σ (e i) (x i))
        (fun j => σ j ((Equiv.arrowCongr e (Equiv.refl α) x) j)) (fun i => by simp)
    have hprod2 : ∏ i : Fin k, x i =
        ∏ j : Fin k, (Equiv.arrowCongr e (Equiv.refl α) x) j :=
      Fintype.prod_equiv e x (fun j => (Equiv.arrowCongr e (Equiv.refl α) x) j) (fun i => by simp)
    rw [hprod1, hprod2]
  have hbij_sum :
      ∑ f : Fin k → Fin k,
          (if Finset.image f Finset.univ = Finset.univ then (1 : ℂ) else 0) *
            prodForm Φ (fun i => σ (f i)) =
        ∑ e : Equiv.Perm (Fin k), prodForm Φ σ := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun f hf =>
        let hsurj : Function.Surjective f := fun y => by
          have hy : y ∈ Finset.image f Finset.univ := by
            rw [(Finset.mem_filter.mp hf).2]
            exact Finset.mem_univ y
          rcases Finset.mem_image.mp hy with ⟨x, _, hxy⟩
          exact ⟨x, hxy⟩
        Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩) ?_ ?_ ?_ ?_
    · intro f _
      exact Finset.mem_univ _
    · intro f₁ _ f₂ _ heq
      funext i
      exact congrFun (congrArg DFunLike.coe heq) i
    · intro e _
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.symm y, e.apply_symm_apply y⟩
      · ext i
        rfl
    · intro f hf
      have hsurj : Function.Surjective f := by
        intro y
        have hy : y ∈ Finset.image f Finset.univ := by
          rw [(Finset.mem_filter.mp hf).2]
          exact Finset.mem_univ y
        rcases Finset.mem_image.mp hy with ⟨x, _, hxy⟩
        exact ⟨x, hxy⟩
      let e : Equiv.Perm (Fin k) :=
        Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      have he : (fun i => σ (f i)) = (fun i => σ (e i)) := rfl
      rw [he, hperm e]
  rw [hbij_sum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-! ### Theorem 4: Normalized `{0, 1}^k` multilinear polarization identity -/

theorem multilinear_polarization_01 {α : Type*} [Fintype α] [CommMonoid α] {k : ℕ} (hk : 0 < k)
    (Φ : α → ℂ) (σ : Fin k → α → ℂ) :
    (k.factorial : ℂ) * prodForm Φ σ =
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty,
        (-1 : ℂ) ^ (k - I.card) * (I.card : ℂ) ^ k *
          prodForm Φ (fun (_ : Fin k) x => (1 / (I.card : ℂ)) * ∑ j ∈ I, σ j x) := by
  rw [multilinear_polarization_01_unnorm]
  have hempty : prodForm Φ (fun (_ : Fin k) (_ : α) => (0 : ℂ)) = 0 := by
    unfold prodForm
    refine Finset.sum_eq_zero fun x _ => ?_
    have hprod : ∏ _i : Fin k, (0 : ℂ) = 0 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact zero_pow hk.ne'
    simp [hprod]
  have hfilt :
      ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) =
        ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter Finset.Nonempty,
          (-1 : ℂ) ^ (k - I.card) * prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro I _ hI
    have hIe : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun hne =>
      hI (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hne⟩))
    subst hIe
    simp [hempty]
  rw [hfilt]
  refine Finset.sum_congr rfl fun I hI => ?_
  have hne : I.Nonempty := (Finset.mem_filter.mp hI).2
  have hcard_ne : (I.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hscale :
      (I.card : ℂ) ^ k * prodForm Φ (fun (_ : Fin k) x => (1 / (I.card : ℂ)) * ∑ j ∈ I, σ j x) =
        prodForm Φ (fun (_ : Fin k) x => ∑ j ∈ I, σ j x) := by
    unfold prodForm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcancel : (I.card : ℂ) ^ k * (1 / (I.card : ℂ)) ^ k = 1 := by
      rw [← mul_pow, mul_one_div_cancel hcard_ne, one_pow]
    calc
      (I.card : ℂ) ^ k * (((1 / (I.card : ℂ)) ^ k * ∏ i : Fin k, ∑ j ∈ I, σ j (x i)) *
          Φ (∏ i : Fin k, x i))
        = ((I.card : ℂ) ^ k * (1 / (I.card : ℂ)) ^ k) *
            ((∏ i : Fin k, ∑ j ∈ I, σ j (x i)) * Φ (∏ i : Fin k, x i)) := by ring
      _ = (∏ i : Fin k, ∑ j ∈ I, σ j (x i)) * Φ (∏ i : Fin k, x i) := by rw [hcancel, one_mul]
  rw [mul_assoc, hscale]

end MultilinearPolarization

section HenselLifting

private lemma poly_taylor_step (P : Polynomial ℤ) (x h : ℤ) :
    ∃ Q : ℤ, P.eval (x + h) = P.eval x + P.derivative.eval x * h + h ^ 2 * Q := by
  induction P using Polynomial.induction_on with
  | C a =>
    exact ⟨0, by simp⟩
  | add p q ihp ihq =>
    rcases ihp with ⟨Qp, hQp⟩
    rcases ihq with ⟨Qq, hQq⟩
    refine ⟨Qp + Qq, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add]
    linarith
  | monomial n a ih =>
    rcases ih with ⟨Q, hQ⟩
    set P₀ : Polynomial ℤ := Polynomial.C a * Polynomial.X ^ n
    have hmul : Polynomial.C a * Polynomial.X ^ (n + 1) = P₀ * Polynomial.X := by
      dsimp [P₀]
      rw [pow_succ, mul_assoc]
    rw [hmul]
    refine ⟨P₀.derivative.eval x + Q * (x + h), ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.eval_add, mul_one]
    rw [hQ]
    ring

private lemma poly_eval_sub_dvd (P : Polynomial ℤ) (x h : ℤ) :
    h ∣ P.eval (x + h) - P.eval x := by
  rcases poly_taylor_step P x h with ⟨Q, hQ⟩
  exact ⟨P.derivative.eval x + h * Q, by linarith⟩

/-! ### Theorem 5: Exact algebraic Hensel lifting induction in `ℤ` (Lemma 5.0A Step 3) -/

theorem hensel_lifting_induction
    {p : ℕ} (hp : p.Prime) (P : Polynomial ℤ) (x₀ : ℤ) (N₁ L d : ℕ)
    (hP0 : ((p : ℤ) ^ (N₁ + L)) ∣ P.eval x₀)
    (hderiv_dvd : ((p : ℤ) ^ N₁) ∣ P.derivative.eval x₀)
    (hderiv_ndvd : ¬ ((p : ℤ) ^ (N₁ + 1)) ∣ P.derivative.eval x₀)
    (hstep : N₁ + d ≤ L) (hd : 0 < d) :
    ∀ j : ℕ, ∃ x : ℤ,
      ((p : ℤ) ^ (N₁ + L + j * d)) ∣ P.eval x ∧
      ((p : ℤ) ^ L) ∣ (x - x₀) := by
  have hmain : ∀ j : ℕ, ∃ x : ℤ,
      ((p : ℤ) ^ (N₁ + L + j * d)) ∣ P.eval x ∧
      ((p : ℤ) ^ L) ∣ (x - x₀) ∧
      ((p : ℤ) ^ N₁) ∣ P.derivative.eval x ∧
      ¬ ((p : ℤ) ^ (N₁ + 1)) ∣ P.derivative.eval x := by
    intro j
    induction j with
    | zero =>
      exact ⟨x₀, by simpa using hP0, by simp, hderiv_dvd, hderiv_ndvd⟩
    | succ j ih =>
      rcases ih with ⟨x, hPx, hxx₀, hdvd, hndvd⟩
      rcases hPx with ⟨a, ha⟩
      rcases hdvd with ⟨u, hu⟩
      have hp_ndvd_u : ¬ (p : ℤ) ∣ u := by
        intro hpu
        rcases hpu with ⟨v, hv⟩
        apply hndvd
        refine ⟨v, ?_⟩
        rw [hu, hv, pow_succ]
        ring
      have hcop_p : IsCoprime u (p : ℤ) := by
        have hcop_nat : Nat.Coprime u.natAbs p :=
          (hp.coprime_iff_not_dvd.mpr fun hdvd => hp_ndvd_u (Int.natCast_dvd.mpr hdvd)).symm
        have hgcd : Int.gcd u (p : ℤ) = 1 := by
          simpa [Int.gcd] using hcop_nat
        refine ⟨Int.gcdA u (p : ℤ), Int.gcdB u (p : ℤ), ?_⟩
        have hbez := Int.gcd_eq_gcd_ab u (p : ℤ)
        rw [hgcd] at hbez
        push_cast at hbez
        linarith
      have hcop_pd : IsCoprime u ((p : ℤ) ^ d) := hcop_p.pow_right
      rcases hcop_pd with ⟨s, r, hsr⟩
      set t : ℤ := -a * s
      set h : ℤ := t * (p : ℤ) ^ (L + j * d)
      refine ⟨x + h, ?_, ?_, ?_, ?_⟩
      · rcases poly_taylor_step P x h with ⟨Q, hQ⟩
        have hlin_dvd : ((p : ℤ) ^ d) ∣ (a + u * t) := by
          refine ⟨a * r, ?_⟩
          have h1 : a + u * t = a * (1 - s * u) := by
            dsimp [t]
            ring
          have h2 : 1 - s * u = r * (p : ℤ) ^ d := by linarith
          rw [h1, h2]
          ring
        rcases hlin_dvd with ⟨c, hc⟩
        have hexp_le : N₁ + L + (j + 1) * d ≤ 2 * (L + j * d) := by
          have : (j + 1) * d = j * d + d := by ring
          omega
        have hquad_dvd : ((p : ℤ) ^ (N₁ + L + (j + 1) * d)) ∣ h ^ 2 * Q := by
          have hpow_dvd : ((p : ℤ) ^ (N₁ + L + (j + 1) * d)) ∣ (p : ℤ) ^ (2 * (L + j * d)) :=
            pow_dvd_pow (p : ℤ) hexp_le
          have hsq : h ^ 2 * Q = (p : ℤ) ^ (2 * (L + j * d)) * (t ^ 2 * Q) := by
            dsimp [h]
            rw [mul_pow, ← pow_mul, mul_comm (L + j * d) 2]
            ring
          rw [hsq]
          exact dvd_mul_of_dvd_left hpow_dvd _
        have hmain_eq : P.eval x + P.derivative.eval x * h =
            (p : ℤ) ^ (N₁ + L + (j + 1) * d) * c := by
          have hpow1 : (p : ℤ) ^ N₁ * (p : ℤ) ^ (L + j * d) = (p : ℤ) ^ (N₁ + L + j * d) := by
            rw [← pow_add]
            congr 1
            omega
          have hpow2 : (p : ℤ) ^ (N₁ + L + j * d) * (p : ℤ) ^ d =
              (p : ℤ) ^ (N₁ + L + (j + 1) * d) := by
            rw [← pow_add]
            congr 1
            ring
          calc
            P.eval x + P.derivative.eval x * h
              = (p : ℤ) ^ (N₁ + L + j * d) * a +
                  ((p : ℤ) ^ N₁ * (p : ℤ) ^ (L + j * d)) * (u * t) := by
                rw [ha, hu]
                dsimp [h]
                ring
            _ = (p : ℤ) ^ (N₁ + L + j * d) * (a + u * t) := by
                rw [hpow1]
                ring
            _ = ((p : ℤ) ^ (N₁ + L + j * d) * (p : ℤ) ^ d) * c := by
                rw [hc]
                ring
            _ = (p : ℤ) ^ (N₁ + L + (j + 1) * d) * c := by rw [hpow2]
        rw [hQ, hmain_eq]
        exact dvd_add (dvd_mul_right _ c) hquad_dvd
      · have hL_dvd_h : ((p : ℤ) ^ L) ∣ h := by
          dsimp [h]
          exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (Nat.le_add_right L (j * d))) t
        have hdiff : x + h - x₀ = (x - x₀) + h := by ring
        rw [hdiff]
        exact dvd_add hxx₀ hL_dvd_h
      · have hdiff_dvd : ((p : ℤ) ^ (N₁ + 1)) ∣ (P.derivative.eval (x + h) - P.derivative.eval x) := by
          have h1 : h ∣ (P.derivative.eval (x + h) - P.derivative.eval x) :=
            poly_eval_sub_dvd P.derivative x h
          have h2 : ((p : ℤ) ^ (N₁ + 1)) ∣ h := by
            dsimp [h]
            exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) t
          exact h2.trans h1
        have hN1_diff : ((p : ℤ) ^ N₁) ∣ (P.derivative.eval (x + h) - P.derivative.eval x) :=
          (pow_dvd_pow (p : ℤ) (Nat.le_succ N₁)).trans hdiff_dvd
        have heq : P.derivative.eval (x + h) =
            (P.derivative.eval (x + h) - P.derivative.eval x) + P.derivative.eval x := by ring
        rw [heq]
        exact dvd_add hN1_diff ⟨u, hu⟩
      · intro hcontra
        have hdiff_dvd : ((p : ℤ) ^ (N₁ + 1)) ∣ (P.derivative.eval (x + h) - P.derivative.eval x) := by
          have h1 : h ∣ (P.derivative.eval (x + h) - P.derivative.eval x) :=
            poly_eval_sub_dvd P.derivative x h
          have h2 : ((p : ℤ) ^ (N₁ + 1)) ∣ h := by
            dsimp [h]
            exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega)) t
          exact h2.trans h1
        have heq : P.derivative.eval x =
            P.derivative.eval (x + h) - (P.derivative.eval (x + h) - P.derivative.eval x) := by ring
        apply hndvd
        rw [heq]
        exact dvd_sub hcontra hdiff_dvd
  intro j
  rcases hmain j with ⟨x, h1, h2, _, _⟩
  exact ⟨x, h1, h2⟩

end HenselLifting

end PadicFourier
