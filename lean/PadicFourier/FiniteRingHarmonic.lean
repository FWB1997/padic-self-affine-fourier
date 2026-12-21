import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Finite-Ring Harmonic Analysis on `ZMod N`

This module formalizes the core finite-ring harmonic analysis engine on `ZMod N`,
including:
* Additive characters `eChar`, discrete Fourier transform `dft`,
  multiplicative pushforward `mulPush`, and additive convolution `addConv`.
* Exact `dft_mulPush` valid for all `y : ZMod N` (including zero divisors).
* Exact $\ell^1$ preservation (`l1_mulPush_nonneg`) and Cauchy-Schwarz $\ell^2$ fiber
  bounds (`l2_mulPush_fiber_bound`).
* Exact zero-divisor fiber cardinality bound on `ZMod (p^r)` (`zmod_primePow_fiber_card`)
  and the resulting Lemma 5.1 $\ell^2$ bound (`l2_mulPush_primePow_bound`).
* Convolution theorem (`dft_addConv`), Parseval identity (`parseval_zmod`), and
  the multiplicative-shift Parseval identity (`parseval_conv_mulPush`).
-/

open scoped BigOperators
open Finset

namespace PadicFourier

variable {N : ℕ} [NeZero N]

/-- Standard additive character `u ↦ exp(2πi u.val / N)` on `ZMod N`. -/
noncomputable def eChar (N : ℕ) [NeZero N] (u : ZMod N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u.val : ℂ) / (N : ℂ))

/-- Discrete Fourier transform on `ZMod N`. -/
noncomputable def dft (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  ∑ x : ZMod N, f x * eChar N (ξ * x)

/-- Multiplicative pushforward `(y · f)(z) = ∑_{y * x = z} f(x)` on `ZMod N`. -/
def mulPush {α : Type*} [AddCommMonoid α] (y : ZMod N) (f : ZMod N → α) (z : ZMod N) : α :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z), f x

/-- Additive convolution `(f * g)(z) = ∑_x f(x) g(z - x)` on `ZMod N`. -/
def addConv {α : Type*} [Semiring α] (f g : ZMod N → α) (z : ZMod N) : α :=
  ∑ x : ZMod N, f x * g (z - x)

lemma eChar_zero : eChar N 0 = 1 := by
  simp [eChar]

lemma eChar_add (u v : ZMod N) : eChar N (u + v) = eChar N u * eChar N v := by
  unfold eChar
  rw [← Complex.exp_add]
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (u + v).val + N * ((u.val + v.val) / N) = u.val + v.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (u.val + v.val) N
  have hcast : ((u.val : ℂ) + (v.val : ℂ)) =
      (((u + v).val : ℂ) + (N : ℂ) * (((u.val + v.val) / N : ℕ) : ℂ)) := by
    exact_mod_cast hval.symm
  have hexp :
      2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / (N : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ) / (N : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((u + v).val : ℂ) / (N : ℂ) +
      (((u.val + v.val) / N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    calc
      2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / (N : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * (v.val : ℂ) / (N : ℂ)
        = 2 * (Real.pi : ℂ) * Complex.I * ((u.val : ℂ) + (v.val : ℂ)) / (N : ℂ) := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I *
            (((u + v).val : ℂ) + (N : ℂ) * (((u.val + v.val) / N : ℕ) : ℂ)) / (N : ℂ) := by
          rw [hcast]
      _ = 2 * (Real.pi : ℂ) * Complex.I * ((u + v).val : ℂ) / (N : ℂ) +
            (((u.val + v.val) / N : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          field_simp [hN]
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma eChar_norm (u : ZMod N) : ‖eChar N u‖ = 1 := by
  unfold eChar
  have h : 2 * (Real.pi : ℂ) * Complex.I * (u.val : ℂ) / (N : ℂ) =
      (((2 * Real.pi * (u.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eChar_conj (u : ZMod N) : starRingEnd ℂ (eChar N u) = eChar N (-u) := by
  have h1 : eChar N u * eChar N (-u) = 1 := by
    rw [← eChar_add, add_neg_cancel, eChar_zero]
  have h2 : eChar N u * starRingEnd ℂ (eChar N u) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, eChar_norm]
    norm_num
  have hne : eChar N u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h2.trans h1.symm)

lemma eChar_sub (u v : ZMod N) : eChar N (u - v) = eChar N u * starRingEnd ℂ (eChar N v) := by
  rw [sub_eq_add_neg, eChar_add, eChar_conj]

lemma eChar_ne_one_of_ne_zero {d : ZMod N} (hd : d ≠ 0) : eChar N d ≠ 1 := by
  unfold eChar
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · norm_num
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Complex.I_ne_zero
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * ((d.val : ℂ) / (N : ℂ)) =
      (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
    calc
      (2 * (Real.pi : ℂ) * Complex.I) * ((d.val : ℂ) / (N : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * (d.val : ℂ) / (N : ℂ) := by ring
      _ = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
      _ = (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by ring
  have h2 : (d.val : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ hpi h1
  have h3 : (d.val : ℂ) = (k : ℂ) * (N : ℂ) := (div_eq_iff hN).mp h2
  have h4 : (d.val : ℤ) = k * (N : ℤ) := by exact_mod_cast h3
  have hd_pos : 0 < d.val := Nat.pos_of_ne_zero (fun h0 => hd ((ZMod.val_eq_zero d).mp h0))
  have hd_lt : d.val < N := ZMod.val_lt d
  have hk_pos : 0 < k := by
    by_contra hle
    push Not at hle
    have hmul : k * (N : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (Int.natCast_nonneg N)
    omega
  have hge : (N : ℤ) ≤ k * (N : ℤ) := by
    nlinarith [Int.natCast_nonneg N]
  omega

lemma sum_eChar_mul (d : ZMod N) :
    ∑ ξ : ZMod N, eChar N (ξ * d) = if d = 0 then (N : ℂ) else 0 := by
  by_cases hd : d = 0
  · subst hd
    simp [eChar_zero, ZMod.card]
  · simp only [hd, ↓reduceIte]
    have hshift : eChar N d * ∑ ξ : ZMod N, eChar N (ξ * d) = ∑ ξ : ZMod N, eChar N (ξ * d) := by
      rw [Finset.mul_sum]
      have hrew : ∀ ξ : ZMod N, eChar N d * eChar N (ξ * d) = eChar N ((ξ + 1) * d) := by
        intro ξ
        rw [← eChar_add]
        congr 1
        ring
      simp_rw [hrew]
      exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ (fun _ => rfl)
    have hsub : (eChar N d - 1) * ∑ ξ : ZMod N, eChar N (ξ * d) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (eChar_ne_one_of_ne_zero hd))

/-! ### Theorem 1: Exact `dft_mulPush` for all `y : ZMod N` (including zero divisors) -/

theorem dft_mulPush (y : ZMod N) (f : ZMod N → ℂ) (ξ : ZMod N) :
    dft (mulPush y f) ξ = dft f (y * ξ) := by
  unfold dft mulPush
  calc
    ∑ z : ZMod N, (∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z), f x) * eChar N (ξ * z)
      = ∑ z : ZMod N, ∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z),
          f x * eChar N (ξ * (y * x)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
    _ = ∑ x : ZMod N, f x * eChar N (ξ * (y * x)) := by
        exact Finset.sum_fiberwise Finset.univ (fun x : ZMod N => y * x)
          (fun x => f x * eChar N (ξ * (y * x)))
    _ = ∑ x : ZMod N, f x * eChar N (y * ξ * x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 2
        ring

/-! ### Theorem 2: Exact `l1_mulPush_nonneg` ($\ell^1$ preservation) -/

theorem l1_mulPush_nonneg (y : ZMod N) (f : ZMod N → ℝ) :
    ∑ z : ZMod N, mulPush y f z = ∑ x : ZMod N, f x := by
  unfold mulPush
  exact Finset.sum_fiberwise Finset.univ (fun x : ZMod N => y * x) f

/-! ### Theorem 3: Exact Cauchy-Schwarz $\ell^2$ fiber bound -/

theorem l2_mulPush_fiber_bound (y : ZMod N) (f : ZMod N → ℝ) (F : ℕ)
    (hF : ∀ z : ZMod N, (Finset.univ.filter (fun x : ZMod N => y * x = z)).card ≤ F) :
    ∑ z : ZMod N, (mulPush y f z) ^ 2 ≤ (F : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
  have hterm : ∀ z : ZMod N,
      (mulPush y f z) ^ 2 ≤
        (F : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z), (f x) ^ 2 := by
    intro z
    set S := Finset.univ.filter (fun x : ZMod N => y * x = z)
    have hcs : (∑ x ∈ S, f x) ^ 2 ≤ (S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 := by
      have h0 : (0 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 :=
        Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
      have hexp : ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2 =
          2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - (∑ x ∈ S, f x) ^ 2) := by
        have h1 : ∀ x : ZMod N, ∑ y ∈ S, (f x - f y) ^ 2 =
            (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
          intro x
          calc
            ∑ y ∈ S, (f x - f y) ^ 2
              = ∑ y ∈ S, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
                refine Finset.sum_congr rfl fun y _ => by ring
            _ = (∑ _y ∈ S, (f x) ^ 2) - (∑ y ∈ S, 2 * f x * f y) + ∑ y ∈ S, (f y) ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = (S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        calc
          ∑ x ∈ S, ∑ y ∈ S, (f x - f y) ^ 2
            = ∑ x ∈ S, ((S.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ S, f y) + ∑ y ∈ S, (f y) ^ 2) :=
              Finset.sum_congr rfl fun x _ => h1 x
          _ = (∑ x ∈ S, (S.card : ℝ) * (f x) ^ 2) - (∑ x ∈ S, 2 * f x * (∑ y ∈ S, f y)) +
                ∑ _x ∈ S, ∑ y ∈ S, (f y) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℝ) * (∑ x ∈ S, (f x) ^ 2) - 2 * (∑ x ∈ S, f x) * (∑ y ∈ S, f y) +
                (S.card : ℝ) * (∑ y ∈ S, (f y) ^ 2) := by
              rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              have hmid : ∑ x ∈ S, 2 * f x * (∑ y ∈ S, f y) =
                  2 * (∑ x ∈ S, f x) * (∑ y ∈ S, f y) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [hmid]
          _ = 2 * ((S.card : ℝ) * ∑ x ∈ S, (f x) ^ 2 - (∑ x ∈ S, f x) ^ 2) := by ring
      linarith
    have hcard : (S.card : ℝ) ≤ (F : ℝ) := Nat.cast_le.mpr (hF z)
    have hsum_nonneg : 0 ≤ ∑ x ∈ S, (f x) ^ 2 :=
      Finset.sum_nonneg fun x _ => sq_nonneg (f x)
    exact hcs.trans (mul_le_mul_of_nonneg_right hcard hsum_nonneg)
  calc
    ∑ z : ZMod N, (mulPush y f z) ^ 2
      ≤ ∑ z : ZMod N,
          (F : ℝ) * ∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z), (f x) ^ 2 :=
        Finset.sum_le_sum fun z _ => hterm z
    _ = (F : ℝ) * ∑ z : ZMod N,
          ∑ x ∈ Finset.univ.filter (fun x : ZMod N => y * x = z), (f x) ^ 2 := by
        rw [Finset.mul_sum]
    _ = (F : ℝ) * ∑ x : ZMod N, (f x) ^ 2 := by
        rw [Finset.sum_fiberwise Finset.univ (fun x : ZMod N => y * x) (fun x => (f x) ^ 2)]

/-! ### Theorem 4: Zero-divisor fiber cardinality bound on `ZMod (p^r)` and Lemma 5.1 -/

theorem zmod_primePow_fiber_card {p t r : ℕ} [hp : Fact p.Prime] (htr : t ≤ r)
    (u : (ZMod (p ^ r))ˣ) (z : ZMod (p ^ r)) :
    (Finset.univ.filter
      (fun x : ZMod (p ^ r) => (((p ^ t : ℕ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))) * x = z)).card
      ≤ p ^ t := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  set y : ZMod (p ^ r) := ((p ^ t : ℕ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))
  set S := Finset.univ.filter (fun x : ZMod (p ^ r) => y * x = z)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    have hx₀_eq : y * x₀ = z := (Finset.mem_filter.mp hx₀).2
    have hdiv : ∀ x ∈ S, p ^ (r - t) ∣ (x - x₀).val := by
      intro x hx
      have hx_eq : y * x = z := (Finset.mem_filter.mp hx).2
      have hdiff : y * (x - x₀) = 0 := by
        rw [mul_sub, hx_eq, hx₀_eq, sub_self]
      have hpt : ((p ^ t : ℕ) : ZMod (p ^ r)) * (x - x₀) = 0 := by
        have hmul : ((u⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (y * (x - x₀)) = 0 := by
          rw [hdiff, mul_zero]
        have hsimp : ((u⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (y * (x - x₀)) =
            ((p ^ t : ℕ) : ZMod (p ^ r)) * (x - x₀) := by
          dsimp [y]
          calc
            ((u⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) *
                (((p ^ t : ℕ) : ZMod (p ^ r)) * (u : ZMod (p ^ r)) * (x - x₀))
              = ((p ^ t : ℕ) : ZMod (p ^ r)) *
                  ((((u⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))) * (x - x₀)) := by
                ring
            _ = ((p ^ t : ℕ) : ZMod (p ^ r)) * (x - x₀) := by
                rw [Units.inv_mul, one_mul]
        rw [← hsimp]
        exact hmul
      have hcast : ((p ^ t * (x - x₀).val : ℕ) : ZMod (p ^ r)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        exact hpt
      have hdvd_pr : p ^ r ∣ p ^ t * (x - x₀).val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
      have hpow : p ^ r = p ^ t * p ^ (r - t) := by
        rw [← pow_add, Nat.add_sub_of_le htr]
      have hdvd_mul : p ^ t * p ^ (r - t) ∣ p ^ t * (x - x₀).val :=
        (dvd_of_eq hpow.symm).trans hdvd_pr
      exact (Nat.mul_dvd_mul_iff_left (pow_pos hp.out.pos t)).mp hdvd_mul
    have hcard : S.card ≤ (Finset.range (p ^ t)).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x - x₀).val / p ^ (r - t)) ?_ ?_
      · intro x _
        simp only [Finset.mem_coe, Finset.mem_range]
        have hlt : (x - x₀).val < p ^ r := ZMod.val_lt (x - x₀)
        have hpow : p ^ r = p ^ (r - t) * p ^ t := by
          rw [← pow_add, Nat.sub_add_cancel htr]
        have hlt' : (x - x₀).val < p ^ (r - t) * p ^ t := lt_of_lt_of_eq hlt hpow
        exact Nat.div_lt_of_lt_mul hlt'
      · intro x₁ hx₁ x₂ hx₂ heq
        dsimp only at heq
        have hd1 : p ^ (r - t) ∣ (x₁ - x₀).val := hdiv x₁ (Finset.mem_coe.mp hx₁)
        have hd2 : p ^ (r - t) ∣ (x₂ - x₀).val := hdiv x₂ (Finset.mem_coe.mp hx₂)
        have hval_eq : (x₁ - x₀).val = (x₂ - x₀).val := by
          calc
            (x₁ - x₀).val = p ^ (r - t) * ((x₁ - x₀).val / p ^ (r - t)) :=
              (Nat.mul_div_cancel' hd1).symm
            _ = p ^ (r - t) * ((x₂ - x₀).val / p ^ (r - t)) := by rw [heq]
            _ = (x₂ - x₀).val := Nat.mul_div_cancel' hd2
        have hsub_eq : x₁ - x₀ = x₂ - x₀ := ZMod.val_injective (p ^ r) hval_eq
        exact sub_left_inj.mp hsub_eq
    simpa [Finset.card_range] using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem l2_mulPush_primePow_bound {p t r : ℕ} [hp : Fact p.Prime] (htr : t ≤ r)
    (u : (ZMod (p ^ r))ˣ) (f : ZMod (p ^ r) → ℝ) :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    ∑ z : ZMod (p ^ r),
        (mulPush (((p ^ t : ℕ) : ZMod (p ^ r)) * (u : ZMod (p ^ r))) f z) ^ 2 ≤
      ((p ^ t : ℕ) : ℝ) * ∑ x : ZMod (p ^ r), (f x) ^ 2 := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  exact l2_mulPush_fiber_bound _ f (p ^ t) (zmod_primePow_fiber_card htr u)

/-! ### Theorem 5: Convolution theorem `dft_addConv` -/

theorem dft_addConv (f g : ZMod N → ℂ) (ξ : ZMod N) :
    dft (addConv f g) ξ = dft f ξ * dft g ξ := by
  unfold dft addConv
  calc
    ∑ z : ZMod N, (∑ x : ZMod N, f x * g (z - x)) * eChar N (ξ * z)
      = ∑ z : ZMod N, ∑ x : ZMod N, f x * g (z - x) * eChar N (ξ * z) := by
        refine Finset.sum_congr rfl fun z _ => Finset.sum_mul _ _ _
    _ = ∑ x : ZMod N, ∑ z : ZMod N, f x * g (z - x) * eChar N (ξ * z) := by
        exact Finset.sum_comm
    _ = ∑ x : ZMod N, (f x * eChar N (ξ * x)) * ∑ z : ZMod N, g (z - x) * eChar N (ξ * (z - x)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hdecomp : ξ * z = ξ * x + ξ * (z - x) := by ring
        rw [hdecomp, eChar_add]
        ring
    _ = ∑ x : ZMod N, (f x * eChar N (ξ * x)) * ∑ w : ZMod N, g w * eChar N (ξ * w) := by
        have hshift : ∀ x : ZMod N,
            ∑ z : ZMod N, g (z - x) * eChar N (ξ * (z - x)) =
              ∑ w : ZMod N, g w * eChar N (ξ * w) := fun x =>
          Finset.sum_bij (fun z _ => z - x) (fun _ _ => Finset.mem_univ _)
            (fun z₁ _ z₂ _ h => sub_left_inj.mp h)
            (fun w _ => ⟨w + x, Finset.mem_univ _, add_sub_cancel_right w x⟩)
            (fun _ _ => rfl)
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hshift x]
    _ = (∑ x : ZMod N, f x * eChar N (ξ * x)) * ∑ w : ZMod N, g w * eChar N (ξ * w) := by
        rw [← Finset.sum_mul]

/-! ### Theorem 6: Exact Parseval identity on `ZMod N` -/

theorem parseval_zmod (f : ZMod N → ℂ) :
    (N : ℝ) * ∑ x : ZMod N, ‖f x‖ ^ 2 = ∑ ξ : ZMod N, ‖dft f ξ‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have hnorm_sq : ∀ c : ℂ, (‖c‖ : ℂ) ^ 2 = c * starRingEnd ℂ c := by
    intro c
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [hnorm_sq]
  calc
    (N : ℂ) * ∑ x : ZMod N, f x * starRingEnd ℂ (f x)
      = ∑ x : ZMod N, ∑ y : ZMod N,
          f x * starRingEnd ℂ (f y) * (if x - y = 0 then (N : ℂ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hinner : ∑ y : ZMod N,
            f x * starRingEnd ℂ (f y) * (if x - y = 0 then (N : ℂ) else 0) =
            (N : ℂ) * (f x * starRingEnd ℂ (f x)) := by
          rw [Finset.sum_eq_single x]
          · simp [sub_self, mul_comm]
          · intro y _ hy
            have hne : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
            simp [hne]
          · intro hx
            exact absurd (Finset.mem_univ x) hx
        exact hinner.symm
    _ = ∑ x : ZMod N, ∑ y : ZMod N,
          f x * starRingEnd ℂ (f y) * ∑ ξ : ZMod N, eChar N (ξ * (x - y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [sum_eChar_mul]
    _ = ∑ x : ZMod N, ∑ y : ZMod N, ∑ ξ : ZMod N,
          (f x * eChar N (ξ * x)) * starRingEnd ℂ (f y * eChar N (ξ * y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [mul_sub, eChar_sub, map_mul]
        ring
    _ = ∑ ξ : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
          (f x * eChar N (ξ * x)) * starRingEnd ℂ (f y * eChar N (ξ * y)) := by
        trans ∑ x : ZMod N, ∑ ξ : ZMod N, ∑ y : ZMod N,
            (f x * eChar N (ξ * x)) * starRingEnd ℂ (f y * eChar N (ξ * y))
        · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ ξ : ZMod N, dft f ξ * starRingEnd ℂ (dft f ξ) := by
        refine Finset.sum_congr rfl fun ξ _ => ?_
        unfold dft
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]

/-! ### Theorem 7: Multiplicative-shift Parseval identity -/

theorem parseval_conv_mulPush (y : ZMod N) (f : ZMod N → ℂ) :
    (N : ℝ) * ∑ z : ZMod N, ‖addConv f (mulPush y f) z‖ ^ 2 =
      ∑ ξ : ZMod N, ‖dft f ξ‖ ^ 2 * ‖dft f (y * ξ)‖ ^ 2 := by
  rw [parseval_zmod]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [dft_addConv, dft_mulPush, norm_mul, mul_pow]

/-! ### Theorem 8: Interoperability bridge with Mathlib4 `ZMod.dft` -/

lemma eChar_eq_stdAddChar (u : ZMod N) : eChar N u = ZMod.stdAddChar u := by
  rw [eChar, ZMod.stdAddChar_apply, ZMod.toCircle_apply]

/-- Bridge connecting `PadicFourier.dft` to Mathlib4's `ZMod.dft` (accounting for the
sign convention `ZMod.dft f k = ∑ j, ZMod.stdAddChar (-(j * k)) * f j`). -/
theorem dft_eq_mathlib_dft (f : ZMod N → ℂ) (ξ : ZMod N) :
    dft f ξ = ZMod.dft f (-ξ) := by
  rw [dft, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [smul_eq_mul, mul_neg, neg_neg, mul_comm x ξ, ← eChar_eq_stdAddChar, mul_comm]

end PadicFourier
