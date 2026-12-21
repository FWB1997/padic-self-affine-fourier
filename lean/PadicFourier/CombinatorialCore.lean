import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Combinatorial Core for Lemma 3.2 (`SP-p`) on `ZMod (p ^ r)`

This module formalizes the four combinatorial building blocks of Lemma 3.2 (`lem:5.0B`, `SP-p`)
using Mathlib4's `Mathlib.Combinatorics.Additive.PluenneckeRuzsa`:
* `ruzsa_triangle_dense_subset`: One-line Ruzsa-triangle transfer from a nonempty subset `X' ⊆ X`
  back to `X` in an arbitrary `AddCommGroup`.
* `smallDoubling_mul_closed`: Unit-product closure of small additive doubling in a commutative
  ring (`|X + (a * b) X| ≤ K * K₁ * K₂ * |X|` for a unit `a : Rˣ` and arbitrary `b : R`).
* `smallDoubling_add_sub_closed`: Sum and difference closure of small additive doubling for
  arbitrary (including non-unit) ring multipliers via Mathlib's Plünnecke–Ruzsa inequality.
* `fubini_ideal_energy_bound`: Exact Cauchy–Schwarz + Fubini additive-energy lower bound over
  the ideal `p^{t₀} R_r` in `ZMod (p ^ r)` without inverting zero divisors.
-/

open scoped BigOperators Pointwise
open Finset

namespace PadicFourier

section RuzsaTransfer

/-- Exact Lemma 3.2 Step 1 Ruzsa-triangle transfer from a nonempty subset `X' ⊆ X` back to `X`
in an arbitrary abelian group `G`: if `|X + X| ≤ K |X|` and `|X' + A| ≤ M |X'|`, then
`|X + A| ≤ K² M |X|`. -/
theorem ruzsa_triangle_dense_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (X X' A : Finset G) (K M : ℝ)
    (hX'ne : X'.Nonempty) (hX'sub : X' ⊆ X)
    (hK : 0 ≤ K)
    (hX : ((X + X).card : ℝ) ≤ K * (X.card : ℝ))
    (hA : ((X' + A).card : ℝ) ≤ M * (X'.card : ℝ)) :
    ((X + A).card : ℝ) ≤ K ^ 2 * M * (X.card : ℝ) := by
  have hXne : X.Nonempty := hX'ne.mono hX'sub
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hX'pos : (0 : ℝ) < (X'.card : ℝ) := Nat.cast_pos.mpr hX'ne.card_pos
  have hdiff_nat : (X - X).card * X.card ≤ (X + X).card * (X + X).card :=
    Finset.ruzsa_triangle_inequality_sub_add_add X X X
  have hdiff_mul : ((X - X).card : ℝ) * (X.card : ℝ) ≤
      (K ^ 2 * (X.card : ℝ)) * (X.card : ℝ) := by
    have hcast : ((X - X).card : ℝ) * (X.card : ℝ) ≤
        ((X + X).card : ℝ) * ((X + X).card : ℝ) := by exact_mod_cast hdiff_nat
    have hsq : ((X + X).card : ℝ) * ((X + X).card : ℝ) ≤
        (K * (X.card : ℝ)) * (K * (X.card : ℝ)) :=
      mul_le_mul hX hX (Nat.cast_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _))
    linarith [hcast, hsq]
  have hdiff : ((X - X).card : ℝ) ≤ K ^ 2 * (X.card : ℝ) :=
    le_of_mul_le_mul_right hdiff_mul hXpos
  have htri_nat : X'.card * (X + A).card ≤ (X' - X).card * (X' + A).card :=
    Finset.ruzsa_triangle_inequality_add_sub_add X X' A
  have hsub_le : ((X' - X).card : ℝ) ≤ ((X - X).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.sub_subset_sub_right hX'sub)
  have htri_real : (X'.card : ℝ) * ((X + A).card : ℝ) ≤
      ((X - X).card : ℝ) * ((X' + A).card : ℝ) := by
    have hcast : (X'.card : ℝ) * ((X + A).card : ℝ) ≤
        ((X' - X).card : ℝ) * ((X' + A).card : ℝ) := by exact_mod_cast htri_nat
    exact hcast.trans (mul_le_mul_of_nonneg_right hsub_le (Nat.cast_nonneg _))
  have hbound : ((X - X).card : ℝ) * ((X' + A).card : ℝ) ≤
      (K ^ 2 * (X.card : ℝ)) * (M * (X'.card : ℝ)) :=
    mul_le_mul hdiff hA (Nat.cast_nonneg _) (by positivity)
  have hmul : (X'.card : ℝ) * ((X + A).card : ℝ) ≤
      (X'.card : ℝ) * (K ^ 2 * M * (X.card : ℝ)) := by
    linarith [htri_real, hbound]
  exact le_of_mul_le_mul_left hmul hX'pos

end RuzsaTransfer

section RingSmallDoubling

variable {R : Type*} [CommRing R] [DecidableEq R]

/-- Multiplicative dilation `a • X = {a * x | x ∈ X}` of a finite subset of a ring. -/
def mulDil (a : R) (X : Finset R) : Finset R :=
  X.image (fun x => a * x)

lemma card_mulDil_unit (a : Rˣ) (X : Finset R) :
    (mulDil (a : R) X).card = X.card :=
  Finset.card_image_of_injective X fun x y h => by
    have h' := congrArg (fun z => ((a⁻¹ : Rˣ) : R) * z) h
    simpa [← mul_assoc] using h'

lemma mulDil_add (a : R) (X Y : Finset R) :
    mulDil a (X + Y) = mulDil a X + mulDil a Y := by
  ext z
  simp only [mulDil, Finset.mem_image, Finset.mem_add]
  constructor
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨a * x, ⟨x, hx, rfl⟩, a * y, ⟨y, hy, rfl⟩, (mul_add a x y).symm⟩
  · rintro ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, mul_add a x y⟩

lemma mulDil_mul (a b : R) (X : Finset R) :
    mulDil a (mulDil b X) = mulDil (a * b) X := by
  ext z
  simp only [mulDil, Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, mul_assoc a b x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨b * x, ⟨x, hx, rfl⟩, (mul_assoc a b x).symm⟩

private lemma card_sub_comm {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    (A - B).card = (B - A).card := by
  refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
  · intro x hx
    rcases Finset.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    exact Finset.mem_sub.mpr ⟨b, hb, a, ha, by abel⟩
  · intro x₁ _ x₂ _ h
    exact neg_injective h
  · intro y hy
    rcases Finset.mem_sub.mp hy with ⟨b, hb, a, ha, rfl⟩
    exact ⟨a - b, Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩, by abel⟩

/-- Lemma 3.2 Step 1 (unit-product closure of small doubling): in any commutative ring `R`,
if `a : Rˣ` is a unit and `b : R` is arbitrary, then `|X + X| ≤ K |X|`, `|X + a X| ≤ K₁ |X|`,
and `|X + b X| ≤ K₂ |X|` imply `|X + (a * b) X| ≤ K * K₁ * K₂ * |X|`. -/
theorem smallDoubling_mul_closed
    (X : Finset R) (hXne : X.Nonempty) (a : Rˣ) (b : R) (K K₁ K₂ : ℝ)
    (hK : 0 ≤ K) (hK₁ : 0 ≤ K₁)
    (hX : ((X + X).card : ℝ) ≤ K * (X.card : ℝ))
    (ha : ((X + mulDil (a : R) X).card : ℝ) ≤ K₁ * (X.card : ℝ))
    (hb : ((X + mulDil b X).card : ℝ) ≤ K₂ * (X.card : ℝ)) :
    ((X + mulDil ((a : R) * b) X).card : ℝ) ≤ K * K₁ * K₂ * (X.card : ℝ) := by
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hsub_nat : (X - mulDil (a : R) X).card * X.card ≤
      (X + X).card * (mulDil (a : R) X + X).card :=
    Finset.ruzsa_triangle_inequality_sub_add_add X X (mulDil (a : R) X)
  rw [add_comm (mulDil (a : R) X) X] at hsub_nat
  have hsub_mul : ((X - mulDil (a : R) X).card : ℝ) * (X.card : ℝ) ≤
      (K * K₁ * (X.card : ℝ)) * (X.card : ℝ) := by
    have hcast : ((X - mulDil (a : R) X).card : ℝ) * (X.card : ℝ) ≤
        ((X + X).card : ℝ) * ((X + mulDil (a : R) X).card : ℝ) := by exact_mod_cast hsub_nat
    have hprod : ((X + X).card : ℝ) * ((X + mulDil (a : R) X).card : ℝ) ≤
        (K * (X.card : ℝ)) * (K₁ * (X.card : ℝ)) :=
      mul_le_mul hX ha (Nat.cast_nonneg _) (mul_nonneg hK (Nat.cast_nonneg _))
    linarith [hcast, hprod]
  have hsub : ((X - mulDil (a : R) X).card : ℝ) ≤ K * K₁ * (X.card : ℝ) :=
    le_of_mul_le_mul_right hsub_mul hXpos
  have htri_nat : (mulDil (a : R) X).card * (X + mulDil ((a : R) * b) X).card ≤
      (mulDil (a : R) X - X).card * (mulDil (a : R) X + mulDil ((a : R) * b) X).card :=
    Finset.ruzsa_triangle_inequality_add_sub_add X (mulDil (a : R) X) (mulDil ((a : R) * b) X)
  have hscale_add : (mulDil (a : R) X + mulDil ((a : R) * b) X).card = (X + mulDil b X).card := by
    rw [← mulDil_mul, ← mulDil_add, card_mulDil_unit]
  rw [card_mulDil_unit, card_sub_comm, hscale_add] at htri_nat
  have htri_real : (X.card : ℝ) * ((X + mulDil ((a : R) * b) X).card : ℝ) ≤
      ((X - mulDil (a : R) X).card : ℝ) * ((X + mulDil b X).card : ℝ) := by
    exact_mod_cast htri_nat
  have hbound : ((X - mulDil (a : R) X).card : ℝ) * ((X + mulDil b X).card : ℝ) ≤
      (K * K₁ * (X.card : ℝ)) * (K₂ * (X.card : ℝ)) :=
    mul_le_mul hsub hb (Nat.cast_nonneg _) (by positivity)
  have hmul : (X.card : ℝ) * ((X + mulDil ((a : R) * b) X).card : ℝ) ≤
      (X.card : ℝ) * (K * K₁ * K₂ * (X.card : ℝ)) := by
    linarith [htri_real, hbound]
  exact le_of_mul_le_mul_left hmul hXpos

/-- Lemma 3.2 Step 2 (sum and difference closure of small doubling via Mathlib's Plünnecke–Ruzsa
inequality): for any (possibly non-unit) multipliers `a₁, a₂ : R`, if `|X + X| ≤ K |X|`,
`|X + a₁ X| ≤ K₁ |X|`, and `|X + a₂ X| ≤ K₂ |X|`, then both `|X + (a₁ + a₂) X|` and
`|X + (a₁ - a₂) X|` are bounded by `(K + K₁ + K₂) ^ 3 * |X|`. -/
theorem smallDoubling_add_sub_closed
    (X : Finset R) (hXne : X.Nonempty) (a₁ a₂ : R) (K K₁ K₂ : ℝ)
    (hX : ((X + X).card : ℝ) ≤ K * (X.card : ℝ))
    (h1 : ((X + mulDil a₁ X).card : ℝ) ≤ K₁ * (X.card : ℝ))
    (h2 : ((X + mulDil a₂ X).card : ℝ) ≤ K₂ * (X.card : ℝ)) :
    ((X + mulDil (a₁ + a₂) X).card : ℝ) ≤ (K + K₁ + K₂) ^ 3 * (X.card : ℝ) ∧
    ((X + mulDil (a₁ - a₂) X).card : ℝ) ≤ (K + K₁ + K₂) ^ 3 * (X.card : ℝ) := by
  set U : Finset R := X ∪ mulDil a₁ X ∪ mulDil a₂ X
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hXU_eq : X + U = (X + X) ∪ (X + mulDil a₁ X) ∪ (X + mulDil a₂ X) := by
    dsimp [U]
    rw [Finset.add_union, Finset.add_union]
  have hXU_card : (X + U).card ≤
      (X + X).card + (X + mulDil a₁ X).card + (X + mulDil a₂ X).card := by
    rw [hXU_eq]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hXU_real : ((X + U).card : ℝ) ≤ (K + K₁ + K₂) * (X.card : ℝ) := by
    have hcast : ((X + U).card : ℝ) ≤
        ((X + X).card : ℝ) + ((X + mulDil a₁ X).card : ℝ) + ((X + mulDil a₂ X).card : ℝ) := by
      exact_mod_cast hXU_card
    linarith
  have hratio : ((X + U).card : ℝ) / (X.card : ℝ) ≤ K + K₁ + K₂ :=
    (div_le_iff₀ hXpos).mpr hXU_real
  have hXsubU : X ⊆ U :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have ha1subU : mulDil a₁ X ⊆ U :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have ha2subU : mulDil a₂ X ⊆ U :=
    Finset.subset_union_right
  have hpr : ∀ m n : ℕ, m + n = 3 →
      (((m • U - n • U).card : ℝ)) ≤ (K + K₁ + K₂) ^ 3 * (X.card : ℝ) := by
    intro m n hmn
    have hq := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hXne U m n
    have hq_nat : (m • U - n • U).card * X.card ^ (m + n) ≤
        (X + U).card ^ (m + n) * X.card := by
      have hXpos_q : (0 : ℚ≥0) < (X.card : ℚ≥0) := Nat.cast_pos.mpr hXne.card_pos
      have h1 : (((m • U - n • U).card : ℚ≥0) * (X.card : ℚ≥0) ^ (m + n)) ≤
          (((X + U).card : ℚ≥0) / (X.card : ℚ≥0)) ^ (m + n) * (X.card : ℚ≥0) *
            (X.card : ℚ≥0) ^ (m + n) :=
        mul_le_mul_of_nonneg_right hq (by positivity)
      rw [div_pow, mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ hXpos_q.ne')] at h1
      exact_mod_cast h1
    have hr_mul : ((m • U - n • U).card : ℝ) * (X.card : ℝ) ^ (m + n) ≤
        ((X + U).card : ℝ) ^ (m + n) * (X.card : ℝ) := by
      exact_mod_cast hq_nat
    have hr : (((m • U - n • U).card : ℝ)) ≤
        (((X + U).card : ℝ) / (X.card : ℝ)) ^ (m + n) * (X.card : ℝ) := by
      rw [div_pow, mul_comm _ (X.card : ℝ), ← mul_div_assoc, le_div_iff₀ (pow_pos hXpos _)]
      linarith
    rw [hmn] at hr
    have hpow : (((X + U).card : ℝ) / (X.card : ℝ)) ^ 3 ≤ (K + K₁ + K₂) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hratio 3
    exact hr.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  constructor
  · have hsub : X + mulDil (a₁ + a₂) X ⊆ 3 • U - 0 • U := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨x, hx, w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have h3 : 3 • U - 0 • U = U + U + U := by
        simp [succ_nsmul, add_assoc]
      rw [h3]
      have hxU : x ∈ U := hXsubU hx
      have hy1U : a₁ * y ∈ U := ha1subU (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have hy2U : a₂ * y ∈ U := ha2subU (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have hmem : (x + a₁ * y) + a₂ * y ∈ (U + U) + U :=
        Finset.add_mem_add (Finset.add_mem_add hxU hy1U) hy2U
      have heq : x + (a₁ + a₂) * y = (x + a₁ * y) + a₂ * y := by ring
      rwa [heq]
    have hle : ((X + mulDil (a₁ + a₂) X).card : ℝ) ≤ ((3 • U - 0 • U).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hpr 3 0 rfl)
  · have hsub : X + mulDil (a₁ - a₂) X ⊆ 2 • U - 1 • U := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨x, hx, w, hw, rfl⟩
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have h21 : 2 • U - 1 • U = (U + U) - U := by
        simp [succ_nsmul]
      rw [h21]
      have hxU : x ∈ U := hXsubU hx
      have hy1U : a₁ * y ∈ U := ha1subU (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have hy2U : a₂ * y ∈ U := ha2subU (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
      have hmem : (x + a₁ * y) - a₂ * y ∈ (U + U) - U :=
        Finset.sub_mem_sub (Finset.add_mem_add hxU hy1U) hy2U
      have heq : x + (a₁ - a₂) * y = (x + a₁ * y) - a₂ * y := by ring
      rwa [heq]
    have hle : ((X + mulDil (a₁ - a₂) X).card : ℝ) ≤ ((2 • U - 1 • U).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hpr 2 1 rfl)

end RingSmallDoubling

section FubiniEnergy

/-- The ideal `p ^ t₀ • ZMod (p ^ r)` as a finite subset of `ZMod (p ^ r)`. -/
def idealPow (p r t₀ : ℕ) [NeZero (p ^ r)] : Finset (ZMod (p ^ r)) :=
  Finset.univ.image (fun b : ZMod (p ^ r) => ((p ^ t₀ : ℕ) : ZMod (p ^ r)) * b)

/-- Quadruple additive energy `E_a(X) = |{(x₁, x₂, y₁, y₂) ∈ X⁴ : x₁ + a y₁ = x₂ + a y₂}|`,
valid for arbitrary ring multipliers `a` (including zero divisors). -/
def mulAddEnergy {R : Type*} [Ring R] [DecidableEq R] (X : Finset R) (a : R) : ℕ :=
  (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + a * q.2.1 = q.1.2 + a * q.2.2)).card

lemma card_pow_four_le_mul_mulAddEnergy {R : Type*} [CommRing R] [DecidableEq R]
    (X : Finset R) (a : R) :
    X.card ^ 4 ≤ (X + mulDil a X).card * mulAddEnergy X a := by
  let r : R → ℕ := fun z => ((X ×ˢ X).filter (fun xy => xy.1 + a * xy.2 = z)).card
  have hsum_r : ∑ z ∈ X + mulDil a X, r z = X.card ^ 2 := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (X ×ˢ X) (X + mulDil a X)
      (fun xy => xy.1 + a * xy.2)
    have hfilt : (X ×ˢ X).filter (fun xy => xy.1 + a * xy.2 ∈ X + mulDil a X) = X ×ˢ X := by
      rw [Finset.filter_eq_self]
      intro xy hxy
      rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
      exact Finset.add_mem_add hx (Finset.mem_image.mpr ⟨xy.2, hy, rfl⟩)
    rw [hfilt, Finset.card_product, ← sq] at hfib
    exact hfib
  have hsum_sq : ∑ z ∈ X + mulDil a X, (r z) ^ 2 = mulAddEnergy X a := by
    unfold mulAddEnergy
    have hrew :
        (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + a * q.2.1 = q.1.2 + a * q.2.2)).card =
        (((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + a * q.1.2 = q.2.1 + a * q.2.2)).card := by
      refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.1.2, q.2.2))) ?_ ?_ ?_
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hmem, heq⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        rcases Finset.mem_product.mp h1 with ⟨hx1, hx2⟩
        rcases Finset.mem_product.mp h2 with ⟨hy1, hy2⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, hy1⟩,
            Finset.mem_product.mpr ⟨hx2, hy2⟩⟩, heq⟩
      · intro q₁ _ q₂ _ h
        rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
        rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at h ⊢
        tauto
      · intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hmem, heq⟩
        rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
        rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
        rcases Finset.mem_product.mp h2 with ⟨hx2, hy2⟩
        refine ⟨((q.1.1, q.2.1), (q.1.2, q.2.2)), ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩,
            Finset.mem_product.mpr ⟨hy1, hy2⟩⟩, heq⟩
    rw [hrew]
    set S := ((X ×ˢ X) ×ˢ (X ×ˢ X)).filter (fun q => q.1.1 + a * q.1.2 = q.2.1 + a * q.2.2)
    have hfib := Finset.sum_card_fiberwise_eq_card_filter S (X + mulDil a X)
      (fun q => q.1.1 + a * q.1.2)
    have hSfilt : S.filter (fun q => q.1.1 + a * q.1.2 ∈ X + mulDil a X) = S := by
      rw [Finset.filter_eq_self]
      intro q hq
      have hmem := (Finset.mem_filter.mp hq).1
      rcases Finset.mem_product.mp hmem with ⟨h1, _⟩
      rcases Finset.mem_product.mp h1 with ⟨hx1, hy1⟩
      exact Finset.add_mem_add hx1 (Finset.mem_image.mpr ⟨q.1.2, hy1, rfl⟩)
    rw [hSfilt] at hfib
    rw [← hfib]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp [r]
    rw [sq, ← Finset.card_product]
    congr 1
    ext ⟨p1, p2⟩
    simp only [S, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp1, hz1⟩, ⟨hp2, hz2⟩⟩
      exact ⟨⟨⟨hp1, hp2⟩, hz1.trans hz2.symm⟩, hz1⟩
    · rintro ⟨⟨⟨hp1, hp2⟩, heq⟩, hz1⟩
      exact ⟨⟨hp1, hz1⟩, ⟨hp2, heq.symm.trans hz1⟩⟩
  have hcs : (∑ z ∈ X + mulDil a X, r z) ^ 2 ≤
      (X + mulDil a X).card * ∑ z ∈ X + mulDil a X, (r z) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R := ℕ) (X + mulDil a X) (fun _ => 1) r
  rw [hsum_r, hsum_sq] at hcs
  calc
    X.card ^ 4 = (X.card ^ 2) ^ 2 := by ring
    _ ≤ (X + mulDil a X).card * mulAddEnergy X a := hcs

lemma sum_mulAddEnergy_eq_fubini {R : Type*} [CommRing R] [DecidableEq R]
    (I X : Finset R) :
    ∑ a ∈ I, mulAddEnergy X a =
      ∑ x₁ ∈ X, ∑ x₂ ∈ X, ∑ y₁ ∈ X, ∑ y₂ ∈ X,
        (I.filter (fun a => a * (y₁ - y₂) = x₂ - x₁)).card := by
  have heq_iff : ∀ a x₁ x₂ y₁ y₂ : R,
      (x₁ + a * y₁ = x₂ + a * y₂) ↔ (a * (y₁ - y₂) = x₂ - x₁) := by
    intro a x₁ x₂ y₁ y₂
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  have hcard : ∀ a : R, mulAddEnergy X a =
      ∑ x₁ ∈ X, ∑ x₂ ∈ X, ∑ y₁ ∈ X, ∑ y₂ ∈ X,
        if a * (y₁ - y₂) = x₂ - x₁ then 1 else 0 := by
    intro a
    unfold mulAddEnergy
    rw [Finset.card_filter]
    simp_rw [Finset.sum_product, heq_iff]
  simp_rw [hcard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x₂ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₂ _ => ?_
  rw [Finset.card_filter]

/-- Lemma 3.2 Step 3 (Fubini ideal energy lower bound without zero-divisor inversion):
on `ZMod (p ^ r)`, for any nonempty `X` and ideal `I = p^{t₀} R_r` (`t₀ ≤ r`), if every
`a ∈ I` satisfies `|X + a X| ≤ M |X|` (with `0 < M`), then
`(|I| * |X|^3) / M ≤ ∑_{x₁, x₂, y₁, y₂ ∈ X} |{a ∈ I : a * (y₁ - y₂) = x₂ - x₁}|`. -/
theorem fubini_ideal_energy_bound {p r t₀ : ℕ} [hp : Fact p.Prime] (_ht₀ : t₀ ≤ r)
    (X : Finset (ZMod (p ^ r))) (hXne : X.Nonempty) (M : ℝ) (hM : 0 < M)
    (hdoub :
      have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
      ∀ a ∈ idealPow p r t₀, ((X + mulDil a X).card : ℝ) ≤ M * (X.card : ℝ)) :
    have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
    ((idealPow p r t₀).card : ℝ) * (X.card : ℝ) ^ 3 / M ≤
      ∑ x₁ ∈ X, ∑ x₂ ∈ X, ∑ y₁ ∈ X, ∑ y₂ ∈ X,
        (((idealPow p r t₀).filter (fun a => a * (y₁ - y₂) = x₂ - x₁)).card : ℝ) := by
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.out.ne_zero⟩
  set I := idealPow p r t₀
  have hXpos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hpt : ∀ a ∈ I, (X.card : ℝ) ^ 3 / M ≤ (mulAddEnergy X a : ℝ) := by
    intro a ha
    have hcs_real : (X.card : ℝ) ^ 4 ≤
        ((X + mulDil a X).card : ℝ) * (mulAddEnergy X a : ℝ) := by
      exact_mod_cast card_pow_four_le_mul_mulAddEnergy X a
    have hle : ((X + mulDil a X).card : ℝ) * (mulAddEnergy X a : ℝ) ≤
        (M * (X.card : ℝ)) * (mulAddEnergy X a : ℝ) :=
      mul_le_mul_of_nonneg_right (hdoub a ha) (Nat.cast_nonneg _)
    have hstep : (X.card : ℝ) ^ 3 ≤ M * (mulAddEnergy X a : ℝ) := by
      have hmul : (X.card : ℝ) ^ 3 * (X.card : ℝ) ≤
          (M * (mulAddEnergy X a : ℝ)) * (X.card : ℝ) := by
        have h4 : (X.card : ℝ) ^ 4 = (X.card : ℝ) ^ 3 * (X.card : ℝ) := by ring
        linarith [hcs_real, hle, h4]
      exact le_of_mul_le_mul_right hmul hXpos
    exact (div_le_iff₀ hM).mpr (by linarith)
  have hsum_le : (I.card : ℝ) * ((X.card : ℝ) ^ 3 / M) ≤
      ∑ a ∈ I, (mulAddEnergy X a : ℝ) := by
    calc
      (I.card : ℝ) * ((X.card : ℝ) ^ 3 / M)
        = ∑ _a ∈ I, ((X.card : ℝ) ^ 3 / M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ I, (mulAddEnergy X a : ℝ) := Finset.sum_le_sum hpt
  have hfub : (∑ a ∈ I, (mulAddEnergy X a : ℝ)) =
      ∑ x₁ ∈ X, ∑ x₂ ∈ X, ∑ y₁ ∈ X, ∑ y₂ ∈ X,
        ((I.filter (fun a => a * (y₁ - y₂) = x₂ - x₁)).card : ℝ) := by
    exact_mod_cast sum_mulAddEnergy_eq_fubini I X
  dsimp only
  change (I.card : ℝ) * (X.card : ℝ) ^ 3 / M ≤ _
  rw [← hfub]
  simpa [mul_div_assoc] using hsum_le

end FubiniEnergy

end PadicFourier
