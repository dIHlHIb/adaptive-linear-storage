import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The finite second moment underlying the core test. The field rank calculation
and the transitivity of the type orbit supply the two explicit premises.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Collision
variable {W G Y I : Type} [Fintype W] [Fintype G] [Fintype Y] [Fintype I]
def bit (p : Prop) : ℚ := if p then 1 else 0
def K (a y : Y) : ℚ := (Fintype.card Y : ℚ) * bit (a = y) - 1
def Q (f : W → Y) : ℚ :=
  𝔼 y, ((Fintype.card Y : ℚ) * (𝔼 w, bit (f w = y)) - 1)^2

lemma kernel (a b : Y) : (𝔼 y, K a y * K b y) = K a b := by
  letI : Nonempty Y := ⟨a⟩
  have hz : (𝔼 y, K a y) = 0 := by
    unfold K
    rw [expect_sub_distrib, ← mul_expect, Fintype.card_mul_expect, Fintype.expect_const]
    simp [bit]
  have h : ∀ y, K a y * K b y =
      (Fintype.card Y : ℚ) * (if b = y then K a y else 0) - K a y := by
    intro y
    by_cases e : b = y <;> simp [K,bit,e]
    ring
  simp_rw [h]
  rw [expect_sub_distrib, ← mul_expect, Fintype.card_mul_expect, hz]
  simp

variable [Nonempty W]

lemma identity (f : W → Y) :
    Q f = 𝔼 w, 𝔼 z, K (f w) (f z) := by
  have hh (y : Y) :
      (Fintype.card Y : ℚ) * (𝔼 w, bit (f w = y)) - 1 = 𝔼 w, K (f w) y := by
    unfold K
    rw [expect_sub_distrib, ← mul_expect, Fintype.expect_const]
  unfold Q
  simp_rw [hh, sq, Fintype.expect_mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun w _ => ?_
  rw [expect_comm]
  exact expect_congr rfl fun z _ => kernel _ _

-- same i w z means that words w and z agree on projection i.
-- In the application i runs over nonzero subspaces, with weight q^(k dim i).
theorem projectedMean (out : G → W → Y) (same : I → W → W → Prop)
    (weight prob : I → ℚ)
    (pair : ∀ w z, (𝔼 g, K (out g w) (out g z)) ≤
                       ∑ i, weight i * bit (same i w z))
    (uniform : ∀ i w, (𝔼 z, bit (same i w z)) = prob i) :
    (𝔼 g, Q (out g)) ≤ ∑ i, weight i * prob i := by
  simp_rw [identity]
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro w _
  rw [expect_comm]
  refine le_trans (expect_le_expect (s := univ) fun z _ => pair w z) ?_
  rw [expect_sum_comm]
  apply sum_le_sum
  intro i _
  rw [← mul_expect,uniform]

-- Aggregate over arbitrary nodes and dependent histories via a common seed.
theorem sharedCore [Nonempty G] {V : Type} [Fintype V]
    (score : V → G → ℚ) (budget : V → ℚ)
    (enough : ∀ v, (𝔼 g, score v g) ≤ budget v) (small : ∑ v, budget v < 1) :
    ∃ g, (∑ v, score v g) < 1 := by
  have h : (𝔼 g, ∑ v, score v g) < 1 := by
    rw [expect_sum_comm]
    exact lt_of_le_of_lt (sum_le_sum fun i _ => enough i) small
  obtain ⟨g,_,hg⟩ := exists_lt_of_expect_lt univ_nonempty h
  exact ⟨g,hg⟩
end Collision

#print axioms Collision.projectedMean
#print axioms Collision.sharedCore
