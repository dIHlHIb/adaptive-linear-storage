import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A logarithm-free projected converse. All weights may be rational because
the common empirical marginal of the strategy on a finite request space is.
-/
open Finset
open scoped Classical BigOperators
namespace Converse

variable {A B R I : Type}

-- Normalized AM-GM, proved here to keep the imports small.
lemma product_bound (s : Finset B) (f : B → ℚ) (hn : ∀ i ∈ s, 0 ≤ f i)
    (hs : ∑ i ∈ s, f i ≤ (s.card : ℚ)) : ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : ∀ i ∈ s, f i ≤ 1
    · exact prod_le_one hn h
    push_neg at h
    obtain ⟨b,hb,large⟩ := h
    have small : ∃ a ∈ s, f a < 1 := by
      by_contra! hh
      have hlt := sum_lt_sum hh ⟨b,hb,large⟩
      simp only [sum_const,nsmul_eq_mul,mul_one] at hlt
      exact (not_lt.mpr hs) hlt
    obtain ⟨a,ha,low⟩ := small
    have ab : a ≠ b := by intro e; rw [e] at low; exact (not_lt.mpr large.le) low
    let t := s.erase b
    have hat : a ∈ t := mem_erase.mpr ⟨ab,ha⟩
    let g (i : B) := if i = a then f a + f b - 1 else f i
    have ge : ∀ i ∈ t.erase a, g i = f i :=
      fun i hi => if_neg (mem_erase.mp hi).1
    have ga : g a = f a + f b - 1 := if_pos rfl
    have gn : ∀ i ∈ t, 0 ≤ g i := by
      intro i hi
      by_cases e : i = a
      · rw [e,ga]
        linarith [hn a ha]
      · rw [show g i = f i from if_neg e]
        exact hn i (mem_of_mem_erase hi)
    have tc : (t.card : ℚ) + 1 = s.card := by
      exact_mod_cast card_erase_add_one hb
    have st : ∑ i ∈ t, g i ≤ (t.card : ℚ) := by
      rw [← add_sum_erase _ g hat, ga, sum_congr rfl ge]
      rw [← add_sum_erase _ f hb, ← add_sum_erase _ f hat] at hs
      linarith
    have bound := ih t (erase_ssubset hb) g gn st
    rw [← mul_prod_erase _ g hat, ga, prod_congr rfl ge] at bound
    rw [← mul_prod_erase _ f hb, ← mul_prod_erase _ f hat, ← mul_assoc]
    have up : f b * f a ≤ f a + f b - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr large.le) (sub_nonneg.mpr low.le)]
    exact le_trans (mul_le_mul_of_nonneg_right up (prod_nonneg fun i hi =>
      hn i (mem_of_mem_erase (mem_of_mem_erase hi)))) bound

variable [Fintype B] [Fintype R] [Fintype I] [Fintype A]

-- B indexes projected requests. R indexes the remaining independent
-- request coordinates. Keep the very same p across every r and position.
theorem projected (word : R → B → I → A)
    (separate : ∀ r, Function.Injective (word r))
    (p : A → ℚ) (hn : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) :
    (∏ r, ∏ b, ((Fintype.card B : ℚ) * ∏ i, p (word r b i))) ≤ 1 := by
  have total : (∑ x : I → A, ∏ i, p (x i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : I => A) (fun _ a => p a)]
    simp [hp]
  let wt (x : I → A) := ∏ i, p (x i)
  have nonneg : ∀ x, 0 ≤ wt x := fun x => prod_nonneg (fun _ _ => hn _)
  have h0 (r : R) (b : B) : 0 ≤ (Fintype.card B : ℚ) * wt (word r b) :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg _)
  apply prod_le_one
  · exact fun r _ => prod_nonneg (fun b _ => h0 r b)
  intro r _
  apply product_bound _ _ (fun b _ => h0 r b)
  have part : (∑ b, wt (word r b)) ≤ 1 := by
    rw [← total, ← sum_image (f := wt) (separate r).injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x)
  rw [← mul_sum,card_univ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left part
    (Nat.cast_nonneg (α := ℚ) (Fintype.card B))

-- Any deterministic decoding identity yields the separation premise.
omit [Fintype B] [Fintype R] [Fintype I] [Fintype A] in
theorem separates (word : R → B → I → A) (read : (I → A) → B)
    (ok : ∀ r b, read (word r b) = b) :
    ∀ r, Function.Injective (word r) :=
  fun r => Function.LeftInverse.injective (ok r)

-- Every choice of child is allowed after each answer at a fixed history.
-- Histories and their remaining counts may be different at each child.
omit [Fintype B] in
theorem reserve {H C : Type} [Fintype H] [Nonempty H]
    (H' : C → Type) [∀ c, Fintype (H' c)] [∀ c, Nonempty (H' c)]
    (before : H → ℕ) (after : (c : C) → H' c → ℕ)
    (left : H → B → ℕ)
    (extend : ∀ h b c, ∃ u, after c u = left h b) :
    ∃ h, (∀ t, before h ≤ before t) ∧
      ∀ b c, (univ.inf' univ_nonempty (after c)) ≤ left h b := by
  obtain ⟨h,_,hm⟩ := exists_min_image univ before univ_nonempty
  refine ⟨h,fun t => hm t (mem_univ t), ?_⟩
  intro b c
  obtain ⟨u,hu⟩ := extend h b c
  rw [← hu]
  exact inf'_le _ (mem_univ u)

end Converse

#print axioms Converse.projected
#print axioms Converse.separates
#print axioms Converse.reserve
