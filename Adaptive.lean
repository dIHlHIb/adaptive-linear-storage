import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite adaptive lifting over arbitrary finite history and word types.
One parameter (a family of correction pools) works for all histories except
the certified failure fraction. No independence is assumed between histories.
-/
open Finset
open scoped BigOperators Classical
noncomputable section
namespace Adaptive

variable {Y H W S T : Type}
def bit (p : Prop) : ℚ := if p then 1 else 0
lemma bit_nn (p : Prop) : 0 ≤ bit p := by
  unfold bit
  split <;> simp

variable [Fintype Y] [Fintype H] [Fintype W]

def holes (P : Y → Prop) : ℚ := 𝔼 y, bit (¬ P y)

lemma holes_nn (P : Y → Prop) : 0 ≤ holes P :=
  expect_nonneg fun _ _ => bit_nn _

lemma fail_le (P : Y → Prop) (c : ℚ) (hc : (Fintype.card Y : ℚ) ≤ c) :
    bit (¬ ∀ y, P y) ≤ min 1 (c * holes P) := by
  have hm := mul_le_mul_of_nonneg_right hc (holes_nn P)
  unfold holes at hm
  rw [Fintype.card_mul_expect] at hm
  by_cases h : ∀ y, P y
  · rw [show bit (¬ ∀ y, P y) = 0 from if_neg (not_not_intro h)]
    exact le_min zero_le_one ((sum_nonneg (f := fun z => bit (¬ P z))
      fun _ _ => bit_nn _).trans hm)
  · obtain ⟨y, hy⟩ := not_forall.mp h
    have hw := (single_le_sum (s := univ) (f := fun z => bit (¬ P z))
      (fun _ _ => bit_nn _) (mem_univ y)).trans hm
    rw [show bit (¬ P y) = 1 from if_pos hy] at hw
    rw [show bit (¬ ∀ y, P y) = 1 from if_pos h]
    exact le_min le_rfl hw

variable [AddCommGroup Y]

-- Shift s is stored as the translation -s.
def step (P : Y → Prop) (s : Y) (y : Y) : Prop := P y ∨ P (y+s)

lemma squaring (P : Y → Prop) :
    (𝔼 s, holes (step P s)) = holes P * holes P := by
  unfold holes
  rw [expect_comm, Fintype.expect_mul_expect]
  refine expect_congr rfl fun y _ => ?_
  refine Fintype.expect_equiv (Equiv.addLeft y) _ _ fun s => ?_
  change bit (¬ (P y ∨ P (y+s))) = bit (¬P y) * bit (¬P (y+s))
  by_cases a : P y <;> by_cases b : P (y+s) <;> simp [bit,a,b]

def pot (c : ℚ) (P : Y → Prop) := min 1 (c * holes P)

theorem oneShift (c : ℚ) (hc : 0 ≤ c) (P : Y → Prop) :
    (𝔼 s, pot (c*c) (step P s)) ≤ pot c P := by
  apply le_min
  · exact expect_le univ_nonempty (fun _ _ => min_le_left _ _)
  · by_cases h : c * holes P ≤ 1
    · calc
        _ ≤ 𝔼 s, c*c * holes (step P s) :=
          expect_le_expect fun _ _ => min_le_right _ _
        _ = (c * holes P) * (c * holes P) := by
          rw [← mul_expect, squaring]
          ring
        _ ≤ _ := by simpa only [mul_one] using
                   mul_le_mul_of_nonneg_left h (mul_nonneg hc (holes_nn P))
    · exact (expect_le univ_nonempty (fun _ _ => min_le_left _ _)).trans (le_of_not_ge h)

def pool (P : Y → Prop) : List Y → Y → Prop
  | [] => P
  | s :: ss => pool (step P s) ss

omit [Fintype Y] in
theorem pool_iff (P : Y → Prop) (ss : List Y) (y : Y) :
    pool P ss y ↔ ∃ t : List Y, t.Sublist ss ∧ P (y + t.sum) := by
  induction ss generalizing P with
  | nil => simp [pool]
  | cons s ss ih =>
    rw [pool, ih]
    constructor
    · rintro ⟨t, ht, ha | hb⟩
      · exact ⟨t, ht.cons s, ha⟩
      · exact ⟨s :: t, ht.cons₂ s, by simpa [add_assoc,add_comm,add_left_comm] using hb⟩
    · rintro ⟨t, ht, h⟩
      cases ht with
      | cons _ ht => exact ⟨_, ht, Or.inl h⟩
      | cons₂ _ ht =>
        refine ⟨_, ht, Or.inr ?_⟩
        simpa [add_assoc,add_comm,add_left_comm] using h

theorem common (j : ℕ) (c : ℚ) (hc : 0 ≤ c)
    (hsize : (Fintype.card Y : ℚ) ≤ c ^ (2^j)) (P : H → Y → Prop) :
    ∃ ss : List Y, ss.length = j ∧
      (𝔼 h, bit (¬ ∀ y, pool (P h) ss y)) ≤ 𝔼 h, pot c (P h) := by
  induction j generalizing c P with
  | zero =>
    simp only [pow_zero, pow_one] at hsize
    exact ⟨[], rfl, expect_le_expect fun h _ => fail_le (P h) c hsize⟩
  | succ j ih =>
    let f (s : Y) := 𝔼 h, pot (c*c) (step (P h) s)
    obtain ⟨s, _, hs⟩ := exists_min_image univ f univ_nonempty
    have hmin : f s ≤ 𝔼 h, pot c (P h) := by
      calc
        _ ≤ 𝔼 t, f t := le_expect univ_nonempty hs
        _ = 𝔼 h, 𝔼 t, pot (c*c) (step (P h) t) := expect_comm _ _ _
        _ ≤ _ := expect_le_expect fun h _ => oneShift c hc (P h)
    have hsize' : (Fintype.card Y : ℚ) ≤ (c*c) ^ (2^j) := by
      rw [← sq, ← pow_mul, Nat.mul_comm 2, ← pow_succ]
      exact hsize
    obtain ⟨ss, hj, hss⟩ := ih (c*c) (mul_nonneg hc hc) hsize' (fun h => step (P h) s)
    exact ⟨s :: ss, by simp [hj], hss.trans hmin⟩

-- The full-word output density relative to uniform and its squared error.
def dens (g : W → Y) (y : Y) : ℚ :=
  (Fintype.card Y : ℚ) * 𝔼 w, bit (g w = y)

def score (g : W → Y) : ℚ := 𝔼 y, (dens g y - 1)^2

def kept (g : W → Y) (ok : W → Prop) (y : Y) : Prop :=
  ∃ w, g w = y ∧ ok w

def lost (g : W → Y) (ok : W → Prop) (y : Y) : ℚ :=
  (Fintype.card Y : ℚ) * 𝔼 w, bit (g w = y ∧ ¬ ok w)

omit [AddCommGroup Y] in
lemma lostMean (g : W → Y) (ok : W → Prop) :
    (𝔼 y, lost g ok y) = 𝔼 w, bit (¬ ok w) := by
  unfold lost
  rw [← mul_expect, expect_comm, mul_expect]
  apply expect_congr rfl
  intro w _
  rw [Fintype.card_mul_expect]
  by_cases h : ok w <;> simp [bit,h]

omit [AddCommGroup Y] in
lemma discard (g : W → Y) (ok : W → Prop) :
    holes (kept g ok) ≤ score g + 2 * 𝔼 w, bit (¬ ok w) := by
  rw [← lostMean g ok, mul_expect]
  unfold score holes
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro y _
  by_cases a : kept g ok y
  · have hh : 0 ≤ lost g ok y :=
      mul_nonneg (Nat.cast_nonneg _) (expect_nonneg fun _ _ => bit_nn _)
    simp only [bit, a, not_true_eq_false, if_false]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by decide) hh)
  · have he : lost g ok y = dens g y := by
      unfold lost dens
      congr 1
      apply expect_congr rfl
      intro w _
      by_cases b : g w = y
      · have c : ¬ ok w := fun h => a ⟨w,b,h⟩
        simp [b,c]
      · simp [b]
    rw [he]
    simp only [bit, a, not_false_eq_true, if_true]
    nlinarith [sq_nonneg (dens g y)]

-- The parameter S holds every correction pool in a subtree. It is fixed
-- outside the average over histories and outside every request quantifier.
def bound (win : S → H → Prop) (r : ℚ) : Prop :=
  ∃ s, (𝔼 h, bit (¬ win s h)) ≤ r

theorem terminal : bound (fun (_ : Unit) (_ : H) => True) 0 :=
  ⟨(), by simp [bit]⟩

theorem fork {A : S → H → Prop} {B : T → H → Prop} {a b : ℚ}
    (ha : bound A a) (hb : bound B b) :
    bound (fun (p : S × T) h => A p.1 h ∧ B p.2 h) (a+b) := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  refine ⟨(s,t), le_trans ?_ (add_le_add hs ht)⟩
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro h _
  by_cases aa : A s h <;> by_cases bb : B t h <;> simp [bit,aa,bb]

def play (g : H → W → Y) (children : S → H × W → Prop) (j : ℕ)
    (p : List Y × S) (h : H) : Prop :=
  p.1.length = j ∧ ∀ y, pool (kept (g h) (fun w => children p.2 (h,w))) p.1 y

theorem lift (g : H → W → Y) {children : S → H × W → Prop} {r : ℚ}
    (child : bound children r) (j : ℕ) (size : (Fintype.card Y : ℚ) ≤ 2^(2^j)) :
    bound (play g children j) (2 * (𝔼 h, score (g h)) + 4*r) := by
  obtain ⟨s, hs⟩ := child
  let good := fun h w => children s (h,w)
  let P := fun h => kept (g h) (good h)
  obtain ⟨ss,len,hh⟩ := common j 2 (by decide) size P
  have hprod : (𝔼 h, 𝔼 w, bit (¬ good h w)) ≤ r := by
    rw [← expect_product', univ_product_univ]
    exact hs
  refine ⟨(ss,s), ?_⟩
  simp only [play,len,true_and]
  refine hh.trans ?_
  calc
    _ ≤ 𝔼 h, 2 * (score (g h) + 2 * 𝔼 w, bit (¬ good h w)) := by
      apply expect_le_expect
      intro h _
      exact (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (discard (g h) (good h)) (by decide))
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib, ← mul_expect]
      linarith

theorem initial {A : S → Unit → Prop} {r : ℚ}
    (ha : bound A r) (hr : r < 1) : ∃ s, A s () := by
  obtain ⟨s, hs⟩ := ha
  refine ⟨s, ?_⟩
  by_contra h
  have a : (𝔼 u, bit (¬ A s u)) = 1 := by
    calc
      _ = 𝔼 _u : Unit, (1 : ℚ) := expect_congr rfl (by rintro ⟨⟩ _; simp [bit,h])
      _ = 1 := Fintype.expect_const _
  exact (not_le.mpr hr) (a ▸ hs)

end Adaptive

#print axioms Adaptive.lift
#print axioms Adaptive.fork
#print axioms Adaptive.terminal
#print axioms Adaptive.initial
#print axioms Adaptive.pool_iff
