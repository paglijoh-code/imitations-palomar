module

public import Imitations.Code
public import Imitations.Ternary

@[expose] public section

/-!
# The high factor

Blocks 14 and 15 alternate with blocks 4, 8, 9 that follow a square-free word. The choice between 14 and 15 is free, and
each block 15 lowers the sum by one. This adjusts two residues modulo 420.
-/

namespace Imitations.Internal

open Finset

variable {w : ℕ → ℕ} {x : ℕ → Bool}

lemma psum_add (w : ℕ → ℕ) (a b : ℕ) : psum w (a + b) = psum w a + ∑ j ∈ range b, w (a + j) := by
  unfold psum; exact sum_range_add _ _ _

/-! ### Sums of blocks -/

/-- The sum of a block. -/
def bs (b : ℕ) : ℕ := ∑ j ∈ range 210, lt ((bk b).testBit j)

lemma bs_vals : bs 2 = 315 ∧ bs 13 = 312 ∧ bs 1 = 313 ∧ bs 6 = 313 ∧ bs 11 = 313 ∧ bs 4 = 316 ∧ bs 14 = 317 ∧
    bs 15 = 316 ∧ bs 8 = 316 ∧ bs 9 = 316 := by decide +kernel

lemma psum_block (c : ℕ → ℕ) (t : ℕ) : psum (cw c) (210 * (t + 1)) = psum (cw c) (210 * t) + bs (c t) := by
  rw [show 210 * (t + 1) = 210 * t + 210 by ring, psum_add, bs,
    sum_congr rfl fun j hj => cw_at (c := c) (t := t) (mem_range.1 hj)]

/-! ### The code -/

/-- The three letters 4, 8, 9. -/
def y3 (a : ℕ) : ℕ := if a = 0 then 4 else if a = 1 then 8 else 9

/-- The sequence of blocks. -/
def hc (x : ℕ → Bool) (t : ℕ) : ℕ := if t % 2 = 0 then (bif x (t / 2) then 15 else 14) else y3 (tern (t / 2))

lemma hc_even (i : ℕ) : hc x (2 * i) = bif x i then 15 else 14 := by
  rw [hc, ite_eq_left (by omega), show 2 * i / 2 = i by omega]

lemma hc_odd (i : ℕ) : hc x (2 * i + 1) = y3 (tern i) := by
  rw [hc, ite_eq_right (by omega), show (2 * i + 1) / 2 = i by omega]

lemma y3_mem (a : ℕ) : y3 a = 4 ∨ y3 a = 8 ∨ y3 a = 9 := by unfold y3; split_ifs <;> simp

lemma hx_mem (b : Bool) : (bif b then 15 else 14) = 14 ∨ (bif b then 15 else 14) = 15 := by cases b <;> simp

lemma hc_pair (x : ℕ → Bool) (t : ℕ) : (hc x t, hc x (t + 1)) ∈ pairs := by
  rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
  · rw [hc_even, hc_odd]
    rcases hx_mem (x i) with h | h <;> rcases y3_mem (tern i) with h' | h' | h' <;> rw [h, h'] <;> decide
  · rw [hc_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by ring, hc_even]
    rcases hx_mem (x (i + 1)) with h | h <;> rcases y3_mem (tern i) with h' | h' | h' <;> rw [h, h'] <;> decide

lemma hc_ne (x : ℕ → Bool) (i j : ℕ) : hc x (2 * i) ≠ hc x (2 * j + 1) := by
  rw [hc_even, hc_odd]
  rcases hx_mem (x i) with h | h <;> rcases y3_mem (tern j) with h' | h' | h' <;> rw [h, h'] <;> decide

lemma hc_Q (x : ℕ → Bool) (k t : ℕ) (hk : 0 < k) : ∃ u < 2 * k - 1, hc x (t + u) ≠ hc x (t + u + k) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · obtain ⟨u, hu, hne⟩ := tern_map (f := y3) (by decide) m (t / 2) (by omega)
    refine ⟨2 * (t / 2 + u) + 1 - t, by omega, ?_⟩
    rw [show t + (2 * (t / 2 + u) + 1 - t) = 2 * (t / 2 + u) + 1 by omega,
      show 2 * (t / 2 + u) + 1 + 2 * m = 2 * (t / 2 + u + m) + 1 by ring, hc_odd, hc_odd]
    exact hne
  · refine ⟨0, by omega, ?_⟩
    rcases Nat.even_or_odd' t with ⟨i, rfl | rfl⟩
    · rw [add_zero, show 2 * i + (2 * m + 1) = 2 * (i + m) + 1 by ring]
      exact hc_ne x _ _
    · rw [add_zero, show 2 * i + 1 + (2 * m + 1) = 2 * (i + m + 1) by ring]
      exact (hc_ne x _ _).symm

/-- The high word is good. -/
theorem high_good (x : ℕ → Bool) (M : ℕ) : Good (cw (hc x)) 0 M :=
  (cw_good (c := hc x) (N := M) (fun t _ => hc_pair x t) fun k t hk _ => hc_Q x k t hk).mono le_rfl (by omega)

/-! ### Sums of the high word -/

/-- The number of blocks 15 among the first `q` choices. -/
def cnt (x : ℕ → Bool) (q : ℕ) : ℕ := ∑ i ∈ range q, bif x i then 1 else 0

lemma high_sum (x : ℕ → Bool) (q : ℕ) : psum (cw (hc x)) (420 * q) + cnt x q = 633 * q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have h1 := psum_block (hc x) (2 * q)
    have h2 := psum_block (hc x) (2 * q + 1)
    have h3 : cnt x (q + 1) = cnt x q + bif x q then 1 else 0 := sum_range_succ _ _
    obtain ⟨_, _, _, _, _, b4, b14, b15, b8, b9⟩ := bs_vals
    have hy : bs (hc x (2 * q + 1)) = 316 := by
      rw [hc_odd]
      rcases y3_mem (tern q) with h | h | h
      · rw [h, b4]
      · rw [h, b8]
      · rw [h, b9]
    have hx : bs (hc x (2 * q)) + (bif x q then 1 else 0) = 317 := by
      rw [hc_even]; cases x q
      · rw [Bool.cond_false, Bool.cond_false, b14]
      · rw [Bool.cond_true, Bool.cond_true, b15]
    rw [show 420 * (q + 1) = 210 * (2 * q + 1 + 1) by ring, h2, h1, h3, hy, show 210 * (2 * q) = 420 * q by ring]
    omega

/-- A sum of the high word, compared with the word without blocks 15. -/
lemma high_cmp (x : ℕ → Bool) (T : ℕ) (h : x (T / 420) = false) :
    psum (cw (hc x)) T + cnt x (T / 420) = psum (cw (hc fun _ => false)) T := by
  obtain ⟨q, e, he, rfl⟩ : ∃ q e, e < 420 ∧ T = 420 * q + e := ⟨T / 420, T % 420, by omega, by omega⟩
  rw [show (420 * q + e) / 420 = q by omega] at h ⊢
  rw [psum_add, psum_add]
  have h1 := high_sum x q
  have h2 := high_sum (fun _ => false) q
  have h3 : cnt (fun _ => false) q = 0 := sum_eq_zero fun _ _ => rfl
  have h4 : ∑ j ∈ range e, cw (hc x) (420 * q + j) = ∑ j ∈ range e, cw (hc fun _ => false) (420 * q + j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    rcases Nat.lt_or_ge j 210 with h5 | h5
    · rw [show 420 * q + j = 210 * (2 * q) + j by ring, cw_at h5, cw_at h5, hc_even, hc_even, h]
    · rw [show 420 * q + j = 210 * (2 * q + 1) + (j - 210) by omega, cw_at (by omega), cw_at (by omega), hc_odd,
        hc_odd]
  omega

lemma cnt_le (x : ℕ → Bool) {q C : ℕ} (A : Finset ℕ) (hA : ∀ i, x i = true → i ∈ A) (hC : A.card ≤ C) :
    cnt x q ≤ C := by
  have : cnt x q = ((range q).filter fun i => x i = true).card := by
    rw [card_filter]; refine sum_congr rfl fun i _ => ?_
    cases x i <;> rfl
  rw [this]
  exact (card_le_card fun i hi => hA i (mem_filter.1 hi).2).trans hC

/-- Two groups of blocks 15. -/
def two15 (a r b r' : ℕ) (i : ℕ) : Bool := decide (a ≤ i ∧ i < a + r ∨ b ≤ i ∧ i < b + r')

variable {a r b r' q : ℕ}

lemma cnt_two (hab : a + r ≤ b) :
    cnt (two15 a r b r') q = (min q (a + r) - min q a) + (min q (b + r') - min q b) := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    have h3 : cnt (two15 a r b r') (q + 1) = cnt (two15 a r b r') q + bif two15 a r b r' q then 1 else 0 :=
      sum_range_succ _ _
    rw [h3, ih, two15]
    by_cases h : a ≤ q ∧ q < a + r ∨ b ≤ q ∧ q < b + r'
    · rw [decide_eq_true h, Bool.cond_true]; omega
    · rw [decide_eq_false h, Bool.cond_false]; omega

lemma two15_false {i : ℕ} (hab : a + r ≤ b) (h : i < a ∨ a + r ≤ i ∧ i < b ∨ b + r' ≤ i) : two15 a r b r' i = false :=
  decide_eq_false (by omega)

end Imitations.Internal
