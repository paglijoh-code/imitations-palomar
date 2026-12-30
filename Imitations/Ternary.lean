module

public import Mathlib.Tactic

@[expose] public section

/-!
# A square-free word on three letters

The Thue–Morse word has no overlap, and its differences form a word on three letters without squares (Thue).
-/

namespace Imitations.Internal

/-- The Thue–Morse word. -/
def tm (n : ℕ) : Bool := if h : n = 0 then false else Bool.xor (n % 2 == 1) (tm (n / 2))
decreasing_by omega

lemma tm_even (n : ℕ) : tm (2 * n) = tm n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h]
  · rw [tm, dite_eq_right (by omega), show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega]
    exact Bool.false_xor _

lemma tm_odd (n : ℕ) : tm (2 * n + 1) = !tm n := by
  rw [tm, dite_eq_right (by omega), show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega]
  exact Bool.true_xor _

/-- There are no three equal letters in a row. -/
lemma tm_three (i : ℕ) (h1 : tm i = tm (i + 1)) (h2 : tm (i + 1) = tm (i + 2)) : False := by
  rcases Nat.even_or_odd' i with ⟨x, rfl | rfl⟩
  · rw [tm_even, tm_odd] at h1
    revert h1; cases tm x <;> decide
  · rw [show 2 * x + 1 + 1 = 2 * (x + 1) by omega, show 2 * x + 1 + 2 = 2 * (x + 1) + 1 by omega, tm_even, tm_odd] at h2
    revert h2; cases tm (x + 1) <;> decide

/-- **No overlaps.** -/
theorem tm_overlap (p : ℕ) : ∀ i, 0 < p → ∃ j ≤ p, tm (i + j) ≠ tm (i + j + p) := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
  intro i hp
  by_contra hc
  push Not at hc
  have hc' : ∀ a, i ≤ a → a ≤ i + p → tm a = tm (a + p) := fun a h1 h2 => by
    have := hc (a - i) (by omega)
    rwa [show i + (a - i) = a by omega] at this
  rcases Nat.even_or_odd' p with ⟨q, hq | hq⟩
  · rcases Nat.even_or_odd' i with ⟨x, hx | hx⟩
    · obtain ⟨j, hj, hne⟩ := ih q (by omega) x (by omega)
      apply hne
      have := hc' (2 * (x + j)) (by omega) (by omega)
      rwa [show 2 * (x + j) + p = 2 * (x + j + q) by omega, tm_even, tm_even] at this
    · obtain ⟨j, hj, hne⟩ := ih q (by omega) x (by omega)
      apply hne
      have := hc' (2 * (x + j) + 1) (by omega) (by omega)
      rw [show 2 * (x + j) + 1 + p = 2 * (x + j + q) + 1 by omega, tm_odd, tm_odd] at this
      exact Bool.not_inj this
  · rcases Nat.eq_zero_or_pos q with h0 | h0
    · refine tm_three i (hc' i le_rfl (by omega) |>.trans (by rw [show i + p = i + 1 by omega])) ?_
      exact (hc' (i + 1) (by omega) (by omega)).trans (by rw [show i + 1 + p = i + 2 by omega])
    · -- a letter pair at an even place, seen at an odd place
      have key : ∀ a b, tm (2 * a) = tm (2 * b + 1) → tm (2 * a + 1) = tm (2 * (b + 1)) → tm b = tm (b + 1) := by
        intro a b h1 h2
        rw [tm_even, tm_odd] at h1
        rw [tm_odd, tm_even] at h2
        rw [← h2, h1, Bool.not_not]
      rcases Nat.even_or_odd' i with ⟨x, hx | hx⟩
      · refine tm_three (x + q) (key x _ ?_ ?_) (key (x + 1) (x + q + 1) ?_ ?_)
        · rw [hc' _ (by omega) (by omega)]; congr 1; omega
        · rw [hc' _ (by omega) (by omega)]; congr 1; omega
        · rw [hc' _ (by omega) (by omega)]; congr 1; omega
        · rw [hc' _ (by omega) (by omega)]; congr 1; omega
      · refine tm_three x (key (x + q + 1) _ ?_ ?_) (key (x + q + 2) (x + 1) ?_ ?_)
        · rw [hc' (2 * x + 1) (by omega) (by omega)]; congr 1; omega
        · rw [hc' (2 * (x + 1)) (by omega) (by omega)]; congr 1; omega
        · rw [hc' (2 * (x + 1) + 1) (by omega) (by omega)]; congr 1; omega
        · rw [hc' (2 * (x + 1 + 1)) (by omega) (by omega)]; congr 1; omega

/-- A difference of two bits, as a letter 0, 1 or 2. -/
def df : Bool → Bool → ℕ
  | false, true => 0
  | true, false => 1
  | _, _ => 2

/-- The ternary word of the differences. -/
def tern (i : ℕ) : ℕ := df (tm i) (tm (i + 1))

lemma tern_lt (i : ℕ) : tern i < 3 := by
  unfold tern; cases tm i <;> cases tm (i + 1) <;> decide

/-- **No squares.** -/
theorem tern_sq (k i : ℕ) (hk : 0 < k) : ∃ u < k, tern (i + u) ≠ tern (i + u + k) := by
  by_contra hc
  push Not at hc
  have h1 : ∀ a b c d : Bool, df a b = df c d → ((a = c ↔ b = d) ∧ (df a b ≠ 2 → a = c)) := by decide
  have hs : ∀ u < k, (tm (i + u) = tm (i + u + k) ↔ tm (i + (u + 1)) = tm (i + (u + 1) + k)) := fun u hu => by
    have := (h1 _ _ _ _ (hc u hu)).1
    rwa [show i + u + k + 1 = i + (u + 1) + k by omega, show i + u + 1 = i + (u + 1) by omega] at this
  have hall : ∀ u ≤ k, (tm (i + 0) = tm (i + 0 + k) ↔ tm (i + u) = tm (i + u + k)) := by
    intro u hu
    induction u with
    | zero => exact Iff.rfl
    | succ u ih => exact (ih (by omega)).trans (hs u (by omega))
  by_cases h2 : ∃ u < k, tern (i + u) ≠ 2
  · obtain ⟨u, hu, hne⟩ := h2
    obtain ⟨j, hj, hj'⟩ := tm_overlap k i hk
    exact hj' ((hall j hj).1 ((hall u hu.le).2 ((h1 _ _ _ _ (hc u hu)).2 hne)))
  · push Not at h2
    have h3 : ∀ a b : Bool, df a b = 2 → a = b := by decide
    have e1 := h3 _ _ (h2 0 hk)
    have e2 : tern (i + 1) = 2 := by
      rcases Nat.lt_or_ge 1 k with h | h
      · exact h2 1 h
      · have := hc 0 hk
        rw [h2 0 hk, show i + 0 + k = i + 1 by omega] at this
        exact this.symm
    exact tm_three i e1 (h3 _ _ e2)

/-- A square-free word on any three different letters. -/
lemma tern_map {f : ℕ → ℕ} (hf : ∀ a < 3, ∀ b < 3, f a = f b → a = b) (k i : ℕ) (hk : 0 < k) :
    ∃ u < k, f (tern (i + u)) ≠ f (tern (i + u + k)) := by
  obtain ⟨u, hu, hne⟩ := tern_sq k i hk
  exact ⟨u, hu, fun h => hne (hf _ (tern_lt _) _ (tern_lt _) h)⟩

end Imitations.Internal
