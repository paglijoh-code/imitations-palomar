module

public import Imitations.Stable

@[expose] public section

/-!
# A block code

Ten blocks of 210 letters, with letters 1 and 2 written as the bits 0 and 1. A sequence of blocks in which only the
listed pairs are adjacent, and no factor of `3 κ - 1` blocks has the period `κ`, spells a good word. The finite checks
are in `CodeData.lean`.
-/

namespace Imitations.Internal

lemma cov_zero (f s m X q : ℕ) (h : ∀ j ≤ m, X.testBit (q + j) = false) : (cov f s m X).testBit q = false := by
  have key : ∀ s ≤ m, ∀ j ≤ m - s, (X ||| (X >>> s)).testBit (q + j) = false := by
    intro s hs j hj
    rw [Nat.testBit_or, Nat.testBit_shiftRight, h j (by omega), Bool.false_or,
      show s + (q + j) = q + (j + s) by omega]
    exact h _ (by omega)
  induction f generalizing s m X with
  | zero => simpa [cov] using h 0 (by omega)
  | succ f ih =>
    cases X with
    | zero => exact Nat.zero_testBit q
    | succ Y =>
      rw [cov]
      cases hm : Nat.ble m s with
      | true => simpa using key m le_rfl 0 (by omega)
      | false =>
        have hs : s < m := by
          by_contra hc
          rw [(Nat.ble_eq ..).mpr (by omega)] at hm
          exact absurd hm (by decide)
        rw [Bool.cond_false]
        refine ih _ _ _ (key s hs.le) fun s' hs' j hj => ?_
        rw [Nat.testBit_or, Nat.testBit_shiftRight, key s hs.le j (by omega), Bool.false_or,
          show s' + (q + j) = q + (j + s') by omega]
        exact key s hs.le _ (by omega)

lemma apart_spec {m k X Y q : ℕ} (h : apart m k X Y = true) (hq : q < k) :
    ∃ j ≤ m, X.testBit (q + j) ≠ Y.testBit (q + j) := by
  by_contra hc
  push Not at hc
  have h1 := cov_zero 8 1 m (X ^^^ Y) q fun j hj => by rw [Nat.testBit_xor, hc j hj, Bool.xor_self]
  have h2 := congrArg (fun n => n.testBit q) (Nat.eq_of_beq_eq_true h)
  rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, h1, decide_eq_true hq] at h2
  exact absurd h2 (by decide)

/-! ### Coded words -/

/-- The letter for a bit. -/
def lt (b : Bool) : ℕ := bif b then 2 else 1

lemma lt_inj {a b : Bool} (h : lt a = lt b) : a = b := by
  revert h; cases a <;> cases b <;> decide

lemma lt_12 (b : Bool) : lt b = 1 ∨ lt b = 2 := by cases b <;> simp [lt]

/-- The word spelled by the sequence `c` of blocks. -/
def cw (c : ℕ → ℕ) (i : ℕ) : ℕ := lt ((bk (c (i / 210))).testBit (i % 210))

variable {c : ℕ → ℕ} {N : ℕ}

lemma cw_at {t o : ℕ} (ho : o < 210) : cw c (210 * t + o) = lt ((bk (c t)).testBit o) := by
  rw [cw, show (210 * t + o) / 210 = t by omega, show (210 * t + o) % 210 = o by omega]

lemma size_ok {a : ℕ × ℕ} (h : a ∈ pairs) : bk a.1 < 2 ^ 210 ∧ bk a.2 < 2 ^ 210 := by
  have := List.all_eq_true.1 check_size a h
  rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at this
  exact ⟨this.1, this.2⟩

lemma cw_two {t o : ℕ} (h : (c t, c (t + 1)) ∈ pairs) (ho : o < 420) :
    cw c (210 * t + o) = lt ((two (c t, c (t + 1))).testBit o) := by
  rw [two, Nat.testBit_or, Nat.testBit_shiftLeft]
  rcases Nat.lt_or_ge o 210 with h1 | h1
  · rw [cw_at h1, decide_eq_false (by omega), Bool.false_and, Bool.or_false]
  · rw [show 210 * t + o = 210 * (t + 1) + (o - 210) by omega, cw_at (by omega),
      Nat.testBit_lt_two_pow ((size_ok h).1.trans_le (Nat.pow_le_pow_right (by omega) h1)), decide_eq_true h1,
      Bool.true_and, Bool.false_or]

/-- Equal windows of ninety letters stand at equal places in their blocks. -/
theorem cw_sync {c c' : ℕ → ℕ} {i i' : ℕ} (h : (c (i / 210), c (i / 210 + 1)) ∈ pairs)
    (h' : (c' (i' / 210), c' (i' / 210 + 1)) ∈ pairs) (he : ∀ j < 90, cw c (i + j) = cw c' (i' + j)) :
    i % 210 = i' % 210 := by
  have key : ∀ (c c' : ℕ → ℕ) (i i' : ℕ), (c (i / 210), c (i / 210 + 1)) ∈ pairs →
      (c' (i' / 210), c' (i' / 210 + 1)) ∈ pairs → (∀ j < 90, cw c (i + j) = cw c' (i' + j)) →
      ¬ i % 210 < i' % 210 := by
    intro c c' i i' h h' he hlt
    have h0 := List.all_eq_true.1 check_sync _ h
    rw [syncAt] at h0
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 h0 _ h')
      (i' % 210 - i % 210 - 1) (List.mem_range.2 (by omega))
    obtain ⟨j, hj, hne⟩ := apart_spec h1 (q := i % 210) (by omega)
    apply hne
    have e := he j (by omega)
    rw [show i + j = 210 * (i / 210) + (i % 210 + j) by omega, cw_two h (by omega),
      show i' + j = 210 * (i' / 210) + (i' % 210 + j) by omega, cw_two h' (by omega)] at e
    rw [Nat.testBit_shiftRight, lt_inj e]
    congr 1; omega
  have k1 := key c c' i i' h h' he
  have k2 := key c' c i' i h' h fun j hj => (he j hj).symm
  omega

/-- **The code.** Allowed neighbours and no period `κ` on `3 κ - 1` blocks give a good word. -/
theorem cw_good (hadj : ∀ t < N, (c t, c (t + 1)) ∈ pairs)
    (hQ : ∀ k t, 0 < k → t + (3 * k - 1) ≤ N → ∃ u < 2 * k - 1, c (t + u) ≠ c (t + u + k)) :
    Good (cw c) 0 (210 * N) := by
  intro p i hp _ h2 hv
  have hLp := lt_Lp hp
  rcases Nat.lt_or_ge p 48 with hs | hs
  · have h1 := List.all_eq_true.1 (List.all_eq_true.1 check_short _ (hadj (i / 210) (by omega))) (p - 1)
      (List.mem_range.2 (by omega))
    rw [show p - 1 + 1 = p by omega] at h1
    have hL : Lp p ≤ 136 := by unfold Lp; split_ifs <;> omega
    obtain ⟨j, hj, hne⟩ := apart_spec h1 (q := i % 210) (by omega)
    apply hne
    have e := hv j (by omega)
    rw [show i + j = 210 * (i / 210) + (i % 210 + j) by omega, cw_two (hadj _ (by omega)) (by omega),
      show 210 * (i / 210) + (i % 210 + j) + p = 210 * (i / 210) + (i % 210 + j + p) by omega,
      cw_two (hadj _ (by omega)) (by omega)] at e
    rw [Nat.testBit_shiftRight, lt_inj e]
    congr 1; omega
  · rw [Lp_big (by omega)] at h2
    have hv' : ∀ j, j + 5 < 2 * p + 0 → cw c (i + j) = cw c (i + j + p) := fun j hj =>
      hv j (by rw [Lp_big (by omega)]; omega)
    have hmod := cw_sync (c := c) (c' := c) (i := i) (i' := i + p) (hadj _ (by omega)) (hadj _ (by omega))
      fun j hj => by rw [hv' j (by omega)]; congr 1; omega
    obtain ⟨k, hk⟩ : ∃ k, p = 210 * k := ⟨p / 210, by omega⟩
    obtain ⟨T, hT1, hT2⟩ : ∃ T, i ≤ 210 * T ∧ 210 * T ≤ i + 209 := ⟨(i + 209) / 210, by omega, by omega⟩
    obtain ⟨u, hu, hne⟩ := hQ k T (by omega) (by omega)
    have h1 := List.all_eq_true.1 (List.all_eq_true.1 check_prefix _ (hadj (T + u) (by omega))) _
      (hadj (T + u + k) (by omega))
    rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact hne (Nat.eq_of_beq_eq_true h1)
    · rw [Bool.not_eq_true', ← Bool.not_eq_true] at h1
      apply h1
      rw [Nat.beq_eq]
      apply Nat.eq_of_testBit_eq
      intro o
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      rcases Nat.lt_or_ge o 206 with ho | ho
      · have e := hv' (210 * (T + u) + o - i) (by omega)
        rw [show i + (210 * (T + u) + o - i) = 210 * (T + u) + o by omega, cw_at (by omega),
          show 210 * (T + u) + o + p = 210 * (T + u + k) + o by omega, cw_at (by omega)] at e
        rw [lt_inj e]
      · rw [decide_eq_false (by omega), Bool.false_and, Bool.false_and]

end Imitations.Internal
