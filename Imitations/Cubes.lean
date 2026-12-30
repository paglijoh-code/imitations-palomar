module

public import Imitations.Stable

@[expose] public section

/-!
# Joins of good words

A word is joined from good pieces at sparse cuts, and at each of these cuts it reads 0011|01011 or 1100|10100, where 0
is the letter 1 and 1 the letter 2. Such a word has no cube, and it has an isolated 2 in every ten consecutive places.
-/

namespace Imitations.Internal

variable {w : ℕ → ℕ} {J : Set ℕ}

/-- The two forms of the nine letters around a join. -/
def pats : List (List ℕ) := [[1, 1, 2, 2, 1, 2, 1, 2, 2], [2, 2, 1, 1, 2, 1, 2, 1, 1]]

/-- The word `w` is good between consecutive members of `J`. -/
structure Joins (w : ℕ → ℕ) (J : Set ℕ) : Prop where
  h12 : ∀ i, w i = 1 ∨ w i = 2
  four : ∀ j ∈ J, 4 ≤ j
  pat : ∀ j ∈ J, win w (j - 4) 9 ∈ pats
  sparse : ∀ j ∈ J, ∀ j' ∈ J, j < j' → 4 * j < j'
  good : ∀ a b, (∀ j ∈ J, a < j → b ≤ j) → Good w a b

lemma Joins.letters (H : Joins w J) {j : ℕ} (hj : j ∈ J) : ∃ l ∈ pats, ∀ i < 9, w (j - 4 + i) = l.getD i 0 :=
  ⟨_, H.pat j hj, fun _ hi => (getD_win hi).symm⟩

/-- Five alternating letters occur only at a join. -/
lemma Joins.alt (H : Joins w J) {a : ℕ} (h : Viol w 2 a) : a + 1 ∈ J := by
  by_contra hc
  obtain ⟨j, hj, h1, h2⟩ : ∃ j ∈ J, a < j ∧ j < a + 5 := by
    by_contra h0
    push Not at h0
    exact H.good a (a + 5) h0 2 a (by omega) le_rfl le_rfl h
  obtain ⟨l, hl, e⟩ := H.letters hj
  have h4 := H.four j hj
  have hne : j ≠ a + 1 := fun h => hc (h ▸ hj)
  have key : ∀ l ∈ pats, ∀ d < 5, 2 ≤ d → ∃ i < 3, l.getD (4 - d + i) 0 ≠ l.getD (4 - d + i + 2) 0 := by decide
  obtain ⟨i, hi, hne'⟩ := key l hl (j - a) (by omega) (by omega)
  apply hne'
  rw [← e _ (by omega), ← e _ (by omega)]
  have := h i (by show i + 2 < 5; omega)
  rw [show j - 4 + (4 - (j - a) + i) = a + i by omega, this]
  congr 1; omega

lemma Joins.alt' (H : Joins w J) {j : ℕ} (hj : j ∈ J) : Viol w 2 (j - 1) := by
  obtain ⟨l, hl, e⟩ := H.letters hj
  have h4 := H.four j hj
  intro i hi
  have hi' : i + 2 < 5 := hi
  have key : ∀ l ∈ pats, ∀ i < 3, l.getD (3 + i) 0 = l.getD (3 + i + 2) 0 := by decide
  have := key l hl i (by omega)
  rw [← e _ (by omega), ← e _ (by omega)] at this
  rw [show j - 1 + i = j - 4 + (3 + i) by omega, this]
  congr 1

/-- **No cubes.** -/
theorem Joins.cube_free (H : Joins w J) (i p : ℕ) (hp : 0 < p) : ∃ j < 2 * p, w (i + j) ≠ w (i + j + p) := by
  by_contra hc
  push Not at hc
  have hc' : ∀ a, i ≤ a → a < i + 2 * p → w a = w (a + p) := fun a h1 h2 => by
    have := hc (a - i) (by omega)
    rwa [show i + (a - i) = a by omega] at this
  have hL : Lp p ≤ 3 * p := by unfold Lp; split_ifs <;> omega
  -- some join lies inside
  obtain ⟨j, hj, h1, h2⟩ : ∃ j ∈ J, i < j ∧ j < i + Lp p := by
    by_contra h0
    push Not at h0
    exact H.good i (i + Lp p) h0 p i hp le_rfl le_rfl fun j hj => hc j (by omega)
  obtain ⟨l, hl, e⟩ := H.letters hj
  have h4 := H.four j hj
  rcases Nat.lt_or_ge p 4 with hp4 | hp4
  · -- short periods are seen in the nine letters
    have key : ∀ l ∈ pats, ∀ p < 4, 0 < p → ∀ d < 3 * p, 0 < d → ∃ i < 2 * p, 4 ≤ i + 4 + 4 - d ∧ d ≤ i + 4 ∧
        i + 4 - d + p < 9 ∧ l.getD (i + 4 - d) 0 ≠ l.getD (i + 4 - d + p) 0 := by decide
    obtain ⟨u, hu, _, hu2, hu3, hne⟩ := key l hl p hp4 hp (j - i) (by omega) (by omega)
    apply hne
    rw [← e _ (by omega), ← e _ (by omega)]
    have := hc u hu
    rw [show j - 4 + (u + 4 - (j - i)) = i + u by omega, this]
    congr 1; omega
  · -- the alternating letters return, so there are joins `p` and `2 p` apart
    rw [Lp_big hp4] at h2
    have shift : ∀ a b, i ≤ a → a + 5 ≤ i + 3 * p → i ≤ b → b + 5 ≤ i + 3 * p → (b = a + p ∨ a = b + p) →
        a + 1 ∈ J → b + 1 ∈ J := by
      intro a b ha1 ha2 hb1 hb2 hab ha
      apply H.alt
      have h := H.alt' ha
      rw [Nat.add_sub_cancel] at h
      intro u hu
      have hu' : u + 2 < 5 := hu
      have h3 := h u hu
      rcases hab with hab | hab
      · rw [show b + u = a + u + p by omega, ← hc' _ (by omega) (by omega), h3,
          hc' _ (by omega) (by omega)]
        congr 1; omega
      · rw [hc' (b + u) (by omega) (by omega), show b + u + p = a + u by omega, h3,
          hc' (b + u + 2) (by omega) (by omega)]
        congr 1; omega
    have hj1 : j - 1 + 1 ∈ J := by rwa [show j - 1 + 1 = j by omega]
    rcases Nat.lt_or_ge (j - 1) (i + p) with h5 | h5
    · have h6 := shift (j - 1) (j - 1 + p) (by omega) (by omega) (by omega) (by omega) (.inl rfl) hj1
      have h7 := H.sparse j hj _ h6 (by omega)
      have h8 := shift (j - 1 + p) (j - 1 + p + p) (by omega) (by omega) (by omega) (by omega) (.inl rfl) h6
      have h9 := H.sparse _ h6 _ h8 (by omega)
      omega
    · obtain ⟨a, ha⟩ : ∃ a, j - 1 = a + p := ⟨j - 1 - p, by omega⟩
      have h6 := shift (j - 1) a (by omega) (by omega) (by omega) (by omega) (.inr ha) hj1
      have h7 := H.sparse _ h6 j hj (by omega)
      have h10 := H.four _ h6
      rcases Nat.lt_or_ge a (i + p) with h8 | h8
      · have h9 := shift (j - 1) (j - 1 + p) (by omega) (by omega) (by omega) (by omega) (.inl rfl) hj1
        have := H.sparse j hj _ h9 (by omega)
        omega
      · omega

/-! ### Isolated letters 2 -/

/-- The word `l` has the factor 1, 2, 1. -/
def iso : List ℕ → Bool
  | a :: b :: c :: l => (Nat.beq a 1 && Nat.beq b 2 && Nat.beq c 1) || iso (b :: c :: l)
  | _ => false

lemma iso_win {i n : ℕ} (h : iso (win w i n) = true) :
    ∃ j, i < j ∧ j + 1 < i + n ∧ w (j - 1) = 1 ∧ w j = 2 ∧ w (j + 1) = 1 := by
  induction n generalizing i with
  | zero => exact absurd h (by simp [win, iso])
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> exact absurd h (by simp [win, iso])
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [win, win, win, iso, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq,
        Nat.beq_eq] at h
      rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
      · exact ⟨i + 1, by omega, by omega, h1, h2, h3⟩
      · obtain ⟨j, h1, h2, h3⟩ := ih h
        exact ⟨j, by omega, by omega, h3⟩

lemma iso_good : ((gw 12).all iso) = true := by decide +kernel

lemma iso_append (l l' : List ℕ) (h : iso l' = true) : iso (l ++ l') = true := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [List.cons_append]
    match hm : l ++ l', ih with
    | [], ih => exact absurd ih (by decide)
    | [_], ih => exact absurd ih (by simp [iso])
    | b :: c :: m, ih => rw [iso, ih, Bool.or_true]

/-- Isolated letters just before a join: `l` ends at the join, and `m` letters follow. -/
lemma iso_pat : (pats.all fun P => (List.range 11).all fun a => (gw (a + 1)).all fun l =>
    !(agree (min 4 (a + 1)) (l.drop (a + 1 - min 4 (a + 1))) (P.drop (4 - min 4 (a + 1)))) ||
      iso (l ++ (P.drop 4).take (11 - a))) = true := by decide +kernel

/-- **An isolated 2 in every ten places.** -/
theorem Joins.isolated (H : Joins w J) (h0 : iso (win w 0 11) = true) (i : ℕ) : ∃ j, i ≤ j ∧ j < i + 10 ∧ 0 < j ∧ w (j - 1) = 1 ∧ w j = 2 ∧
    w (j + 1) = 1 := by
  -- the window of twelve letters around the ten places
  have key : ∀ a, iso (win w a 12) = true := by
    intro a
    by_cases h0' : ∃ j ∈ J, a < j ∧ j < a + 12
    · obtain ⟨j, hj, h1, h2, hmin⟩ : ∃ j ∈ J, a < j ∧ j < a + 12 ∧ ∀ j' ∈ J, a < j' → j ≤ j' := by
        classical
        have hex : ∃ j, j ∈ J ∧ a < j := by obtain ⟨j, hj, h1, _⟩ := h0'; exact ⟨j, hj, h1⟩
        obtain ⟨j, hj, h1, h2⟩ := h0'
        refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
          (Nat.find_min' hex ⟨hj, h1⟩).trans_lt h2, fun j' h3 h4 => Nat.find_min' hex ⟨h3, h4⟩⟩
      have hG := H.good a j hmin
      obtain ⟨m, hm⟩ : ∃ m, j = a + (m + 1) := ⟨j - a - 1, by omega⟩
      obtain ⟨l, hl, e⟩ := H.letters hj
      have hl9 : l.length = 9 := (show ∀ l ∈ pats, l.length = 9 by decide) l hl
      have h4 := H.four j hj
      have h3 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 iso_pat l hl) m
        (List.mem_range.2 (by omega))) _ (mem_gw H.h12 (i := a) (n := m + 1) (hm ▸ hG))
      rw [(agree_iff _ _ _ (by rw [List.length_drop, length_win]; omega) (by rw [List.length_drop]; omega)).2,
        Bool.not_true, Bool.false_or] at h3
      · have h5 : (l.drop 4).take (11 - m) = win w j (min 5 (11 - m)) := by
          refine List.ext_getElem (by rw [List.length_take, List.length_drop, length_win]; omega) fun u h6 h7 => ?_
          rw [length_win] at h7
          rw [List.getElem_take, List.getElem_drop, ← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0,
            getD_win h7, ← e _ (by omega)]
          congr 1; omega
        rw [h5, hm, ← win_add] at h3
        obtain ⟨b, hb1, hb2, hb⟩ := iso_win h3
        obtain ⟨d, hd⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
        subst hd
        have h8 : win w a 12 = win w a d ++ (win w (a + d) 3 ++ win w (a + d + 3) (12 - (d + 3))) := by
          rw [← win_add, ← win_add]
          congr 1; omega
        rw [Nat.add_sub_cancel] at hb
        rw [h8]
        apply iso_append
        rw [show win w (a + d) 3 = [1, 2, 1] by rw [win, win, win, win, hb.1, hb.2.1, hb.2.2]]
        rfl
      · intro u hu
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
          ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, getD_win (by omega), ← e _ (by omega)]
        congr 1; omega
    · push Not at h0'
      exact List.all_eq_true.1 iso_good _ (mem_gw H.h12 (H.good a (a + 12) h0'))
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    obtain ⟨j, h1, h2, h3⟩ := iso_win h0
    exact ⟨j, by omega, by omega, h1, h3⟩
  · obtain ⟨j, h1, h2, h3⟩ := iso_win (key (i - 1))
    exact ⟨j, by omega, by omega, by omega, h3⟩

end Imitations.Internal
