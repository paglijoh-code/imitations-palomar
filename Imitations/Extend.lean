module

public import Imitations.Cubes

@[expose] public section

/-!
# Rows, growth and a new join
-/

namespace Imitations.Internal

variable {w v : ℕ → ℕ} {J : Set ℕ}

/-- The start of row `j`: `n_0 = 2` and `n_{j+1} = P(n_j)`. -/
def row (w : ℕ → ℕ) (j : ℕ) : ℕ := (psum w)^[j] 2

lemma row_zero : row w 0 = 2 := rfl

lemma row_succ (j : ℕ) : row w (j + 1) = psum w (row w j) := Function.iterate_succ_apply' _ _ _

lemma psum_congr {a : ℕ} (h : ∀ i < a, w i = v i) : psum w a = psum v a :=
  Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)

lemma le_psum12 (h12 : ∀ i, w i = 1 ∨ w i = 2) (x : ℕ) : x ≤ psum w x := by
  have := (psum_bounds h12 0 x).1
  rw [psum_zero, zero_add] at this; omega

lemma psum_le12 (h12 : ∀ i, w i = 1 ∨ w i = 2) (x : ℕ) : psum w x ≤ 2 * x := by
  have := (psum_bounds h12 0 x).2
  rw [psum_zero, zero_add] at this; omega

lemma row_mono (h12 : ∀ i, w i = 1 ∨ w i = 2) : Monotone (row w) :=
  monotone_nat_of_le_succ fun j => by rw [row_succ]; exact le_psum12 h12 _

lemma row_le (h12 : ∀ i, w i = 1 ∨ w i = 2) (j : ℕ) : row w j ≤ 2 ^ (j + 1) := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => rw [row_succ, pow_succ]; have := psum_le12 h12 (row w j); omega

/-- Rows depend only on the letters before them. -/
lemma row_congr (h12 : ∀ i, w i = 1 ∨ w i = 2) {b : ℕ} (h : ∀ i < b, w i = v i) {j : ℕ} (hj : row w j ≤ b) :
    row v j = row w j ∧ row v (j + 1) = row w (j + 1) := by
  have key : row v j = row w j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have h1 := (row_mono h12 (Nat.le_succ j)).trans hj
      rw [row_succ, row_succ, ih h1]
      exact (psum_congr fun i hi => h i (hi.trans_le h1)).symm
  refine ⟨key, ?_⟩
  rw [row_succ, row_succ, key]
  exact (psum_congr fun i hi => h i (hi.trans_le hj)).symm

/-- A word without three equal letters in a row grows. -/
lemma Joins.grow (H : Joins w J) (x : ℕ) : 4 * x ≤ psum w (3 * x) := by
  induction x with
  | zero => omega
  | succ x ih =>
    rw [show 3 * (x + 1) = 3 * x + 1 + 1 + 1 by ring, psum_succ, psum_succ, psum_succ]
    obtain ⟨j, hj, hne⟩ := H.cube_free (3 * x) 1 one_pos
    have h0 := H.h12 (3 * x)
    have h1 := H.h12 (3 * x + 1)
    have h2 := H.h12 (3 * x + 1 + 1)
    have e : 3 * x + 1 + 1 = 3 * x + 2 := rfl
    rw [e] at h2 ⊢
    have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl
    · rw [add_zero] at hne; omega
    · rw [e] at hne; omega

lemma Joins.grow' (H : Joins w J) (x : ℕ) : 4 * x ≤ 3 * psum w x + 8 := by
  have h1 := H.grow (x / 3)
  have h2 := psum_mono (w := w) (show 3 * (x / 3) ≤ x by omega)
  omega

/-- Rows grow at least by the factor 5/4. -/
lemma Joins.row_grow (H : Joins w J) {l : ℕ} (hl : 32 ≤ row w l) (D : ℕ) : 5 ^ D * row w l ≤ 4 ^ D * row w (l + D) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have h1 := H.grow' (row w (l + D))
    have h2 := row_mono H.h12 (show l ≤ l + D by omega)
    rw [← add_assoc, row_succ]
    have h3 : 5 * row w (l + D) ≤ 4 * psum w (row w (l + D)) := by omega
    calc 5 ^ (D + 1) * row w l = 5 * (5 ^ D * row w l) := by ring
      _ ≤ 5 * (4 ^ D * row w (l + D)) := Nat.mul_le_mul_left _ ih
      _ = 4 ^ D * (5 * row w (l + D)) := by ring
      _ ≤ 4 ^ D * (4 * psum w (row w (l + D))) := Nat.mul_le_mul_left _ h3
      _ = _ := by ring

lemma win_of {a : ℕ} {l : List ℕ} (h : ∀ i < l.length, w (a + i) = l.getD i 0) : win w a l.length = l := by
  refine List.ext_getElem (length_win ..) fun u h6 h7 => ?_
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h7, h u h7]

lemma Good.congr {a b : ℕ} (hG : Good w a b) (h : ∀ i, a ≤ i → i < b → w i = v i) : Good v a b := by
  intro p i hp h1 h2 hV
  refine hG p i hp h1 h2 fun j hj => ?_
  rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]
  exact hV j hj

lemma Good.shift {a b c : ℕ} (hG : Good w a b) (h : ∀ i, w (a + i) = v (c + i)) : Good v c (c + (b - a)) := by
  intro p i hp h1 h2 hV
  have hL := lt_Lp (p := p)
  by_cases hb : a ≤ b
  · refine hG p (a + (i - c)) hp (by omega) (by omega) fun j hj => ?_
    have := hV j hj
    rw [show i + j = c + (i - c + j) by omega, show c + (i - c + j) + p = c + (i - c + j + p) by ring, ← h, ← h] at this
    rw [add_assoc, this]; congr 1; omega
  · omega

/-- **A new join** at the cut `c`. -/
theorem Joins.extend (H : Joins v J) {c : ℕ} (h12 : ∀ i, w i = 1 ∨ w i = 2) (hc : 4 ≤ c) (hJ : ∀ j ∈ J, 4 * j < c)
    (h : ∀ i < c, v i = w i) (hp : win w (c - 4) 9 ∈ pats) (hg : ∀ b, Good w c b) : Joins w (insert c J) where
  h12 := h12
  four j hj := by
    rcases hj with rfl | hj
    · exact hc
    · exact H.four j hj
  pat j hj := by
    rcases hj with rfl | hj
    · exact hp
    · have h1 := H.four j hj
      have h2 := hJ j hj
      have : win w (j - 4) 9 = win v (j - 4) 9 := by
        have h9 := length_win (w := v) (i := j - 4) (n := 9)
        have := win_of (w := w) (a := j - 4) (l := win v (j - 4) 9) fun i hi => by
          rw [h9] at hi
          rw [getD_win hi, h _ (by omega)]
        rwa [h9] at this
      rw [this]; exact H.pat j hj
  sparse j hj j' hj' hlt := by
    rcases hj with rfl | hj <;> rcases hj' with rfl | hj'
    · omega
    · have := hJ j' hj'; omega
    · exact hJ j hj
    · exact H.sparse j hj j' hj' hlt
  good a b hab := by
    rcases Nat.lt_or_ge a c with h1 | h1
    · have h2 := hab c (Set.mem_insert _ _) h1
      exact (H.good a b fun j hj => hab j (Set.mem_insert_of_mem _ hj)).congr fun i _ hi => h i (by omega)
    · exact (hg b).mono h1 le_rfl

/-! ### Places for a new join -/

/-- The word `l` has two neighbouring letters 2. -/
def dbl : List ℕ → Bool
  | a :: b :: l => (Nat.beq a 2 && Nat.beq b 2) || dbl (b :: l)
  | _ => false

lemma dbl_win {i n : ℕ} (h : dbl (win w i n) = true) : ∃ j, i ≤ j ∧ w j = 2 ∧ w (j + 1) = 2 := by
  induction n generalizing i with
  | zero => exact absurd h (by simp [win, dbl])
  | succ n ih =>
    rcases Nat.lt_or_ge n 1 with hn | hn
    · obtain rfl : n = 0 := by omega
      exact absurd h (by simp [win, dbl])
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [win, win, dbl, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
      rcases h with ⟨h1, h2⟩ | h
      · exact ⟨i, le_rfl, h1, h2⟩
      · obtain ⟨j, h1, h2⟩ := ih h
        exact ⟨j, by omega, h2⟩

lemma dbl_good : ((gw 10).all dbl) = true := by decide +kernel

/-- In an exact good tail there are late places after 1122 or 2211. -/
theorem exists_splice (h12 : ∀ i, w i = 1 ∨ w i = 2) {n : ℕ} (hE : ∀ M, Exact w n M) (hG : ∀ M, Good w n M) (N : ℕ) :
    ∃ s, N + n + 4 ≤ s ∧ ((∀ i < 4, w (s - 4 + i) = [1, 1, 2, 2].getD i 0) ∨
      ∀ i < 4, w (s - 4 + i) = [2, 2, 1, 1].getD i 0) := by
  obtain ⟨y, h1, h2, h3⟩ := dbl_win (List.all_eq_true.1 dbl_good _
    (mem_gw h12 (i := N + n + 4) (n := 10) ((hG _).mono (by omega) le_rfl)))
  have e1 := psum_succ (w := w) y
  have e2 := psum_succ (w := w) (y + 1)
  have hy := le_psum12 h12 y
  have a1 := hE (y + 2) y (by omega) (by omega)
  have a2 := hE (y + 2) (y + 1) (by omega) (by omega)
  have b1 := a1 (psum w y) le_rfl (by omega)
  have b2 := a1 (psum w y + 1) (by omega) (by omega)
  have b3 := a2 (psum w y + 2) (by omega) (by omega)
  have b4 := a2 (psum w y + 3) (by omega) (by omega)
  refine ⟨psum w y + 4, by omega, ?_⟩
  rw [Nat.add_sub_cancel]
  rcases Nat.mod_two_eq_zero_or_one y with h | h
  · left; intro i hi
    interval_cases i
    · rw [add_zero, b1, h]; rfl
    · rw [b2, h]; rfl
    · rw [b3, show (y + 1) % 2 = 1 by omega]; rfl
    · rw [b4, show (y + 1) % 2 = 1 by omega]; rfl
  · right; intro i hi
    interval_cases i
    · rw [add_zero, b1, h]; rfl
    · rw [b2, h]; rfl
    · rw [b3, show (y + 1) % 2 = 0 by omega]; rfl
    · rw [b4, show (y + 1) % 2 = 0 by omega]; rfl

end Imitations.Internal
