module

public import Imitations.Tree
public import Imitations.SelfReading

@[expose] public section

/-!
# Theorem D: bands and levels

The word starts `2 2 1 1 45 99`. From cut 4 on it splits into bands, each the image of the one before it. Large and
small letters alternate from band to band, and in each band a positive stretch is followed by a negative one.
-/

namespace Imitations.Internal

open Finset

/-- The rule of Theorem D for words. -/
abbrev RD : (ℕ → ℕ) → Prop := Rule fun a x => fD a x

lemma fD_nat (a x : ℕ) : fD a x = if x % 2 = 0 then (tD a).1 else (tD a).2 := by
  have h : (x : ZMod 2) = ((x % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod x 2).symm
  rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> rw [h, h2] <;> rfl

lemma fD_pos (a : ℕ) (s : ZMod 2) : 0 < fD a s := by
  unfold fD tD; split_ifs <;> norm_num

theorem exists_D : ∃ w, RD w ∧ w 0 = 2 := by
  obtain ⟨w, h1, h2, h3⟩ := exists_reader (fun l x => fD (l.getD x 1) x) [2, 2, 1, 1] 2 (fun _ _ => fD_pos _ _)
    (by decide) (by decide) (by decide)
  have h0 : w 0 = 2 := h1 0 (by decide)
  have h0' : w 1 = 2 := h1 1 (by decide)
  have p1 : psum w 1 = 2 := by rw [psum_succ, h0]; rfl
  have p2 : psum w 2 = 4 := by rw [psum_succ, p1, h0']
  have p3 : 2 < psum w 2 := by rw [p2]; norm_num
  refine ⟨w, ⟨h2, fun x i h4 h5 => ?_⟩, h0⟩
  rcases Nat.lt_or_ge x 2 with hx | hx
  · interval_cases x
    · rw [zero_add, p1] at h5
      rw [h1 i (by simp; omega), h0]
      exact (by decide : ∀ i (hi : i < [2, 2, 1, 1].length), i < 2 → [2, 2, 1, 1][i] = fD 2 ((0 : ℕ) : ZMod 2)) i _ h5
    · rw [p2] at h5; rw [p1] at h4
      rw [h1 i (by simp; omega), h0']
      exact (by decide : ∀ i (hi : i < [2, 2, 1, 1].length), 2 ≤ i → [2, 2, 1, 1][i] = fD 2 ((1 : ℕ) : ZMod 2)) i _ h4
  · have hlt : x < psum w x := by
      clear h4 h5
      induction x, hx using Nat.le_induction with
      | base => exact p3
      | succ x _ ih => have := h2 x; rw [psum_succ]; omega
    rw [h3 x hx i h4 h5, List.getD_eq_getElem _ _ (by simpa using hlt)]
    simp

/-- The step of a letter. -/
def st (a : ℕ) : ℤ :=
  if a = 3 ∨ a = 5 then 11 else if a = 9 ∨ a = 11 then -5
  else if a = 75 ∨ a = 90 ∨ a = 45 ∨ a = 54 then 11 * a
  else if a = 33 ∨ a = 22 ∨ a = 27 ∨ a = 18 ∨ a = 99 then -5 * a else 0

/-- The level of a cut. -/
def X (w : ℕ → ℕ) (z : ℕ) : ℤ := ∑ i ∈ range z, st (w i)

/-- Large positive, large negative, small positive, small negative letters. -/
def PL : Finset ℕ := {75, 90, 45, 54}
def NL : Finset ℕ := {33, 22, 27, 18, 99}
def PS : Finset ℕ := {3, 5}
def NS : Finset ℕ := {9, 11}

variable {w : ℕ → ℕ}

lemma X_succ (z : ℕ) : X w (z + 1) = X w z + st (w z) := sum_range_succ _ _

section
variable (h : RD w) (h0 : w 0 = 2)
include h

lemma X_image (x : ℕ) : X w (psum w (x + 1)) = X w (psum w x) + w x * st (fD (w x) x) := by
  have key : ∀ r ≤ w x, X w (psum w x + r) = X w (psum w x) + r * st (fD (w x) x) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, X_succ, ih (by omega),
        h.2 x (psum w x + r) (by omega) (by rw [psum_succ]; omega)]
      push_cast; ring
  rw [psum_succ, key _ le_rfl]

/-- The letters of the image of an interval. -/
lemma image_letters {C C' : Finset ℕ} (hC : ∀ a ∈ C, ∀ s, fD a s ∈ C') {a b : ℕ}
    (hab : ∀ i, a ≤ i → i < b → w i ∈ C) : ∀ i, psum w a ≤ i → i < psum w b → w i ∈ C' := by
  intro i h1 h2
  obtain ⟨x, h3, h4⟩ := exists_run h.1 i
  have mono := (psum_lt h.1).monotone
  have ha : a ≤ x := by
    by_contra hx
    have := mono (show x + 1 ≤ a by omega); omega
  have hb : x < b := by
    by_contra hx
    have := mono (show b ≤ x by omega); omega
  rw [h.2 x i h3 h4]
  exact hC _ (hab x ha hb) _

/-- A large interval: the image has the same levels. -/
lemma large_levels {b e : ℕ} (hL : ∀ i, b ≤ i → i < e → w i ∈ PL ∪ NL) {z : ℕ} (h1 : b ≤ z) (h2 : z ≤ e) :
    X w (psum w z) - X w (psum w b) = X w z - X w b := by
  induction z, h1 using Nat.le_induction with
  | base => simp
  | succ z h3 ih =>
    have h4 : ∀ a ∈ PL ∪ NL, ∀ s, (a : ℤ) * st (fD a s) = st a := by decide
    rw [X_image h, X_succ, h4 _ (hL z h3 (by omega))]
    have := ih (by omega); omega

/-- A small interval that starts at an even cut of level zero. -/
lemma small_levels {b e : ℕ} (hS : ∀ i, b ≤ i → i < e → w i ∈ PS ∪ NS) (e1 : b % 2 = 0)
    (e2 : psum w b % 2 = 0) (e3 : X w b = 0) (e4 : X w (psum w b) = 0) {z : ℕ} (h1 : b ≤ z) (h2 : z ≤ e) :
    X w z % 2 = z % 2 ∧ psum w z % 2 = z % 2 ∧ X w (psum w z) = 495 * (X w z / 2) := by
  induction z, h1 using Nat.le_induction with
  | base => rw [e3, e4]; omega
  | succ z h3 ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have h4 := hS z h3 (by omega)
    rw [X_image h, X_succ, psum_succ, fD_nat]
    have h5 : w z = 3 ∨ w z = 5 ∨ w z = 9 ∨ w z = 11 :=
      (by decide : ∀ a ∈ PS ∪ NS, a = 3 ∨ a = 5 ∨ a = 9 ∨ a = 11) _ h4
    have st1 : st 3 = 11 := rfl
    have st2 : st 5 = 11 := rfl
    have st3 : st 9 = -5 := rfl
    have st4 : st 11 = -5 := rfl
    have t1 : tD 3 = (75, 90) := rfl
    have t2 : tD 5 = (45, 54) := rfl
    have t3 : tD 9 = (33, 22) := rfl
    have t4 : tD 11 = (27, 18) := rfl
    have s1 : st 75 = 825 ∧ st 90 = 990 ∧ st 45 = 495 ∧ st 54 = 594 := by decide
    have s2 : st 33 = -165 ∧ st 22 = -110 ∧ st 27 = -135 ∧ st 18 = -90 := by decide
    obtain ⟨a1, a2, a3, a4⟩ := s1
    obtain ⟨b1, b2, b3, b4⟩ := s2
    rcases Nat.mod_two_eq_zero_or_one z with p | p <;> rcases h5 with q | q | q | q <;>
      simp only [p, q, st1, st2, st3, st4, t1, t2, t3, t4, a1, a2, a3, a4, b1, b2, b3, b4, ite_true, one_ne_zero,
        ite_false] <;> omega

end

/-- The start of band `n`. -/
def B (w : ℕ → ℕ) (n : ℕ) : ℕ := (psum w)^[n] 4

/-- The cut between the two stretches of band `n`. -/
def M (w : ℕ → ℕ) (n : ℕ) : ℕ := (psum w)^[n] 5

lemma B_succ (n : ℕ) : B w (n + 1) = psum w (B w n) := Function.iterate_succ_apply' _ _ _
lemma M_succ (n : ℕ) : M w (n + 1) = psum w (M w n) := Function.iterate_succ_apply' _ _ _

/-- The letters of band `n`. -/
def Letters (w : ℕ → ℕ) (n : ℕ) (Q N : Finset ℕ) : Prop :=
  (∀ i, B w n ≤ i → i < M w n → w i ∈ Q) ∧ ∀ i, M w n ≤ i → i < B w (n + 1) → w i ∈ N

lemma Letters.union {n : ℕ} {Q N : Finset ℕ} (h : Letters w n Q N) :
    ∀ i, B w n ≤ i → i < B w (n + 1) → w i ∈ Q ∪ N := fun i h1 h2 => by
  rcases Nat.lt_or_ge i (M w n) with h3 | h3
  · exact mem_union_left _ (h.1 i h1 h3)
  · exact mem_union_right _ (h.2 i h3 h2)

section
variable (h : RD w) (h0 : w 0 = 2)
include h h0

lemma start_D : w 1 = 2 ∧ w 2 = 1 ∧ w 3 = 1 ∧ w 4 = 45 ∧ w 5 = 99 ∧ psum w 4 = 6 ∧ psum w 5 = 51 ∧
    psum w 6 = 150 := by
  have p1 : psum w 1 = 2 := by rw [psum_succ, h0]; rfl
  have w1 : w 1 = 2 := by rw [h.2 0 1 (by simp) (by rw [p1]; norm_num), h0]; rfl
  have p2 : psum w 2 = 4 := by rw [psum_succ, p1, w1]
  have w2 : w 2 = 1 := by rw [h.2 1 2 p1.le (by rw [p2]; norm_num), w1]; rfl
  have w3 : w 3 = 1 := by rw [h.2 1 3 (by rw [p1]; norm_num) (by rw [p2]; norm_num), w1]; rfl
  have p3 : psum w 3 = 5 := by rw [psum_succ, p2, w2]
  have p4 : psum w 4 = 6 := by rw [psum_succ, p3, w3]
  have w4 : w 4 = 45 := by rw [h.2 2 4 p2.le (by rw [p3]; norm_num), w2]; rfl
  have w5 : w 5 = 99 := by rw [h.2 3 5 p3.le (by rw [p4]; norm_num), w3]; rfl
  have p5 : psum w 5 = 51 := by rw [psum_succ, p4, w4]
  exact ⟨w1, w2, w3, w4, w5, p4, p5, by rw [psum_succ, p5, w5]⟩

omit h0 in
lemma B_lt_M (n : ℕ) : B w n < M w n := (psum_lt h.1).iterate n (by norm_num)

lemma M_lt_B (n : ℕ) : M w n < B w (n + 1) := by
  rw [B, Function.iterate_succ_apply, (start_D h h0).2.2.2.2.2.1]
  exact (psum_lt h.1).iterate n (by norm_num)

/-- All facts about a large band and its image. -/
lemma big_band (j : ℕ) : Letters w (2 * j) PL NL ∧ B w (2 * j) % 2 = 0 ∧ B w (2 * j + 1) % 2 = 0 ∧
    X w (B w (2 * j)) = 0 ∧ X w (B w (2 * j + 1)) = 0 := by
  induction j with
  | zero =>
    obtain ⟨w1, w2, w3, w4, w5, p4, p5, p6⟩ := start_D h h0
    have b1 : B w 1 = 6 := p4
    have x4 : X w 4 = 0 := by simp [X, sum_range_succ, h0, w1, w2, w3, st]
    rw [mul_zero]
    refine ⟨⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩, by change 4 % 2 = 0; norm_num, by rw [b1], x4, ?_⟩
    · have : i = 4 := by change 4 ≤ i at h1; change i < 5 at h2; omega
      rw [this, w4]; decide
    · have : i = 5 := by change 5 ≤ i at h1; rw [b1] at h2; omega
      rw [this, w5]; decide
    · rw [b1, show 6 = 4 + 1 + 1 from rfl, X_succ, X_succ, x4, w4, w5]; rfl
  | succ j ih =>
    obtain ⟨hl, e0, e1, x0, x1⟩ := ih
    rw [show 2 * (j + 1) = 2 * j + 2 from rfl]
    set n := 2 * j
    have bb : B w (n + 1 + 1) = B w (n + 2) := rfl
    have l1 : Letters w (n + 1) PS NS := by
      constructor
      · rw [B_succ, M_succ]; exact image_letters h (by decide) hl.1
      · rw [M_succ, B_succ (n + 1)]; exact image_letters h (by decide) hl.2
    have l2 : Letters w (n + 2) PL NL := by
      constructor
      · rw [B_succ, M_succ]; exact image_letters h (by decide) l1.1
      · rw [M_succ, B_succ (n + 2)]; exact image_letters h (by decide) l1.2
    have x2 : X w (B w (n + 2)) = 0 := by
      have := large_levels h hl.union (z := B w (n + 1)) ((B_lt_M h n).trans (M_lt_B h h0 n)).le le_rfl
      rw [← B_succ, ← B_succ, x0, x1] at this; simpa using this
    have hs := small_levels h (b := B w (n + 1)) (e := B w (n + 2)) l1.union e1
    -- parity of the image of the start of the small band
    have par : ∀ z, B w (n + 1) ≤ z → z ≤ B w (n + 2) → X w z % 2 = z % 2 := by
      intro z h1 h2
      induction z, h1 using Nat.le_induction with
      | base => rw [x1]; omega
      | succ z h3 ih2 =>
        have h4 := ih2 (by omega)
        have h5 : ∀ a ∈ PS ∪ NS, st a % 2 = 1 := by decide
        have h6 := h5 _ (l1.union z h3 (by omega))
        rw [X_succ]; push_cast; omega
    have e2 : B w (n + 2) % 2 = 0 := by
      have := par _ ((B_lt_M h (n + 1)).trans (M_lt_B h h0 (n + 1))).le le_rfl
      rw [x2] at this; omega
    have hz := hs (by rw [← B_succ]; exact e2) x1 (by rw [← B_succ]; exact x2) (z := B w (n + 2))
      ((B_lt_M h (n + 1)).trans (M_lt_B h h0 (n + 1))).le le_rfl
    rw [← B_succ, bb, x2] at hz
    exact ⟨l2, e2, by have := hz.2.1; change B w (n + 2 + 1) % 2 = 0; omega, x2, by simpa using hz.2.2⟩

lemma small_band (j : ℕ) : Letters w (2 * j + 1) PS NS := by
  have hl := (big_band h h0 j).1
  constructor
  · rw [B_succ, M_succ]; exact image_letters h (by decide) hl.1
  · rw [M_succ, B_succ (2 * j + 1)]; exact image_letters h (by decide) hl.2

lemma B_even (n : ℕ) : B w n % 2 = 0 ∧ X w (B w n) = 0 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact ⟨(big_band h h0 j).2.1, (big_band h h0 j).2.2.2.1⟩
  · exact ⟨(big_band h h0 j).2.2.1, (big_band h h0 j).2.2.2.2⟩

/-- Levels of the image of a large band. -/
lemma level_large {j z : ℕ} (h1 : B w (2 * j) ≤ z) (h2 : z ≤ B w (2 * j + 1)) : X w (psum w z) = X w z := by
  have := large_levels h (big_band h h0 j).1.union h1 h2
  rwa [← B_succ, (B_even h h0 _).2, (B_even h h0 _).2, sub_zero, sub_zero] at this

/-- Levels of the image of a small band. -/
lemma level_small {j z : ℕ} (h1 : B w (2 * j + 1) ≤ z) (h2 : z ≤ B w (2 * j + 2)) :
    X w z % 2 = z % 2 ∧ psum w z % 2 = z % 2 ∧ X w (psum w z) = 495 * (X w z / 2) :=
  small_levels h (small_band h h0 j).union (B_even h h0 _).1 (by rw [← B_succ]; exact (B_even h h0 _).1)
    (B_even h h0 _).2 (by rw [← B_succ]; exact (B_even h h0 _).2) h1 h2

lemma B_strictMono : StrictMono (B w) :=
  strictMono_nat_of_lt_succ fun n => (B_lt_M h n).trans (M_lt_B h h0 n)

/-- Every site from 4 on lies in a band. -/
lemma exists_band {i : ℕ} (hi : 4 ≤ i) : ∃ n, B w n ≤ i ∧ i < B w (n + 1) := by
  induction i, hi using Nat.le_induction with
  | base => exact ⟨0, le_rfl, B_strictMono h h0 Nat.one_pos⟩
  | succ i _ ih =>
    obtain ⟨n, h1, h2⟩ := ih
    rcases Nat.lt_or_ge (i + 1) (B w (n + 1)) with h3 | h3
    · exact ⟨n, by omega, h3⟩
    · exact ⟨n + 1, h3, by have := B_strictMono h h0 (Nat.lt_succ_self (n + 1)); simp only [Nat.succ_eq_add_one] at this; omega⟩

/-- Signs and sorts. -/
lemma band_letters (n : ℕ) : (∀ i, B w n ≤ i → i < M w n → 0 < st (w i)) ∧
    (∀ i, M w n ≤ i → i < B w (n + 1) → st (w i) < 0) ∧
    ∀ i, B w n ≤ i → i < B w (n + 1) → (w i ∈ PS ∪ NS ↔ n % 2 = 1) ∧ 3 ≤ w i := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hl := (big_band h h0 j).1
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ⟨iff_of_false ?_ (by omega), ?_⟩⟩
    · exact (by decide : ∀ a ∈ PL, 0 < st a) _ (hl.1 i h1 h2)
    · exact (by decide : ∀ a ∈ NL, st a < 0) _ (hl.2 i h1 h2)
    · exact (by decide : ∀ a ∈ PL ∪ NL, a ∉ PS ∪ NS) _ (hl.union i h1 h2)
    · exact (by decide : ∀ a ∈ PL ∪ NL, 3 ≤ a) _ (hl.union i h1 h2)
  · have hl := small_band h h0 j
    refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_, fun i h1 h2 => ⟨iff_of_true (hl.union i h1 h2) (by omega), ?_⟩⟩
    · exact (by decide : ∀ a ∈ PS, 0 < st a) _ (hl.1 i h1 h2)
    · exact (by decide : ∀ a ∈ NS, st a < 0) _ (hl.2 i h1 h2)
    · exact (by decide : ∀ a ∈ PS ∪ NS, 3 ≤ a) _ (hl.union i h1 h2)

end

end Imitations.Internal
