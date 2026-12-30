module

public import Imitations.Bands

@[expose] public section

/-!
# Theorem D: columns, marked copies and the missing factor
-/

namespace Imitations.Internal

open Finset

/-- Two cuts have the same column modulo 2. -/
def SameCol (w : ℕ → ℕ) (z z' : ℕ) : Prop := ∀ d, col 2 (psum w) d z = col 2 (psum w) d z'

variable {w : ℕ → ℕ}

lemma SameCol.mod {z z' : ℕ} (hs : SameCol w z z') : z % 2 = z' % 2 := by
  have h1 : ((z : ZMod 2), col 2 (psum w) 0 (psum w z)) = ((z' : ZMod 2), col 2 (psum w) 0 (psum w z')) := hs 1
  exact (ZMod.natCast_eq_natCast_iff' z z' 2).mp (Prod.mk.inj h1).1

lemma SameCol.image {z z' : ℕ} (hs : SameCol w z z') : SameCol w (psum w z) (psum w z') := fun d => by
  have h1 : ((z : ZMod 2), col 2 (psum w) d (psum w z)) = ((z' : ZMod 2), col 2 (psum w) d (psum w z')) :=
    hs (d + 1)
  exact (Prod.mk.inj h1).2

section
variable (h : RD w) (h0 : w 0 = 2)
include h

/-- Equal letters keep equal columns equal. -/
lemma SameCol.add {z z' l : ℕ} (hs : SameCol w z z') (hc : ∀ i < l, w (z + i) = w (z' + i)) :
    SameCol w (z + l) (z' + l) := by
  induction l with
  | zero => exact hs
  | succ l ih =>
    intro d
    rw [← add_assoc, ← add_assoc, Rule.col_succ (f := fD) h, Rule.col_succ (f := fD) h, hc l (by omega),
      ih (fun i hi => hc i (by omega)) d]

include h0

omit h0 in
/-- The image of a cut of band `n` is a cut of band `n + 1`. -/
lemma image_cut {n z : ℕ} (h1 : B w n ≤ z) (h2 : z ≤ B w (n + 1)) :
    B w (n + 1) ≤ psum w z ∧ psum w z ≤ B w (n + 2) := by
  have mono := (psum_lt h.1).monotone
  exact ⟨by rw [B_succ]; exact mono h1, by rw [B_succ (n + 1)]; exact mono h2⟩

/-- In small bands, the column determines the level. -/
lemma level_dvd (i : ℕ) : ∀ j j' z z', B w (2 * j + 1) ≤ z → z ≤ B w (2 * j + 2) → B w (2 * j' + 1) ≤ z' →
    z' ≤ B w (2 * j' + 2) → SameCol w z z' → (2 : ℤ) ^ i ∣ X w z - X w z' := by
  induction i with
  | zero => intros; simp
  | succ i ih =>
    intro j j' z z' h1 h2 h3 h4 hs
    obtain ⟨a1, _, a3⟩ := level_small h h0 h1 h2
    obtain ⟨b1, _, b3⟩ := level_small h h0 h3 h4
    have c1 := image_cut h h1 h2
    have c2 := image_cut h h3 h4
    have d1 := level_large h h0 (j := j + 1) c1.1 c1.2
    have d2 := level_large h h0 (j := j' + 1) c2.1 c2.2
    have e1 := image_cut h c1.1 c1.2
    have e2 := image_cut h c2.1 c2.2
    have key := ih (j + 1) (j' + 1) _ _ e1.1 e1.2 e2.1 e2.2 hs.image.image
    rw [d1, d2, a3, b3, ← mul_sub] at key
    have cop : IsCoprime ((2 : ℤ) ^ i) 495 := (show IsCoprime (2 : ℤ) 495 from ⟨-247, 1, by norm_num⟩).pow_left
    obtain ⟨c, hc⟩ := cop.dvd_of_dvd_mul_left key
    have hm := hs.mod
    refine ⟨c, ?_⟩
    rw [pow_succ, mul_right_comm, ← hc]
    omega

/-- **The column determines the level** within one sort. -/
theorem level_of_column {n n' z z' : ℕ} (hn : n % 2 = n' % 2) (h1 : B w n ≤ z) (h2 : z ≤ B w (n + 1))
    (h3 : B w n' ≤ z') (h4 : z' ≤ B w (n' + 1)) (hs : SameCol w z z') : X w z = X w z' := by
  have zero : ∀ t : ℤ, (∀ i : ℕ, (2 : ℤ) ^ i ∣ t) → t = 0 := fun t ht => by
    by_contra hne
    have h5 := Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr (ht t.natAbs))
    have h6 : (t.natAbs : ℤ) < 2 ^ t.natAbs := by exact_mod_cast Nat.lt_two_pow_self
    rw [Int.natCast_natAbs] at h6
    omega
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨j', rfl⟩ : ∃ j', n' = 2 * j' := ⟨n' / 2, by omega⟩
    have c1 := image_cut h h1 h2
    have c2 := image_cut h h3 h4
    have := zero _ fun i => level_dvd h h0 i j j' _ _ c1.1 c1.2 c2.1 c2.2 hs.image
    rw [level_large h h0 h1 h2, level_large h h0 h3 h4] at this
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', n' = 2 * j' + 1 := ⟨n' / 2, by omega⟩
    have := zero _ fun i => level_dvd h h0 i j j' _ _ h1 h2 h3 h4 hs
    omega

/-- **Equal levels give equal columns** in small bands, and in large bands for cuts of one parity. -/
theorem column_of_level {n n' z z' : ℕ} (hn : n % 2 = n' % 2) (h1 : B w n ≤ z) (h2 : z ≤ B w (n + 1))
    (h3 : B w n' ≤ z') (h4 : z' ≤ B w (n' + 1)) (hp : n % 2 = 0 → z % 2 = z' % 2) (hX : X w z = X w z') :
    SameCol w z z' := by
  intro d
  induction d generalizing n n' z z' with
  | zero => rfl
  | succ d ih =>
    have c1 := image_cut h h1 h2
    have c2 := image_cut h h3 h4
    have fin : z % 2 = z' % 2 → col 2 (psum w) d (psum w z) = col 2 (psum w) d (psum w z') →
        col 2 (psum w) (d + 1) z = col 2 (psum w) (d + 1) z' := fun e1 e2 =>
      Prod.ext ((ZMod.natCast_eq_natCast_iff' z z' 2).mpr e1) e2
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
    · obtain ⟨j', rfl⟩ : ∃ j', n' = 2 * j' := ⟨n' / 2, by omega⟩
      refine fin (hp (by omega)) (ih (by omega) c1.1 c1.2 c2.1 c2.2 (by omega) ?_)
      rw [level_large h h0 h1 h2, level_large h h0 h3 h4, hX]
    · obtain ⟨j', rfl⟩ : ∃ j', n' = 2 * j' + 1 := ⟨n' / 2, by omega⟩
      obtain ⟨a1, a2, a3⟩ := level_small h h0 h1 h2
      obtain ⟨b1, b2, b3⟩ := level_small h h0 h3 h4
      have e : z % 2 = z' % 2 := by omega
      exact fin e (ih (by omega) c1.1 c1.2 c2.1 c2.2 (fun _ => by omega) (by rw [a3, b3, hX]))

/-- All band boundaries have the same column. -/
theorem boundary_columns (n m : ℕ) : SameCol w (B w n) (B w m) := by
  intro d
  induction d generalizing n m with
  | zero => rfl
  | succ d ih =>
    refine Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ 2).mpr ?_) ?_
    · rw [(B_even h h0 n).1, (B_even h h0 m).1]
    · change col 2 (psum w) d (psum w (B w n)) = col 2 (psum w) d (psum w (B w m))
      rw [← B_succ, ← B_succ]; exact ih _ _

/-- The peaks grow. -/
lemma peak_succ (n : ℕ) : X w (M w (n + 2)) = 495 * (X w (M w n) / 2) := by
  have a := fun n => (B_lt_M h n).le
  have b := fun n => (M_lt_B h h0 n).le
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [M_succ, (level_small h h0 (j := j) (a _) (b _)).2.2, M_succ, level_large h h0 (a _) (b _)]
  · rw [M_succ, show 2 * j + 1 + 1 = 2 * (j + 1) from rfl, level_large h h0 (j := j + 1) (a _) (b _),
      show 2 * (j + 1) = 2 * j + 1 + 1 from rfl, M_succ, (level_small h h0 (j := j) (a _) (b _)).2.2]

lemma peak_ge (n : ℕ) : 495 ≤ X w (M w n) ∧ 495 ≤ X w (M w (n + 1)) := by
  induction n with
  | zero =>
    have e : X w (M w 0) = 495 := by
      change X w (4 + 1) = 495
      rw [X_succ, (start_D h h0).2.2.2.1]
      have := (B_even h h0 0).2
      change X w 4 = 0 at this
      rw [this]; rfl
    refine ⟨e.ge, ?_⟩
    rw [M_succ, level_large h h0 (j := 0) (B_lt_M h 0).le (M_lt_B h h0 0).le, e]
  | succ n ih => exact ⟨ih.2, by rw [peak_succ h h0]; omega⟩

lemma peak_lt {n n' : ℕ} (hn : n % 2 = n' % 2) (hlt : n < n') : X w (M w n) < X w (M w n') := by
  obtain ⟨t, rfl⟩ : ∃ t, n' = n + 2 * (t + 1) := ⟨(n' - n) / 2 - 1, by omega⟩
  clear hn hlt
  have step : ∀ m, X w (M w m) < X w (M w (m + 2)) := fun m => by
    have := (peak_ge h h0 m).1; rw [peak_succ h h0]; omega
  induction t with
  | zero => exact step n
  | succ t ih => exact ih.trans (step _)

omit h h0 in
/-- Strict monotonicity along a stretch. -/
lemma X_lt {z z' : ℕ} (hlt : z < z') (hs : ∀ i, z ≤ i → i < z' → 0 < st (w i)) : X w z < X w z' := by
  induction z', hlt using Nat.le_induction with
  | base => have := hs z le_rfl (by omega); rw [X_succ]; omega
  | succ y hy ih =>
    have h1 := ih fun i h2 h3 => hs i h2 (by omega)
    have h2 := hs y (by omega) (by omega)
    rw [X_succ]; omega

omit h h0 in
lemma X_gt {z z' : ℕ} (hlt : z < z') (hs : ∀ i, z ≤ i → i < z' → st (w i) < 0) : X w z' < X w z := by
  induction z', hlt using Nat.le_induction with
  | base => have := hs z le_rfl (by omega); rw [X_succ]; omega
  | succ y hy ih =>
    have h1 := ih fun i h2 h3 => hs i h2 (by omega)
    have h2 := hs y (by omega) (by omega)
    rw [X_succ]; omega

omit h h0 in
/-- A copy of a stretch that is followed by a change of sign ends at the change of sign. -/
lemma first_change {S : ℕ → Prop} {z z' k e l : ℕ} (hk : k < l) (hc : ∀ i < l, w (z + i) = w (z' + i))
    (h1 : ∀ j < k, S (w (z + j))) (h2 : ¬ S (w (z + k))) (h3 : ∀ i, z' ≤ i → i < e → S (w i))
    (h4 : ¬ S (w e)) (h5 : z' ≤ e) : z' + k = e := by
  rcases Nat.lt_trichotomy (z' + k) e with h6 | h6 | h6
  · exact absurd (hc k hk ▸ h3 _ (by omega) h6) h2
  · exact h6
  · have := h1 (e - z') (by omega)
    rw [hc _ (by omega), show z' + (e - z') = e by omega] at this
    exact absurd this h4

lemma grow {x y : ℕ} (h1 : 4 ≤ x) (h2 : x ≤ y) : psum w x + 3 * (y - x) ≤ psum w y := by
  induction y, h2 using Nat.le_induction with
  | base => simp
  | succ y hy ih =>
    obtain ⟨n, h3, h4⟩ := exists_band h h0 (h1.trans hy)
    have := ((band_letters h h0 n).2.2 y h3 h4).2
    rw [psum_succ]; omega

/-- **Separation of marked copies.** Two copies of a word of length `l > 0` that start at different cuts with equal
columns are more than `2 l` apart. -/
theorem separation {z z' l : ℕ} (hl : 0 < l) (hlt : z < z') (hs : SameCol w z z')
    (hc : ∀ i < l, w (z + i) = w (z' + i)) : 2 * l < z' - z := by
  have hf : w z = w z' := hc 0 hl
  have big : ∀ i, 4 ≤ i → 3 ≤ w i := fun i hi => by
    obtain ⟨n, h1, h2⟩ := exists_band h h0 hi
    exact ((band_letters h h0 n).2.2 i h1 h2).2
  have hz : 4 ≤ z := by
    by_contra hz
    have hm := hs.mod
    obtain ⟨w1, w2, w3, -⟩ := start_D h h0
    have hz' : z' < 4 := by
      by_contra h5
      have h6 := big z' (by omega)
      have : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    have : (z = 0 ∧ z' = 2) ∨ (z = 1 ∧ z' = 3) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨n, h1, h2⟩ := exists_band h h0 hz
  obtain ⟨n', h3, h4⟩ := exists_band h h0 (hz.trans hlt.le)
  obtain ⟨p1, p2, p3⟩ := band_letters h h0 n
  obtain ⟨q1, q2, q3⟩ := band_letters h h0 n'
  have hB := B_strictMono h h0
  have hM : StrictMono (M w) := strictMono_nat_of_lt_succ fun n => (M_lt_B h h0 n).trans (B_lt_M h (n + 1))
  have hpar : n % 2 = n' % 2 := by
    have a := (p3 z h1 h2).1
    have b := (q3 z' h3 h4).1
    rw [hf] at a
    have := a.symm.trans b
    omega
  have hnn : n ≤ n' := by
    by_contra hne
    have := hB.monotone (show n' + 1 ≤ n by omega)
    omega
  have hX := level_of_column h h0 hpar h1 h2.le h3 h4.le hs
  have hB4 : ∀ n, 4 ≤ B w n := fun n => hB.monotone (Nat.zero_le n)
  have g1 := grow h h0 (hB4 n) (B_lt_M h n).le
  have g2 := grow h h0 ((hB4 n).trans (B_lt_M h n).le) (M_lt_B h h0 n).le
  have g3 := grow h h0 (hB4 (n + 1)) (B_lt_M h (n + 1)).le
  rw [← B_succ, ← M_succ] at g1
  rw [← B_succ, ← M_succ] at g2
  rw [← B_succ, ← M_succ] at g3
  have o1 := B_lt_M h (w := w) n
  have o2 := M_lt_B h h0 n
  have o3 := B_lt_M h (w := w) (n + 1)
  have o4 := M_lt_B h h0 (n + 1)
  have o5 := B_lt_M h (w := w) n'
  have o6 := M_lt_B h h0 n'
  have o7 := B_lt_M h (w := w) (n' + 1)
  have o8 := M_lt_B h h0 (n' + 1)
  -- the two copies lie in different bands once their signs agree
  have far : ((z < M w n ∧ z' < M w n') ∨ (M w n ≤ z ∧ M w n' ≤ z')) → n + 2 ≤ n' := by
    intro hcase
    by_contra hne
    have : n' = n := by omega
    subst this
    rcases hcase with ⟨c1, c2⟩ | ⟨c1, c2⟩
    · have := X_lt (w := w) hlt fun i i1 i2 => p1 i (by omega) (by omega)
      omega
    · have := X_gt (w := w) hlt fun i i1 i2 => p2 i (by omega) (by omega)
      omega
  have peak : ∀ i < l, z + i = M w n → z' + i = M w n' → n < n' → False := by
    intro i hi e1 e2 hlt'
    have e3 := level_of_column h h0 (n := n) (n' := n') hpar (z := z + i) (z' := z' + i) (by omega) (by omega)
      (by omega) (by omega) (hs.add h fun j hj => hc j (by omega))
    rw [e1, e2] at e3
    exact (peak_lt h h0 hpar hlt').ne e3
  have peak' : ∀ i < l, z + i = M w (n + 1) → z' + i = M w (n' + 1) → n < n' → False := by
    intro i hi e1 e2 hlt'
    have e3 := level_of_column h h0 (n := n + 1) (n' := n' + 1) (by omega) (z := z + i) (z' := z' + i) (by omega)
      (by omega) (by omega) (by omega) (hs.add h fun j hj => hc j (by omega))
    rw [e1, e2] at e3
    exact (peak_lt h h0 (by omega) (Nat.succ_lt_succ hlt')).ne e3
  rcases Nat.lt_or_ge z (M w n) with s | s
  · -- the copy starts with a positive letter
    have s' : z' < M w n' := by
      by_contra hne
      have a := p1 z h1 s
      have b := q2 z' (by omega) h4
      rw [hf] at a; omega
    have hf2 := far (Or.inl ⟨s, s'⟩)
    have hend : z + l ≤ M w n := by
      by_contra hne
      have e := first_change (S := fun a => 0 < st a) (z := z) (z' := z') (k := M w n - z) (e := M w n') (l := l)
        (by omega) hc (fun j hj => p1 _ (by omega) (by omega))
        (by rw [show z + (M w n - z) = M w n by omega]; exact (p2 _ le_rfl o2).not_gt)
        (fun i i1 i2 => q1 i (by omega) i2) (q2 _ le_rfl o6).not_gt s'.le
      exact peak _ (by omega) (by omega) e (by omega)
    have hh : B w (n + 1 + 1) ≤ B w n' := hB.monotone hf2
    omega
  · have s' : M w n' ≤ z' := by
      by_contra hne
      have a := p2 z s h2
      have b := q1 z' h3 (by omega)
      rw [hf] at a; omega
    have hf2 := far (Or.inr ⟨s, s'⟩)
    obtain ⟨r1, r2, -⟩ := band_letters h h0 (n + 1)
    obtain ⟨t1, t2, -⟩ := band_letters h h0 (n' + 1)
    have hend : z + l ≤ M w (n + 1) := by
      by_contra hne
      have e := first_change (S := fun a => st a < 0) (z := z) (z' := z') (k := B w (n + 1) - z)
        (e := B w (n' + 1)) (l := l) (by omega) hc (fun j hj => p2 _ (by omega) (by omega))
        (by rw [show z + (B w (n + 1) - z) = B w (n + 1) by omega]; exact (r1 _ le_rfl o3).not_gt)
        (fun i i1 i2 => q2 i (by omega) i2) (t1 _ le_rfl o7).not_gt h4.le
      have e' := first_change (S := fun a => 0 < st a) (z := B w (n + 1)) (z' := B w (n' + 1))
        (k := M w (n + 1) - B w (n + 1)) (e := M w (n' + 1)) (l := l - (B w (n + 1) - z)) (by omega)
        (fun i hi => by
          have := hc (B w (n + 1) - z + i) (by omega)
          rwa [show z + (B w (n + 1) - z + i) = B w (n + 1) + i by omega, ← add_assoc, e] at this)
        (fun j hj => r1 _ (by omega) (by omega))
        (by rw [show B w (n + 1) + (M w (n + 1) - B w (n + 1)) = M w (n + 1) by omega]
            exact (r2 _ le_rfl o4).not_gt)
        (fun i i1 i2 => t1 i i1 i2) (t2 _ le_rfl o8).not_gt o7.le
      exact peak' (M w (n + 1) - z) (by omega) (by omega) (by omega) (by omega)
    have hh : M w (n + 1 + 1) ≤ M w n' := hM.monotone hf2
    omega

/-- There is no marked square: no word is followed at once by a copy of itself with the same columns at
corresponding cuts. -/
theorem no_marked_square {z l : ℕ} (hl : 0 < l) (hc : ∀ i < l, w (z + i) = w (z + l + i))
    (hm : ∀ i ≤ l, SameCol w (z + i) (z + l + i)) : False := by
  have := separation h h0 hl (show z < z + l by omega) (hm 0 (Nat.zero_le l)) hc
  omega

/-! ### The self-reader and the missing factor -/

/-- The fifteen letters from site 4 on, apart from 1 and 2. -/
def A13 : Finset ℕ := insert 99 A12

lemma letters_A13 {i : ℕ} (hi : 4 ≤ i) : w i ∈ A13 := by
  obtain ⟨n, h1, h2⟩ := exists_band h h0 hi
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact (by decide : PL ∪ NL ⊆ A13) ((big_band h h0 j).1.union i h1 h2)
  · exact (by decide : PS ∪ NS ⊆ A13) ((small_band h h0 j).union i h1 h2)

theorem selfReader_D : SelfReader w := by
  refine h.selfReader fun x => ?_
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := start_D h h0
  rcases Nat.lt_or_ge x 4 with hx | hx
  · interval_cases x
    · rw [w1, h0]; decide
    · rw [w2, w1]; decide
    · rw [w3, w2]; decide
    · rw [w4, w3]; decide
  · have key : ∀ a ∈ A13, ∀ b ∈ A13, ∀ s : ZMod 2, fD a (s + 1) ≠ fD b s := by decide
    have := key _ (letters_A13 h h0 (show 4 ≤ x + 1 by omega)) _ (letters_A13 h h0 hx) (x : ZMod 2)
    simpa using this

omit h h0 in
/-- A block of equal letters between two other letters is a run. -/
lemma run_of_block (hw : SelfReader w) {i n c : ℕ} (hn : 0 < n) (h1 : w i ≠ c) (h2 : ∀ j < n, w (i + 1 + j) = c)
    (h3 : w (i + 1 + n) ≠ c) : ∃ x, psum w x = i + 1 ∧ w x = n := by
  obtain ⟨x, h4, h5⟩ := exists_run hw.1 (i + 1)
  have hP := psum_lt hw.1 (Nat.lt_succ_self x)
  simp only [Nat.succ_eq_add_one] at hP
  have c0 : w (i + 1) = c := h2 0 hn
  have cx : w (psum w x) = c := by rw [← hw.2.1 x _ h4 h5, c0]
  have e : psum w x = i + 1 := by
    by_contra hne
    exact h1 (by rw [hw.2.1 x i (by omega) (by omega), cx])
  refine ⟨x, e, ?_⟩
  have e2 := psum_succ (w := w) x
  rcases Nat.lt_trichotomy (w x) n with h6 | h6 | h6
  · have := hw.2.2 x
    rw [cx, e2, e, h2 _ h6] at this
    exact absurd rfl this
  · exact h6
  · exact absurd (by rw [hw.2.1 x (i + 1 + n) (by omega) (by omega), cx]) h3

omit h h0 in
lemma Occurs.getD {v : List ℕ} (ho : Occurs w v) : ∃ i, ∀ j < v.length, w (i + j) = v.getD j 0 := by
  obtain ⟨i, hi⟩ := ho
  refine ⟨i, fun j hj => ?_⟩
  rw [List.getD_eq_getElem _ _ hj]
  conv_rhs => rw [List.getElem_of_eq hi hj]
  simp

/-- The factor `5 3^90 5^75 3^75 5`. -/
def missing : List ℕ := 5 :: (List.replicate 90 3 ++ (List.replicate 75 5 ++ (List.replicate 75 3 ++ [5])))

theorem omits_D : ¬ Occurs w missing := by
  intro ho
  obtain ⟨i, hi⟩ := ho.getD
  have hw := selfReader_D h h0
  have len : missing.length = 242 := rfl
  rw [len] at hi
  have m0 : missing.getD 0 0 = 5 := rfl
  have m1 : ∀ j < 90, missing.getD (1 + j) 0 = 3 := by decide
  have m2 : ∀ j < 75, missing.getD (91 + j) 0 = 5 := by decide
  have m3 : missing.getD 166 0 = 3 := by decide
  obtain ⟨x, e1, e2⟩ := run_of_block hw (i := i) (n := 90) (c := 3) (by norm_num)
    (by rw [show i = i + 0 from rfl, hi 0 (by norm_num), m0]; norm_num)
    (fun j hj => by rw [add_assoc, hi _ (by omega), m1 j hj])
    (by rw [add_assoc, hi _ (by norm_num)]; exact fun e => by rw [m2 0 (by norm_num)] at e; norm_num at e)
  obtain ⟨y, e3, e4⟩ := run_of_block hw (i := i + 90) (n := 75) (c := 5) (by norm_num)
    (by rw [hi _ (by norm_num), show 90 = 1 + 89 from rfl, m1 89 (by norm_num)]; norm_num)
    (fun j hj => by rw [show i + 90 + 1 + j = i + (91 + j) by ring, hi _ (by omega), m2 j hj])
    (by rw [show i + 90 + 1 + 75 = i + 166 by ring, hi _ (by norm_num), m3]; decide)
  have hy : y = x + 1 := (psum_lt h.1).injective (by rw [e3, psum_succ, e1, e2])
  subst hy
  -- the run of 75 letters has an odd index
  have odd : (x + 1) % 2 = 1 := by
    have := h.at_start (x + 1)
    rw [e3, e4, show i + 90 + 1 = i + (91 + 0) by ring, hi _ (by norm_num), m2 0 (by norm_num), fD_nat] at this
    by_contra hne
    rw [show (x + 1) % 2 = 0 by omega] at this
    revert this; decide
  -- but a run of the letter 75 starts at an even cut
  obtain ⟨t, h1, h2⟩ := exists_run h.1 (x + 1)
  have ht : w t = 3 ∧ t % 2 = 0 := by
    have h3 := h.2 t _ h1 h2
    rw [e4] at h3
    rcases Nat.lt_or_ge t 4 with h4 | h4
    · obtain ⟨w1, w2, w3, -⟩ := start_D h h0
      interval_cases t
      · rw [h0] at h3; exact absurd h3 (by decide)
      · rw [w1] at h3; exact absurd h3 (by decide)
      · rw [w2] at h3; exact absurd h3 (by decide)
      · rw [w3] at h3; exact absurd h3 (by decide)
    · have key : ∀ a ∈ A13, ∀ s : ZMod 2, 75 = fD a s → a = 3 ∧ s = 0 := by decide
      obtain ⟨k1, k2⟩ := key _ (letters_A13 h h0 h4) _ h3
      exact ⟨k1, by have := (ZMod.natCast_eq_natCast_iff' t 0 2).mp (by simpa using k2); simpa using this⟩
  have h75 : fD (w t) t = 75 := by
    rw [ht.1, fD_nat, ht.2]; rfl
  have start : psum w t = x + 1 := by
    by_contra hne
    have := h.2 t x (by omega) (by omega)
    dsimp only at this
    rw [e2, h75] at this; norm_num at this
  have ht4 : 4 ≤ t := by
    by_contra hne
    obtain ⟨w1, w2, w3, -⟩ := start_D h h0
    have h5 := ht.1
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> omega
  obtain ⟨n, h5, h6⟩ := exists_band h h0 ht4
  have hn := (((band_letters h h0 n).2.2 t h5 h6).1).mp (by rw [ht.1]; decide)
  obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
  have := (level_small h h0 h5 h6.le).2.1
  omega

theorem allowed_D : Allowed (fun a x => fD a x) w missing := by
  obtain ⟨-, -, -, w4, w5, p4, p5, p6⟩ := start_D h h0
  have c4 : ∀ i, 6 ≤ i → i < 51 → w i = 3 := fun i h1 h2 => by
    rw [h.2 4 i (by omega) (by rw [show 4 + 1 = 5 from rfl]; omega), w4]; rfl
  have p7 : psum w 7 = 153 := by rw [psum_succ, p6, c4 6 (by norm_num) (by norm_num)]
  have p8 : psum w 8 = 156 := by rw [psum_succ, p7, c4 7 (by norm_num) (by norm_num)]
  have p9 : psum w 9 = 159 := by rw [psum_succ, p8, c4 8 (by norm_num) (by norm_num)]
  have c7 : ∀ i, 153 ≤ i → i < 156 → w i = 90 := fun i h1 h2 => by
    rw [h.2 7 i (by omega) (by rw [show 7 + 1 = 8 from rfl]; omega), c4 7 (by norm_num) (by norm_num)]; rfl
  have c8 : ∀ i, 156 ≤ i → i < 159 → w i = 75 := fun i h1 h2 => by
    rw [h.2 8 i (by omega) (by rw [show 8 + 1 = 9 from rfl]; omega), c4 8 (by norm_num) (by norm_num)]; rfl
  refine ⟨[90, 90, 75, 75, 75], 1, ⟨154, ?_⟩, List.replicate 89 5, List.replicate 74 5, by decide +kernel⟩
  simp [List.range_succ, c7 154, c7 155, c8 156, c8 157, c8 158]

/-- All letters of the action occur. -/
theorem letters_occur : (A12 : Set ℕ) ⊆ Set.range w := by
  obtain ⟨-, -, -, w4, w5, p4, p5, p6⟩ := start_D h h0
  let Both : ℕ → Prop := fun a => ∀ s : ZMod 2, ∃ x : ℕ, (x : ZMod 2) = s ∧ w x = a
  have step : ∀ a, 2 ≤ a → Both a → ∀ s, Both (fD a s) := by
    intro a ha hb s t
    obtain ⟨x, rfl, h2⟩ := hb s
    have e := psum_succ (w := w) x
    have a0 := h.2 x (psum w x) le_rfl (by omega)
    have a1 := h.2 x (psum w x + 1) (by omega) (by omega)
    rw [h2] at a0 a1
    have : ∀ u t : ZMod 2, u = t ∨ u + 1 = t := by decide
    rcases this (psum w x : ZMod 2) t with q | q
    · exact ⟨_, q, a0⟩
    · exact ⟨_, by push_cast; exact q, a1⟩
  have two : ∀ (x a : ℕ), w x = a → w (x + 1) = a → Both a := fun x a h1 h2 t => by
    have : ∀ u t : ZMod 2, u = t ∨ u + 1 = t := by decide
    rcases this (x : ZMod 2) t with q | q
    · exact ⟨_, q, h1⟩
    · exact ⟨_, by push_cast; exact q, h2⟩
  have b3 : Both 3 := two 6 3 (by rw [h.2 4 6 (by omega) (by rw [show 4 + 1 = 5 from rfl]; omega), w4]; rfl)
    (by rw [h.2 4 7 (by omega) (by rw [show 4 + 1 = 5 from rfl]; omega), w4]; rfl)
  have b11 : Both 11 := two 51 11 (by rw [h.2 5 51 (by omega) (by rw [show 5 + 1 = 6 from rfl]; omega), w5]; rfl)
    (by rw [h.2 5 52 (by omega) (by rw [show 5 + 1 = 6 from rfl]; omega), w5]; rfl)
  have b75 : Both 75 := step 3 (by norm_num) b3 0
  have b90 : Both 90 := step 3 (by norm_num) b3 1
  have b5 : Both 5 := step 75 (by norm_num) b75 1
  have b27 : Both 27 := step 11 (by norm_num) b11 0
  have b18 : Both 18 := step 11 (by norm_num) b11 1
  have b9 : Both 9 := step 27 (by norm_num) b27 0
  have fin : ∀ a, Both a → a ∈ Set.range w := fun a ha => by
    obtain ⟨x, -, hx⟩ := ha 0; exact ⟨x, hx⟩
  intro a ha
  have ha' : a ∈ A12 := ha
  simp only [A12, mem_insert, mem_singleton] at ha'
  rcases ha' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fin _ b3, fin _ b5, fin _ b9, fin _ b11, fin _ b75, fin _ b90, fin _ (step 5 (by norm_num) b5 0),
    fin _ (step 5 (by norm_num) b5 1), fin _ (step 9 (by norm_num) b9 0), fin _ (step 9 (by norm_num) b9 1),
    fin _ b27, fin _ b18]

/-- The two equal columns of the first small band. -/
theorem example_46_62 : SameCol w 46 62 ∧ X w 46 = 440 ∧ X w 62 = 440 := by
  obtain ⟨-, -, -, w4, w5, p4, p5, p6⟩ := start_D h h0
  have b1 : B w 1 = 6 := p4
  have b2 : B w (1 + 1) = 150 := by rw [B_succ, b1, p6]
  have x6 : X w 6 = 0 := by have := (B_even h h0 1).2; rwa [b1] at this
  have c4 : ∀ i, 6 ≤ i → i < 51 → w i = 3 := fun i h1 h2 => by
    rw [h.2 4 i (by omega) (by rw [show 4 + 1 = 5 from rfl]; omega), w4]; rfl
  have c5 : ∀ i, 51 ≤ i → i < 150 → w i = 11 := fun i h1 h2 => by
    rw [h.2 5 i (by omega) (by rw [show 5 + 1 = 6 from rfl]; omega), w5]; rfl
  have up : ∀ n ≤ 45, X w (6 + n) = 11 * n := by
    intro n hn
    induction n with
    | zero => simpa using x6
    | succ n ih =>
      rw [← add_assoc, X_succ, ih (by omega), c4 _ (by omega) (by omega), show st 3 = 11 from rfl]; push_cast; ring
  have down : ∀ n ≤ 99, X w (51 + n) = 495 - 5 * n := by
    intro n hn
    induction n with
    | zero => simpa using up 45 le_rfl
    | succ n ih =>
      rw [← add_assoc, X_succ, ih (by omega), c5 _ (by omega) (by omega), show st 11 = -5 from rfl]; push_cast; ring
  have a1 : X w 46 = 440 := up 40 (by norm_num)
  have a2 : X w 62 = 440 := down 11 (by norm_num)
  exact ⟨column_of_level h h0 (n := 1) (n' := 1) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    (a1.trans a2.symm), a1, a2⟩

omit h h0 in
/-- **Theorem D, the word.** Exactly one word starts with 2 and has runs whose colours are given by the rule `fD`,
from the parent letter and the parity of its index. -/
theorem theorem_D : ∃! w : ℕ → ℕ, w 0 = 2 ∧ RD w := by
  obtain ⟨w, h1, h2⟩ := exists_D
  exact ⟨w, ⟨h2, h1⟩, fun w' h' => h'.2.unique h1 (h'.1.trans h2.symm) (by rw [h'.1])⟩

/-- **Theorem D, its properties.** The word is a self-reader; its letter moves carry columns to columns and are
transitive at every binary depth; it misses an allowed factor; equal columns recur without end, but two copies of a
nonempty word of length `l` that start at equal columns are more than `2 l` apart; there is no marked square. -/
theorem theorem_D' : SelfReader w ∧
    (∀ d x, col 2 (psum w) d (x + 1) = mv fD d (w x) (col 2 (psum w) d x)) ∧
    (∀ d, Transitive fD (Set.range w) d) ∧
    (Allowed (fun a x => fD a x) w missing ∧ ¬ Occurs w missing) ∧
    (∀ N, ∃ z ≥ N, ∃ z' > z, SameCol w z z') ∧
    (∀ z z' l, 0 < l → z < z' → SameCol w z z' → (∀ i < l, w (z + i) = w (z' + i)) → 2 * l < z' - z) ∧
    ¬ ∃ z l, 0 < l ∧ (∀ i < l, w (z + i) = w (z + l + i)) ∧ ∀ i ≤ l, SameCol w (z + i) (z + l + i) :=
  ⟨selfReader_D h h0, fun d x => Rule.col_succ (f := fD) h d x,
    fun d => (transitive_D d).mono (letters_occur h h0), ⟨allowed_D h h0, omits_D h h0⟩,
    fun N => ⟨B w N, (B_strictMono h h0).le_apply, B w (N + 1), B_strictMono h h0 (Nat.lt_succ_self N),
      boundary_columns h h0 _ _⟩,
    fun _ _ _ hl hlt hs hc => separation h h0 hl hlt hs hc,
    fun ⟨_, _, hl, hc, hm⟩ => no_marked_square h h0 hl hc hm⟩

end

end Imitations.Internal
