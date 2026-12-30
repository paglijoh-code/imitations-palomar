module

public import Imitations.Extend
public import Imitations.HighPiece
public import Imitations.Join

@[expose] public section

/-!
# A high piece after a splice
-/

namespace Imitations.Internal

open Finset

variable {w : ℕ → ℕ} {J : Set ℕ} {s o : ℕ} {x : ℕ → Bool}

/-- The word `w` up to the cut `s`, then the high word from its digit `o`. -/
def hi (w : ℕ → ℕ) (s o : ℕ) (x : ℕ → Bool) (i : ℕ) : ℕ := if i < s then w i else cw (hc x) (o + (i - s))

lemma hi_lt {i : ℕ} (h : i < s) : hi w s o x i = w i := ite_eq_left h

lemma hi_ge (t : ℕ) : hi w s o x (s + t) = cw (hc x) (o + t) := by
  rw [hi, ite_eq_right (by omega), Nat.add_sub_cancel_left]

lemma cw_12 (c : ℕ → ℕ) (i : ℕ) : cw c i = 1 ∨ cw c i = 2 := lt_12 _

lemma hi_12 (h12 : ∀ i, w i = 1 ∨ w i = 2) (i : ℕ) : hi w s o x i = 1 ∨ hi w s o x i = 2 := by
  unfold hi; split_ifs
  · exact h12 i
  · exact cw_12 _ _

lemma hc_letter {T : ℕ} (h : x (T / 420) = false) : cw (hc x) T = cw (hc fun _ => false) T := by
  obtain ⟨q, j, he, rfl⟩ : ∃ q e, e < 420 ∧ T = 420 * q + e := ⟨T / 420, T % 420, by omega, by omega⟩
  rw [show (420 * q + j) / 420 = q by omega] at h
  rcases Nat.lt_or_ge j 210 with h5 | h5
  · rw [show 420 * q + j = 210 * (2 * q) + j by ring, cw_at h5, cw_at h5, hc_even, hc_even, h]
  · rw [show 420 * q + j = 210 * (2 * q + 1) + (j - 210) by omega, cw_at (by omega), cw_at (by omega), hc_odd, hc_odd]

lemma hi_psum (t : ℕ) : psum (hi w s o x) (s + t) + psum (cw (hc x)) o = psum w s + psum (cw (hc x)) (o + t) := by
  have h1 : psum (hi w s o x) s = psum w s := psum_congr fun i hi => hi_lt hi
  rw [psum_add, psum_add (cw (hc x)), h1, sum_congr rfl fun j _ => hi_ge (w := w) (s := s) (o := o) (x := x) j]
  ring

/-- Each block 15 before the cut lowers the sum by one. -/
lemma hi_cmp (h0 : x 0 = false) (ho : o < 420) {t : ℕ} (h : x ((o + t) / 420) = false) :
    psum (hi w s o x) (s + t) + cnt x ((o + t) / 420) = psum (hi w s o fun _ => false) (s + t) := by
  have h1 := hi_psum (w := w) (s := s) (o := o) (x := x) t
  have h2 := hi_psum (w := w) (s := s) (o := o) (x := fun _ => false) t
  have h3 := high_cmp x (o + t) h
  have h4 := high_cmp x o (by rwa [Nat.div_eq_of_lt ho])
  rw [Nat.div_eq_of_lt ho, show cnt x 0 = 0 from rfl] at h4
  omega

lemma hi_lower (h12 : ∀ i, w i = 1 ∨ w i = 2) {t g d : ℕ} (h : o + t = 420 * g + d) :
    s + 633 * g ≤ psum (hi w s o x) (s + t) + cnt x g + 2 * o := by
  have h1 := hi_psum (w := w) (s := s) (o := o) (x := x) t
  have h2 := le_psum12 h12 s
  have h3 := high_sum x g
  have h4 := psum_mono (w := cw (hc x)) (show 420 * g ≤ o + t by omega)
  have h5 := psum_le12 (cw_12 (hc x)) o
  omega

/-- The first digit after a splice, for the two forms of the last four letters. -/
def Start (w : ℕ → ℕ) (s o : ℕ) : Prop :=
  o = 3 ∧ (∀ i < 4, w (s - 4 + i) = [1, 1, 2, 2].getD i 0) ∨ o = 17 ∧ ∀ i < 4, w (s - 4 + i) = [2, 2, 1, 1].getD i 0

lemma digits14 : (∀ i < 5, lt ((bk 14).testBit (3 + i)) = [1, 2, 1, 2, 2].getD i 0) ∧
    (∀ i < 5, lt ((bk 14).testBit (17 + i)) = [2, 1, 2, 1, 1].getD i 0) ∧
    (∀ i < 4, lt ((bk 14).testBit (11 + i)) = [1, 1, 2, 2].getD i 0) ∧
    (∀ i < 4, lt ((bk 14).testBit (110 + i)) = [1, 1, 2, 2].getD i 0) ∧
    ∀ i < 5, lt ((bk 2).testBit (54 + i)) = [1, 2, 1, 2, 2].getD i 0 := by decide +kernel

lemma getD_glue (a b : List ℕ) (ha : a.length = 4) (i : ℕ) :
    (a ++ b).getD i 0 = if i < 4 then a.getD i 0 else b.getD (i - 4) 0 := by
  split_ifs with h
  · exact List.getD_append _ _ _ _ (by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega), ha]

/-- Nine letters around a cut from the four before it and the five after it. -/
lemma win_glue {v : ℕ → ℕ} {c : ℕ} (hc : 4 ≤ c) {a b : List ℕ} (ha : a.length = 4) (hb : b.length = 5)
    (h1 : ∀ i < 4, v (c - 4 + i) = a.getD i 0) (h2 : ∀ i < 5, v (c + i) = b.getD i 0) : win v (c - 4) 9 = a ++ b := by
  have hl : (a ++ b).length = 9 := by rw [List.length_append]; omega
  have := win_of (w := v) (a := c - 4) (l := a ++ b) fun i hi => by
    rw [getD_glue a b ha]
    split_ifs with h
    · exact h1 i h
    · rw [← h2 _ (by omega)]; congr 1; omega
  rwa [hl] at this

theorem hi_joins (H : Joins w J) (hs : 4 ≤ s) (hJ : ∀ j ∈ J, 4 * j < s) (hS : Start w s o) (h0 : x 0 = false) :
    Joins (hi w s o x) (insert s J) := by
  refine H.extend (hi_12 H.h12) hs hJ (fun i hi => (hi_lt hi).symm) ?_ fun b => ?_
  · have e : ∀ d < 210, cw (hc x) d = lt ((bk 14).testBit d) := by
      intro d hd
      have := cw_at (c := hc x) (t := 2 * 0) hd
      rw [hc_even, h0, Bool.cond_false, mul_zero, mul_zero, zero_add] at this
      exact this
    obtain ⟨d1, d2, _⟩ := digits14
    rcases hS with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [win_glue hs (a := [1, 1, 2, 2]) (b := [1, 2, 1, 2, 2]) rfl rfl
        (fun i hi => by rw [hi_lt (by omega), h i hi]) fun i hi => by rw [hi_ge, e _ (by omega), d1 i hi]]
      decide
    · rw [win_glue hs (a := [2, 2, 1, 1]) (b := [2, 1, 2, 1, 1]) rfl rfl
        (fun i hi => by rw [hi_lt (by omega), h i hi]) fun i hi => by rw [hi_ge, e _ (by omega), d2 i hi]]
      decide
  · have := ((high_good x (o + b)).mono (Nat.zero_le o) le_rfl).shift (v := hi w s o x) (c := s) fun i =>
      (hi_ge i).symm
    exact this.mono le_rfl (by omega)

/-- The letters 1122 before the end of a high piece. -/
lemma hi_end {t g d : ℕ} (ht : 4 ≤ t) (hd : d = 15 ∨ d = 114) (h : o + t = 420 * g + d) (hg : x g = false) :
    ∀ i < 4, hi w s o x (s + t - 4 + i) = [1, 1, 2, 2].getD i 0 := by
  intro i hi'
  obtain ⟨_, _, d3, d4, _⟩ := digits14
  rw [show s + t - 4 + i = s + (t - 4 + i) by omega, hi_ge, show o + (t - 4 + i) = 210 * (2 * g) + (d - 4 + i) by omega,
    cw_at (by omega), hc_even, hg, Bool.cond_false]
  rcases hd with rfl | rfl
  · exact d3 i hi'
  · exact d4 i hi'

lemma low_start (z : ℕ → ℕ) (K : ℕ) : ∀ i < 5, cw (lowc z K) (54 + i) = [1, 2, 1, 2, 2].getD i 0 := by
  intro i hi
  have := cw_at (c := lowc z K) (t := 0) (o := 54 + i) (by omega)
  rw [mul_zero, zero_add, lowc_zero] at this
  rw [this]; exact digits14.2.2.2.2 i hi

end Imitations.Internal
