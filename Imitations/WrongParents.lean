module

public import Imitations.Spelling

@[expose] public section

/-!
# The low factor after a high piece, and incorrect children

The word is completed after the low factor by its own rule. In a high piece, one parent in every 510 consecutive ones has
incorrect children: two equal blocks at distance 420 have their children at distance 633, which is not a multiple of 210.
-/

namespace Imitations.Internal

open Finset

variable {w v : ℕ → ℕ} {s o : ℕ} {x : ℕ → Bool}

/-- The parent `y` has the prescribed children. -/
def Right (w : ℕ → ℕ) (y : ℕ) : Prop := ∀ i, psum w y ≤ i → i < psum w (y + 1) → w i = 1 + y % 2

lemma Right.congr {c y : ℕ} (h : ∀ i < c, w i = v i) (hy : y < c) (hc : psum w (y + 1) ≤ c) (hR : Right w y) :
    Right v y := by
  intro i h1 h2
  have e1 : psum w y = psum v y := psum_congr fun i hi => h i (by omega)
  have e2 : psum w (y + 1) = psum v (y + 1) := psum_congr fun i hi => h i (by omega)
  rw [← h i (by omega)]
  exact hR i (by omega) (by omega)

/-! ### The low factor -/

/-- Completion of a word by the low factor and then by its own rule. -/
theorem exists_low (h12 : ∀ i, v i = 1 ∨ v i = 2) {z : ℕ → ℕ} {K c : ℕ} (hs : psum v c = c + (420 * K + 421)) :
    ∃ w : ℕ → ℕ, (∀ i, w i = 1 ∨ w i = 2) ∧ (∀ i < c, w i = v i) ∧ (∀ i < 420 * K + 421, w (c + i) = cw (lowc z K) (54 + i)) ∧
      ∀ M, Exact w c M := by
  set seed : List ℕ := win v 0 c ++ win (cw (lowc z K)) 54 (420 * K + 421) with hseed
  have hlen : seed.length = c + (420 * K + 421) := by rw [hseed, List.length_append, length_win, length_win]
  have hsum : ∀ n a, (win v a n).sum = ∑ j ∈ range n, v (a + j) := by
    intro n
    induction n with
    | zero => intro a; rfl
    | succ n ih =>
      intro a
      rw [win, List.sum_cons, ih, sum_range_succ', add_comm, add_zero]
      congr 1; exact sum_congr rfl fun j _ => by congr 1; ring
  have hmem : ∀ a ∈ seed, a = 1 ∨ a = 2 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    rw [← List.getD_eq_getElem _ 0, hseed]
    rcases Nat.lt_or_ge i c with h | h
    · rw [List.getD_append _ _ _ _ (by rwa [length_win]), getD_win h]; exact h12 _
    · rw [List.getD_append_right _ _ _ _ (by rwa [length_win]), length_win, getD_win (by omega)]; exact cw_12 _ _
  obtain ⟨w, h1, h2, h3⟩ := exists_reader (fun _ x => 1 + x % 2) seed c (fun _ _ => by omega) (by omega)
    (by rw [hseed, List.take_left' (length_win ..), hsum, ← hseed, hlen, ← hs]
        exact sum_congr rfl fun j _ => by rw [zero_add])
    fun a ha => by rcases hmem a ha with h | h <;> omega
  have hE : ∀ M, Exact w c M := fun M x hx _ i hi1 hi2 => h3 x hx i hi1 hi2
  have ha : ∀ i < c, w i = v i := fun i hi => by
    rw [h1 i (by omega), ← List.getD_eq_getElem _ 0, hseed, List.getD_append _ _ _ _ (by rwa [length_win]),
      getD_win hi, zero_add]
  refine ⟨w, fun i => ?_, ha, fun i hi => ?_, hE⟩
  · rcases Nat.lt_or_ge i seed.length with h | h
    · rw [h1 i h]; exact hmem _ (List.getElem_mem _)
    · obtain ⟨y, hy1, hy2⟩ := exists_run h2 i
      have hy : c ≤ y := by
        by_contra hc
        have h5 := psum_mono (w := w) (show y + 1 ≤ c by omega)
        have h6 : psum w c = psum v c := psum_congr ha
        omega
      rw [hE (y + 1) y hy (by omega) i hy1 hy2]; omega
  · rw [h1 (c + i) (by omega), ← List.getD_eq_getElem _ 0, hseed,
      List.getD_append_right _ _ _ _ (by rw [length_win]; omega), length_win, Nat.add_sub_cancel_left, getD_win hi]

/-- The sum of the low factor. -/
lemma low_sum {z : ℕ → ℕ} (hz : ∀ i, z i = 1 ∨ z i = 6 ∨ z i = 11) (K : ℕ) :
    ∑ j ∈ range (420 * K + 421), cw (lowc z K) (54 + j) ≤ 625 * K + 683 := by
  obtain ⟨b2, b13, b1, b6, b11, _⟩ := bs_vals
  have hz' : ∀ i, bs (z i) = 313 := fun i => by
    rcases hz i with h | h | h
    · rw [h, b1]
    · rw [h, b6]
    · rw [h, b11]
  have h13 : ∀ j ≤ K, lowc z K (2 * j + 1) = 13 := fun j hj => by
    rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have key : ∀ j ≤ K, psum (cw (lowc z K)) (210 * (2 * j + 1)) = 315 + 625 * j := by
    intro j
    induction j with
    | zero => intro _; rw [mul_zero, psum_block, lowc_zero, b2, mul_zero, psum_zero]
    | succ j ih =>
      intro hj
      rw [psum_block, show 2 * (j + 1) = 2 * j + 1 + 1 by ring, psum_block, ih (by omega), h13 j (by omega), b13,
        lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), hz']
      ring
  have h1 := key K le_rfl
  have h2 := psum_block (lowc z K) (2 * K + 1)
  rw [h13 K le_rfl, b13, h1] at h2
  have h3 := (psum_bounds (cw_12 (lowc z K)) (210 * (2 * K + 1 + 1)) 55).2
  have h4 := psum_add (cw (lowc z K)) 54 (420 * K + 421)
  have h5 := le_psum12 (cw_12 (lowc z K)) 54
  have h6 : 210 * (2 * K + 1 + 1) + 55 = 54 + (420 * K + 421) := by ring
  rw [h6] at h3
  omega

/-! ### Incorrect children -/

/-- One of 510 consecutive parents in a high piece has incorrect children. -/
theorem exists_wrong (h12 : ∀ i, w i = 1 ∨ w i = 2) {q X : ℕ} (hX : s + 420 * q = X + o) (hs : s ≤ X)
    (h1 : x q = false) (h2 : x (q + 1) = false) : ∃ y, X ≤ y ∧ y < X + 510 ∧ ¬ Right (hi w s o x) y := by
  by_contra hno
  push Not at hno
  set v := hi w s o x with hv
  have hv12 : ∀ i, v i = 1 ∨ v i = 2 := hi_12 h12
  have e1 : Exact v X (X + 90) := fun y a b => hno y a (by omega)
  have e2 : Exact v (X + 420) (X + 420 + 90) := fun y a b => hno y (by omega) (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have ht : o + t = 420 * q := by omega
  have hl : ∀ j < 90, v (s + t + 420 + j) = v (s + t + j) := by
    intro j hj
    rw [show s + t + 420 + j = s + (t + 420 + j) by ring, add_assoc s t j, hv, hi_ge, hi_ge,
      show o + (t + 420 + j) = 210 * (2 * (q + 1)) + j by omega, show o + (t + j) = 210 * (2 * q) + j by omega,
      cw_at (by omega), cw_at (by omega), hc_even, hc_even, h1, h2]
  have hP : psum v (s + t + 420) = psum v (s + t) + 633 := by
    have a1 := hi_psum (w := w) (s := s) (o := o) (x := x) t
    have a2 := hi_psum (w := w) (s := s) (o := o) (x := x) (t + 420)
    have a3 := high_sum x q
    have a4 := high_sum x (q + 1)
    have a5 : cnt x (q + 1) = cnt x q + bif x q then 1 else 0 := sum_range_succ _ _
    rw [h1, Bool.cond_false] at a5
    rw [show o + (t + 420) = 420 * (q + 1) by omega, ← add_assoc s] at a2
    rw [ht] at a1
    rw [← hv] at a1 a2
    omega
  have hL : psum v (s + t + 420 + 90) - psum v (s + t + 420) = psum v (s + t + 90) - psum v (s + t) := by
    rw [psum_add v (s + t + 420), psum_add v (s + t) 90, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    exact sum_congr rfl fun j hj => hl j (mem_range.1 hj)
  have hw : win v (s + t + 420) 90 = win v (s + t) 90 := by
    refine List.ext_getElem (by rw [length_win, length_win]) fun u h6 h7 => ?_
    rw [length_win] at h6
    rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h6, getD_win h6, hl u h6]
  have k1 := win_ex e1
  have k2 := win_ex e2
  rw [hL, hP, hw, show (s + t + 420) % 2 = (s + t) % 2 by omega, ← k1] at k2
  have hb := (psum_bounds hv12 (s + t) 90).1
  have hge := le_psum12 hv12 (s + t)
  obtain ⟨u, hu⟩ : ∃ u, psum v (s + t) = s + u := ⟨psum v (s + t) - s, by omega⟩
  have hsync := cw_sync (c := hc x) (c' := hc x) (i := o + u) (i' := o + u + 633) (hc_pair _ _) (hc_pair _ _)
    fun j hj => by
      have h7 : (win v (psum v (s + t) + 633) _).getD j 0 = (win v (psum v (s + t)) _).getD j 0 :=
        congrArg (fun l => l.getD j 0) k2
      rw [getD_win (by omega), getD_win (by omega), hu, show s + u + 633 + j = s + (u + 633 + j) by ring,
        add_assoc s u j, hv, hi_ge, hi_ge] at h7
      rw [add_assoc o u j, ← h7]; congr 1; ring
  omega

lemma le_count {p : ℕ → Prop} [DecidablePred p] {A R M : ℕ} (h : ∀ i < R, ∃ y, A + 840 * i ≤ y ∧ y < A + 840 * (i + 1) ∧ p y)
    (hM : A + 840 * R ≤ M) : R ≤ ((range M).filter p).card := by
  induction R generalizing M with
  | zero => omega
  | succ R ih =>
    have h1 := ih (fun i hi => h i (by omega)) (M := A + 840 * R) le_rfl
    obtain ⟨y, h2, h3, h4⟩ := h R (by omega)
    have : insert y ((range (A + 840 * R)).filter p) ⊆ (range M).filter p := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact mem_filter.2 ⟨mem_range.2 (by omega), h4⟩
      · have := mem_filter.1 ha
        exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 this.1; omega), this.2⟩
    have h5 := card_le_card this
    rw [card_insert_of_notMem fun ha => by have := mem_range.1 (mem_filter.1 ha).1; omega] at h5
    omega

end Imitations.Internal
