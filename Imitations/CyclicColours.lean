module

public import Imitations.SelfReading

@[expose] public section

/-!
# Theorem B: the self-reader with cyclic colours 3, 4, 2, 1

Its letter moves are transitive on all finite columns modulo 4, and it omits the allowed factor 21134.
-/

namespace Imitations.Internal

/-- The cyclic order `3, 4, 2, 1`. -/
def cB (s : ZMod 4) : ℕ := if s = 0 then 3 else if s = 1 then 4 else if s = 2 then 2 else 1

lemma cB_nat (x : ℕ) : cB x = if x % 4 = 0 then 3 else if x % 4 = 1 then 4 else if x % 4 = 2 then 2 else 1 := by
  have h : (x : ZMod 4) = ((x % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod x 4).symm
  have h4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
  rw [h]
  generalize x % 4 = r at h4
  interval_cases r <;> decide

/-- The rule of Theorem B: run `x` has colour `3, 4, 2, 1` in turn. -/
abbrev RB : (ℕ → ℕ) → Prop := Rule fun _ x => cB x

lemma cB_pos (s : ZMod 4) : 0 < cB s := by revert s; decide

theorem exists_B : ∃ w, RB w ∧ w 0 = 3 := by
  obtain ⟨w, h1, h2, h3⟩ := exists_reader (fun _ x => cB x) [3, 3, 3] 1 (fun _ _ => cB_pos _) (by decide)
    (by decide) (by decide)
  have h0 : w 0 = 3 := h1 0 (by decide)
  refine ⟨w, ⟨h2, fun x i h4 h5 => ?_⟩, h0⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have hi : i < 3 := by simpa [psum_succ, h0] using h5
    rw [h1 i hi]
    change [3, 3, 3][i] = cB ((0 : ℕ) : ZMod 4)
    clear h4 h5
    revert hi; revert i; decide
  · exact h3 x hx i h4 h5

variable {w : ℕ → ℕ} (h : RB w)
include h

lemma zero_B : w 0 = 3 := h.2 0 0 le_rfl (by rw [psum_succ]; have := h.1 0; simpa using this)

lemma selfReader_B : SelfReader w := by
  refine h.selfReader fun x => ?_
  have : ∀ s : ZMod 4, cB (s + 1) ≠ cB s := by decide
  simpa using this x

/-- `P(i)` is odd whenever `i` is odd. -/
lemma odd_B : ∀ i, i % 2 = 1 → psum w i % 2 = 1 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨x, h1, h2⟩ := exists_run' h.1 (i := i) (by omega)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h1
    rw [psum_succ] at h2
    have e := h.psum_add (x := x) (r := r + 1) (by omega)
    rw [cB_nat] at e
    rw [add_assoc] at hi ⊢
    have hx := le_psum h.1 x
    rcases Nat.eq_zero_or_pos x with rfl | hpos
    · simp at e hi ⊢; omega
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_lt hpos
    rw [zero_add] at *
    have hy := le_psum h.1 y
    have e' := h.psum_add (x := y) le_rfl
    rw [← psum_succ, cB_nat] at e'
    have e1 := psum_succ (w := w) y
    have hwy := h.1 y
    have a1 := ih (y + 1) (by omega)
    have a2 := ih (psum w (y + 1)) (by omega)
    have a3 := ih y (by omega)
    have a4 := ih (psum w y) (by omega)
    have h4 : (y + 1) % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have c : (y + 1) % 4 = 0 ∨ (y + 1) % 4 = 1 ∨ (y + 1) % 4 = 2 ∨ (y + 1) % 4 = 3 := by omega
    rcases c with c | c | c | c
    · have c' : y % 4 = 3 := by omega
      simp only [c, c'] at e e'
      norm_num at e e'
      omega
    · simp only [c] at e
      norm_num at e
      omega
    · have c' : y % 4 = 1 := by omega
      simp only [c, c'] at e e'
      norm_num at e e'
      omega
    · simp only [c] at e
      norm_num at e
      omega

/-- The factor `21134` does not occur. -/
theorem omits_B : ¬ Occurs w [2, 1, 1, 3, 4] := by
  rintro ⟨i, hi⟩
  have hi : w i = 2 ∧ w (i + 1) = 1 ∧ w (i + 2) = 1 ∧ w (i + 3) = 3 ∧ w (i + 4) = 4 := by
    simp [List.range_succ] at hi; tauto
  obtain ⟨a0, a1, a2, a3, a4⟩ := hi
  obtain ⟨x, h1, h2⟩ := exists_run h.1 (i + 1)
  have col : ∀ {y j}, psum w y ≤ j → j < psum w (y + 1) → w j = _ := fun {y j} p q =>
    (h.2 y j p q).trans (cB_nat y)
  have hx : x % 4 = 3 := by
    have := col h1 h2; rw [a1] at this; split_ifs at this <;> omega
  have p0 : psum w x = i + 1 := by
    by_contra hne
    have := col (y := x) (j := i) (by omega) (by omega)
    rw [a0, hx] at this; norm_num at this
  have p1' := psum_lt h.1 (Nat.lt_succ_self (x + 1))
  have p2' := psum_lt h.1 (Nat.lt_succ_self (x + 2))
  have p1 : psum w (x + 1) = i + 3 := by
    have q1 : i + 2 < psum w (x + 1) := by
      by_contra hne
      have := col (y := x + 1) (j := i + 2) (by omega) (by simp only [Nat.succ_eq_add_one] at p1'; omega)
      rw [a2, show (x + 1) % 4 = 0 by omega] at this; norm_num at this
    by_contra hne
    have := col (y := x) (j := i + 3) (by omega) (by omega)
    rw [a3, hx] at this; norm_num at this
  have p2 : psum w (x + 2) = i + 4 := by
    by_contra hne
    have := col (y := x + 1) (j := i + 4) (by omega) (by
      simp only [Nat.succ_eq_add_one] at p1'
      change _ < psum w (x + 2)
      change psum w (x + 1) < psum w (x + 2) at p1'
      omega)
    rw [a4, show (x + 1) % 4 = 0 by omega] at this; norm_num at this
  have o1 := odd_B h x (by omega)
  have o2 := odd_B h (x + 2) (by omega)
  omega

/-- The factor `21134` is allowed. -/
theorem allowed_B : Allowed (fun _ x => cB x) w [2, 1, 1, 3, 4] := by
  have h0 := zero_B h
  have p1 : psum w 1 = 3 := by rw [psum_succ, h0]; rfl
  have w1 : w 1 = 3 := h.2 0 1 (by simp) (by rw [p1]; norm_num)
  have w2 : w 2 = 3 := h.2 0 2 (by simp) (by rw [p1]; norm_num)
  have p2 : psum w 2 = 6 := by rw [psum_succ, p1, w1]
  have p3 : psum w 3 = 9 := by rw [psum_succ, p2, w2]
  have w3 : w 3 = 4 := h.2 1 3 p1.le (by rw [p2]; norm_num)
  have p4 : psum w 4 = 13 := by rw [psum_succ, p3, w3]
  have w7 : w 7 = 2 := h.2 2 7 (by rw [p2]; norm_num) (by rw [p3]; norm_num)
  have w8 : w 8 = 2 := h.2 2 8 (by rw [p2]; norm_num) (by rw [p3]; norm_num)
  have w9 : w 9 = 1 := h.2 3 9 p3.le (by rw [p4]; norm_num)
  have w10 : w 10 = 1 := h.2 3 10 (by rw [p3]; norm_num) (by rw [p4]; norm_num)
  exact ⟨[2, 2, 1, 1], 2, ⟨7, by simp [List.range_succ, w7, w8, w9, w10]⟩, by decide⟩

omit h in
/-- **Theorem B.** There is exactly one word whose runs have the colours `3, 4, 2, 1` in turn
and its own letters as lengths; it starts with 3. It is a self-reader. Its letter moves are transitive on all finite columns modulo 4,
and they carry the column of each cut to the column of the next. It omits the allowed factor `21134`. -/
theorem theorem_B : ∃! w : ℕ → ℕ, RB w := by
  obtain ⟨w, h1, h2⟩ := exists_B
  exact ⟨w, h1, fun w' h' => h'.unique h1 ((zero_B h').trans h2.symm) (by rw [zero_B h']; norm_num)⟩

theorem theorem_B' :
    SelfReader w ∧ (∀ d x, col 4 (psum w) d (x + 1) = mv (fun _ => cB) d (w x) (col 4 (psum w) d x)) ∧
      (∀ d, Transitive (fun _ => cB) (Set.range cB) d) ∧ (Set.range cB = {3, 4, 2, 1}) ∧
      Allowed (fun _ x => cB x) w [2, 1, 1, 3, 4] ∧ ¬ Occurs w [2, 1, 1, 3, 4] := by
  refine ⟨selfReader_B h, fun d x => Rule.col_succ (f := fun _ => cB) h d x,
    cyclic cB (a := 1) ⟨3, by decide⟩ ⟨2, by decide⟩, ?_, allowed_B h, omits_B h⟩
  ext a
  constructor
  · rintro ⟨s, rfl⟩; revert s; decide
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩]

end Imitations.Internal
