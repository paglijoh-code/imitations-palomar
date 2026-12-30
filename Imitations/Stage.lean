module

public import Imitations.WrongParents

@[expose] public section

/-!
# One stage of the construction

A word with an exact good tail is cut late, continued by a high piece up to the start of a row, by the low factor in that
row, and then by its own rule.
-/

namespace Imitations.Internal

open Finset Classical

variable {w : ℕ → ℕ} {J : Set ℕ} {n : ℕ}

/-- A word with joins, all of them at or before the cut `n`, and exact from `n` on. -/
structure Stage (w : ℕ → ℕ) (J : Set ℕ) (n : ℕ) : Prop where
  joins : Joins w J
  exact : ∀ M, Exact w n M
  le : ∀ j ∈ J, j ≤ n
  start : 32 ≤ row w 12

lemma Stage.good (S : Stage w J n) (M : ℕ) : Good w n M :=
  S.joins.good n M fun j hj h => absurd (S.le j hj) (by omega)

/-- The number of parents before `M` with incorrect children. -/
noncomputable def wrong (w : ℕ → ℕ) (M : ℕ) : ℕ := ((range M).filter fun y => ¬ Right w y).card

lemma Joins.row_unbounded (H : Joins w J) (h : 32 ≤ row w 12) (D : ℕ) : 32 + D ≤ row w (12 + D) := by
  induction D with
  | zero => exact h
  | succ D ih =>
    have := H.grow' (row w (12 + D))
    rw [show 12 + (D + 1) = 12 + D + 1 from rfl, row_succ]; omega

/-- The row that contains the parents of the site before a late cut. -/
lemma Joins.exists_row (H : Joins w J) (h : 32 ≤ row w 12) {s : ℕ} (hs : 2 < s) : ∃ l, row w l < s ∧ s ≤ row w (l + 1) := by
  have hex : ∃ l, s ≤ row w l := ⟨12 + s, by have := H.row_unbounded h s; omega⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := fun h0 => by rw [h0, row_zero] at h1; omega
  refine ⟨Nat.find hex - 1, not_le.1 (Nat.find_min hex (by omega)), ?_⟩
  rwa [show Nat.find hex - 1 + 1 = Nat.find hex by omega]

/-- The three letters 1, 6, 11 along the square-free word. -/
def z3 (i : ℕ) : ℕ := if tern i = 0 then 1 else if tern i = 1 then 6 else 11

lemma z3_mem (i : ℕ) : z3 i = 1 ∨ z3 i = 6 ∨ z3 i = 11 := by unfold z3; split_ifs <;> simp

lemma z3_sq (k i : ℕ) (hk : 0 < k) : ∃ u < k, z3 (i + u) ≠ z3 (i + u + k) :=
  tern_map (f := fun a => if a = 0 then 1 else if a = 1 then 6 else 11) (by decide) k i hk

lemma cnt_mid {a r b r' q : ℕ} (hab : a + r ≤ b) (h1 : a + r ≤ q) (h2 : q ≤ b) : cnt (two15 a r b r') q = r := by
  rw [cnt_two hab, min_eq_right h1, min_eq_right (show a ≤ q by omega), min_eq_left (show q ≤ b + r' by omega),
    min_eq_left h2]
  omega

lemma cnt_end {a r b r' q : ℕ} (hab : a + r ≤ b) (h : b + r' ≤ q) : cnt (two15 a r b r') q = r + r' := by
  rw [cnt_two hab, min_eq_right (show a + r ≤ q by omega), min_eq_right (show a ≤ q by omega), min_eq_right h,
    min_eq_right (show b ≤ q by omega)]
  omega

/-- The numbers of the stage: the choice of the blocks 15. -/
lemma choice {w : ℕ → ℕ} {s o p₀ p₁ T : ℕ} (ho : o = 3 ∨ o = 17) (h0 : s ≤ p₀) (h1 : p₀ + 200000 ≤ p₁)
    (h2 : p₁ + 200000 ≤ T) (hT : psum (hi w s o fun _ => false) p₁ = T)
    (hg : ∀ c, 4 * c ≤ 3 * psum (hi w s o fun _ => false) c + 8) :
    ∃ x : ℕ → Bool, ∃ c g d K, x 0 = false ∧ (∀ q, 420 * q ≤ o + (p₀ - s) → x q = false) ∧
      psum (hi w s o x) p₁ = c ∧ c % 2 = 0 ∧ T < c + 420 ∧ c ≤ T ∧ o + (c - s) = 420 * g + d ∧ (d = 15 ∨ d = 114) ∧ x g = false ∧
      cnt x g ≤ 840 ∧ psum (hi w s o x) c = c + (420 * K + 421) := by
  obtain ⟨d, hd, hpar⟩ : ∃ d, (d = 15 ∨ d = 114) ∧ (s + o + d) % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one (s + o) with h | h
    · exact ⟨114, .inr rfl, by omega⟩
    · exact ⟨15, .inl rfl, by omega⟩
  obtain ⟨r, g, hr, hg'⟩ : ∃ r g, r < 420 ∧ o + (T - s) = 420 * g + d + r :=
    ⟨(o + (T - s) - d) % 420, (o + (T - s) - d) / 420, by omega, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, T = c + r := ⟨T - r, by omega⟩
  set a := (o + (p₀ - s)) / 420 + 1 with ha
  set b := (o + (p₁ - s)) / 420 + 1 with hb
  set P := psum (hi w s o fun _ => false) c with hP
  have hPc := hg c
  rw [← hP] at hPc
  set r' := (P - r - c - 1) % 420 with hr'
  have hr'2 : r' < 420 := Nat.mod_lt _ (by omega)
  have hab : a + r ≤ b := by omega
  have x0 : two15 a r b r' 0 = false := two15_false hab (.inl (by omega))
  have hgb : b + r' ≤ g := by omega
  have xg : two15 a r b r' g = false := two15_false hab (.inr (.inr hgb))
  have c1 := hi_cmp (w := w) (s := s) (o := o) x0 (by omega) (t := p₁ - s)
    (two15_false hab (.inr (.inl ⟨by omega, by omega⟩)))
  have hcg : (o + (c - s)) / 420 = g := by omega
  have c2 := hi_cmp (w := w) (s := s) (o := o) x0 (by omega) (t := c - s) (by rwa [hcg])
  rw [show s + (p₁ - s) = p₁ by omega, hT, cnt_mid hab (by omega) (by omega)] at c1
  rw [show s + (c - s) = c by omega, ← hP, hcg, cnt_end hab hgb] at c2
  refine ⟨two15 a r b r', c, g, d, (P - r - r' - c - 421) / 420, x0,
    fun q hq => two15_false hab (.inl (by omega)), by omega, by omega, by omega, by omega, by omega, hd, xg, ?_, ?_⟩
  · rw [cnt_end hab hgb]; omega
  · omega

/-- The change of the mean across the low factor, in whole numbers. -/
lemma drop_arith {c m l K A : ℕ} (hl : l = 420 * K + 421) (hm : m = c + l) (h1 : 3 * c ≤ 2 * m) (hA : A ≤ 625 * K + 683)
    (hK : 15 ≤ K) : 1000 * (c * (m + A)) + c * m ≤ 1000 * m ^ 2 := by
  have h2 : 1000 * A + m ≤ 1500 * l := by omega
  have h3 : c * (1000 * A + m) ≤ c * (1500 * l) := Nat.mul_le_mul_left _ h2
  have h4 : 3 * c * (500 * l) ≤ 2 * m * (500 * l) := Nat.mul_le_mul_right _ h1
  have h5 : m ^ 2 = c * m + m * l := by rw [hm]; ring
  rw [h5]; nlinarith

/-- **One stage.** The new word agrees with the old one before `s`. The row that contains `s` has index `l` or `l + 1`,
and the word is exact from row `l + 22` on. The mean falls across that row, and many parents before `M` have incorrect
children. -/
theorem Stage.step (S : Stage w J n) (N : ℕ) : ∃ (w' : ℕ → ℕ) (J' : Set ℕ) (c s l M : ℕ), Stage w' J' c ∧ N ≤ s ∧ n < s ∧
    (∀ i < s, w' i = w i) ∧ J ⊆ J' ∧ (∀ j ∈ J', j ∈ J ∨ s ≤ j) ∧ row w' l < s ∧ s ≤ row w' (l + 1) ∧
    c = row w' (l + 22) ∧ 1000 * (c * psum w' (psum w' c)) + c * psum w' c ≤ 1000 * psum w' c ^ 2 ∧
    s ≤ M ∧ psum w' M ≤ c ∧ M ≤ 1000 * wrong w' M := by
  have h12 := S.joins.h12
  obtain ⟨s, hsN, hpat⟩ := exists_splice h12 S.exact S.good (N + 4 * n + 1000000)
  obtain ⟨o, hS⟩ : ∃ o, Start w s o := by
    rcases hpat with h | h
    · exact ⟨3, .inl ⟨rfl, h⟩⟩
    · exact ⟨17, .inr ⟨rfl, h⟩⟩
  have ho : o = 3 ∨ o = 17 := hS.imp And.left And.left
  have hJ : ∀ j ∈ J, 4 * j < s := fun j hj => by have := S.le j hj; omega
  have H0 := hi_joins (x := fun _ => false) S.joins (by omega) hJ hS rfl
  set v₀ := hi w s o fun _ => false with hv₀
  have a0 : ∀ i < s, w i = v₀ i := fun i hi => (hi_lt hi).symm
  have r12 : row w 12 ≤ s := (row_le h12 12).trans (by norm_num; omega)
  obtain ⟨l, hl1, hl2⟩ := S.joins.exists_row S.start (s := s) (by omega)
  have b0 := row_congr h12 a0 hl1.le
  have g0 := H0.row_grow (l := l + 1) (by rw [b0.2]; omega) 19
  rw [b0.2, show l + 1 + 19 = l + 20 by ring] at g0
  norm_num at g0
  have g1 := H0.grow' (row v₀ (l + 20))
  have g2 := H0.grow' (row v₀ (l + 21))
  have e21 : row v₀ (l + 21) = psum v₀ (row v₀ (l + 20)) := row_succ _
  rw [← e21] at g1
  set p₀ := row v₀ (l + 20) with hp₀
  set p₁ := row v₀ (l + 21) with hp₁
  have hp₀s : 69 * s ≤ p₀ := by omega
  obtain ⟨x, c, g, d, K, x0, xq, hc, hc2, hT1, hT2, hgd, hd, xg, hcnt, hK⟩ :=
    choice (w := w) (s := s) (o := o) (p₀ := p₀) (p₁ := p₁) ho (by omega) (by omega) (T := psum v₀ p₁) (by omega) rfl H0.grow'
  have H1 := hi_joins S.joins (by omega) hJ hS x0
  have hlow := hi_lower (w := w) (s := s) (o := o) (x := x) h12 hgd
  rw [show s + (c - s) = c by omega] at hlow
  have hend := hi_end (w := w) (s := s) (o := o) (x := x) (by omega) hd hgd xg
  rw [show s + (c - s) = c by omega] at hend
  have a1 : ∀ i < p₀, v₀ i = hi w s o x i := by
    intro i hi'
    rcases Nat.lt_or_ge i s with h | h
    · rw [hv₀, hi_lt h, hi_lt h]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hv₀, hi_ge, hi_ge, hc_letter (x := x) (xq _ (by omega))]
  have aw : ∀ i < s, w i = hi w s o x i := fun i hi => (hi_lt hi).symm
  set v := hi w s o x with hv
  have b1 := row_congr H0.h12 a1 (j := l + 20) le_rfl
  have b1' : row v (l + 21) = p₁ := b1.2
  have b2 := row_congr h12 aw hl1.le
  have e22 : row v (l + 22) = c := by rw [row_succ, b1', hc]
  obtain ⟨w', k12, k1, k2, k3⟩ := exists_low H1.h12 (z := z3) hK
  have k1' : ∀ i < c, v i = w' i := fun i hi => (k1 i hi).symm
  have hmc : psum w' c = psum v c := psum_congr k1
  have b3 := row_congr H1.h12 k1' (j := l + 21) (by rw [b1']; omega)
  have b4 := row_congr H1.h12 k1' (j := l) (by rw [b2.1]; omega)
  have T : Tail w' z3 K c := ⟨k12, z3_mem, z3_sq, hc2, by rw [hmc, hK], k2, k3⟩
  have hJ' : ∀ j ∈ insert s J, 4 * j < c := by
    rintro j (rfl | hj)
    · omega
    · have := hJ j hj; omega
  have H2 : Joins w' (insert c (insert s J)) := by
    refine H1.extend k12 (by omega) hJ' k1' ?_ T.good
    rw [win_glue (by omega) (a := [1, 1, 2, 2]) (b := [1, 2, 1, 2, 2]) rfl rfl
      (fun i hi => by rw [k1 _ (by omega), hend i hi]) fun i hi => by rw [k2 i (by omega), low_start z3 K i hi]]
    decide
  have hsum : psum w' (psum w' c) = psum w' c + ∑ j ∈ range (420 * K + 421), cw (lowc z3 K) (54 + j) := by
    have h1 := psum_add w' c (420 * K + 421)
    rw [sum_congr rfl fun j hj => k2 j (mem_range.1 hj), ← hK, ← hmc] at h1
    exact h1
  have hΛ := low_sum z3_mem K
  have hp1 : psum v p₀ = p₁ := by
    have h1 := row_succ (w := v) (l + 20)
    rw [b1.1] at h1
    exact h1.symm.trans b1'
  have hp2 : psum w' p₀ = p₁ := (psum_congr fun i hi => k1 i (by omega)).trans hp1
  refine ⟨w', insert c (insert s J), c, s, l, p₀, ⟨H2, k3, ?_, ?_⟩, by omega, by omega,
    fun i hi => by rw [k1 i (by omega), hv, hi_lt hi], fun j hj => .inr (.inr hj), ?_, ?_, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · rintro j (rfl | rfl | hj)
    · exact le_rfl
    · omega
    · have := hJ j hj; omega
  · have e1 := (row_congr h12 aw r12).1
    rw [(row_congr H1.h12 k1' (j := 12) (by rw [e1]; omega)).1, e1]; exact S.start
  · rintro j (rfl | rfl | hj)
    · right; omega
    · exact .inr le_rfl
    · exact .inl hj
  · rw [b4.1, b2.1]; exact hl1
  · rw [b4.2, b2.2]; exact hl2
  · rw [b3.2, e22]
  · rw [hsum, hmc]
    exact drop_arith rfl hK (by omega) hΛ (by omega)
  · rw [hp2]; omega
  · have hR : (p₀ - s) / 840 - 1 ≤ wrong w' p₀ := by
      refine le_count (A := s + 420 - o) (fun i hi => ?_) (by omega)
      obtain ⟨y, y1, y2, y3⟩ := exists_wrong (w := w) (s := s) (o := o) (x := x) h12 (q := 2 * i + 1)
        (X := s + 420 - o + 840 * i) (by omega) (by omega) (xq _ (by omega)) (xq _ (by omega))
      refine ⟨y, y1, y2.trans_le ?_, fun h => y3 (h.congr (c := c) k1 (by omega) ?_)⟩
      · rw [Nat.mul_succ, ← Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) _
      have h1 := psum_mono (w := w') (show y + 1 ≤ p₀ by omega)
      rw [hp2] at h1
      omega
    omega

end Imitations.Internal
