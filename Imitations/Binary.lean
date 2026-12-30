module

public import Imitations.Start
public import Imitations.Density
public import Imitations.Means

@[expose] public section

/-!
# Theorem A

The stages have a limit. It begins with a prescribed prefix of the Kolakoski word, it has no cube, and all rows are
exact outside a set of heights of uniform density zero, but the means of the rows do not converge.
-/

namespace Imitations.Internal

open KSequence

open Finset Classical Filter

variable {w v : ℕ → ℕ}

/-- Row `j` is exact: every parent in `[n_j, n_{j+1})` has the prescribed children. -/
def ExactRow (w : ℕ → ℕ) (j : ℕ) : Prop := ∀ y, row w j ≤ y → y < row w (j + 1) → Right w y

/-- A word with its joins and the cut after which it is exact. -/
def St : Type := {p : (ℕ → ℕ) × Set ℕ × ℕ // Stage p.1 p.2.1 p.2.2}

/-- What one stage gives. -/
structure Next (N : ℕ) (p q : St) (s l M : ℕ) : Prop where
  late : N ≤ s
  after : p.1.2.2 < s
  same : ∀ i < s, q.1.1 i = p.1.1 i
  sub : p.1.2.1 ⊆ q.1.2.1
  new : ∀ j ∈ q.1.2.1, j ∈ p.1.2.1 ∨ s ≤ j
  low : row q.1.1 l < s
  high : s ≤ row q.1.1 (l + 1)
  cut : q.1.2.2 = row q.1.1 (l + 22)
  drop : 1000 * (q.1.2.2 * psum q.1.1 (psum q.1.1 q.1.2.2)) + q.1.2.2 * psum q.1.1 q.1.2.2 ≤
    1000 * psum q.1.1 q.1.2.2 ^ 2
  M_ge : s ≤ M
  M_le : psum q.1.1 M ≤ q.1.2.2
  count : M ≤ 1000 * wrong q.1.1 M

lemma exists_next (N : ℕ) (p : St) : ∃ q s l M, Next N p q s l M := by
  obtain ⟨w', J', c, s, l, M, h, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := p.2.step N
  exact ⟨⟨(w', J', c), h⟩, s, l, M, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- The sequence of stages. -/
lemma exists_seq (N : ℕ) : ∃ (W : ℕ → St) (s l M : ℕ → ℕ), W 0 = ⟨(wK, ∅, 0), stage_K⟩ ∧
    ∀ i, Next (2 ^ ((W i).1.2.2 + i + N + 200)) (W i) (W (i + 1)) (s i) (l i) (M i) := by
  choose f s l M h using fun (i : ℕ) (p : St) => exists_next (2 ^ (p.1.2.2 + i + N + 200)) p
  let W : ℕ → St := fun n => Nat.rec (motive := fun _ => St) ⟨(wK, ∅, 0), stage_K⟩ (fun i p => f i p) n
  exact ⟨W, fun i => s i (W i), fun i => l i (W i), fun i => M i (W i), rfl, fun i => h i (W i)⟩

lemma win_congr {a n : ℕ} (h : ∀ i, a ≤ i → i < a + n → w i = v i) : win w a n = win v a n := by
  refine List.ext_getElem (by rw [length_win, length_win]) fun u h6 h7 => ?_
  rw [length_win] at h6
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h6, getD_win h6, h _ (by omega) (by omega)]

/-- **Theorem A.** For every length `N` there is a word on 1 and 2 that begins with the first `N` letters of the
Kolakoski word, has no cube, and has an isolated 2 in every ten consecutive places. All rows are exact outside a set of
heights of uniform density zero. The mean falls infinitely often by at least 1/1000 from one row to the next, and the
proportion of parents with incorrect children has positive upper limit. -/
theorem theorem_A (N : ℕ) : ∃ w : ℕ → ℕ, (∀ i, w i = 1 ∨ w i = 2) ∧ (∀ i < N, w i = KSequence.val (k i)) ∧
    (∀ i p, 0 < p → ∃ j < 2 * p, w (i + j) ≠ w (i + j + p)) ∧
    (∀ i, ∃ j, i ≤ j ∧ j < i + 10 ∧ 0 < j ∧ w (j - 1) = 1 ∧ w j = 2 ∧ w (j + 1) = 1) ∧
    UniformZero (fun j => ¬ ExactRow w j) ∧
    (∃ η : ℝ, 0 < η ∧ ∃ᶠ j : ℕ in atTop, η ≤ mean w (row w j) - mean w (row w (j + 1))) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ M : ℕ in atTop, c * (M : ℝ) ≤ (wrong w M : ℝ) := by
  obtain ⟨W, s, l, M, hW0, hW⟩ := exists_seq (N + 11)
  set u : ℕ → ℕ → ℕ := fun i => (W i).1.1 with hu
  set J : ℕ → Set ℕ := fun i => (W i).1.2.1 with hJ
  set c : ℕ → ℕ := fun i => (W i).1.2.2 with hc
  have hS : ∀ i, Stage (u i) (J i) (c i) := fun i => (W i).2
  have late : ∀ i, 2 ^ (c i + i + (N + 11) + 200) ≤ s i := fun i => (hW i).late
  have same : ∀ i, ∀ t < s i, u (i + 1) t = u i t := fun i => (hW i).same
  have cut : ∀ i, c (i + 1) = row (u (i + 1)) (l i + 22) := fun i => (hW i).cut
  have high : ∀ i, s i ≤ row (u (i + 1)) (l i + 1) := fun i => (hW i).high
  have low : ∀ i, row (u (i + 1)) (l i) < s i := fun i => (hW i).low
  have h12 : ∀ i t, u i t = 1 ∨ u i t = 2 := fun i => (hS i).joins.h12
  have late' : ∀ i, c i + i + N + 211 < s i := fun i => by
    have h1 := late i
    have h2 := Nat.lt_two_pow_self (n := c i + i + (N + 11) + 200)
    omega
  have late2 : ∀ i, 2 * c i < s i := fun i => by
    have h1 := late i
    have h2 := Nat.lt_two_pow_self (n := c i + i + (N + 11) + 199)
    rw [show c i + i + (N + 11) + 200 = c i + i + (N + 11) + 199 + 1 by ring, pow_succ] at h1
    omega
  have sc : ∀ i, s i ≤ c (i + 1) := fun i => by
    rw [cut]; exact (high i).trans (row_mono (h12 _) (by omega))
  have smono : StrictMono s := strictMono_nat_of_lt_succ fun i => (sc i).trans_lt (by have := late' (i + 1); omega)
  have agree' : ∀ i d, ∀ t < s i, u (i + d) t = u i t := by
    intro i d
    induction d with
    | zero => intro t _; rfl
    | succ d ih =>
      intro t ht
      rw [← ih t ht]
      exact same (i + d) t (ht.trans_le (smono.monotone (by omega)))
  have jag : ∀ i d, J i ⊆ J (i + d) ∧ ∀ j ∈ J (i + d), j < s i → j ∈ J i := by
    intro i d
    induction d with
    | zero => exact ⟨subset_rfl, fun j hj _ => hj⟩
    | succ d ih =>
      refine ⟨ih.1.trans (hW (i + d)).sub, fun j hj h => ?_⟩
      rcases (hW (i + d)).new j hj with h1 | h1
      · exact ih.2 j h1 h
      · have := smono.monotone (show i ≤ i + d by omega)
        exact absurd h (by omega)
  -- the limit
  set w : ℕ → ℕ := fun t => u t t with hw
  have lim : ∀ i, ∀ t < s i, w t = u i t := by
    intro i t ht
    rcases Nat.le_total i t with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact agree' i d _ ht
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (agree' t d t (by have := late' t; omega)).symm
  have H : Joins w (⋃ i, J i) := by
    refine ⟨fun t => h12 t t, fun j hj => ?_, fun j hj => ?_, fun j hj j' hj' h => ?_, fun a b hab => ?_⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
      exact (hS i).joins.four j hi
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
      have h1 := (hS i).le j hi
      have h2 := late' i
      have h3 := (hS i).joins.four j hi
      rw [win_congr (v := u i) fun t _ ht => lim i t (by omega)]
      exact (hS i).joins.pat j hi
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hj
      obtain ⟨i', hi'⟩ := Set.mem_iUnion.1 hj'
      exact (hS (i + i')).joins.sparse j ((jag i i').1 hi) j' (by rw [add_comm]; exact (jag i' i).1 hi') h
    · refine ((hS b).joins.good a b fun j hj => hab j (Set.mem_iUnion.2 ⟨b, hj⟩)).congr fun t _ ht => ?_
      exact (lim b t (by have := late' b; omega)).symm
  have u0 : u 0 = wK := by rw [hu]; simp only [hW0]
  have c0 : c 0 = 0 := by rw [hc]; simp only [hW0]
  have pre : ∀ t < N + 11, w t = wK t := fun t ht => by rw [lim 0 t (by have := late' 0; omega), u0]
  have rows : ∀ i j, row (u i) j < s i → row w j = row (u i) j ∧ row w (j + 1) = row (u i) (j + 1) :=
    fun i j hj => row_congr (h12 i) (fun t ht => (lim i t ht).symm) hj.le
  have low' : ∀ i, row (u i) (l i) < s i := fun i => by
    have h1 := row_congr (h12 (i + 1)) (same i) (low i).le
    rw [h1.1]; exact low i
  have lc : ∀ i, l i + 42 ≤ c (i + 1) := fun i => by
    have := (hS (i + 1)).joins.row_unbounded (hS (i + 1)).start (l i + 10)
    rw [cut, show l i + 22 = 12 + (l i + 10) by ring]; omega
  have lgap : ∀ i, c i + i + 200 ≤ l i := fun i => by
    have h1 := ((late i).trans (high i)).trans (row_le (h12 (i + 1)) (l i + 1))
    have h2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
    omega
  -- exact rows
  have exact_rows : ∀ j, ¬ ExactRow w j → ∃ i, l i ≤ j + 2 ∧ j < l i + 22 := by
    intro j hj
    by_contra hno
    push Not at hno
    apply hj
    have hex : ∃ i, j + 2 < l i := ⟨j + 3, by have := lgap (j + 3); omega⟩
    obtain ⟨i, hi, hmin⟩ : ∃ i, j + 2 < l i ∧ c i ≤ row (u i) j := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
      · rw [h, c0]; exact Nat.zero_le _
      · obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := ⟨Nat.find hex - 1, by omega⟩
        have h1 := Nat.find_min hex (show i < Nat.find hex by omega)
        rw [hi, cut]
        exact row_mono (h12 _) (hno i (by omega))
    have m1 := row_mono (h12 i) (show j ≤ l i by omega)
    have m2 := row_mono (h12 i) (show j + 1 ≤ l i by omega)
    have m3 := row_mono (h12 i) (show j + 1 + 1 ≤ l i by omega)
    have hs := low' i
    have e := rows i j (by omega)
    intro y hy1 hy2
    rw [e.1] at hy1
    rw [e.2] at hy2
    have hR : Right (u i) y := fun t a b => (hS i).exact (y + 1) y (by omega) (by omega) t a b
    refine hR.congr (c := s i) (fun t ht => (lim i t ht).symm) (by omega) ?_
    have := psum_mono (w := u i) (show y + 1 ≤ row (u i) (j + 1) by omega)
    rw [← row_succ] at this
    omega
  refine ⟨w, H.h12, fun i hi => pre i (by omega), H.cube_free, H.isolated ?_, ?_, ?_, ?_⟩
  · rw [win_congr (v := wK) fun t _ ht => pre t (by omega)]
    decide +kernel
  · exact uniformZero_of_clusters (l := l) (fun i => by have := lgap (i + 1); have := lc i; omega) exact_rows
  · refine ⟨1 / 1000, by norm_num, frequently_atTop.2 fun a => ⟨l a + 22, by have := lgap a; omega, ?_⟩⟩
    have a1 : ∀ t < s (a + 1), w t = u (a + 1) t := lim (a + 1)
    have h1 := late2 (a + 1)
    have h2 := psum_le12 (h12 (a + 1)) (c (a + 1))
    have h3 := le_psum12 (h12 (a + 1)) (c (a + 1))
    have e := rows (a + 1) (l a + 22) (by rw [← cut]; omega)
    have e1 : row w (l a + 22) = c (a + 1) := by rw [e.1, cut]
    have e2 : row w (l a + 22 + 1) = psum (u (a + 1)) (c (a + 1)) := by rw [e.2, row_succ, cut]
    have hd := (hW a).drop
    change 1000 * (c (a + 1) * psum (u (a + 1)) (psum (u (a + 1)) (c (a + 1)))) + c (a + 1) * psum (u (a + 1)) (c (a + 1)) ≤
      1000 * psum (u (a + 1)) (c (a + 1)) ^ 2 at hd
    have hcpos : 0 < c (a + 1) := by have := sc a; have := late' a; omega
    rw [e1, e2, mean, mean, psum_congr fun t ht => a1 t (show t < s (a + 1) by omega),
      psum_congr fun t ht => a1 t (show t < s (a + 1) by omega)]
    generalize psum (u (a + 1)) (psum (u (a + 1)) (c (a + 1))) = Q at *
    generalize psum (u (a + 1)) (c (a + 1)) = m at *
    generalize c (a + 1) = n at *
    have hn : (0 : ℝ) < n := by exact_mod_cast hcpos
    have hm : (0 : ℝ) < m := by exact_mod_cast hcpos.trans_le h3
    have hd' : 1000 * ((n : ℝ) * Q) + n * m ≤ 1000 * (m : ℝ) ^ 2 := by exact_mod_cast hd
    rw [div_sub_div _ _ hn.ne' hm.ne', div_le_div_iff₀ (by norm_num) (mul_pos hn hm)]
    nlinarith
  · refine ⟨1 / 1000, by norm_num, frequently_atTop.2 fun a => ⟨M a, ?_, ?_⟩⟩
    · have h1 : s a ≤ M a := (hW a).M_ge
      have := late' a
      omega
    · have h1 : psum (u (a + 1)) (M a) ≤ c (a + 1) := (hW a).M_le
      have h2 : M a ≤ 1000 * wrong (u (a + 1)) (M a) := (hW a).count
      have h3 : wrong (u (a + 1)) (M a) ≤ wrong w (M a) := by
        refine card_le_card fun y hy => ?_
        obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
        have hy3 := mem_range.1 hy1
        refine mem_filter.2 ⟨hy1, fun h => hy2 ?_⟩
        have hs := late2 (a + 1)
        have h4 := le_psum12 (h12 (a + 1)) (M a)
        have h5 := psum_mono (w := u (a + 1)) (show y + 1 ≤ M a by omega)
        refine h.congr (c := s (a + 1)) (lim (a + 1)) (by omega) ?_
        have h6 : psum w (y + 1) = psum (u (a + 1)) (y + 1) :=
          psum_congr fun t ht => lim (a + 1) t (show t < s (a + 1) by omega)
        rw [h6]; omega
      have h4 : (M a : ℝ) ≤ 1000 * (wrong w (M a) : ℝ) := by exact_mod_cast h2.trans (Nat.mul_le_mul_left _ h3)
      linarith

end Imitations.Internal
