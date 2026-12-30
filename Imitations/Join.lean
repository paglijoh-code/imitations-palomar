module

public import Imitations.Code

@[expose] public section

/-!
# One join

An exact word whose row starts with a coded factor of the low blocks stays good for ever: every finite range after the
start of the factor is good. Only one place has to be checked, the end of the factor.
-/

namespace Imitations.Internal

variable {w : ℕ → ℕ}

/-! ### Reading the parents -/

/-- The run lengths of a word that starts at a cut, without a last incomplete run. -/
def dec : List ℕ → List ℕ
  | a :: b :: l => bif Nat.beq a b then 2 :: dec l else 1 :: dec (b :: l)
  | _ => []

lemma win_cons {i n a : ℕ} {l : List ℕ} (h : win w i (n + 1) = a :: l) : w i = a ∧ win w (i + 1) n = l := by
  rw [win] at h
  exact ⟨(List.cons.inj h).1, (List.cons.inj h).2⟩

lemma dec_spec (h12 : ∀ i, w i = 1 ∨ w i = 2) {a b : ℕ} (hE : Exact w a b) (n : ℕ) :
    ∀ (l : List ℕ) (x : ℕ), l.length = n → a ≤ x → x ≤ b → psum w x + l.length ≤ psum w b →
      win w (psum w x) l.length = l → win w x (dec l).length = dec l ∧ x + (dec l).length ≤ b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l x hn ha hb hl hw
  match l, hn, hl, hw with
  | [], _, _, _ => exact ⟨rfl, hb⟩
  | [_], _, _, _ => exact ⟨rfl, hb⟩
  | c :: d :: l, hn, hl, hw =>
    simp only [List.length_cons] at hn hl hw
    obtain ⟨e1, hw1⟩ := win_cons hw
    obtain ⟨e2, hw2⟩ := win_cons hw1
    have hxb : x < b := by
      by_contra hc
      have := psum_mono (w := w) (show b ≤ x by omega)
      omega
    have hs := psum_succ (w := w) x
    have hx := hE x ha hxb
    rw [dec]
    cases hcd : Nat.beq c d with
    | true =>
      have hcd' := Nat.eq_of_beq_eq_true hcd
      have hx2 : w x = 2 := by
        rcases h12 x with h | h
        · exfalso
          have hxb' : x + 1 < b := by
            by_contra hc
            have := psum_mono (w := w) (show b ≤ x + 1 by omega)
            omega
          have h1 := hx (psum w x) le_rfl (by omega)
          have h2 := hE (x + 1) (by omega) hxb' (psum w x + 1) (by omega)
            (by have := psum_succ (w := w) (x + 1); rcases h12 (x + 1) with h | h <;> omega)
          omega
        · exact h
      have hs2 : psum w (x + 1) = psum w x + 1 + 1 := by omega
      obtain ⟨h1, h2⟩ := ih l.length (by omega) l (x + 1) rfl (by omega) hxb (by omega) (by rw [hs2]; exact hw2)
      rw [Bool.cond_true, List.length_cons, win, h1, hx2]
      exact ⟨rfl, by omega⟩
    | false =>
      have hx1 : w x = 1 := by
        rcases h12 x with h | h
        · exact h
        · exfalso
          have h1 := hx (psum w x) le_rfl (by omega)
          have h2 := hx (psum w x + 1) (by omega) (by omega)
          rw [show c = d by omega, Nat.beq_refl] at hcd
          exact absurd hcd (by decide)
      have hs2 : psum w (x + 1) = psum w x + 1 := by omega
      obtain ⟨h1, h2⟩ := ih (l.length + 1) (by omega) (d :: l) (x + 1) rfl (by omega) hxb
        (by rw [List.length_cons]; omega) (by rw [hs2]; exact hw1)
      rw [Bool.cond_false, List.length_cons, win, h1, hx1]
      exact ⟨rfl, by omega⟩

/-- A factor whose first two letters differ determines its parents. -/
lemma parents (h12 : ∀ i, w i = 1 ∨ w i = 2) {a b q : ℕ} (hE : Exact w a b) (L : List ℕ)
    (hL : 2 ≤ L.length) (hcd : L.getD 0 0 ≠ L.getD 1 0) (h1 : psum w a ≤ q) (h2 : q + L.length ≤ psum w b)
    (hw : win w q L.length = L) :
    ∃ x, a ≤ x ∧ psum w x = q + 1 ∧ win w x (dec L.tail).length = dec L.tail ∧ x + (dec L.tail).length ≤ b := by
  match L, hL, hcd, h2, hw with
  | c :: d :: l, _, hcd, h2, hw =>
    simp only [List.length_cons] at h2 hw
    obtain ⟨e1, hw1⟩ := win_cons hw
    have e2 := (win_cons hw1).1
    obtain ⟨x, hx⟩ := (cut_iff h12 hE (c := q + 1) (by omega) (by omega)).2
      (by rw [Nat.add_sub_cancel, e1, e2]; exact hcd)
    have hax : a ≤ x := by
      by_contra hc
      have := psum_mono (w := w) (show x ≤ a by omega)
      omega
    have hxb : x ≤ b := by
      by_contra hc
      have := psum_mono (w := w) (show b ≤ x by omega)
      omega
    obtain ⟨h3, h4⟩ := dec_spec h12 hE _ (d :: l) x rfl hax hxb (by rw [List.length_cons]; omega)
      (by rw [hx]; exact hw1)
    exact ⟨x, hax, hx, h3, h4⟩

/-- A word with a forbidden factor does not lie in a good range. -/
lemma Good.no_word {a b x p r : ℕ} (hG : Good w a b) (l : List ℕ) (hp : 0 < p) (hv : vio l p r = true)
    (hl : r + Lp p ≤ l.length) (h1 : a ≤ x) (h2 : x + l.length ≤ b) : win w x l.length ≠ l := by
  intro hw
  refine hG p (x + r) hp (by omega) (by omega) fun j hj => ?_
  have h := (vio_iff l p r hl (lt_Lp hp)).1 hv j (by omega)
  rw [← hw, getD_win (by omega), getD_win (by omega)] at h
  rw [show x + r + j = x + (r + j) by omega, h]
  congr 1; omega

/-! ### The markers -/

/-- The last letters of the coded factor. -/
def JL : List ℕ :=
  [2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 1,
    2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2,
    2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2]

/-- The first letters of its children. -/
def JR : List ℕ :=
  [1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1,
    1, 2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1,
    1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1]

/-- The marker before the join. -/
def mk1 : List ℕ :=
  [2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2, 2, 1]

/-- A marker near the start of the factor. -/
def mk2 : List ℕ :=
  [2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 2, 2, 1, 2]

/-- The children of `mk2` with one letter on both sides. -/
def mk3 : List ℕ :=
  [1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 2, 2, 1]

/-- The word `l` stands at the place `o` of the bits of `X`. -/
def mt : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | a :: l, X, o => Nat.beq (1 + (X >>> o) % 2) a && mt l X (o + 1)

lemma lt_testBit (X o : ℕ) : lt (X.testBit o) = 1 + (X >>> o) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ o) with h | h <;> rw [h] <;> rfl

lemma mt_of_win {l : List ℕ} {X o q : ℕ} (h : ∀ j < l.length, w (q + j) = lt (X.testBit (o + j)))
    (hw : win w q l.length = l) : mt l X o = true := by
  induction l generalizing o q with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨e1, hw1⟩ := win_cons hw
    rw [mt, Bool.and_eq_true, Nat.beq_eq]
    refine ⟨?_, ih (q := q + 1) (fun j hj => ?_) hw1⟩
    · rw [← lt_testBit, ← e1]; exact (h 0 (by simp)).symm
    · have := h (j + 1) (by rw [List.length_cons]; omega)
      rw [show q + 1 + j = q + (j + 1) by omega, this]; congr 2; omega

/-- The pairs in the interior of the factor. -/
def low : List (ℕ × ℕ) := [(13, 1), (13, 6), (13, 11), (1, 13), (6, 13), (11, 13), (13, 4)]

lemma low_1 : (low.all fun a => (List.range 210).all fun o => !mt mk1 (two a) o) = true := by decide +kernel

lemma low_2 : (low.all fun a => (List.range 210).all fun o => !mt mk2 (two a) o) = true := by decide +kernel

lemma low_3 : (low.all fun a => (List.range 210).all fun o => !mt mk3 (two a) o) = true := by decide +kernel

lemma first_1 : ((List.range 156).all fun o => !mt mk1 (two (2, 13)) (o + 54)) = true := by decide +kernel

lemma first_2 : ((List.range 156).all fun o => Nat.beq o 7 || !mt mk2 (two (2, 13)) (o + 54)) = true := by
  decide +kernel

lemma first_3 : ((List.range 156).all fun o => !mt mk3 (two (2, 13)) (o + 54)) = true := by decide +kernel

lemma last_1 : ((List.range 39).all fun o => Nat.beq o 33 || !mt mk1 (two (4, 14)) o) = true := by decide +kernel

lemma last_2 : ((List.range 39).all fun o => !mt mk2 (two (4, 14)) o) = true := by decide +kernel

lemma last_3 : ((List.range 28).all fun o => !mt mk3 (two (4, 14)) o) = true := by decide +kernel

lemma join_short : ((List.range 91).all fun s => (List.range 32).all fun p =>
    !(Nat.ble (s + Lp (p + 1)) 182 && Nat.ble 92 (s + Lp (p + 1)) && vio (JL ++ JR) (p + 1) s)) = true := by
  decide +kernel

lemma join_2 : ((List.range 16).all fun s => !agree 17 mk2 ((JL ++ JR).drop (75 + s))) = true := by decide +kernel

lemma join_3 : ((List.range 27).all fun s => !agree 28 mk3 ((JL ++ JR).drop (64 + s))) = true := by decide +kernel

lemma JL_eq : ((List.range 91).all fun o => Nat.beq (1 + (two (13, 4) >>> (174 + o)) % 2) (JL.getD o 0)) = true := by
  decide +kernel

lemma JR_eq : agree 91 (ex 1 ((List.range 70).map fun o => 1 + (two (2, 13) >>> (54 + o)) % 2)) JR = true := by
  decide +kernel

/-! ### The low factor -/

/-- The blocks of the factor: 2, 13, z₀, 13, z₁, …, 13, 4, and a block 14 that is not used. -/
def lowc (z : ℕ → ℕ) (K t : ℕ) : ℕ :=
  if t = 0 then 2 else if t = 2 * K + 2 then 4 else if t = 2 * K + 3 then 14
  else if t % 2 = 1 then 13 else z (t / 2 - 1)

variable {z : ℕ → ℕ} {K : ℕ}

lemma lowc_pair (hz : ∀ i, z i = 1 ∨ z i = 6 ∨ z i = 11) {t : ℕ} (h0 : 0 < t) (ht : t < 2 * K + 2) :
    (lowc z K t, lowc z K (t + 1)) ∈ low := by
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rcases hz (t / 2 - 1) with h | h | h <;> rw [h] <;> decide
  · rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      lowc, ite_eq_right (by omega)]
    rcases Nat.lt_or_ge (t + 1) (2 * K + 2) with h1 | h1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rcases hz ((t + 1) / 2 - 1) with h | h | h <;> rw [h] <;> decide
    · rw [ite_eq_left (by omega)]; decide

lemma lowc_zero : lowc z K 0 = 2 := rfl

lemma lowc_one : lowc z K 1 = 13 := by
  rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma lowc_end : lowc z K (2 * K + 2) = 4 := by
  rw [lowc, ite_eq_right (by omega), ite_eq_left (by omega)]

lemma lowc_end' : lowc z K (2 * K + 3) = 14 := by
  rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

lemma lowc_adj (hz : ∀ i, z i = 1 ∨ z i = 6 ∨ z i = 11) {t : ℕ} (ht : t < 2 * K + 3) :
    (lowc z K t, lowc z K (t + 1)) ∈ pairs := by
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; rw [lowc_zero, lowc_one]; decide
  · rcases Nat.lt_or_ge t (2 * K + 2) with h1 | h1
    · exact (show ∀ a ∈ low, a ∈ pairs by decide) _ (lowc_pair hz h h1)
    · rw [show t = 2 * K + 2 by omega, lowc_end, lowc_end']; decide

lemma lowc_Q (hz : ∀ i, z i = 1 ∨ z i = 6 ∨ z i = 11) (hsq : ∀ k i, 0 < k → ∃ u < k, z (i + u) ≠ z (i + u + k))
    (k t : ℕ) (hk : 0 < k) (ht : t + (3 * k - 1) ≤ 2 * K + 3) :
    ∃ u < 2 * k - 1, lowc z K (t + u) ≠ lowc z K (t + u + k) := by
  have hz' : ∀ i, z i ≠ 2 ∧ z i ≠ 13 ∧ z i ≠ 4 := fun i => by rcases hz i with h | h | h <;> omega
  have odd : ∀ s, s % 2 = 1 → s < 2 * K + 3 → lowc z K s = 13 := fun s h1 h2 => by
    rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have even : ∀ s, s % 2 = 0 → 0 < s → s < 2 * K + 2 → lowc z K s = z (s / 2 - 1) := fun s h1 h2 h3 => by
    rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have ev : ∀ s, s % 2 = 0 → s < 2 * K + 3 → lowc z K s ≠ 13 := fun s h1 h2 => by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; rw [lowc_zero]; decide
    · rcases Nat.lt_or_ge s (2 * K + 2) with h3 | h3
      · rw [even s h1 h h3]; exact (hz' _).2.1
      · rw [show s = 2 * K + 2 by omega, lowc_end]; decide
  rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · -- an even period
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0
      refine ⟨0, by omega, ?_⟩
      rw [zero_add, zero_add, lowc_zero, even k hk2 hk (by omega)]
      exact (hz' _).1.symm
    · rcases Nat.lt_or_ge (t + (3 * k - 1)) (2 * K + 3) with h1 | h1
      · obtain ⟨u, hu, hne⟩ := hsq (k / 2) ((t + 1) / 2 - 1) (by omega)
        refine ⟨2 * ((t + 1) / 2) - t + 2 * u, by omega, ?_⟩
        rw [even _ (by omega) (by omega) (by omega), even _ (by omega) (by omega) (by omega)]
        rw [show (t + (2 * ((t + 1) / 2) - t + 2 * u)) / 2 - 1 = (t + 1) / 2 - 1 + u by omega,
          show (t + (2 * ((t + 1) / 2) - t + 2 * u) + k) / 2 - 1 = (t + 1) / 2 - 1 + u + k / 2 by omega]
        exact hne
      · refine ⟨2 * k - 2, by omega, ?_⟩
        rw [show t + (2 * k - 2) + k = 2 * K + 2 by omega, lowc_end, even _ (by omega) (by omega) (by omega)]
        exact (hz' _).2.2
  · -- an odd period
    refine ⟨0, by omega, ?_⟩
    rw [add_zero]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [odd (t + k) (by omega) (by omega)]
      exact ev t h (by omega)
    · rw [odd t h (by omega)]
      exact (ev (t + k) (by omega) (by omega)).symm

/-! ### The tail -/

/-- The word `w` has the low factor in the row that starts at the cut `n`, and it is exact from there on. -/
structure Tail (w z : ℕ → ℕ) (K n : ℕ) : Prop where
  h12 : ∀ i, w i = 1 ∨ w i = 2
  hz : ∀ i, z i = 1 ∨ z i = 6 ∨ z i = 11
  hsq : ∀ k i, 0 < k → ∃ u < k, z (i + u) ≠ z (i + u + k)
  even : n % 2 = 0
  row : psum w n = n + (420 * K + 421)
  low : ∀ i < 420 * K + 421, w (n + i) = cw (lowc z K) (54 + i)
  exact : ∀ M, Exact w n M

namespace Tail

variable {n : ℕ} (T : Tail w z K n)
include T

lemma pos (i : ℕ) : 0 < w i := by rcases T.h12 i with h | h <;> omega

lemma good_low : Good w n (n + (420 * K + 421)) := by
  have h := cw_good (c := lowc z K) (N := 2 * K + 3) (fun t ht => lowc_adj T.hz ht) (lowc_Q T.hz T.hsq)
  intro p i hp h1 h2 hv
  refine h p (54 + (i - n)) hp (by omega) (by omega) fun j hj => ?_
  have e := hv j hj
  rw [show i + j = n + (i - n + j) by omega, T.low _ (by omega),
    show n + (i - n + j) + p = n + (i - n + j + p) by omega, T.low _ (by omega)] at e
  rw [show 54 + (i - n) + j = 54 + (i - n + j) by omega, e]
  congr 1; omega

/-- The place of a word in the factor. -/
lemma place (l : List ℕ) {i : ℕ} (hl : l.length ≤ 210) (hi : i + l.length ≤ 420 * K + 421)
    (hw : win w (n + i) l.length = l) :
    (i < 156 ∧ mt l (two (2, 13)) (i + 54) = true) ∨
    (∃ a ∈ Internal.low, ∃ o < 210, mt l (two a) o = true) ∨
    (∃ o, o + l.length ≤ 55 ∧ i = 420 * K + 366 + o ∧ mt l (two (4, 14)) o = true) := by
  have key : ∀ t o, o < 210 → 54 + i = 210 * t + o → t < 2 * K + 3 →
      mt l (two (lowc z K t, lowc z K (t + 1))) o = true := fun t o ho e ht => by
    refine mt_of_win (q := n + i) (fun j hj => ?_) hw
    rw [add_assoc, T.low _ (by omega), ← cw_two (lowc_adj T.hz ht) (by omega)]
    congr 1; omega
  obtain ⟨t, o, ho, e⟩ : ∃ t o, o < 210 ∧ 54 + i = 210 * t + o := ⟨(54 + i) / 210, (54 + i) % 210, by omega, by omega⟩
  rcases Nat.eq_zero_or_pos t with h0 | h0
  · subst h0
    have := key 0 o ho e (by omega)
    rw [lowc_zero, lowc_one] at this
    exact .inl ⟨by omega, by rwa [show i + 54 = o by omega]⟩
  · rcases Nat.lt_or_ge t (2 * K + 2) with h1 | h1
    · exact .inr (.inl ⟨_, lowc_pair T.hz h0 h1, o, ho, key t o ho e (by omega)⟩)
    · have ht : t = 2 * K + 2 := by omega
      subst ht
      have := key _ o ho e (by omega)
      rw [lowc_end, lowc_end'] at this
      exact .inr (.inr ⟨o, by omega, by omega, this⟩)

lemma place_1 {i : ℕ} (hi : i + 17 ≤ 420 * K + 421) (hw : win w (n + i) 17 = mk1) : i = 420 * K + 399 := by
  rcases T.place mk1 (by decide) hi hw with ⟨h, h'⟩ | ⟨a, ha, o, ho, h'⟩ | ⟨o, ho, e, h'⟩
  · have := List.all_eq_true.1 first_1 i (List.mem_range.2 h)
    rw [h'] at this; exact absurd this (by decide)
  · have := List.all_eq_true.1 (List.all_eq_true.1 low_1 a ha) o (List.mem_range.2 ho)
    rw [h'] at this; exact absurd this (by decide)
  · have hl : mk1.length = 17 := rfl
    have := List.all_eq_true.1 last_1 o (List.mem_range.2 (by omega))
    rw [h', Bool.not_true, Bool.or_false] at this
    have := Nat.eq_of_beq_eq_true this
    omega

lemma place_2 {i : ℕ} (hi : i + 17 ≤ 420 * K + 421) (hw : win w (n + i) 17 = mk2) : i = 7 := by
  rcases T.place mk2 (by decide) hi hw with ⟨h, h'⟩ | ⟨a, ha, o, ho, h'⟩ | ⟨o, ho, e, h'⟩
  · have := List.all_eq_true.1 first_2 i (List.mem_range.2 h)
    rw [h', Bool.not_true, Bool.or_false] at this
    exact Nat.eq_of_beq_eq_true this
  · have := List.all_eq_true.1 (List.all_eq_true.1 low_2 a ha) o (List.mem_range.2 ho)
    rw [h'] at this; exact absurd this (by decide)
  · have hl : mk2.length = 17 := rfl
    have := List.all_eq_true.1 last_2 o (List.mem_range.2 (by omega))
    rw [h'] at this; exact absurd this (by decide)

lemma place_3 {i : ℕ} (hi : i + 28 ≤ 420 * K + 421) : win w (n + i) 28 ≠ mk3 := by
  intro hw
  rcases T.place mk3 (by decide) hi hw with ⟨h, h'⟩ | ⟨a, ha, o, ho, h'⟩ | ⟨o, ho, e, h'⟩
  · have := List.all_eq_true.1 first_3 i (List.mem_range.2 h)
    rw [h'] at this; exact absurd this (by decide)
  · have := List.all_eq_true.1 (List.all_eq_true.1 low_3 a ha) o (List.mem_range.2 ho)
    rw [h'] at this; exact absurd this (by decide)
  · have hl : mk3.length = 28 := rfl
    have := List.all_eq_true.1 last_3 o (List.mem_range.2 (by omega))
    rw [h'] at this; exact absurd this (by decide)

/-- The letters around the join. -/
lemma around {j : ℕ} (hj : j < 182) : w (n + (420 * K + 330) + j) = (JL ++ JR).getD j 0 := by
  have hL : JL.length = 91 := rfl
  have hR : JR.length = 91 := rfl
  rcases Nat.lt_or_ge j 91 with h | h
  · rw [List.getD_append _ _ _ _ (by omega), add_assoc, T.low _ (by omega),
      show 54 + (420 * K + 330 + j) = 210 * (2 * K + 1) + (174 + j) by omega,
      cw_two (lowc_adj T.hz (by omega)) (by omega), lowc_end, lt_testBit]
    have h1 : lowc z K (2 * K + 1) = 13 := by
      rw [lowc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    rw [h1]
    exact Nat.eq_of_beq_eq_true (List.all_eq_true.1 JL_eq j (List.mem_range.2 h))
  · rw [List.getD_append_right _ _ _ _ (by omega), hL]
    have e := win_ex (T.exact (n + 70))
    have hw : win w n 70 = (List.range 70).map fun o => 1 + (two (2, 13) >>> (54 + o)) % 2 := by
      refine List.ext_getElem (by rw [length_win, List.length_map, List.length_range]) fun i h1 h2 => ?_
      rw [length_win] at h1
      rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ 0, getD_win h1, T.low _ (by omega),
        show 54 + i = 210 * 0 + (54 + i) by omega, cw_two (lowc_adj T.hz (by omega)) (by omega), lt_testBit,
        lowc_zero, lowc_one, show 210 * 0 + (54 + i) = 54 + i by omega]
    have hb := psum_bounds T.h12 n 70
    have hlen : 91 ≤ psum w (n + 70) - psum w n := by
      have : (ex (1 + n % 2) (win w n 70)).length = psum w (n + 70) - psum w n := by rw [← e, length_win]
      rw [← this, T.even, hw]
      decide +kernel
    have h3 := (agree_iff 91 _ JR (by rw [← hw, ← show 1 + n % 2 = 1 by rw [T.even], ← e, length_win]; exact hlen)
      (by rw [hR])).1 JR_eq (j - 91) (by omega)
    rw [← h3, ← hw, ← show 1 + n % 2 = 1 by rw [T.even], ← e, getD_win (by omega), T.row]
    exact congrArg w (by omega)

lemma win_around {s l : ℕ} (h : s + l ≤ 182) (L : List ℕ) (hl : L.length = l)
    (hw : win w (n + (420 * K + 330) + s) l = L) : agree l L ((JL ++ JR).drop s) = true := by
  have hJ : (JL ++ JR).length = 182 := rfl
  rw [agree_iff _ _ _ hl.ge (by rw [List.length_drop]; omega)]
  intro j hj
  rw [← hw, getD_win hj, add_assoc, T.around (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_drop]

/-- The marker in the children of the factor. -/
lemma mark_3 : win w (n + (420 * K + 330) + 100) 28 = mk3 := by
  refine List.ext_getElem (by rw [length_win]; rfl) fun i h1 h2 => ?_
  rw [length_win] at h1
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h1, add_assoc, T.around (by omega)]
  exact (show ∀ i < 28, (JL ++ JR).getD (100 + i) 0 = mk3.getD i 0 by decide +kernel) i h1

lemma mark_1 : win w (n + (420 * K + 330) + 69) 17 = mk1 := by
  refine List.ext_getElem (by rw [length_win]; rfl) fun i h1 h2 => ?_
  rw [length_win] at h1
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h1, add_assoc, T.around (by omega)]
  exact (show ∀ i < 17, (JL ++ JR).getD (69 + i) 0 = mk1.getD i 0 by decide +kernel) i h1

/-- The marker `mk1` does not return after the join. -/
lemma no_mk1 {M q : ℕ} (hG : Good w n M) (h1 : n + (420 * K + 421) ≤ q) (h2 : q + 17 ≤ psum w M) :
    win w q 17 ≠ mk1 := by
  intro hw
  -- the first letter is dropped, so that the word starts just before a cut
  have hw' : win w (q + 1) 16 = mk1.tail := (win_cons (n := 16) hw).2
  obtain ⟨x, hx1, _, hx3, hx4⟩ := parents T.h12 (T.exact M) mk1.tail (by decide) (by decide) (by rw [T.row]; omega)
    (by rw [show mk1.tail.length = 16 from rfl]; omega) hw'
  exact hG.no_word (p := 3) (r := 0) _ (by omega) (by decide) (by decide) hx1 hx4 hx3

/-- The marker `mk3` does not return after the join. -/
lemma no_mk3 {M q : ℕ} (hG : Good w n M) (h1 : n + (420 * K + 430) < q) (h2 : q + 28 ≤ psum w M) :
    win w q 28 ≠ mk3 := by
  intro hw
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ := parents T.h12 (T.exact M) mk3 (by decide) (by decide) (by rw [T.row]; omega)
    (by rw [show mk3.length = 28 from rfl]; omega) hw
  obtain ⟨y, hy1, hy2, hy3, hy4⟩ := parents (q := n + (420 * K + 430)) T.h12 (T.exact M) mk3 (by decide)
    (by decide) (by rw [T.row]; omega) (by rw [show mk3.length = 28 from rfl]; omega) T.mark_3
  rw [show dec mk3.tail = mk2 by decide, show mk2.length = 17 from rfl] at hx3 hx4 hy3 hy4
  have hd : ∀ x, n ≤ x → x + 17 ≤ M → win w x 17 = mk2 → x = n + 7 := by
    intro x hx1 hx4 hx3
    rcases Nat.lt_or_ge (n + (420 * K + 421)) (x + 17) with h | h
    · exfalso
      rcases Nat.lt_or_ge x (n + (420 * K + 421)) with h' | h'
      · have := T.win_around (l := 17) (s := 75 + (x - (n + (420 * K + 405)))) (by omega) mk2 rfl
          ((congrArg (fun q => win w q 17) (by omega)).trans hx3)
        have h3 := List.all_eq_true.1 join_2 _ (List.mem_range.2 (show x - (n + (420 * K + 405)) < 16 by omega))
        rw [this] at h3; exact absurd h3 (by decide)
      · obtain ⟨y, hy1, _, hy3, hy4⟩ := parents T.h12 (T.exact M) mk2 (by decide) (by decide) (by rw [T.row]; omega)
          (by rw [show mk2.length = 17 from rfl]; have := le_psum T.pos M; omega) hx3
        exact hG.no_word (p := 3) (r := 0) _ (by omega) (by decide) (by decide) hy1 hy4 hy3
    · have := T.place_2 (i := x - n) (by omega) (by rw [show n + (x - n) = x by omega]; exact hx3)
      omega
  have ex := hd x hx1 hx4 hx3
  have ey := hd y hy1 hy4 hy3
  rw [ex, ← ey, hy2] at hx2
  omega

omit T in
lemma win_shift {p i q l : ℕ} (hv : Viol w p i) (h1 : i ≤ q) (h2 : q + l + p ≤ i + Lp p) :
    win w (q + p) l = win w q l := by
  refine List.ext_getElem (by rw [length_win, length_win]) fun j h3 h4 => ?_
  rw [length_win] at h3
  rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0, getD_win h3, getD_win h3]
  have := hv (q - i + j) (by omega)
  rw [show q + j = i + (q - i + j) by omega, this]
  congr 1; omega

omit T in
lemma aux_1 {p : ℕ} (h : n + (420 * K + 430) - p + 28 ≤ n + (420 * K + 421)) :
    420 * K + 430 - p + 28 ≤ 420 * K + 421 := by
  have h1 : 37 ≤ p := by
    by_contra hc
    omega
  have h2 := Nat.sub_le_sub_left h1 (420 * K + 430)
  rw [show 420 * K + 430 - 37 = 420 * K + 393 by omega] at h2
  exact (Nat.add_le_add_right h2 28)

omit T in
lemma aux_2 {p i L P : ℕ} (h : n + (420 * K + 330) + 100 + 28 + p ≤ i + L) (h' : i + L ≤ P) :
    n + (420 * K + 330) + 100 + p + 28 ≤ P := by omega

lemma step {M : ℕ} (hG : Good w n M) (hM : n + (420 * K + 421) ≤ M) : Good w n (M + 1) := by
  have hG' := hG.expand T.h12 (T.exact M)
  rw [T.row] at hG'
  have hlen : M + 1 ≤ psum w M := by
    have := (psum_bounds T.h12 n (M - n)).1
    rw [show n + (M - n) = M by omega, T.row] at this
    omega
  intro p i hp h1 h2 hv
  rcases Nat.lt_or_ge i (n + (420 * K + 421)) with hi | hi
  swap
  · exact hG' p i hp hi (by omega) hv
  rcases Nat.lt_or_ge (n + (420 * K + 421)) (i + Lp p) with hj | hj
  swap
  · exact T.good_low p i hp h1 hj hv
  rcases Nat.lt_or_ge p 33 with hs | hs
  · have hL : Lp p ≤ 91 := by unfold Lp; split_ifs <;> omega
    have h3 := List.all_eq_true.1 (List.all_eq_true.1 join_short (i - (n + (420 * K + 330)))
      (List.mem_range.2 (by omega))) (p - 1) (List.mem_range.2 (by omega))
    rw [show p - 1 + 1 = p by omega, (Nat.ble_eq ..).mpr (by omega), (Nat.ble_eq ..).mpr (by omega),
      (vio_iff _ _ _ (by rw [show (JL ++ JR).length = 182 from rfl]; omega) (lt_Lp hp)).2] at h3
    · exact absurd h3 (by decide)
    · intro j hj'
      rw [← T.around (by omega), ← T.around (by omega)]
      have := hv j (by omega)
      rw [show n + (420 * K + 330) + (i - (n + (420 * K + 330)) + j) = i + j by omega, this]
      congr 1; omega
  · have hL : Lp p = 3 * p - 5 := Lp_big (by omega)
    rcases Nat.lt_or_ge (n + (420 * K + 399)) i with h3 | h3
    · -- the marker after the join
      have e := T.mark_3
      rcases Nat.lt_or_ge (i + Lp p) (n + (420 * K + 330) + 100 + 28 + p) with h4 | h4
      · have h5 := win_shift (q := n + (420 * K + 430) - p) (l := 28) hv (by omega) (by omega)
        rw [show n + (420 * K + 430) - p + p = n + (420 * K + 330) + 100 by omega, e] at h5
        rcases Nat.lt_or_ge (n + (420 * K + 421)) (n + (420 * K + 430) - p + 28) with h6 | h6
        · have := T.win_around (l := 28) (s := 64 + (n + (420 * K + 430) - p - (n + (420 * K + 394)))) (by omega) mk3 rfl
            ((congrArg (fun q => win w q 28) (by omega)).trans h5.symm)
          have h7 := List.all_eq_true.1 join_3 _
            (List.mem_range.2 (show n + (420 * K + 430) - p - (n + (420 * K + 394)) < 27 by omega))
          rw [this] at h7; exact absurd h7 (by decide)
        · have h8 : 420 * K + 430 - p + 28 ≤ 420 * K + 421 := aux_1 h6
          exact T.place_3 h8
            ((congrArg (fun q => win w q 28) (by omega)).trans h5.symm)
      · have h5 := win_shift (q := n + (420 * K + 330) + 100) (l := 28) hv (by omega) (by omega)
        rw [e] at h5
        have h8 : n + (420 * K + 430) < n + (420 * K + 330) + 100 + p := by
          have := Nat.lt_add_of_pos_right (n := n + (420 * K + 430)) hp
          linarith
        have h9 : n + (420 * K + 330) + 100 + p + 28 ≤ psum w M := aux_2 h4 (h2.trans hlen)
        exact T.no_mk3 hG h8 h9 h5
    · -- the marker before the join
      have e := T.mark_1
      rcases Nat.lt_or_ge (i + Lp p) (n + (420 * K + 330) + 69 + 17 + p) with h4 | h4
      · have h5 := win_shift (q := n + (420 * K + 399) - p) (l := 17) hv (by omega) (by omega)
        rw [show n + (420 * K + 399) - p + p = n + (420 * K + 330) + 69 by omega, e] at h5
        have := T.place_1 (i := 420 * K + 399 - p) (by omega) ((congrArg (fun q => win w q 17) (by omega)).trans h5.symm)
        omega
      · have h5 := win_shift (q := n + (420 * K + 330) + 69) (l := 17) hv (by omega) (by omega)
        rw [e] at h5
        exact T.no_mk1 (q := n + (420 * K + 330) + 69 + p) hG (by omega) (by omega) h5

/-- **One join.** The word is good from the start of the factor on. -/
theorem good (M : ℕ) : Good w n M := by
  have key : ∀ d, Good w n (n + (420 * K + 421) + d) := fun d => by
    induction d with
    | zero => exact T.good_low
    | succ d ih => exact T.step ih (Nat.le_add_right _ _)
  exact (key M).mono le_rfl (by omega)

end Tail

end Imitations.Internal
