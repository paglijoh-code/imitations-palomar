module

public import Imitations.SelfReading
public import Imitations.CodeData

@[expose] public section

/-!
# Words that stay repetition-poor under expansion

A word of ones and twos is good on a range if it has no factor of period `p` and length `L p` there, with `L 1 = 3`,
`L 2 = 5`, `L 3 = 9` and `L p = 3 p - 5` for `p ≥ 4`. The children of a good range form a good range.
-/

namespace Imitations.Internal

variable {w : ℕ → ℕ}

lemma Lp_big {p : ℕ} (h : 4 ≤ p) : Lp p = 3 * p - 5 := by
  unfold Lp; split_ifs <;> omega

/-- A factor of period `p` and length `Lp p` starts at the site `i`. -/
def Viol (w : ℕ → ℕ) (p i : ℕ) : Prop := ∀ j, j + p < Lp p → w (i + j) = w (i + j + p)

/-- No forbidden factor lies between the cuts `a` and `b`. -/
def Good (w : ℕ → ℕ) (a b : ℕ) : Prop := ∀ p i, 0 < p → a ≤ i → i + Lp p ≤ b → ¬ Viol w p i

lemma Good.mono {a b a' b' : ℕ} (h : Good w a b) (ha : a ≤ a') (hb : b' ≤ b) : Good w a' b' :=
  fun p i hp h1 h2 => h p i hp (ha.trans h1) (h2.trans hb)

/-- The parents between the cuts `a` and `b` have the prescribed children. -/
def Exact (w : ℕ → ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x < b → ∀ i, psum w x ≤ i → i < psum w (x + 1) → w i = 1 + x % 2

lemma Exact.mono {a b a' b' : ℕ} (h : Exact w a b) (ha : a ≤ a') (hb : b' ≤ b) : Exact w a' b' :=
  fun x h1 h2 => h x (ha.trans h1) (h2.trans_le hb)

/-! ### Finite windows -/

/-- The factor of length `n` that starts at the site `i`. -/
def win (w : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, n + 1 => w i :: win w (i + 1) n

lemma length_win (i n : ℕ) : (win w i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [win, List.length_cons, ih]

lemma getD_win {i n j : ℕ} (h : j < n) : (win w i n).getD j 0 = w (i + j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => rw [win, List.getD_cons_succ, ih (by omega)]; congr 1; omega

lemma win_add (i m n : ℕ) : win w i (m + n) = win w i m ++ win w (i + m) n := by
  induction m generalizing i with
  | zero => simp [win]
  | succ m ih =>
    rw [show m + 1 + n = m + n + 1 by omega, win, win, ih, List.cons_append,
      show i + (m + 1) = i + 1 + m by omega]

lemma win_const {c i n : ℕ} (h : ∀ j < n, w (i + j) = c) : win w i n = List.replicate n c := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [win, List.replicate_succ, ih fun j hj => by rw [← h (j + 1) (by omega)]; congr 1; omega]
    rw [← h 0 (by omega)]; rfl

/-- The expansion of a finite word with the colours `c`, `3 - c`, … -/
def ex : ℕ → List ℕ → List ℕ
  | _, [] => []
  | c, a :: l => List.replicate a c ++ ex (3 - c) l

lemma win_ex {x n : ℕ} (h : Exact w x (x + n)) :
    win w (psum w x) (psum w (x + n) - psum w x) = ex (1 + x % 2) (win w x n) := by
  induction n generalizing x with
  | zero => simp [win, ex]
  | succ n ih =>
    have h1 := psum_succ (w := w) x
    have h2 : psum w (x + 1) ≤ psum w (x + 1 + n) := by
      unfold psum; exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [show x + (n + 1) = x + 1 + n by omega,
      show psum w (x + 1 + n) - psum w x = w x + (psum w (x + 1 + n) - psum w (x + 1)) by omega, win_add,
      win, ex, ← h1, ih (h.mono (by omega) (by omega)), win_const (c := 1 + x % 2)]
    · congr 2; omega
    · intro j hj
      exact h x le_rfl (by omega) _ (by omega) (by omega)

/-- The first `n` letters of two words agree. -/
def agree : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | n + 1, a :: l, b :: l' => Nat.beq a b && agree n l l'
  | _ + 1, _, _ => false

lemma agree_iff (n : ℕ) (l l' : List ℕ) (h : n ≤ l.length) (h' : n ≤ l'.length) :
    agree n l l' = true ↔ ∀ j < n, l.getD j 0 = l'.getD j 0 := by
  induction n generalizing l l' with
  | zero => simp [agree]
  | succ n ih =>
    cases l with
    | nil => simp at h
    | cons a l =>
      cases l' with
      | nil => simp at h'
      | cons b l' =>
        rw [agree, Bool.and_eq_true, Nat.beq_eq, ih l l' (by simpa using h) (by simpa using h')]
        constructor
        · rintro ⟨h1, h2⟩ j hj
          cases j with
          | zero => exact h1
          | succ j => exact h2 j (by omega)
        · intro H
          exact ⟨H 0 (by omega), fun j hj => H (j + 1) (by omega)⟩

lemma lt_Lp {p : ℕ} (h : 0 < p) : p < Lp p := by
  unfold Lp; split_ifs <;> omega

/-- The word `l` has period `p` on the forbidden length from the place `i` on. -/
def vio (l : List ℕ) (p i : ℕ) : Bool := agree (Lp p - p) (l.drop i) (l.drop (i + p))

lemma vio_iff (l : List ℕ) (p i : ℕ) (h : i + Lp p ≤ l.length) (hp : p < Lp p) :
    vio l p i = true ↔ ∀ j < Lp p - p, l.getD (i + j) 0 = l.getD (i + j + p) 0 := by
  rw [vio, agree_iff _ _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)]
  refine forall₂_congr fun j _ => ?_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD, show i + p + j = i + j + p by omega]

lemma vio_win {i n p r : ℕ} (hp : 0 < p) (h : Viol w p (i + r)) (hn : r + Lp p ≤ n) :
    vio (win w i n) p r = true := by
  rw [vio_iff _ _ _ (by rwa [length_win]) (lt_Lp hp)]
  intro j hj
  rw [getD_win (by omega), getD_win (by omega), ← add_assoc, h j (by omega)]
  congr 1; omega

/-- All good words of length `n`. -/
def gw : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => ((gw n).flatMap fun l => [1 :: l, 2 :: l]).filter fun l =>
      (List.range (n + 1)).all fun p => !(Nat.ble (Lp (p + 1)) (n + 1) && vio l (p + 1) 0)

lemma vio_win' {i n p : ℕ} (hp : 0 < p) (h : vio (win w i n) p 0 = true) (hn : Lp p ≤ n) : Viol w p i := by
  rw [vio_iff _ _ _ (by rw [length_win]; omega) (lt_Lp hp)] at h
  intro j hj
  have := h j (by omega)
  rwa [zero_add, getD_win (by omega), getD_win (by omega), ← add_assoc] at this

lemma mem_gw (h12 : ∀ i, w i = 1 ∨ w i = 2) {i n : ℕ} (h : Good w i (i + n)) : win w i n ∈ gw n := by
  induction n generalizing i with
  | zero => exact List.mem_singleton.2 rfl
  | succ n ih =>
    rw [gw, List.mem_filter, List.mem_flatMap, List.all_eq_true]
    refine ⟨⟨win w (i + 1) n, ih (h.mono (by omega) (by omega)), ?_⟩, fun p _ => ?_⟩
    · rw [win]
      rcases h12 i with h0 | h0 <;> rw [h0] <;> simp
    · by_contra hc
      rw [Bool.not_eq_true, Bool.not_eq_false', Bool.and_eq_true, Nat.ble_eq] at hc
      obtain ⟨hp, hc⟩ := hc
      exact h (p + 1) i (by omega) le_rfl (by omega) (vio_win' (by omega) hc hp)

/-! ### Short periods -/

/-- No forbidden factor of period at most six starts in the first run of an expansion of a good word of length `n`. -/
def small (n : ℕ) : Bool := (gw n).all fun l => [1, 2].all fun c => [0, 1].all fun r => [1, 2, 3, 4, 5, 6].all fun p =>
  !(Nat.ble (r + 1) (l.getD 0 0) && Nat.ble (r + Lp p) (ex c l).length && vio (ex c l) p r)

lemma small_ok : ∀ n < 14, small n = true := by decide +kernel

lemma psum_mono {x y : ℕ} (h : x ≤ y) : psum w x ≤ psum w y :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma psum_bounds (h12 : ∀ i, w i = 1 ∨ w i = 2) (x n : ℕ) :
    psum w x + n ≤ psum w (x + n) ∧ psum w (x + n) ≤ psum w x + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := psum_succ (w := w) (x + n)
    rw [← add_assoc x]
    rcases h12 (x + n) with h | h <;> omega

lemma good_small (h12 : ∀ i, w i = 1 ∨ w i = 2) {a b p i : ℕ} (hG : Good w a b) (hE : Exact w a b) (hp : 0 < p)
    (hp6 : p ≤ 6) (h1 : psum w a ≤ i) (h2 : i + Lp p ≤ psum w b) : ¬ Viol w p i := by
  intro hv
  have hpos : ∀ i, 0 < w i := fun i => by rcases h12 i with h | h <;> omega
  obtain ⟨x, hx1, hx2⟩ := exists_run hpos i
  have hL : Lp p ≤ 13 ∧ 0 < Lp p := by
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hax : a ≤ x := by
    by_contra hc
    have := psum_mono (w := w) (show x + 1 ≤ a by omega)
    omega
  have hxb : x < b := by
    by_contra hc
    have := psum_mono (w := w) (show b ≤ x by omega)
    omega
  obtain ⟨n, hn, hnb, hnL⟩ : ∃ n, n < 14 ∧ x + n ≤ b ∧ i + Lp p ≤ psum w (x + n) := by
    rcases Nat.lt_or_ge b (x + 13) with h | h
    · exact ⟨b - x, by omega, by omega, by rwa [show x + (b - x) = b by omega]⟩
    · refine ⟨13, by omega, h, ?_⟩
      have h3 := (psum_bounds h12 (x + 1) 12).1
      rw [show x + 1 + 12 = x + 13 by omega] at h3
      omega
  have h0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · rw [add_zero] at hnL; omega
    · exact h
  have hm := mem_gw h12 (hG.mono hax hnb)
  have hs := small_ok n hn
  rw [small, List.all_eq_true] at hs
  have hs := hs _ hm
  rw [List.all_eq_true] at hs
  have hs := hs (1 + x % 2) (by rcases Nat.mod_two_eq_zero_or_one x with h | h <;> rw [h] <;> simp)
  rw [List.all_eq_true] at hs
  have hw := psum_succ (w := w) x
  have hs := hs (i - psum w x) (by
    have : i - psum w x = 0 ∨ i - psum w x = 1 := by rcases h12 x with h | h <;> omega
    rcases this with h | h <;> rw [h] <;> simp)
  rw [List.all_eq_true] at hs
  have hs := hs p (by
    have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  rw [← win_ex (hE.mono hax hnb), length_win, getD_win h0, add_zero,
    vio_win hp (by rwa [show psum w x + (i - psum w x) = i by omega]) (by omega),
    (Nat.ble_eq ..).mpr (by omega), (Nat.ble_eq ..).mpr (by omega)] at hs
  exact absurd hs (by decide)

/-! ### Long periods -/

/-- A cut inside an exact range is the start of a run exactly if the letter changes there. -/
lemma cut_iff (h12 : ∀ i, w i = 1 ∨ w i = 2) {a b c : ℕ} (hE : Exact w a b) (h1 : psum w a < c)
    (h2 : c < psum w b) : (∃ x, psum w x = c) ↔ w (c - 1) ≠ w c := by
  have hpos : ∀ i, 0 < w i := fun i => by rcases h12 i with h | h <;> omega
  obtain ⟨x, hx1, hx2⟩ := exists_run hpos c
  have hax : a ≤ x := by
    by_contra hc
    have := psum_mono (w := w) (show x + 1 ≤ a by omega)
    omega
  have hxb : x < b := by
    by_contra hc
    have := psum_mono (w := w) (show b ≤ x by omega)
    omega
  have e1 := hE x hax hxb c hx1 hx2
  constructor
  · rintro ⟨y, hy⟩
    have hyx : y = x := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have := psum_mono (w := w) (show y + 1 ≤ x by omega)
        have := psum_succ (w := w) y
        have := hpos y
        omega
      · have := psum_mono (w := w) (show x + 1 ≤ y by omega)
        omega
    subst hyx
    have hy0 : a < y := by
      rcases Nat.lt_or_ge a y with h | h
      · exact h
      · have := psum_mono (w := w) h; omega
    have h3 := psum_succ (w := w) (y - 1)
    rw [show y - 1 + 1 = y by omega] at h3
    have := hpos (y - 1)
    have e2 := hE (y - 1) (by omega) (by omega) (c - 1) (by omega)
      (by rw [show y - 1 + 1 = y by omega]; omega)
    omega
  · intro hne
    refine ⟨x, ?_⟩
    by_contra hc
    exact hne ((hE x hax hxb (c - 1) (by omega) (by omega)).trans e1.symm)

/-- **The children of a good range form a good range.** -/
theorem Good.expand (h12 : ∀ i, w i = 1 ∨ w i = 2) {a b : ℕ} (hG : Good w a b) (hE : Exact w a b) :
    Good w (psum w a) (psum w b) := by
  intro p i hp h1 h2 hv
  rcases Nat.lt_or_ge p 7 with hp6 | hp7
  · exact good_small h12 hG hE hp (by omega) h1 h2 hv
  have hpos : ∀ i, 0 < w i := fun i => by rcases h12 i with h | h <;> omega
  have hmono := psum_lt hpos
  rw [Lp_big (by omega)] at h2
  have hv' : ∀ c, i ≤ c → c + p < i + (3 * p - 5) → w c = w (c + p) := by
    intro c hc1 hc2
    have := hv (c - i) (by rw [Lp_big (by omega)]; omega)
    rwa [show i + (c - i) = c by omega] at this
  obtain ⟨e, he⟩ : ∃ e, e = i + (3 * p - 5) := ⟨_, rfl⟩
  rw [← he] at h2 hv'
  -- the first complete run
  obtain ⟨x0, hx0a, hx0i, hx0', hx0d⟩ : ∃ x0, a ≤ x0 ∧ i ≤ psum w x0 ∧ psum w x0 ≤ i + 1 ∧
      (psum w x0 = i → w x0 = 2) := by
    obtain ⟨x, hx1, hx2⟩ := exists_run hpos i
    have hax : a ≤ x := by
      by_contra hc
      have := psum_mono (w := w) (show x + 1 ≤ a by omega)
      omega
    have hs := psum_succ (w := w) x
    rcases h12 x with h | h
    · exact ⟨x + 1, by omega, by omega, by omega, fun _ => by omega⟩
    · rcases Nat.eq_or_lt_of_le hx1 with h3 | h3
      · exact ⟨x, hax, by omega, by omega, fun _ => h⟩
      · exact ⟨x + 1, by omega, by omega, by omega, fun _ => by omega⟩
  -- the end of the last complete run
  obtain ⟨x1, hx1b, hx1e, hx1', hx1d⟩ : ∃ x1, x1 ≤ b ∧ psum w x1 ≤ e ∧ e ≤ psum w x1 + 1 ∧
      (psum w x1 = e → w (x1 - 1) = 2) := by
    obtain ⟨x, hx1, hx2⟩ := exists_run' hpos (show 0 < e by omega)
    have hxb : x < b := hmono.lt_iff_lt.1 (hx1.trans_le h2)
    have hs := psum_succ (w := w) x
    rcases h12 x with h | h
    · exact ⟨x, hxb.le, by omega, by omega, fun _ => by omega⟩
    · rcases Nat.eq_or_lt_of_le hx2 with h3 | h3
      · exact ⟨x + 1, hxb, by omega, by omega, fun _ => h⟩
      · exact ⟨x, hxb.le, by omega, by omega, fun _ => by omega⟩
  have hcut : ∀ c, i < c → c + p < e → ((∃ x, psum w x = c) ↔ ∃ x, psum w x = c + p) := by
    intro c hc1 hc2
    rw [cut_iff h12 hE (by omega) (by omega), cut_iff h12 hE (by omega) (by omega), ← hv' c (by omega) hc2,
      show c + p - 1 = c - 1 + p by omega, ← hv' (c - 1) (by omega) (by omega)]
  -- cuts go to cuts
  have hstep : ∀ x, x0 ≤ x → psum w x + p ≤ psum w x1 → ∃ y, psum w y = psum w x + p := by
    intro x hx hxp
    have hx' := hmono.monotone hx
    rcases Nat.eq_or_lt_of_le hxp with h3 | h3
    · exact ⟨x1, h3.symm⟩
    rcases Nat.eq_or_lt_of_le (hx0i.trans hx') with h4 | h4
    · have hxx : x = x0 := hmono.injective (by omega)
      subst hxx
      have hd := hx0d h4.symm
      have hs := psum_succ (w := w) x
      obtain ⟨y, hy⟩ := (hcut (psum w (x + 1)) (by omega) (by omega)).1 ⟨_, rfl⟩
      have hy0 : y ≠ 0 := by rintro rfl; rw [psum_zero] at hy; omega
      have hs' := psum_succ (w := w) (y - 1)
      rw [show y - 1 + 1 = y by omega] at hs'
      rcases h12 (y - 1) with h5 | h5
      · exfalso
        have h6 := (cut_iff h12 hE (c := psum w x + p + 1) (by omega) (by omega)).1 ⟨y - 1, by omega⟩
        apply h6
        have hax : x < b := hmono.lt_iff_lt.1 (by omega)
        rw [show psum w x + p + 1 - 1 = psum w x + p by omega, ← hv' (psum w x) (by omega) (by omega),
          show psum w x + p + 1 = psum w x + 1 + p by omega, ← hv' (psum w x + 1) (by omega) (by omega),
          hE x hx0a hax _ le_rfl (by omega), hE x hx0a hax _ (by omega) (by omega)]
      · exact ⟨y - 1, by omega⟩
    · exact (hcut _ h4 (by omega)).1 ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hstep x0 le_rfl (by omega)
  have hyx : x0 < y := hmono.lt_iff_lt.1 (by omega)
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hyx.le
  have hall : ∀ t, psum w (x0 + t) + p ≤ psum w x1 → psum w (x0 + q + t) = psum w (x0 + t) + p := by
    intro t
    induction t with
    | zero => exact fun _ => hy
    | succ t ih =>
      intro ht
      have hs := psum_succ (w := w) (x0 + t)
      have h0 := hpos (x0 + t)
      have ih := ih (by rw [← add_assoc] at ht; omega)
      obtain ⟨z, hz⟩ := hstep (x0 + (t + 1)) (by omega) ht
      have hz1 : x0 + q + t < z := hmono.lt_iff_lt.1 (by rw [← add_assoc] at hz; omega)
      rcases Nat.eq_or_lt_of_le (show x0 + q + t + 1 ≤ z from hz1) with h3 | h3
      · rw [show x0 + q + (t + 1) = z by omega, hz]
      · exfalso
        have h4 := hmono h3
        have h5 := hmono (Nat.lt_succ_self (x0 + q + t))
        have hge := hmono.monotone (show x0 ≤ x0 + t by omega)
        rw [← add_assoc] at hz ht
        change _ < psum w (x0 + q + t + 1) at h5
        obtain ⟨u, hu⟩ := (hcut (psum w (x0 + q + t + 1) - p) (by omega) (by omega)).2 ⟨x0 + q + t + 1, by omega⟩
        have h6 : x0 + t < u := hmono.lt_iff_lt.1 (by omega)
        have h7 : u < x0 + t + 1 := hmono.lt_iff_lt.1 (by omega)
        omega
  -- the number of runs in a period is even and at least four
  have hx1x0 : x0 < x1 := hmono.lt_iff_lt.1 (by omega)
  have hqx : x0 + q < b := hmono.lt_iff_lt.1 (by omega)
  have heven : q % 2 = 0 := by
    have e1 := hE x0 hx0a (by omega) _ le_rfl (hmono (Nat.lt_succ_self _))
    have e2 := hE (x0 + q) (by omega) hqx _ le_rfl (hmono (Nat.lt_succ_self _))
    rw [hy, ← hv' _ hx0i (by omega), e1] at e2
    omega
  have hq4 : 4 ≤ q := by
    by_contra hc
    have hq2 : q = 2 := by omega
    subst hq2
    have := (psum_bounds h12 x0 2).2
    omega
  have hall' : ∀ t, x0 + q + t ≤ x1 → psum w (x0 + q + t) = psum w (x0 + t) + p := by
    intro t
    induction t with
    | zero => exact fun _ => hy
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      apply hall
      by_contra hc
      have s1 := psum_succ (w := w) (x0 + t)
      have s2 := psum_succ (w := w) (x0 + q + t)
      have h3 := hmono.monotone (show x0 + q + t + 1 ≤ x1 by omega)
      have h4 := hmono.monotone (show x0 ≤ x0 + t by omega)
      rw [← add_assoc] at hc
      have h5 : w (x0 + t) = 2 ∧ w (x0 + q + t) = 1 := by
        rcases h12 (x0 + t) with h | h <;> rcases h12 (x0 + q + t) with h' | h' <;> omega
      have h6 : psum w (x0 + q + t + 1) = psum w x1 := by omega
      have h7 : x0 + q + t + 1 = x1 := hmono.injective h6
      have h8 : psum w x1 < e := by
        rcases Nat.eq_or_lt_of_le hx1e with h | h
        · have := hx1d h
          rw [← h7, Nat.add_sub_cancel] at this
          omega
        · exact h
      obtain ⟨u, hu⟩ := (hcut (psum w (x0 + t) + 1) (by omega) (by omega)).2 ⟨x0 + q + t + 1, by omega⟩
      have h9 : x0 + t < u := hmono.lt_iff_lt.1 (by omega)
      have h10 : u < x0 + t + 1 := hmono.lt_iff_lt.1 (by omega)
      omega
  have h2q := hall q (by omega)
  have h2q' : x0 + q + q ≤ x1 := hmono.le_iff_le.1 (by omega)
  have hlong : x0 + (3 * q - 5) ≤ x1 := by
    by_contra hc
    obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show x0 + q ≤ x1 by omega)
    have e1 := hall' z (by omega)
    rw [← hz] at e1
    have e2 := hmono.monotone (show x0 + z + 6 ≤ x0 + q + q by omega)
    have three : ∀ x, x0 ≤ x → x + 3 ≤ x1 → psum w x + 4 ≤ psum w (x + 3) := by
      intro x hx hx'
      have g := hG 1 x one_pos (by omega) (by change x + 3 ≤ b; omega)
      have t1 := psum_succ (w := w) x
      have t2 := psum_succ (w := w) (x + 1)
      have t3 : psum w (x + 3) = psum w (x + 1 + 1) + w (x + 2) := psum_succ (x + 2)
      by_contra hcon
      apply g
      intro j hj
      have hj2 : j + 1 < 3 := hj
      rcases h12 x with h | h <;> rcases h12 (x + 1) with h' | h' <;> rcases h12 (x + 2) with h'' | h'' <;>
        try omega
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl
      · exact h.trans h'.symm
      · exact h'.trans h''.symm
    have t1 := three (x0 + z) (by omega) (by omega)
    have t2 := three (x0 + z + 3) (by omega) (by omega)
    rw [show x0 + z + 3 + 3 = x0 + z + 6 by omega] at t2
    omega
  refine hG q x0 (by omega) hx0a (by rw [Lp_big hq4]; omega) fun j hj => ?_
  rw [Lp_big hq4] at hj
  have e1 := hall' j (by omega)
  have e2 := hall' (j + 1) (by omega)
  have s1 := psum_succ (w := w) (x0 + j)
  have s2 := psum_succ (w := w) (x0 + q + j)
  rw [← add_assoc, ← add_assoc] at e2
  rw [show x0 + j + q = x0 + q + j by omega]
  omega

end Imitations.Internal
