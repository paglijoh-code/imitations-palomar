module

public import Imitations.MarkedSquares
public import Imitations.Selection

@[expose] public section

/-!
# Theorem C: a self-reader that follows a target, with distinct columns
-/

namespace Imitations.Internal

open Finset

variable {T : ℕ → ℝ} {w : ℕ → ℕ}

/-! ### Heights of cuts -/

lemma Kn.unique (hw : ∀ i, 0 < w i) {n n' u u' y : ℕ} (h : Kn w n u y) (h' : Kn w n' u' y) : n = n' ∧ u = u' := by
  have key : ∀ n n' u u', n ≤ n' → Kn w n u y → Kn w n' u' y → n = n' ∧ u = u' := by
    intro n n' u u' hn h h'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    have e := h.2.2.trans h'.2.2.symm
    rw [Function.iterate_add_apply] at e
    have e2 := (psum_lt hw).injective.iterate n e
    rcases k with _ | k
    · exact ⟨rfl, e2⟩
    · rw [Function.iterate_succ_apply'] at e2
      exact absurd e2.symm (h.2.1 _)
  rcases le_total n n' with hn | hn
  · exact key _ _ _ _ hn h h'
  · obtain ⟨h1, h2⟩ := key _ _ _ _ hn h' h; exact ⟨h1.symm, h2.symm⟩

lemma Kn.succ {n u y : ℕ} (h : Kn w n u y) : Kn w (n + 1) u (psum w y) :=
  ⟨h.1, h.2.1, by rw [Function.iterate_succ_apply', h.2.2]⟩

lemma Kn.iter {n u y : ℕ} (h : Kn w n u y) (i : ℕ) : Kn w (n + i) u ((psum w)^[i] y) := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.succ

lemma exists_Kn (hw : ∀ i, 0 < w i) (h0 : 2 ≤ w 0) (y : ℕ) (hy : 0 < y) : ∃ n u, Kn w n u y := by
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases h : ∃ t, psum w t = y
    · obtain ⟨t, rfl⟩ := h
      have ht : 0 < t := Nat.pos_of_ne_zero fun h => by subst h; simp at hy
      obtain ⟨n, u, h1⟩ := ih t (lt_psum hw h0 ht) ht
      exact ⟨n + 1, u, h1.succ⟩
    · exact ⟨0, y, hy, fun t ht => h ⟨t, ht⟩, rfl⟩

/-- Two progressions of marks that agree from some point on are equal. -/
lemma mark_inj {a b u u' : ℕ} (h : ∀ i ≥ 10, Mark (a + i) u ↔ Mark (b + i) u') : a = b ∧ u = u' := by
  have key : ∀ {a b u u' : ℕ}, (∀ i ≥ 10, Mark (a + i) u → Mark (b + i) u') →
      ∃ j, 0 < j ∧ 2 * u + 1 = (2 * u' + 1) * (2 ^ j - 1) ∧
        ∀ᶠ m in Filter.atTop, (2 * u + 1) * 2 ^ m + b = (2 * u' + 1) * 2 ^ m + a := by
    intro a b u u' h
    have step : ∀ m ≥ a + 10, ∃ j, 0 < j ∧ 2 * u + 1 = (2 * u' + 1) * (2 ^ j - 1) ∧
        (2 * u + 1) * 2 ^ m + b = (2 * u' + 1) * 2 ^ m + a := by
      intro m hm
      have big : m < 2 ^ m := Nat.lt_two_pow_self
      have big2 : 2 ^ m ≤ (2 * u + 1) * 2 ^ m := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨k, hk⟩ := h ((2 * u + 1) * 2 ^ m - a) (by omega) ⟨m, by omega⟩
      have d : (2 * u + 1) * 2 ^ (m + 1) = 2 * ((2 * u + 1) * 2 ^ m) := by ring
      obtain ⟨l, hl⟩ := h (2 * ((2 * u + 1) * 2 ^ m) - a) (by omega) ⟨m + 1, by omega⟩
      have e : (2 * u' + 1) * 2 ^ k + (2 * u + 1) * 2 ^ m = (2 * u' + 1) * 2 ^ l := by omega
      have hkl : k < l := by
        by_contra hne
        have := Nat.mul_le_mul_left (2 * u' + 1) (Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hne))
        omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkl.le
      have hj : 0 < j := by omega
      have e1 : (2 * u + 1) * 2 ^ m = (2 * u' + 1) * (2 ^ j - 1) * 2 ^ k := by
        obtain ⟨c, hc⟩ : ∃ c, 2 ^ j = c + 1 := ⟨2 ^ j - 1, by have := Nat.one_le_two_pow (n := j); omega⟩
        rw [pow_add, hc] at e
        rw [hc, Nat.add_sub_cancel]
        linarith [e, show (2 * u' + 1) * (2 ^ k * (c + 1)) = (2 * u' + 1) * c * 2 ^ k + (2 * u' + 1) * 2 ^ k by ring]
      have odd1 : ¬ 2 ∣ 2 * u + 1 := by omega
      have odd2 : ¬ 2 ∣ (2 * u' + 1) * (2 ^ j - 1) := by
        rw [Nat.prime_two.dvd_mul]
        have : 2 ∣ 2 ^ j := dvd_pow_self 2 hj.ne'
        have := Nat.one_le_two_pow (n := j)
        omega
      have hkm : k = m := by
        rcases Nat.lt_trichotomy k m with h1 | h1 | h1
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h1
          refine absurd ⟨(2 * u + 1) * 2 ^ c, ?_⟩ odd2
          apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ k by positivity)
          rw [← e1]; ring
        · exact h1
        · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt h1
          refine absurd ⟨(2 * u' + 1) * (2 ^ j - 1) * 2 ^ c, ?_⟩ odd1
          apply Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ m by positivity)
          rw [e1]; ring
      subst hkm
      exact ⟨j, hj, Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ k by positivity) e1, by omega⟩
    obtain ⟨j, h1, h2, -⟩ := step (a + 10) le_rfl
    exact ⟨j, h1, h2, Filter.eventually_atTop.mpr ⟨a + 10, fun m hm => (step m hm).choose_spec.2.2⟩⟩
  obtain ⟨j, h1, h2, h3⟩ := key fun i hi => (h i hi).mp
  obtain ⟨j', h1', h2', -⟩ := key fun i hi => (h i hi).mpr
  have le1 : ∀ {j : ℕ}, 0 < j → 1 ≤ 2 ^ j - 1 := fun {j} hj => by
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) hj; omega
  have g1 := Nat.mul_le_mul_left (2 * u' + 1) (le1 h1)
  have g2 := Nat.mul_le_mul_left (2 * u + 1) (le1 h1')
  have e : u = u' := by omega
  subst e
  obtain ⟨m, hm⟩ := h3.exists
  exact ⟨by omega, rfl⟩

namespace Track

variable (h : Track T w)
include h

lemma seed_sum {n : ℕ} (hn : n ≤ 81) : psum w n = ∑ i ∈ range n, seedC.getD i 1 :=
  sum_congr rfl fun i hi => h.seed i ((mem_range.mp hi).trans_le hn)

lemma seed_P {x : ℕ} (hx : x ≤ 9) : psum w x = 9 * x := by
  rw [h.seed_sum (by omega)]; revert x; decide

lemma mono : StrictMono (psum w) := psum_lt h.pos

lemma w_zero : w 0 = 9 := h.seed 0 (by norm_num)

/-- The colours. -/
lemma colour (x : ℕ) : (x % 2 = 0 → w (psum w x) = 9) ∧ (x % 2 = 1 → w (psum w x) = 12 ∨ w (psum w x) = 31) := by
  rcases Nat.lt_or_ge x 9 with hx | hx
  · rw [h.seed_P hx.le, h.seed _ (by omega)]; revert x; decide
  · obtain ⟨v, h1, h2⟩ := exists_run h.pos x
    have hv : 1 ≤ v := by
      by_contra hv
      rw [show v = 0 by omega, h.seed_P (by norm_num)] at h2; omega
    rw [h.rule v hv x h1 h2]
    exact ⟨fun hx => sel_even hx, fun hx => sel_odd hx⟩

lemma letters (i : ℕ) : w i = 9 ∨ w i = 12 ∨ w i = 31 := by
  obtain ⟨x, h1, h2⟩ := exists_run h.pos i
  rw [h.run x i h1 h2]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx
  · exact Or.inl ((h.colour x).1 hx)
  · exact Or.inr ((h.colour x).2 hx)

lemma selfReader : SelfReader w := by
  refine ⟨h.pos, h.run, fun x => ?_⟩
  have h1 := h.colour x
  have h2 := h.colour (x + 1)
  omega

lemma twice (x : ℕ) : psum w (psum w (x + 1)) = psum w (psum w x) + w x * w (psum w x) := by
  have key : ∀ r ≤ w x, psum w (psum w x + r) = psum w (psum w x) + r * w (psum w x) := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, psum_succ, ih (by omega), h.run x (psum w x + r) (by omega) (by rw [psum_succ]; omega)]
      ring
  rw [psum_succ x, key _ le_rfl]

lemma block_sum (v : ℕ) : psum w (psum w (psum w (v + 1))) = psum w (psum w (psum w v)) +
    w (psum w v) * ∑ y ∈ Ico (psum w v) (psum w (v + 1)), w (psum w y) := by
  have key : ∀ z, psum w v ≤ z → z ≤ psum w (v + 1) → psum w (psum w z) = psum w (psum w (psum w v)) +
      w (psum w v) * ∑ y ∈ Ico (psum w v) z, w (psum w y) := by
    intro z hz
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ z hz ih =>
      intro h2
      rw [h.twice, ih (by omega), sum_Ico_succ_top hz, h.run v z hz (by omega)]; ring
  exact key _ (h.mono (Nat.lt_succ_self v)).le le_rfl

lemma block_len (v : ℕ) : psum w v + 9 ≤ psum w (v + 1) := by
  have := h.letters v; rw [psum_succ]; omega

/-- The third digit after an odd block. -/
lemma digit_step {v : ℕ} (hv : 1 ≤ v) (hL : w (psum w v) % 2 = 1) :
    psum w (psum w (psum w (v + 1))) % 2 = 1 ↔ Tg w v := by
  have e : ∑ y ∈ Ico (psum w v) (psum w (v + 1)), w (psum w y) =
      ∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y :=
    sum_congr rfl fun y hy => h.rule v hv y (mem_Ico.mp hy).1 (mem_Ico.mp hy).2
  have p : (∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y) % 2 = 1 ↔ _ := sel_parity (h.block_len v)
  rw [h.block_sum, e, Nat.add_mod, Nat.mul_mod, hL]
  generalize (∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y) = A at p ⊢
  by_cases ht : Tg w v
  · simp only [ht, iff_true] at p ⊢; omega
  · simp only [ht, iff_false] at p ⊢; omega

/-- **The colour of an odd run is recorded by digit three of its cut.** -/
theorem digit_colour {x : ℕ} (hx : x % 2 = 1) : psum w (psum w (psum w x)) % 2 = 1 ↔ w (psum w x) = 31 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = v + 1 := ⟨x - 1, by omega⟩
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · have p1 : psum w (0 + 1) = 9 := h.seed_P (by norm_num)
    have p9 : psum w 9 = 81 := h.seed_P le_rfl
    rw [p1, p9, h.seed _ (by norm_num), h.seed_sum le_rfl]
    decide +kernel
  · rw [h.digit_step hv (by rw [(h.colour v).1 (by omega)]), Tg]
    exact ⟨fun h1 => h1.elim (·.2) fun h2 => by omega, fun h1 => Or.inl ⟨hx, h1⟩⟩

lemma P_ge {a b : ℕ} (hab : a ≤ b) : psum w a + 9 * (b - a) ≤ psum w b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => have := h.letters b; rw [psum_succ]; omega

lemma iter_ge (j : ℕ) {a b : ℕ} (hab : a < b) : (psum w)^[j] a + 9 ^ j ≤ (psum w)^[j] b := by
  induction j with
  | zero => simpa using hab
  | succ j ih =>
    have p : 0 < 9 ^ j := by positivity
    have := h.P_ge (show (psum w)^[j] a ≤ (psum w)^[j] b by omega)
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ]; omega

lemma sp_eq {t : ℕ} (ht : Sp w t) : ∃ s, 0 < s ∧ (psum w)^[9] s = t := by
  obtain ⟨n, hn, u, h1, h2, h3⟩ := ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Function.iterate_add_apply] at h3
  have : u ≤ (psum w)^[k] u := Function.id_le_iterate_of_id_le (fun x => le_psum h.pos x) k u
  exact ⟨_, by omega, h3⟩

/-- Prescriptions are far apart. -/
lemma sp_far {t t' : ℕ} (ht : Sp w t) (ht' : Sp w t') (hlt : t < t') : t + 1000 ≤ t' := by
  obtain ⟨s, -, rfl⟩ := h.sp_eq ht
  obtain ⟨s', -, rfl⟩ := h.sp_eq ht'
  have : s < s' := by
    by_contra hne
    have := (h.mono.iterate 9).monotone (not_lt.mp hne); omega
  have := h.iter_ge 9 this
  norm_num at this ⊢; omega

lemma sp_big {t : ℕ} (ht : Sp w t) : 1000 ≤ t := by
  obtain ⟨s, h0, rfl⟩ := h.sp_eq ht
  have := h.iter_ge 9 h0
  norm_num at this ⊢; omega

/-- **Digit three of the cut `P^n u`**, for `n ≥ 10`, follows the prescription. -/
theorem digit_mark {n u y : ℕ} (hn : 10 ≤ n) (hK : Kn w n u y) :
    psum w (psum w (psum w y)) % 2 = 1 ↔ Mark n u := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, hKt, rfl⟩ : ∃ t, Kn w m u t ∧ psum w t = y :=
    ⟨_, ⟨hK.1, hK.2.1, rfl⟩, (Function.iterate_succ_apply' (psum w) m u).symm.trans hK.2.2⟩
  have hsp : Sp w t := ⟨m, by omega, u, hKt⟩
  have ht := h.sp_big hsp
  have ltt := h.mono (Nat.lt_succ_self t)
  rcases Nat.mod_two_eq_zero_or_one (psum w t) with hy | hy
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hl := h.block_len s
    obtain ⟨v, hv⟩ : ∃ v, psum w (s + 1) = v + 1 := ⟨psum w (s + 1) - 1, by omega⟩
    have hv1 : 1 ≤ v := by omega
    have c : w (psum w v) = 31 := (h.rule s (by omega) v (by omega) (by omega)).trans
      (sel_last (by omega) hsp hv.symm hl)
    rw [hv, h.digit_step hv1 (by rw [c]), Tg, ← hv]
    constructor
    · rintro (h1 | ⟨-, n', -, u', h2, h3⟩)
      · omega
      · obtain ⟨rfl, rfl⟩ := h2.unique h.pos hK; exact h3
    · exact fun h1 => Or.inr ⟨hy, m + 1, hn, u, hK, h1⟩
  · rw [h.digit_colour hy, h.rule t (by omega) _ le_rfl ltt]
    refine (sel_first hy hsp).trans ⟨?_, fun h1 => ⟨m, by omega, u, hKt, h1⟩⟩
    rintro ⟨n', -, u', h2, h3⟩
    obtain ⟨rfl, rfl⟩ := h2.unique h.pos hKt; exact h3

/-- **All columns are distinct.** -/
theorem columns {x y : ℕ} (hs : SameCol w x y) : x = y := by
  have im : ∀ i, SameCol w ((psum w)^[i] x) ((psum w)^[i] y) := fun i => by
    induction i with
    | zero => exact hs
    | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.image
  have h0 : 2 ≤ w 0 := by rw [h.w_zero]; norm_num
  have zero : ∀ {y}, 0 < y → (∀ i, (psum w)^[i] y % 2 = 0) → False := by
    intro y hy hz
    obtain ⟨n, u, hK⟩ := exists_Kn h.pos h0 y hy
    have big : n + 10 < 2 ^ (n + 10) := Nat.lt_two_pow_self
    have big2 : 2 ^ (n + 10) ≤ (2 * u + 1) * 2 ^ (n + 10) := Nat.le_mul_of_pos_left _ (by omega)
    have := (h.digit_mark (by omega) (hK.iter ((2 * u + 1) * 2 ^ (n + 10) - n))).mpr ⟨n + 10, by omega⟩
    rw [← Function.iterate_succ_apply' (psum w), ← Function.iterate_succ_apply' (psum w),
      ← Function.iterate_succ_apply' (psum w), hz] at this
    omega
  have z0 : ∀ i, (psum w)^[i] 0 = 0 := fun i => Function.iterate_fixed rfl i
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · by_contra hne
    exact zero (y := y) (by omega) fun i => by rw [← (im i).mod, z0]
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · exact (zero hx fun i => by rw [(im i).mod, z0]).elim
  obtain ⟨n, u, hK⟩ := exists_Kn h.pos h0 x hx
  obtain ⟨n', u', hK'⟩ := exists_Kn h.pos h0 y hy
  obtain ⟨rfl, rfl⟩ := mark_inj (a := n) (b := n') (u := u) (u' := u') fun i hi => by
    rw [← h.digit_mark (by omega) (hK.iter i), ← h.digit_mark (by omega) (hK'.iter i), (im i).image.image.image.mod]
  exact hK.2.2.symm.trans hK'.2.2

/-! ### Following the target -/

/-- The error of the word at a cut. -/
def err (T : ℕ → ℝ) (w : ℕ → ℕ) (y : ℕ) : ℝ := psum w y - T y

variable (hT : ∀ x, 69 / 5 ≤ T (x + 1) - T x ∧ T (x + 1) - T x ≤ 76 / 5)
include hT

omit h in
lemma T_diff (y n : ℕ) : 69 / 5 * (n : ℝ) ≤ T (y + n) - T y ∧ T (y + n) - T y ≤ 76 / 5 * (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => have := hT (y + n); rw [← add_assoc]; push_cast; constructor <;> linarith [ih.1, ih.2, this.1, this.2]

lemma err_diff (y n : ℕ) : |err T w (y + n) - err T w y| ≤ 18 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hT (y + n)
    have h2 : (9 : ℝ) ≤ w (y + n) ∧ (w (y + n) : ℝ) ≤ 31 := by
      rcases h.letters (y + n) with e | e | e <;> rw [e] <;> norm_num
    have h3 : err T w (y + (n + 1)) - err T w (y + n) = w (y + n) - (T (y + n + 1) - T (y + n)) := by
      rw [← add_assoc, err, err, psum_succ]; push_cast; ring
    rw [abs_le] at ih ⊢
    push_cast
    constructor <;> linarith [ih.1, ih.2, h1.1, h1.2, h2.1, h2.2]

/-- The error at the start of the output of block `v`. -/
def Er (T : ℕ → ℝ) (w : ℕ → ℕ) (v : ℕ) : ℝ := err T w (psum w (psum w v))

omit hT in
lemma out_len (v : ℕ) : w v * w (psum w v) ≤ 961 := by
  rcases h.letters v with e | e | e <;> rcases h.letters (psum w v) with e' | e' | e' <;> rw [e, e'] <;> norm_num

lemma Er_diff (v : ℕ) : |Er T w (v + 1) - Er T w v| ≤ 17298 := by
  have h1 := h.err_diff hT (psum w (psum w v)) (w v * w (psum w v))
  have h2 : ((w v * w (psum w v) : ℕ) : ℝ) ≤ 961 := by exact_mod_cast h.out_len v
  rw [Er, Er, h.twice]; linarith

lemma Er_normal {v : ℕ} (hv : 1 ≤ v) (h0 : ¬ Sp w v) (h1 : ¬ Sp w (v + 1)) :
    |Er T w (v + 1)| ≤ max (|Er T w v| - 82) 17298 := by
  have d := abs_le.mp (h.Er_diff hT v)
  have hm : psum w (v + 1) = psum w v + 9 ∨ psum w (v + 1) = psum w v + 12 ∨ psum w (v + 1) = psum w v + 31 := by
    rw [psum_succ]; have := h.letters v; omega
  have hm' : psum w (v + 1) - psum w v = w v := by rw [psum_succ]; omega
  have e : ∑ y ∈ Ico (psum w v) (psum w (v + 1)), w (psum w y) =
      ∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y :=
    sum_congr rfl fun y hy => h.rule v hv y (mem_Ico.mp hy).1 (mem_Ico.mp hy).2
  have q := sel_normal (hi := (psum w (psum w (psum w v)) : ℝ) < T (psum w (psum w v))) (f0 := Sp w v) (b0 := Sb w v)
    (f1 := Sp w (v + 1)) (o := ¬ (psum w (psum w (psum w v)) % 2 = 1 ↔ Tg w v)) h0 h1 hm
  change (_ → 5 * ∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y + 46 ≤ _) ∧
    (_ → _ ≤ 5 * ∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y) at q
  have b := h.block_sum v
  rw [e] at b
  rw [hm'] at q
  generalize (∑ y ∈ Ico (psum w v) (psum w (v + 1)), colv T w v y) = A at q b
  have t := T_diff hT (psum w (psum w v)) (w v * w (psum w v))
  rw [← h.twice] at t
  have L : (9 : ℝ) ≤ w (psum w v) := by rcases h.letters (psum w v) with e | e | e <;> rw [e] <;> norm_num
  have b' : (psum w (psum w (psum w (v + 1))) : ℝ) = psum w (psum w (psum w v)) + w (psum w v) * A := by
    exact_mod_cast b
  have ed : Er T w (v + 1) - Er T w v =
      w (psum w v) * A - (T (psum w (psum w (v + 1))) - T (psum w (psum w v))) := by
    rw [Er, Er, err, err, b']; ring
  push_cast at t
  rcases lt_or_ge (Er T w v) 0 with hE | hE
  · have q' : (76 * (w v : ℝ) + 66) ≤ 5 * A := by exact_mod_cast q.2 (by rw [Er, err] at hE; linarith)
    have := mul_le_mul_of_nonneg_left q' (show (0 : ℝ) ≤ w (psum w v) by linarith)
    have inc : 82 ≤ Er T w (v + 1) - Er T w v := by rw [ed]; nlinarith [t.1, t.2]
    rw [abs_of_neg hE]
    rcases abs_cases (Er T w (v + 1)) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5]
    · exact le_max_of_le_right (by linarith [d.2])
    · exact le_max_of_le_left (by linarith)
  · have q' : 5 * (A : ℝ) + 46 ≤ 69 * w v := by exact_mod_cast q.1 (by rw [Er, err] at hE; linarith)
    have := mul_le_mul_of_nonneg_left q' (show (0 : ℝ) ≤ w (psum w v) by linarith)
    have inc : Er T w (v + 1) - Er T w v ≤ -82 := by rw [ed]; nlinarith [t.1, t.2]
    rw [abs_of_nonneg hE]
    rcases abs_cases (Er T w (v + 1)) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5]
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith [d.1])

lemma Er_bounded : ∃ B : ℝ, ∀ v ≥ 1, |Er T w v| ≤ B := by
  set A : ℝ := |Er T w 1| + 17298 with hA
  have A1 := abs_nonneg (Er T w 1)
  have key : ∀ v ≥ 1, |Er T w v| ≤ A + 34596 ∧ (Sp w v → |Er T w v| ≤ A + 17298) ∧
      ∀ k : ℕ, k < v → (∀ t, v - k ≤ t → t ≤ v → ¬ Sp w t) → |Er T w v| ≤ max A (A + 34596 - 82 * k) := by
    intro v hv
    induction v, hv using Nat.le_induction with
    | base => exact ⟨by linarith, fun _ => by linarith, fun k _ _ => le_max_of_le_left (by linarith)⟩
    | succ v hv ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have d := (abs_sub_abs_le_abs_sub (Er T w (v + 1)) (Er T w v)).trans (h.Er_diff hT v)
      have ab : |Er T w (v + 1)| ≤ A + 34596 ∧ (Sp w (v + 1) → |Er T w (v + 1)| ≤ A + 17298) := by
        by_cases s1 : Sp w (v + 1)
        · have big := h.sp_big s1
          have := i3 450 (by omega) fun t t1 t2 ht => by have := h.sp_far ht s1 (by omega); omega
          rw [max_eq_left (by push_cast; linarith)] at this
          exact ⟨by linarith, fun _ => by linarith⟩
        · refine ⟨?_, fun h => absurd h s1⟩
          by_cases s0 : Sp w v
          · have := i2 s0; linarith
          · exact (h.Er_normal hT hv s0 s1).trans (max_le (by linarith) (by linarith))
      refine ⟨ab.1, ab.2, fun k hk hs => ?_⟩
      rcases k with _ | k
      · exact le_max_of_le_right (by push_cast; linarith [ab.1])
      · have := i3 k (by omega) fun t t1 t2 => hs t (by omega) (by omega)
        refine (h.Er_normal hT hv (hs v (by omega) (by omega)) (hs (v + 1) (by omega) le_rfl)).trans (max_le ?_ ?_)
        · rcases le_max_iff.mp this with h5 | h5
          · exact le_max_of_le_left (by linarith)
          · exact le_max_of_le_right (by push_cast; linarith)
        · exact le_max_of_le_left (by linarith)
  exact ⟨_, fun v hv => (key v hv).1⟩

/-- **The word follows the target.** -/
theorem follows : ∃ C : ℝ, ∀ x, |(psum w x : ℝ) - T x| ≤ C := by
  obtain ⟨B, hB⟩ := h.Er_bounded hT
  refine ⟨max B |Er T w 0| + 17298, fun x => ?_⟩
  obtain ⟨y, h1, h2⟩ := exists_run h.pos x
  obtain ⟨v, h3, h4⟩ := exists_run h.pos y
  have h5 := h.mono.monotone h3
  have h6 := h.mono.monotone (show y + 1 ≤ psum w (v + 1) by omega)
  have h7 := h.twice v
  have h8 := h.out_len v
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (h5.trans h1)
  have h9 := h.err_diff hT (psum w (psum w v)) n
  have h10 : (n : ℝ) ≤ 961 := by exact_mod_cast (show n ≤ 961 by omega)
  have h11 : |Er T w v| ≤ max B |Er T w 0| := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · exact le_max_right _ _
    · exact le_max_of_le_left (hB v hv)
  have h12 := abs_sub_abs_le_abs_sub (err T w (psum w (psum w v) + n)) (err T w (psum w (psum w v)))
  change |err T w _| ≤ _
  rw [Er] at h11
  linarith

end Track

/-- **Theorem C, the word.** For every target whose successive differences lie in `[13.8, 15.2]` there is a self-reader
on 9, 12, 31 that follows it with a bounded error and has distinct columns; the colour of run `x` is 9 if `x` is even,
and otherwise 12 or 31 by digit three of the column of the cut `x`. The condition `T 0 = 0` is not needed. -/
theorem theorem_C (T : ℕ → ℝ) (hT : ∀ x, 69 / 5 ≤ T (x + 1) - T x ∧ T (x + 1) - T x ≤ 76 / 5) :
    ∃ w : ℕ → ℕ, SelfReader w ∧ Set.range w = {9, 12, 31} ∧ (∃ C : ℝ, ∀ x, |(psum w x : ℝ) - T x| ≤ C) ∧
      (∀ x y, SameCol w x y → x = y) ∧
      ∀ x, w (psum w x) = if x % 2 = 0 then 9 else if (psum w)^[3] x % 2 = 0 then 12 else 31 := by
  obtain ⟨w, h⟩ := exists_track T
  refine ⟨w, h.selfReader, ?_, h.follows hT, fun x y => h.columns, fun x => ?_⟩
  · ext a
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; exact h.letters i
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, h.seed 0 (by norm_num)⟩
      · exact ⟨9, h.seed 9 (by norm_num)⟩
      · exact ⟨63, h.seed 63 (by norm_num)⟩
  · have c := h.colour x
    split_ifs with h1 h2
    · exact c.1 h1
    · have := h.digit_colour (x := x) (by omega)
      change psum w (psum w (psum w x)) % 2 = 0 at h2
      have := c.2 (by omega); omega
    · have := h.digit_colour (x := x) (by omega)
      change ¬ psum w (psum w (psum w x)) % 2 = 0 at h2
      omega

end Imitations.Internal
