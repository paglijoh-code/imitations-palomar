module

public import Imitations.SelfReading

@[expose] public section

/-!
# Theorem C: the choice of colours

Runs are grouped in blocks: block `v` consists of the runs with index in `[P v, P (v + 1))`, which all have the same
length. In each block the free odd indices get one colour, chosen by comparison with the target, and one reserved odd
index repairs the parity of the third digit of the next cut.
-/

namespace Imitations.Internal

open Finset Classical

/-- The colour before the repair. -/
noncomputable def dflt (l r : ℕ) (hi f0 b0 f1 : Prop) (x : ℕ) : ℕ :=
  if x % 2 = 0 then 9 else if x = l ∧ f0 then (if b0 then 31 else 12)
  else if x + 1 = r ∧ f1 then 31 else if hi then 31 else 12

/-- The reserved index of a block. -/
def rsv (l : ℕ) : ℕ := if l % 2 = 0 then l + 5 else l + 4

/-- The colour of run `x` in the block `[l, r)`. -/
noncomputable def sel (l r : ℕ) (hi f0 b0 f1 o : Prop) (x : ℕ) : ℕ :=
  if x = rsv l ∧ ¬ ((∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y) % 2 = 1 ↔ o) then 43 - dflt l r hi f0 b0 f1 x
  else dflt l r hi f0 b0 f1 x

variable {l r : ℕ} {hi f0 b0 f1 o : Prop}

lemma dflt_even {x : ℕ} (hx : x % 2 = 0) : dflt l r hi f0 b0 f1 x = 9 := by simp [dflt, hx]

lemma dflt_odd {x : ℕ} (hx : x % 2 = 1) : dflt l r hi f0 b0 f1 x = 12 ∨ dflt l r hi f0 b0 f1 x = 31 := by
  unfold dflt; split_ifs <;> simp_all

lemma rsv_spec (l : ℕ) : rsv l % 2 = 1 ∧ l + 4 ≤ rsv l ∧ rsv l ≤ l + 5 := by
  unfold rsv; split_ifs <;> omega

lemma sel_even {x : ℕ} (hx : x % 2 = 0) : sel l r hi f0 b0 f1 o x = 9 := by
  have := rsv_spec l
  rw [sel, ite_eq_right (fun h => by omega), dflt_even hx]

lemma sel_odd {x : ℕ} (hx : x % 2 = 1) : sel l r hi f0 b0 f1 o x = 12 ∨ sel l r hi f0 b0 f1 o x = 31 := by
  unfold sel; rcases dflt_odd (l := l) (r := r) (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) hx with h | h <;>
    split_ifs <;> omega

lemma sel_ne {x : ℕ} (hx : x ≠ rsv l) : sel l r hi f0 b0 f1 o x = dflt l r hi f0 b0 f1 x := by
  rw [sel, ite_eq_right (fun h => hx h.1)]

lemma sel_first (hl : l % 2 = 1) (h0 : f0) : sel l r hi f0 b0 f1 o l = 31 ↔ b0 := by
  have := rsv_spec l
  rw [sel_ne (by omega), dflt, ite_eq_right (by omega), ite_eq_left ⟨rfl, h0⟩]
  split_ifs with h <;> simp [h]

lemma sel_last {x : ℕ} (hx : x % 2 = 1) (h1 : f1) (hr : x + 1 = r) (hl : l + 9 ≤ r) :
    sel l r hi f0 b0 f1 o x = 31 := by
  have := rsv_spec l
  rw [sel_ne (by omega), dflt, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨hr, h1⟩]

/-- The sum over the block, compared with the sum before the repair. -/
lemma sel_sum (hl : l + 9 ≤ r) : ∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y + dflt l r hi f0 b0 f1 (rsv l) =
    ∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y + sel l r hi f0 b0 f1 o (rsv l) := by
  have := rsv_spec l
  have hm : rsv l ∈ Ico l r := mem_Ico.mpr (by omega)
  rw [← add_sum_erase _ _ hm, ← add_sum_erase _ (dflt l r hi f0 b0 f1) hm,
    sum_congr rfl fun y hy => sel_ne (o := o) (ne_of_mem_erase hy)]
  ring

/-- The repair works. -/
lemma sel_parity (hl : l + 9 ≤ r) : (∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y) % 2 = 1 ↔ o := by
  have h1 := sel_sum (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) (o := o) hl
  have h2 := dflt_odd (l := l) (r := r) (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) (rsv_spec l).1
  by_cases h : (∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y) % 2 = 1 ↔ o
  · rw [show sel l r hi f0 b0 f1 o (rsv l) = dflt l r hi f0 b0 f1 (rsv l) by
      rw [sel, ite_eq_right fun h' => h'.2 h]] at h1
    rw [show ∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y = ∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y by omega]
    exact h
  · rw [show sel l r hi f0 b0 f1 o (rsv l) = 43 - dflt l r hi f0 b0 f1 (rsv l) by
      rw [sel, ite_eq_left ⟨rfl, h⟩]] at h1
    have h3 : (∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y) % 2 = 1 ↔
      ¬ (∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y) % 2 = 1 := by omega
    rw [h3]; tauto

/-- The sum in a block without prescriptions. -/
lemma sel_normal (h0 : ¬ f0) (h1 : ¬ f1) (hm : r = l + 9 ∨ r = l + 12 ∨ r = l + 31) :
    (¬ hi → 5 * ∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y + 46 ≤ 69 * (r - l)) ∧
      (hi → 76 * (r - l) + 66 ≤ 5 * ∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y) := by
  have hl : l + 9 ≤ r := by omega
  have e1 := sel_sum (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) (o := o) hl
  have e2 := dflt_odd (l := l) (r := r) (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) (rsv_spec l).1
  have e3 := sel_odd (l := l) (r := r) (hi := hi) (f0 := f0) (b0 := b0) (f1 := f1) (o := o) (rsv_spec l).1
  have e4 : ∀ y, dflt l r hi f0 b0 f1 y = if y % 2 = 0 then 9 else if hi then 31 else 12 := fun y => by
    simp [dflt, h0, h1]
  have e5 : ∀ g : ℕ, ∑ y ∈ Ico l r, (if y % 2 = 0 then 9 else g) =
      ∑ i ∈ range (r - l), if (l % 2 + i) % 2 = 0 then 9 else g := fun g => by
    rw [sum_Ico_eq_sum_range]
    exact sum_congr rfl fun i _ => by rw [Nat.mod_add_mod]
  have e6 : ∑ y ∈ Ico l r, dflt l r hi f0 b0 f1 y =
      ∑ i ∈ range (r - l), if (l % 2 + i) % 2 = 0 then 9 else if hi then 31 else 12 := by
    rw [sum_congr rfl fun y _ => e4 y, e5]
  have p := Nat.mod_two_eq_zero_or_one l
  generalize ∑ y ∈ Ico l r, sel l r hi f0 b0 f1 o y = A at e1 ⊢
  generalize sel l r hi f0 b0 f1 o (rsv l) = C at e1 e3
  constructor <;> intro hh
  · simp only [hh, ite_false] at e6
    rw [e4, (rsv_spec l).1] at e1 e2
    simp only [hh, ite_false, one_ne_zero] at e1
    rcases hm with rfl | rfl | rfl <;> rw [Nat.add_sub_cancel_left] at * <;> rcases p with p | p <;>
      rw [p] at e6 <;> simp [sum_range_succ] at e6 <;> omega
  · simp only [hh, ite_true] at e6
    rw [e4, (rsv_spec l).1] at e1 e2
    simp only [hh, ite_true, one_ne_zero, ite_false] at e1
    rcases hm with rfl | rfl | rfl <;> rw [Nat.add_sub_cancel_left] at * <;> rcases p with p | p <;>
      rw [p] at e6 <;> simp [sum_range_succ] at e6 <;> omega

/-! ### The rule for words -/

/-- `y` is the `n`-th image of the cut `u > 0`, which is itself no image. -/
def Kn (w : ℕ → ℕ) (n u y : ℕ) : Prop := 0 < u ∧ (∀ t, psum w t ≠ u) ∧ (psum w)^[n] u = y

/-- The index of the run in which `x` lies. -/
def pa (w : ℕ → ℕ) (x : ℕ) : ℕ := Nat.findGreatest (fun v => psum w v ≤ x) x

/-- Digit three of the cut `P^n u`, `n ≥ 10`, will be one exactly when `n` has this form. -/
def Mark (n u : ℕ) : Prop := ∃ m, n = (2 * u + 1) * 2 ^ m

/-- The cuts that carry a prescription. -/
def Sp (w : ℕ → ℕ) (v : ℕ) : Prop := ∃ n ≥ 9, ∃ u, Kn w n u v

def Sb (w : ℕ → ℕ) (v : ℕ) : Prop := ∃ n ≥ 9, ∃ u, Kn w n u v ∧ Mark (n + 1) u

/-- The wanted third digit of the cut `v + 1`. -/
def Tg (w : ℕ → ℕ) (v : ℕ) : Prop :=
  ((v + 1) % 2 = 1 ∧ w (psum w (v + 1)) = 31) ∨
    ((v + 1) % 2 = 0 ∧ ∃ n ≥ 10, ∃ u, Kn w n u (v + 1) ∧ Mark n u)

/-- The colour of run `x` in block `v`. -/
noncomputable def colv (T : ℕ → ℝ) (w : ℕ → ℕ) (v x : ℕ) : ℕ :=
  sel (psum w v) (psum w (v + 1)) ((psum w (psum w (psum w v)) : ℝ) < T (psum w (psum w v))) (Sp w v) (Sb w v)
    (Sp w (v + 1)) (¬ (psum w (psum w (psum w v)) % 2 = 1 ↔ Tg w v)) x

section Local
variable {w w' : ℕ → ℕ} (hw : ∀ i, 0 < w i) (hw' : ∀ i, 0 < w' i) {N : ℕ} (ha : ∀ i < N, w' i = w i)
include ha

lemma psum_local {y : ℕ} (hy : y ≤ N) : psum w' y = psum w y :=
  sum_congr rfl fun i hi => ha i ((mem_range.mp hi).trans_le hy)

include hw hw'

lemma Kn_local {n u y : ℕ} (hy : y ≤ N) (h : Kn w n u y) : Kn w' n u y := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ n, (psum w)^[n] u ≤ N → (psum w')^[n] u = (psum w)^[n] u ∧ u ≤ (psum w)^[n] u := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨rfl, le_rfl⟩
    | succ n ih =>
      intro h4
      rw [Function.iterate_succ_apply'] at h4 ⊢
      have h5 := le_psum hw ((psum w)^[n] u)
      obtain ⟨h6, h7⟩ := ih (h5.trans h4)
      rw [Function.iterate_succ_apply', h6, psum_local ha (h5.trans h4)]
      exact ⟨rfl, h7.trans h5⟩
  obtain ⟨h4, h5⟩ := key n (by rw [h3]; exact hy)
  refine ⟨h1, fun t ht => ?_, h4.trans h3⟩
  have h6 := le_psum hw' t
  exact h2 t (by rw [← psum_local ha (by omega), ht])

lemma Kn_iff {n u y : ℕ} (hy : y ≤ N) : Kn w' n u y ↔ Kn w n u y :=
  ⟨Kn_local hw' hw (fun i hi => (ha i hi).symm) hy, Kn_local hw hw' ha hy⟩

/-- The rule for a block depends only on the word before the run. -/
lemma colv_local (T : ℕ → ℝ) {v x : ℕ} (h1 : v + 1 < x) (h2 : psum w v ≤ x) (hN : psum w x = N) :
    colv T w' v x = colv T w v x := by
  have mono := (psum_lt hw).monotone
  have hx := le_psum hw x
  have e1 := psum_local ha (y := v) (by omega)
  have e2 := psum_local ha (y := v + 1) (by omega)
  have e3 := psum_local ha (y := psum w v) (by omega)
  have e4 := psum_local ha (y := psum w (psum w v)) (by rw [← hN]; exact mono h2)
  have e5 : Sp w' v = Sp w v := propext (by simp only [Sp, Kn_iff hw hw' ha (show v ≤ N by omega)])
  have e6 : Sb w' v = Sb w v := propext (by simp only [Sb, Kn_iff hw hw' ha (show v ≤ N by omega)])
  have e7 : Sp w' (v + 1) = Sp w (v + 1) :=
    propext (by simp only [Sp, Kn_iff hw hw' ha (show v + 1 ≤ N by omega)])
  have e8 : w' (psum w (v + 1)) = w (psum w (v + 1)) := ha _ (by rw [← hN]; exact psum_lt hw h1)
  have e9 : Tg w' v = Tg w v := propext (by
    simp only [Tg, e2, e8, Kn_iff hw hw' ha (show v + 1 ≤ N by omega)])
  simp only [colv, e1, e2, e3, e4, e5, e6, e7, e9]

end Local

lemma pa_eq {w : ℕ → ℕ} (hw : ∀ i, 0 < w i) {v x : ℕ} (h1 : psum w v ≤ x) (h2 : x < psum w (v + 1)) :
    pa w x = v := by
  have mono := (psum_lt hw).monotone
  have h3 : psum w (pa w x) ≤ x :=
    Nat.findGreatest_spec (P := fun v => psum w v ≤ x) (Nat.zero_le x) (by simp)
  have h4 : v ≤ pa w x := Nat.le_findGreatest (P := fun v => psum w v ≤ x) ((le_psum hw v).trans h1) h1
  by_contra hne
  have := mono (show v + 1 ≤ pa w x by omega)
  omega

/-- The first nine runs. -/
def seedC : List ℕ := List.replicate 9 9 ++ List.replicate 9 12 ++ List.replicate 9 9 ++ List.replicate 9 12 ++
  List.replicate 9 9 ++ List.replicate 9 12 ++ List.replicate 9 9 ++ List.replicate 9 31 ++ List.replicate 9 9

/-- The words that follow the target `T`. -/
structure Track (T : ℕ → ℝ) (w : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < w i
  run : ∀ x i, psum w x ≤ i → i < psum w (x + 1) → w i = w (psum w x)
  seed : ∀ i < 81, w i = seedC.getD i 1
  rule : ∀ v ≥ 1, ∀ x, psum w v ≤ x → x < psum w (v + 1) → w (psum w x) = colv T w v x

theorem exists_track (T : ℕ → ℝ) : ∃ w, Track T w := by
  have hpos : ∀ (w : ℕ → ℕ) v x, 0 < colv T w v x := fun w v x => by
    rcases Nat.mod_two_eq_zero_or_one x with hx | hx
    · rw [colv, sel_even hx]; norm_num
    · rcases sel_odd hx with h | h <;> rw [colv, h] <;> norm_num
  obtain ⟨w, h1, h2, h3⟩ := exists_reader
    (fun l x => colv T (fun i => l.getD i 1) (pa (fun i => l.getD i 1) x) x) seedC 9
    (fun _ _ => hpos _ _ _) (by decide) (by decide) (by decide)
  have len : seedC.length = 81 := rfl
  have hs : ∀ i < 81, w i = seedC.getD i 1 := fun i hi => by
    rw [h1 i (by rw [len]; exact hi), List.getD_eq_getElem]
  have pn : ∀ n ≤ 81, psum w n = ∑ i ∈ range n, seedC.getD i 1 := fun n hn =>
    sum_congr rfl fun i hi => hs i ((mem_range.mp hi).trans_le hn)
  have p1 : psum w 1 = 9 := by rw [pn 1 (by norm_num)]; decide
  have mono := (psum_lt h2).monotone
  -- the rule for the runs from nine on, in terms of the word itself
  have key : ∀ x ≥ 9, ∀ v, psum w v ≤ x → x < psum w (v + 1) → ∀ i, psum w x ≤ i → i < psum w (x + 1) →
      w i = colv T w v x := by
    intro x hx v h4 h5 i h6 h7
    rw [h3 x hx i h6 h7]
    set w' : ℕ → ℕ := fun i => ((List.range (psum w x)).map w).getD i 1 with hw'
    have ha : ∀ i < psum w x, w' i = w i := fun i hi => by
      rw [hw']; dsimp only; rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    have hp : ∀ i, 0 < w' i := fun i => by
      rcases Nat.lt_or_ge i (psum w x) with h8 | h8
      · rw [ha i h8]; exact h2 i
      · rw [hw']; dsimp only; rw [List.getD_eq_default _ _ (by simpa using h8)]; norm_num
    have hv : v + 1 < x := by
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · omega
      · have : ∀ v ≥ 1, v + 8 ≤ psum w v := fun v hv => by
          induction v, hv using Nat.le_induction with
          | base => rw [p1]
          | succ v _ ih => have := h2 v; rw [psum_succ]; omega
        have := this v hv; omega
    have hxx := le_psum h2 x
    have e : pa w' x = v := pa_eq hp (by rw [psum_local ha (by omega)]; exact h4)
      (by rw [psum_local ha (by omega)]; exact h5)
    change colv T w' (pa w' x) x = _
    rw [e]
    exact colv_local h2 hp ha T hv h4 rfl
  refine ⟨w, h2, fun x i h4 h5 => ?_, hs, fun v hv x h4 h5 => ?_⟩
  · have lt := psum_lt h2 (Nat.lt_succ_self x)
    rcases Nat.lt_or_ge x 9 with hx | hx
    · have q : ∀ x < 9, psum w x = 9 * x := fun x hx => by
        rw [pn x (by omega)]; revert x; decide
      have q9 : ∀ x < 9, psum w (x + 1) = 9 * (x + 1) := fun x hx => by
        rw [pn _ (by omega)]; revert x; decide
      rw [q9 x hx] at h5
      rw [q x hx] at h4 ⊢
      rw [hs i (by omega), hs _ (by omega)]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h4
      have : ∀ x < 9, ∀ j < 9, seedC.getD (9 * x + j) 1 = seedC.getD (9 * x) 1 := by decide
      exact this x hx j (by omega)
    · obtain ⟨v, h6, h7⟩ := exists_run h2 x
      rw [key x hx v h6 h7 i h4 h5, key x hx v h6 h7 _ le_rfl lt]
  · have hx : 9 ≤ x := by have := mono hv; omega
    exact key x hx v h4 h5 _ le_rfl (psum_lt h2 (Nat.lt_succ_self x))

end Imitations.Internal
