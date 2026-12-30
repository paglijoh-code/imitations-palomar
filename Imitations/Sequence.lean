module

public import Imitations.Words

@[expose] public section

/-!
# The Kolakoski sequence and its runs

`k` is the sequence, with terms numbered from 0, and `P n` is the cut after its first `n` runs.
-/

namespace Imitations.KSequence

open List

/-- The prefix chain `12, 122, 12211, …` (each is the run expansion of the last, first colour 1). -/
def kp : ℕ → List Bool
  | 0 => [false, true]
  | m + 1 => E false (kp m)

/-- The first `kp m` of length at least `n` (search with fuel `n`). -/
def kpUntil (n : ℕ) : List Bool := go n (kp 0)
where
  go : ℕ → List Bool → List Bool
    | 0, w => w
    | f + 1, w => if n ≤ w.length then w else go f (E false w)

/-- The first `x` letters of `K`. -/
def pre (x : ℕ) : List Bool := (kpUntil x).take x

/-- `k x = K_{x+1}`. -/
def k (x : ℕ) : Bool := (pre (x + 1)).getD x false

/-- `P x = Σ_{j<x} k_j`. -/
def P (x : ℕ) : ℕ := valsum (pre x)

/-- The letters of `K` at cuts `a ≤ x < b`. -/
def seg (a b : ℕ) : List Bool := (pre b).drop a

/-- The phase bits `(Pʲ(x) mod 2)_{j<n}`. -/
def phs (n x : ℕ) : List Bool := (List.range n).map fun j => (P^[j] x).bodd

lemma valsum_append (u v : List Bool) : valsum (u ++ v) = valsum u + valsum v := by
  simp [valsum]

lemma valsum_eq (w : List Bool) : valsum w = w.length + w.count true := by
  induction w with
  | nil => simp [valsum]
  | cons x w ih =>
    cases x <;> simp_all [valsum] <;> omega

lemma length_le_valsum (w : List Bool) : w.length ≤ valsum w := by
  rw [valsum_eq]; omega

lemma valsum_le (w : List Bool) : valsum w ≤ 2 * w.length := by
  rw [valsum_eq]; have := count_le_length (a := true) (l := w); omega

lemma E_prefix {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
  obtain ⟨t, rfl⟩ := h
  rw [E_append]; exact prefix_append _ _

lemma kp_prefix_succ (m : ℕ) : kp m <+: kp (m + 1) := by
  induction m with
  | zero => exact ⟨[true], rfl⟩
  | succ m ih => exact E_prefix ih false

lemma kp_prefix {m m' : ℕ} (h : m ≤ m') : kp m <+: kp m' := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (kp_prefix_succ _)

lemma true_mem_kp (m : ℕ) : true ∈ kp m :=
  (kp_prefix (Nat.zero_le m)).subset (by simp [kp])

lemma length_kp (m : ℕ) : m + 2 ≤ (kp m).length := by
  induction m with
  | zero => simp [kp]
  | succ m ih =>
    rw [kp, length_E, valsum_eq]
    have := count_pos_iff.2 (true_mem_kp m)
    omega

lemma kpUntil_go (n f m : ℕ) :
    ∃ m', kpUntil.go n f (kp m) = kp m' ∧ (n ≤ (kp m').length ∨ m' = m + f) := by
  induction f generalizing m with
  | zero => exact ⟨m, rfl, Or.inr rfl⟩
  | succ f ih =>
    simp only [kpUntil.go]
    split_ifs with h
    · exact ⟨m, rfl, Or.inl h⟩
    · obtain ⟨m', h1, h2⟩ := ih (m + 1)
      refine ⟨m', h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; omega

lemma kpUntil_spec (n : ℕ) : ∃ m, kpUntil n = kp m ∧ n ≤ (kp m).length := by
  obtain ⟨m', h1, h2⟩ := kpUntil_go n n 0
  refine ⟨m', h1, ?_⟩
  rcases h2 with h2 | h2
  · exact h2
  · have := length_kp m'; omega

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {x : ℕ} (hx : x ≤ u.length) :
    u.take x = v.take x := by
  obtain ⟨t, rfl⟩ := h
  rw [take_append_of_le_length hx]

/-- `pre x` is the first `x` letters of any long enough `kp m`. -/
lemma pre_eq {x m : ℕ} (hx : x ≤ (kp m).length) : pre x = (kp m).take x := by
  obtain ⟨m', h1, h2⟩ := kpUntil_spec x
  rw [pre, h1]
  rcases le_total m m' with h | h
  · exact (take_of_prefix (kp_prefix h) hx).symm
  · exact take_of_prefix (kp_prefix h) h2

lemma pre_eq' (x : ℕ) : pre x = (kp x).take x :=
  pre_eq (by have := length_kp x; omega)

lemma length_pre (x : ℕ) : (pre x).length = x := by
  rw [pre_eq', length_take]; have := length_kp x; omega

lemma pre_take {a b : ℕ} (h : a ≤ b) : pre a = (pre b).take a := by
  rw [pre_eq (m := b) (by have := length_kp b; omega), pre_eq' b, take_take, min_eq_left h]

lemma pre_succ (x : ℕ) : pre (x + 1) = pre x ++ [k x] := by
  have h1 := pre_take (Nat.le_succ x)
  have hl := length_pre (x + 1)
  conv_lhs => rw [← take_append_drop x (pre (x + 1))]
  rw [← h1]
  congr 1
  have : (pre (x + 1)).drop x = [(pre (x + 1))[x]'(by omega)] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp at h2; subst h2; simp
  rw [this, k]
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl

/-- **Self-reading.** The run expansion of `K` (first colour 1) is `K`. -/
lemma E_pre (x : ℕ) : E false (pre x) = pre (P x) := by
  have hpre : E false (pre x) <+: kp (x + 1) := by
    rw [pre_eq', kp]
    exact E_prefix (take_prefix x _) false
  have hl : (E false (pre x)).length = P x := length_E _ _
  rw [prefix_iff_eq_take.1 hpre, hl]
  exact (pre_eq (by rw [← hl]; exact hpre.length_le)).symm

lemma val_pos (x : Bool) : 0 < val x := by cases x <;> simp

lemma P_succ (x : ℕ) : P (x + 1) = P x + val (k x) := by
  simp [P, pre_succ, valsum]

lemma P_zero : P 0 = 0 := by simp [P, pre, valsum]

lemma le_P (x : ℕ) : x ≤ P x := by
  have := length_le_valsum (pre x); rwa [length_pre] at this

lemma P_mono : Monotone P := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [P_succ]; omega

lemma P_iter_mono (n : ℕ) : Monotone (P^[n]) := P_mono.iterate n

lemma le_P_iter (n x : ℕ) : x ≤ P^[n] x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact (le_P x).trans (ih _)

lemma pre_append_seg {a b : ℕ} (h : a ≤ b) : pre a ++ seg a b = pre b := by
  rw [seg, pre_take h, take_append_drop]

lemma length_seg (a b : ℕ) : (seg a b).length = b - a := by
  simp [seg, length_pre]

lemma seg_self (a : ℕ) : seg a a = [] := by
  simp [seg, length_pre]

lemma seg_append {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : seg a b ++ seg b c = seg a c := by
  have e1 := pre_append_seg h1
  have e2 := pre_append_seg h2
  have e3 := pre_append_seg (h1.trans h2)
  rw [← e1, append_assoc] at e2
  rw [← e3] at e2
  exact append_cancel_left e2

lemma seg_single (a : ℕ) : seg a (a + 1) = [k a] := by
  have := pre_append_seg (Nat.le_succ a)
  rw [pre_succ] at this
  exact append_cancel_left this

lemma seg_snoc {a b : ℕ} (h : a ≤ b) : seg a (b + 1) = seg a b ++ [k b] := by
  rw [← seg_append h (Nat.le_succ b), seg_single]

lemma seg_cons {a b : ℕ} (h : a < b) : seg a b = k a :: seg (a + 1) b := by
  rw [← seg_append (Nat.le_succ a) h, seg_single]; rfl

/-- **Self-reading, one run.** Cut `x` reads as the run `x` of colour `1 + (x mod 2)`. -/
lemma seg_run (x : ℕ) : seg (P x) (P (x + 1)) = replicate (val (k x)) x.bodd := by
  have h1 : pre (P (x + 1)) = pre (P x) ++ replicate (val (k x)) x.bodd := by
    rw [← E_pre, pre_succ, E_append, ← E_pre, length_pre]
    simp
  have h2 := pre_append_seg (P_mono (Nat.le_succ x))
  rw [h1] at h2
  exact append_cancel_left h2

lemma k_P (x : ℕ) : k (P x) = x.bodd := by
  have h := seg_run x
  have hlt : P x < P (x + 1) := by rw [P_succ]; cases k x <;> simp
  rw [seg_cons hlt] at h
  cases hk : k x <;> simp [hk] at h <;> exact h.1

lemma k_P_succ {x : ℕ} (hx : k x = true) : k (P x + 1) = x.bodd := by
  have h := seg_run x
  have hlt : P x + 1 < P (x + 1) := by rw [P_succ, hx]; simp
  rw [seg_cons (by omega), seg_cons hlt, hx] at h
  simp at h
  exact h.2.1

end Imitations.KSequence
