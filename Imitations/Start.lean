module

public import Imitations.Stage
public import Imitations.Sequence

@[expose] public section

/-!
# The Kolakoski word as the first stage
-/

namespace Imitations.Internal

open KSequence

open Finset

/-- The Kolakoski word with letters 1 and 2. -/
def wK (i : ℕ) : ℕ := KSequence.val (k i)

lemma wK_12 (i : ℕ) : wK i = 1 ∨ wK i = 2 := by unfold wK; cases k i <;> simp [KSequence.val]

lemma psum_wK (x : ℕ) : psum wK x = P x := by
  induction x with
  | zero => rw [psum_zero, P_zero]
  | succ x ih => rw [psum_succ, P_succ, ih]; rfl

lemma val_bodd (x : ℕ) : KSequence.val x.bodd = 1 + x % 2 := by
  rw [Nat.mod_two_of_bodd]; cases x.bodd <;> rfl

lemma wK_exact (M : ℕ) : Exact wK 0 M := by
  intro x _ _ i h1 h2
  rw [psum_wK] at h1 h2
  rw [P_succ] at h2
  rw [← val_bodd, wK]
  cases hk : k x with
  | false =>
    rw [hk] at h2
    have h3 : KSequence.val false = 1 := rfl
    rw [show i = P x by omega, k_P]
  | true =>
    rw [hk] at h2
    have h3 : KSequence.val true = 2 := rfl
    have : i = P x ∨ i = P x + 1 := by omega
    rcases this with rfl | rfl
    · rw [k_P]
    · rw [k_P_succ hk]

lemma wK_good (M : ℕ) : Good wK 0 M := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    rcases Nat.lt_or_ge M 3 with h | h
    · intro p i hp _ h2
      exfalso
      have h3 := lt_Lp hp
      have h4 : p = 1 ∨ 2 ≤ p := by omega
      rcases h4 with rfl | h4
      · have : Lp 1 = 3 := by decide
        omega
      · omega
    · have h1 := (ih (M - 1) (by omega)).expand wK_12 (wK_exact _)
      rw [psum_zero] at h1
      refine h1.mono le_rfl ?_
      have h2 := (psum_bounds wK_12 2 (M - 3)).1
      have h3 : 3 ≤ psum wK 2 := by rw [psum_wK]; decide
      rw [show 2 + (M - 3) = M - 1 by omega] at h2
      omega

theorem stage_K : Stage wK ∅ 0 where
  joins :=
    { h12 := wK_12
      four := fun _ h => absurd h (Set.notMem_empty _)
      pat := fun _ h => absurd h (Set.notMem_empty _)
      sparse := fun _ h => absurd h (Set.notMem_empty _)
      good := fun _ b _ => (wK_good b).mono (Nat.zero_le _) le_rfl }
  exact := wK_exact
  le := fun _ h => absurd h (Set.notMem_empty _)
  start := by
    have : psum wK = P := funext psum_wK
    rw [row, this]
    decide +kernel

end Imitations.Internal
