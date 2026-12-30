module

public import Mathlib

@[expose] public section

/-!
# Words over `Bool` and their run expansion

`false` stands for the letter 1 and `true` for the letter 2. `E b w` is the word whose run lengths are
given by `w` and whose first letter is `b`.
-/

namespace Imitations.KSequence

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

/-- Run expansion with phase `b` (first run has colour `b`, i.e. the letter `1 + b`). -/
def E (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => List.replicate (val x) b ++ E (!b) w

/-- Iterated run expansion of an arbitrary word `w` along a list of phases. -/
def Wf (w : List Bool) : List Bool → List Bool
  | [] => w
  | t :: ts => Wf (E t w) ts

open List

@[simp] lemma E_nil (b : Bool) : E b [] = [] := rfl
@[simp] lemma E_cons (b x : Bool) (w : List Bool) :
    E b (x :: w) = replicate (val x) b ++ E (!b) w := rfl
@[simp] lemma Wf_nil (w : List Bool) : Wf w [] = w := rfl
@[simp] lemma Wf_cons (w : List Bool) (t : Bool) (ts : List Bool) :
    Wf w (t :: ts) = Wf (E t w) ts := rfl

@[simp] lemma val_false : val false = 1 := rfl
@[simp] lemma val_true : val true = 2 := rfl

/-- Expanding a concatenation: the second block starts with the phase shifted by `|u| mod 2`. -/
lemma E_append (b : Bool) (u v : List Bool) :
    E b (u ++ v) = E b u ++ E (b ^^ u.length.bodd) v := by
  induction u generalizing b with
  | nil => simp
  | cons x u ih => cases b <;> simp [ih, Nat.bodd_succ]

/-- Sum of the letter values of a word (`Σ_{c ∈ w} c`). -/
def valsum (w : List Bool) : ℕ := (w.map val).sum

lemma length_E (b : Bool) (w : List Bool) : (E b w).length = valsum w := by
  induction w generalizing b with
  | nil => simp [valsum]
  | cons x w ih => simp [valsum, ih]

end Imitations.KSequence
