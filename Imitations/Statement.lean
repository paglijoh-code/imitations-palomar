module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# The definitions used in the statements

These are the definitions of `Challenge.lean`, repeated word for word.
-/

namespace Imitations

/-! ### Words and their runs -/

/-- `P(x)`, the sum of the first `x` letters. The *children* of site `x` occupy the sites `i` with
`P(x) ≤ i < P(x + 1)`, so that site `x` has `w x` children. -/
def prefixSum (w : ℕ → ℕ) (x : ℕ) : ℕ := ∑ i ∈ Finset.range x, w i

/-- `M(x) = P(x) / x`, the mean of the first `x` letters. -/
noncomputable def mean (w : ℕ → ℕ) (x : ℕ) : ℝ := (prefixSum w x : ℝ) / x

/-- `K` is the Kolakoski sequence: its letters are 1 and 2, and for every `x` its run number `x`
consists of the sites `P(x) ≤ i < P(x + 1)`, which carry the letter 1 if `x` is even and the letter 2 if
`x` is odd. -/
def IsKolakoski (K : ℕ → ℕ) : Prop :=
  (∀ i, K i = 1 ∨ K i = 2) ∧
    ∀ x i, prefixSum K x ≤ i → i < prefixSum K (x + 1) → K i = 1 + x % 2

/-- `w` is a *self-reader*: it equals the list of the lengths of its maximal constant runs. In detail,
the letters are positive, `w` is constant on the children of every site `x`, and the children of `x` and
of `x + 1` carry different letters. So the children of `x` form run number `x`, of length `w x`. -/
def IsSelfReader (w : ℕ → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧
    (∀ x i, prefixSum w x ≤ i → i < prefixSum w (x + 1) → w i = w (prefixSum w x)) ∧
    ∀ x, w (prefixSum w (x + 1)) ≠ w (prefixSum w x)

/-- The letters of `w` are positive, and all children of site `x` carry the letter `f a s`, where `a` is
the letter at `x` and `s` is the index `x` modulo `q`. The function `f` is called a *colour rule*. -/
def FollowsRule {q : ℕ} (f : ℕ → ZMod q → ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ i, 0 < w i) ∧
    ∀ x i, prefixSum w x ≤ i → i < prefixSum w (x + 1) → w i = f (w x) x

/-! ### Factors -/

/-- The finite word `v` occurs in `w`. -/
def Occurs (w : ℕ → ℕ) (v : List ℕ) : Prop :=
  ∃ i, v = (List.range v.length).map fun j => w (i + j)

/-- The expansion of a finite word by the rule `f`, if its first letter has index `s` modulo `q`: every
letter `a` is replaced by `a` copies of its colour, and the index grows by one from letter to letter. -/
def expansion {q : ℕ} (f : ℕ → ZMod q → ℕ) : ZMod q → List ℕ → List ℕ
  | _, [] => []
  | s, a :: u => List.replicate a (f a s) ++ expansion f (s + 1) u

/-- `v` is an *allowed* factor of a word `w` with rule `f`: it is a factor of an expansion of a word `u`
that occurs in `w`, where the index of the first letter of `u` may be chosen freely modulo `q`. -/
def IsAllowed {q : ℕ} (f : ℕ → ZMod q → ℕ) (w : ℕ → ℕ) (v : List ℕ) : Prop :=
  ∃ u s, Occurs w u ∧ v <:+: expansion f s u

/-! ### Columns and letter moves -/

/-- The cuts `x` and `y` have the same *column* modulo `q`: the numbers `P^i(x)` and `P^i(y)` agree
modulo `q` for every `i ≥ 0`. For `q = 2` columns are also called parity histories. -/
def SameColumn (q : ℕ) (w : ℕ → ℕ) (x y : ℕ) : Prop :=
  ∀ i, (prefixSum w)^[i] x % q = (prefixSum w)^[i] y % q

/-- Strings of `h` digits modulo `q`. A string of `h + 1` digits is a pair of its first digit and the
string of the others. -/
def Digits (q : ℕ) : ℕ → Type
  | 0 => Unit
  | h + 1 => ZMod q × Digits q h

/-- The first `h` digits of the column of the cut `x`: the residues modulo `q` of
`x, P(x), …, P^(h-1)(x)`. -/
def column (q : ℕ) (w : ℕ → ℕ) : (h : ℕ) → ℕ → Digits q h
  | 0, _ => ()
  | h + 1, x => ((x : ZMod q), column q w h (prefixSum w x))

/-- The *letter move* of `a`, the paper's `g_a`, on strings of `h` digits:
`g_a (s, v) = (s + 1, g_c^a v)` with the colour `c = f a s`. Formula (2.1) of the paper. -/
def move {q : ℕ} (f : ℕ → ZMod q → ℕ) : (h : ℕ) → ℕ → Digits q h → Digits q h
  | 0, _, _ => ()
  | h + 1, a, (s, v) => (s + 1, (move f h (f a s))^[a] v)

/-- The moves of the letters in `A` are *transitive* on strings of `h` digits: from every string one can
pass to every other by a finite sequence of these moves, chosen freely. -/
def IsTransitive {q : ℕ} (f : ℕ → ZMod q → ℕ) (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ u v : Digits q h, ∃ l : List ℕ, (∀ a ∈ l, a ∈ A) ∧ l.foldl (fun t a => move f h a t) u = v

/-! ### Binary words, row by row -/

/-- `n_j`, the start of row `j`: `n_0 = 2` and `n_(j+1) = P(n_j)`. Row `j` consists of the sites `x` with
`n_j ≤ x < n_(j+1)`, and `j` is called its height. -/
def rowStart (w : ℕ → ℕ) (j : ℕ) : ℕ := (prefixSum w)^[j] 2

/-- Site `x` has the *correct children* for the binary rule: all of them carry the letter 1 if `x` is
even and the letter 2 if `x` is odd. -/
def HasCorrectChildren (w : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ i, prefixSum w x ≤ i → i < prefixSum w (x + 1) → w i = 1 + x % 2

/-- Row `j` is *exact*: every site in it has the correct children. -/
def IsExactRow (w : ℕ → ℕ) (j : ℕ) : Prop :=
  ∀ x, rowStart w j ≤ x → x < rowStart w (j + 1) → HasCorrectChildren w x

/-- The set `B` has *uniform density zero*: the largest number of its elements among `r` consecutive
numbers is `o(r)`. -/
def HasUniformDensityZero (B : Set ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a : ℕ, ((B ∩ Set.Ico a (a + r)).ncard : ℝ) ≤ ε * r

/-! ### The two colour rules -/

/-- The rule of Theorem B: the colours are `3, 4, 2, 1` in cyclic order. They do not depend on the
letter. -/
def ruleB (_ : ℕ) (s : ZMod 4) : ℕ :=
  if s = 0 then 3 else if s = 1 then 4 else if s = 2 then 2 else 1

/-- The two colours of the letter `a` in the rule of Theorem D, for an even and for an odd index, as in
Section 3 of the paper. The last line is for the letters 33, 22, 27, 18 and 99. -/
def coloursD (a : ℕ) : ℕ × ℕ :=
  if a = 2 then (2, 1) else if a = 1 then (45, 99)
  else if a = 3 then (75, 90) else if a = 5 then (45, 54)
  else if a = 9 then (33, 22) else if a = 11 then (27, 18)
  else if a = 75 ∨ a = 90 ∨ a = 45 ∨ a = 54 then (3, 5)
  else (9, 11)

/-- The rule of Theorem D. -/
def ruleD (a : ℕ) (s : ZMod 2) : ℕ := if s = 0 then (coloursD a).1 else (coloursD a).2

/-- The factor `5 3^90 5^75 3^75 5` of Section 3, where powers denote repetition. -/
def factorD : List ℕ :=
  [5] ++ List.replicate 90 3 ++ List.replicate 75 5 ++ List.replicate 75 3 ++ [5]

end Imitations
