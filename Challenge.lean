module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Sequences that imitate the Kolakoski sequence and what they rule out

The Kolakoski sequence `K = 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, …` begins with 1 and is its own sequence of
run lengths. This file states Theorems A, B, C and D of the paper, about four other infinite words that
share some of its properties, and the few facts about columns and letter moves that Theorems B and D
use. **Nothing is said here about the letter frequencies or the factors of `K` itself**; both questions
are open. The proofs are in `Solution.lean`.

An infinite word is a function `w : ℕ → ℕ`. Its letters `w 0, w 1, …` are positive integers, and they
are numbered from 0, as in the paper.
-/

namespace Imitations

open Filter Topology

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

/-! ### Preliminary facts -/

/-- There is exactly one Kolakoski sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K := by
  sorry

/-- Every letter move is a permutation of the strings of `h` digits. -/
theorem move_bijective {q : ℕ} (f : ℕ → ZMod q → ℕ) (h a : ℕ) : Function.Bijective (move f h a) := by
  sorry

/-- In a word with rule `f`, crossing the letter `w x` moves the column of the cut `x` to the column of
the cut `x + 1`. -/
theorem column_succ {q : ℕ} {f : ℕ → ZMod q → ℕ} {w : ℕ → ℕ} (hw : FollowsRule f w) (h x : ℕ) :
    column q w h (x + 1) = move f h (w x) (column q w h x) := by
  sorry

/-- **Lemma 1.** For a cyclic order `c` of `q` letters, two of which are consecutive integers, the moves
are transitive at every depth. The letters need not be distinct. -/
theorem transitive_of_cyclic {q : ℕ} [NeZero q] (c : ZMod q → ℕ) {a : ℕ} (ha : a ∈ Set.range c)
    (ha' : a + 1 ∈ Set.range c) (h : ℕ) : IsTransitive (fun _ s => c s) (Set.range c) h := by
  sorry

/-! ### Theorem A -/

/-- **Theorem A**, without the sentence on factor complexity. For every `N` there is a word `w` over
`{1, 2}` such that

* `w` begins with the first `N` letters of the Kolakoski sequence;
* `w` contains no cube `uuu` with `u` nonempty;
* any ten consecutive sites contain an isolated 2, that is, a 2 between two 1s;
* the heights of the rows that are not exact have uniform density zero;
* for some `η > 0`, the mean falls by at least `η` from `n_j` to `n_(j+1)` for infinitely many `j`;
* the proportion of sites with incorrect children has positive upper limit: for some `c > 0` and
  infinitely many `m`, at least `c m` of the sites `x < m` have incorrect children.

The paper adds that the word can have polynomial factor complexity. That is not stated here. -/
theorem theoremA {K : ℕ → ℕ} (hK : IsKolakoski K) (N : ℕ) :
    ∃ w : ℕ → ℕ, (∀ i, w i = 1 ∨ w i = 2) ∧ (∀ i < N, w i = K i) ∧
      (¬ ∃ i p, 0 < p ∧ ∀ j < 2 * p, w (i + j) = w (i + j + p)) ∧
      (∀ i, ∃ j, i ≤ j ∧ j < i + 10 ∧ 0 < j ∧ w (j - 1) = 1 ∧ w j = 2 ∧ w (j + 1) = 1) ∧
      HasUniformDensityZero {j | ¬ IsExactRow w j} ∧
      (∃ η : ℝ, 0 < η ∧ ∃ᶠ j in atTop, η ≤ mean w (rowStart w j) - mean w (rowStart w (j + 1))) ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ᶠ m : ℕ in atTop, c * m ≤ ({x | x < m ∧ ¬ HasCorrectChildren w x}.ncard : ℝ) := by
  sorry

/-! ### Theorem B -/

/-- There is exactly one word in which the runs have the colours `3, 4, 2, 1` in cyclic order, starting
with 3, and the lengths given by the word itself. -/
theorem existsUnique_ruleB : ∃! w : ℕ → ℕ, FollowsRule ruleB w := by
  sorry

/-- **Theorem B.** The word with cyclic colours `3, 4, 2, 1` starts with 3, uses exactly these letters
and is a self-reader. Its moves are transitive on the columns modulo 4 at every finite depth. It omits
`21134`, an allowed factor. -/
theorem theoremB {w : ℕ → ℕ} (hw : FollowsRule ruleB w) :
    w 0 = 3 ∧ Set.range w = {3, 4, 2, 1} ∧ IsSelfReader w ∧
      (∀ h, IsTransitive ruleB (Set.range w) h) ∧
      IsAllowed ruleB w [2, 1, 1, 3, 4] ∧ ¬ Occurs w [2, 1, 1, 3, 4] := by
  sorry

/-! ### Theorem C -/

/-- **Theorem C**, first part. Let every successive difference of `T` lie in `[13.8, 15.2]`. There is a
self-reader on the letters 9, 12, 31 with `P(x) = T(x) + O(1)` in which different cuts have different
columns modulo 2. Run `x` has colour 9 if `x` is even. Otherwise it has colour 12 or 31 according as
`P³(x)` is even or odd. The paper also assumes `T(0) = 0`, which is not needed. -/
theorem theoremC (T : ℕ → ℝ) (hT : ∀ x, T (x + 1) - T x ∈ Set.Icc (13.8 : ℝ) 15.2) :
    ∃ w : ℕ → ℕ, IsSelfReader w ∧ Set.range w = {9, 12, 31} ∧
      (∃ C : ℝ, ∀ x, |(prefixSum w x : ℝ) - T x| ≤ C) ∧
      (∀ x y, SameColumn 2 w x y → x = y) ∧
      ∀ x, w (prefixSum w x) =
        if x % 2 = 0 then 9 else if (prefixSum w)^[3] x % 2 = 0 then 12 else 31 := by
  sorry

/-- **Theorem C**, second part. There is a self-reader as in the first part, for a suitable target `T`, for
which `M(P(x)) - M(x)` tends to 0, while the limit points of the sequence `M(n_j)` form the
whole interval `[14, 15]`. -/
theorem theoremC_means :
    ∃ w : ℕ → ℕ, IsSelfReader w ∧ Set.range w = {9, 12, 31} ∧
      (∃ T : ℕ → ℝ, (∀ x, T (x + 1) - T x ∈ Set.Icc (13.8 : ℝ) 15.2) ∧
        ∃ C : ℝ, ∀ x, |(prefixSum w x : ℝ) - T x| ≤ C) ∧
      (∀ x y, SameColumn 2 w x y → x = y) ∧
      (∀ x, w (prefixSum w x) =
        if x % 2 = 0 then 9 else if (prefixSum w)^[3] x % 2 = 0 then 12 else 31) ∧
      Tendsto (fun x => mean w (prefixSum w x) - mean w x) atTop (𝓝 0) ∧
      {c | MapClusterPt c atTop fun j => mean w (rowStart w j)} = Set.Icc 14 15 := by
  sorry

/-! ### Theorem D -/

/-- There is exactly one word that starts with 2 and follows the rule of Theorem D. -/
theorem existsUnique_ruleD : ∃! w : ℕ → ℕ, w 0 = 2 ∧ FollowsRule ruleD w := by
  sorry

/-- **Theorem D.** The word that starts with 2 and follows `ruleD` is a self-reader; the colour of a run
depends only on the parent letter and the parity of its index.

* Its moves are transitive at every binary depth.
* It misses an allowed factor, namely `factorD`.
* Equal columns recur: infinitely many cuts have the same column as the cut 0.
* If two copies of a nonempty word of length `l` start at cuts `z < z'` with equal columns, their
  distance `z' - z` is greater than `2 l`.
* There is no marked square: no two adjacent equal words of length `l > 0` whose corresponding cuts
  have equal columns. -/
theorem theoremD {w : ℕ → ℕ} (h0 : w 0 = 2) (hw : FollowsRule ruleD w) :
    IsSelfReader w ∧
      (∀ h, IsTransitive ruleD (Set.range w) h) ∧
      (IsAllowed ruleD w factorD ∧ ¬ Occurs w factorD) ∧
      (∀ N, ∃ z > N, SameColumn 2 w 0 z) ∧
      (∀ z z' l, 0 < l → z < z' → SameColumn 2 w z z' → (∀ i < l, w (z + i) = w (z' + i)) →
        2 * l < z' - z) ∧
      ¬ ∃ z l, 0 < l ∧ (∀ i < l, w (z + i) = w (z + l + i)) ∧
        ∀ i ≤ l, SameColumn 2 w (z + i) (z + l + i) := by
  sorry

end Imitations
