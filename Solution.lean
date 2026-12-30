module

public import Imitations

@[expose] public section

/-!
# Proofs of the theorems stated in `Challenge.lean`

The definitions are in `Imitations/Statement.lean`.
-/

namespace Imitations

open Filter Topology

/-! ### Preliminary facts -/

/-- There is exactly one Kolakoski sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K :=
  Internal.existsUnique_isKolakoski

/-- Every letter move is a permutation of the strings of `h` digits. -/
theorem move_bijective {q : ℕ} (f : ℕ → ZMod q → ℕ) (h a : ℕ) : Function.Bijective (move f h a) :=
  Internal.move_bijective h a

/-- In a word with rule `f`, crossing the letter `w x` moves the column of the cut `x` to the column of
the cut `x + 1`. -/
theorem column_succ {q : ℕ} {f : ℕ → ZMod q → ℕ} {w : ℕ → ℕ} (hw : FollowsRule f w) (h x : ℕ) :
    column q w h (x + 1) = move f h (w x) (column q w h x) :=
  Internal.column_succ hw h x

/-- **Lemma 1.** For a cyclic order `c` of `q` letters, two of which are consecutive integers, the moves
are transitive at every depth. The letters need not be distinct. -/
theorem transitive_of_cyclic {q : ℕ} [NeZero q] (c : ZMod q → ℕ) {a : ℕ} (ha : a ∈ Set.range c)
    (ha' : a + 1 ∈ Set.range c) (h : ℕ) : IsTransitive (fun _ s => c s) (Set.range c) h :=
  Internal.transitive_of_cyclic c ha ha' h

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
        ∃ᶠ m : ℕ in atTop, c * m ≤ ({x | x < m ∧ ¬ HasCorrectChildren w x}.ncard : ℝ) :=
  Internal.theoremA hK N

/-! ### Theorem B -/

/-- There is exactly one word in which the runs have the colours `3, 4, 2, 1` in cyclic order, starting
with 3, and the lengths given by the word itself. -/
theorem existsUnique_ruleB : ∃! w : ℕ → ℕ, FollowsRule ruleB w :=
  Internal.existsUnique_ruleB

/-- **Theorem B.** The word with cyclic colours `3, 4, 2, 1` starts with 3, uses exactly these letters
and is a self-reader. Its moves are transitive on the columns modulo 4 at every finite depth. It omits
`21134`, an allowed factor. -/
theorem theoremB {w : ℕ → ℕ} (hw : FollowsRule ruleB w) :
    w 0 = 3 ∧ Set.range w = {3, 4, 2, 1} ∧ IsSelfReader w ∧
      (∀ h, IsTransitive ruleB (Set.range w) h) ∧
      IsAllowed ruleB w [2, 1, 1, 3, 4] ∧ ¬ Occurs w [2, 1, 1, 3, 4] :=
  Internal.theoremB hw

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
        if x % 2 = 0 then 9 else if (prefixSum w)^[3] x % 2 = 0 then 12 else 31 :=
  Internal.theoremC T hT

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
      {c | MapClusterPt c atTop fun j => mean w (rowStart w j)} = Set.Icc 14 15 :=
  Internal.theoremC_means

/-! ### Theorem D -/

/-- There is exactly one word that starts with 2 and follows the rule of Theorem D. -/
theorem existsUnique_ruleD : ∃! w : ℕ → ℕ, w 0 = 2 ∧ FollowsRule ruleD w :=
  Internal.existsUnique_ruleD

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
        ∀ i ≤ l, SameColumn 2 w (z + i) (z + l + i) :=
  Internal.theoremD h0 hw

end Imitations
