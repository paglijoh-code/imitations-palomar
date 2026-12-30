module

public import Imitations.Binary
public import Imitations.CyclicColours
public import Imitations.Statement

@[expose] public section

/-!
# The theorems about the public definitions

The library has its own definitions of runs, rules, columns and rows. This file compares them with the definitions of
`Statement.lean` and proves the theorems of `Challenge.lean`.
-/

namespace Imitations.Internal

open Filter Topology

/-! ### The Kolakoski sequence -/

theorem isKolakoski_wK : IsKolakoski wK :=
  ⟨wK_12, fun x i h1 h2 => wK_exact (x + 1) x (Nat.zero_le _) (Nat.lt_succ_self x) i h1 h2⟩

theorem kolakoski_unique {K L : ℕ → ℕ} (hK : IsKolakoski K) (hL : IsKolakoski L) : K = L := by
  have pos : ∀ {M : ℕ → ℕ}, IsKolakoski M → ∀ i, 0 < M i := fun hM i => by
    rcases hM.1 i with h | h <;> omega
  have zero : ∀ {M : ℕ → ℕ}, IsKolakoski M → M 0 = 1 := fun {M} hM =>
    hM.2 0 0 le_rfl (by change 0 < psum M 1; rw [psum_succ]; have := pos hM 0; omega)
  have one : ∀ {M : ℕ → ℕ}, IsKolakoski M → M 1 = 2 := fun {M} hM => by
    have e : psum M 1 = 1 := by rw [psum_succ, psum_zero, zero hM]
    exact hM.2 1 1 e.le (by change 1 < psum M (1 + 1); rw [psum_succ, e]; have := pos hM 1; omega)
  have grow : ∀ {M : ℕ → ℕ}, IsKolakoski M → ∀ x, 2 ≤ x → x < psum M x := fun {M} hM x hx => by
    induction x, hx using Nat.le_induction with
    | base => rw [psum_succ, psum_succ, psum_zero, zero hM, one hM]; norm_num
    | succ x _ ih => have := pos hM x; rw [psum_succ]; omega
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h01 : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    rcases h01 with rfl | rfl | hn
    · rw [zero hK, zero hL]
    · rw [one hK, one hL]
    · obtain ⟨x, h1, h2⟩ := exists_run (pos hK) n
      have hx : x < n := by
        rcases Nat.lt_or_ge x 2 with h | h
        · omega
        · exact (grow hK x h).trans_le h1
      have e : ∀ y ≤ n, psum K y = psum L y := fun y hy =>
        Finset.sum_congr rfl fun i hi => ih i ((Finset.mem_range.mp hi).trans_le hy)
      have h3 : psum L x ≤ n := by rw [← e x hx.le]; exact h1
      have h4 : n < psum L (x + 1) := by rw [← e (x + 1) hx]; exact h2
      rw [hK.2 x n h1 h2, hL.2 x n h3 h4]

theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K :=
  ⟨wK, isKolakoski_wK, fun _ h => kolakoski_unique h isKolakoski_wK⟩

/-! ### Columns and letter moves -/

section Columns

variable {q : ℕ} {f : ℕ → ZMod q → ℕ} {w : ℕ → ℕ}

/-- The public strings of digits are those of the library. -/
def toStr : (h : ℕ) → Digits q h ≃ Str q h
  | 0 => Equiv.refl Unit
  | h + 1 => Equiv.prodCongr (Equiv.refl (ZMod q)) (toStr h)

lemma toStr_column (h x : ℕ) : toStr h (column q w h x) = col q (psum w) h x := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => exact congrArg (Prod.mk (x : ZMod q)) (ih (psum w x))

lemma toStr_move (h a : ℕ) (u : Digits q h) : toStr h (move f h a u) = mv f h a (toStr h u) := by
  induction h generalizing a with
  | zero => rfl
  | succ h ih =>
    obtain ⟨s, v⟩ := u
    have it : ∀ n (v : Digits q h), toStr h ((move f h (f a s))^[n] v) = (mv f h (f a s) ^ n) (toStr h v) := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ihn => intro v; rw [Function.iterate_succ_apply', ih, ihn, pow_succ']; rfl
    exact congrArg (Prod.mk (s + 1)) (it a v)

theorem move_bijective (h a : ℕ) : Function.Bijective (move f h a) := by
  have e : move f h a = (toStr h).symm ∘ mv f h a ∘ toStr h := by
    funext u; rw [Function.comp_apply, Function.comp_apply, ← toStr_move, Equiv.symm_apply_apply]
  rw [e]
  exact (toStr h).symm.bijective.comp ((mv f h a).bijective.comp (toStr h).bijective)

theorem column_succ (hw : FollowsRule f w) (h x : ℕ) :
    column q w h (x + 1) = move f h (w x) (column q w h x) := by
  apply (toStr h).injective
  rw [toStr_column, toStr_move, toStr_column]
  exact Rule.col_succ (f := f) hw h x

lemma isTransitive {A : Set ℕ} {h : ℕ} (H : Transitive f A h) : IsTransitive f A h := by
  intro u v
  obtain ⟨l, hl, e⟩ := H (toStr h u) (toStr h v)
  refine ⟨l, hl, (toStr h).injective ?_⟩
  rw [← e]
  clear e hl
  induction l generalizing u with
  | nil => rfl
  | cons a l ih =>
    change toStr h (l.foldl _ (move f h a u)) = path f h l (mv f h a (toStr h u))
    rw [ih, toStr_move]

lemma sameCol_iff {x y : ℕ} : SameCol w x y ↔ SameColumn 2 w x y := by
  have key : ∀ d x y, col 2 (psum w) d x = col 2 (psum w) d y ↔
      ∀ i < d, (psum w)^[i] x % 2 = (psum w)^[i] y % 2 := by
    intro d
    induction d with
    | zero => intro x y; exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
    | succ d ih =>
      intro x y
      change (((x : ZMod 2), col 2 (psum w) d (psum w x)) = ((y : ZMod 2), col 2 (psum w) d (psum w y))) ↔ _
      rw [Prod.mk.injEq, ih, ZMod.natCast_eq_natCast_iff']
      constructor
      · rintro ⟨h1, h2⟩ i hi
        cases i with
        | zero => exact h1
        | succ i => exact h2 i (by omega)
      · intro h
        exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega)⟩
  exact ⟨fun h i => (key (i + 1) x y).1 (h _) i (Nat.lt_succ_self i), fun h d => (key d x y).2 fun i _ => h i⟩

lemma expandFrom_eq (r : ℕ) (u : List ℕ) : expandFrom (fun a x => f a x) r u = expansion f r u := by
  induction u generalizing r with
  | nil => rfl
  | cons a u ih =>
    change List.replicate a (f a r) ++ expandFrom (fun a x => f a x) (r + 1) u =
      List.replicate a (f a r) ++ expansion f ((r : ZMod q) + 1) u
    rw [ih, Nat.cast_succ]

lemma isAllowed {v : List ℕ} (h : Allowed (fun a x => f a x) w v) : IsAllowed f w v := by
  obtain ⟨u, r, h1, h2⟩ := h
  exact ⟨u, r, h1, by rwa [expandFrom_eq] at h2⟩

end Columns

theorem transitive_of_cyclic {q : ℕ} [NeZero q] (c : ZMod q → ℕ) {a : ℕ} (ha : a ∈ Set.range c)
    (ha' : a + 1 ∈ Set.range c) (h : ℕ) : IsTransitive (fun _ s => c s) (Set.range c) h :=
  isTransitive (cyclic c ha ha' h)

/-! ### Theorem A -/

theorem theoremA {K : ℕ → ℕ} (hK : IsKolakoski K) (N : ℕ) :
    ∃ w : ℕ → ℕ, (∀ i, w i = 1 ∨ w i = 2) ∧ (∀ i < N, w i = K i) ∧
      (¬ ∃ i p, 0 < p ∧ ∀ j < 2 * p, w (i + j) = w (i + j + p)) ∧
      (∀ i, ∃ j, i ≤ j ∧ j < i + 10 ∧ 0 < j ∧ w (j - 1) = 1 ∧ w j = 2 ∧ w (j + 1) = 1) ∧
      HasUniformDensityZero {j | ¬ IsExactRow w j} ∧
      (∃ η : ℝ, 0 < η ∧
        ∃ᶠ j in atTop, η ≤ Imitations.mean w (rowStart w j) - Imitations.mean w (rowStart w (j + 1))) ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ᶠ m : ℕ in atTop, c * m ≤ ({x | x < m ∧ ¬ HasCorrectChildren w x}.ncard : ℝ) := by
  classical
  obtain ⟨w, h1, h2, h3, h4, h5, h6, c, hc, h7⟩ := theorem_A N
  refine ⟨w, h1, fun i hi => ?_, ?_, h4, ?_, h6, c, hc, ?_⟩
  · rw [h2 i hi, kolakoski_unique hK isKolakoski_wK]; rfl
  · rintro ⟨i, p, hp, h⟩
    obtain ⟨j, hj, hne⟩ := h3 i p hp
    exact hne (h j hj)
  · intro ε hε
    obtain ⟨r₀, hr⟩ := h5 ε hε
    refine ⟨r₀, fun r h a => ?_⟩
    have e : {j | ¬ IsExactRow w j} ∩ Set.Ico a (a + r) =
        (((Finset.Ico a (a + r)).filter fun j => ¬ ExactRow w j : Finset ℕ) : Set ℕ) := by
      ext j
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico]
      exact and_comm
    rw [e, Set.ncard_coe_finset]
    convert hr r h a
  · refine h7.mono fun m hm => ?_
    have e : {x | x < m ∧ ¬ HasCorrectChildren w x} =
        (((Finset.range m).filter fun y => ¬ Right w y : Finset ℕ) : Set ℕ) := by
      ext j
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact Iff.rfl
    rw [e, Set.ncard_coe_finset]
    rw [wrong] at hm
    convert hm

/-! ### Theorem B -/

theorem existsUnique_ruleB : ∃! w : ℕ → ℕ, FollowsRule ruleB w := theorem_B

theorem theoremB {w : ℕ → ℕ} (hw : FollowsRule ruleB w) :
    w 0 = 3 ∧ Set.range w = {3, 4, 2, 1} ∧ IsSelfReader w ∧
      (∀ h, IsTransitive ruleB (Set.range w) h) ∧
      IsAllowed ruleB w [2, 1, 1, 3, 4] ∧ ¬ Occurs w [2, 1, 1, 3, 4] := by
  have h : RB w := hw
  obtain ⟨h1, -, h3, h4, h5, h6⟩ := theorem_B' h
  have hr : Set.range w = Set.range cB := by
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, h7, h8⟩ := exists_run h.1 i
      exact ⟨x, (h.2 x i h7 h8).symm⟩
    · rintro ⟨s, rfl⟩
      refine ⟨psum w s.val, ?_⟩
      rw [h.at_start, ZMod.natCast_zmod_val]
  refine ⟨zero_B h, hr.trans h4, h1, fun d => ?_, isAllowed (f := ruleB) h5, h6⟩
  rw [hr]
  exact isTransitive (h3 d)

/-! ### Theorem C -/

theorem theoremC (T : ℕ → ℝ) (hT : ∀ x, T (x + 1) - T x ∈ Set.Icc (13.8 : ℝ) 15.2) :
    ∃ w : ℕ → ℕ, IsSelfReader w ∧ Set.range w = {9, 12, 31} ∧
      (∃ C : ℝ, ∀ x, |(prefixSum w x : ℝ) - T x| ≤ C) ∧
      (∀ x y, SameColumn 2 w x y → x = y) ∧
      ∀ x, w (prefixSum w x) =
        if x % 2 = 0 then 9 else if (prefixSum w)^[3] x % 2 = 0 then 12 else 31 := by
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := theorem_C T fun x => by
    obtain ⟨h1, h2⟩ := hT x
    exact ⟨by linarith, by linarith⟩
  exact ⟨w, h1, h2, h3, fun x y h => h4 x y (sameCol_iff.2 h), h5⟩

theorem theoremC_means :
    ∃ w : ℕ → ℕ, IsSelfReader w ∧ Set.range w = {9, 12, 31} ∧
      (∃ T : ℕ → ℝ, (∀ x, T (x + 1) - T x ∈ Set.Icc (13.8 : ℝ) 15.2) ∧
        ∃ C : ℝ, ∀ x, |(prefixSum w x : ℝ) - T x| ≤ C) ∧
      (∀ x y, SameColumn 2 w x y → x = y) ∧
      (∀ x, w (prefixSum w x) =
        if x % 2 = 0 then 9 else if (prefixSum w)^[3] x % 2 = 0 then 12 else 31) ∧
      Tendsto (fun x => Imitations.mean w (prefixSum w x) - Imitations.mean w x) atTop (𝓝 0) ∧
      {c | MapClusterPt c atTop fun j => Imitations.mean w (rowStart w j)} = Set.Icc 14 15 := by
  obtain ⟨w, h1, h2, ⟨T, hT, C, hC⟩, h4, h5, h6, h7⟩ := theorem_C_means
  have hT' : ∀ x, T (x + 1) - T x ∈ Set.Icc (13.8 : ℝ) 15.2 := fun x => by
    obtain ⟨h8, h9⟩ := hT x
    norm_num
    exact ⟨by linarith, by linarith⟩
  exact ⟨w, h1, h2, ⟨T, hT', C, hC⟩, fun x y h => h4 x y (sameCol_iff.2 h), h5, h6, h7⟩

/-! ### Theorem D -/

theorem existsUnique_ruleD : ∃! w : ℕ → ℕ, w 0 = 2 ∧ FollowsRule ruleD w := theorem_D

lemma factorD_eq : factorD = missing := by
  simp only [factorD, missing, List.append_assoc, List.cons_append, List.nil_append]

theorem theoremD {w : ℕ → ℕ} (h0 : w 0 = 2) (hw : FollowsRule ruleD w) :
    IsSelfReader w ∧
      (∀ h, IsTransitive ruleD (Set.range w) h) ∧
      (IsAllowed ruleD w factorD ∧ ¬ Occurs w factorD) ∧
      (∀ N, ∃ z > N, SameColumn 2 w 0 z) ∧
      (∀ z z' l, 0 < l → z < z' → SameColumn 2 w z z' → (∀ i < l, w (z + i) = w (z' + i)) →
        2 * l < z' - z) ∧
      ¬ ∃ z l, 0 < l ∧ (∀ i < l, w (z + i) = w (z + l + i)) ∧
        ∀ i ≤ l, SameColumn 2 w (z + i) (z + l + i) := by
  obtain ⟨h1, -, h3, ⟨h4, h5⟩, -, h7, h8⟩ := theorem_D' hw h0
  rw [factorD_eq]
  refine ⟨h1, fun d => isTransitive (h3 d), ⟨isAllowed (f := ruleD) h4, h5⟩, fun N => ?_, ?_, ?_⟩
  · refine ⟨B w (N + 1), (Nat.lt_succ_self N).trans_le (B_strictMono hw h0).le_apply, fun i => ?_⟩
    have e : (psum w)^[i] (B w (N + 1)) = B w (i + (N + 1)) := (Function.iterate_add_apply _ i (N + 1) 4).symm
    have z : (psum w)^[i] 0 = 0 := Function.iterate_fixed psum_zero i
    change (psum w)^[i] 0 % 2 = (psum w)^[i] (B w (N + 1)) % 2
    rw [e, z, (B_even hw h0 _).1]
  · exact fun z z' l hl hz h hc => h7 z z' l hl hz (sameCol_iff.2 h) hc
  · rintro ⟨z, l, hl, hc, h⟩
    exact h8 ⟨z, l, hl, hc, fun i hi => sameCol_iff.2 (h i hi)⟩

end Imitations.Internal
