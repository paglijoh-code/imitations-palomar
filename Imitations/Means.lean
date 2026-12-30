module

public import Imitations.Drift

@[expose] public section

/-!
# Theorem C: vanishing changes of the mean and a whole interval of limit points
-/

namespace Imitations.Internal

open Filter Topology Real

/-- The mean of the first `x` letters. -/
noncomputable def mean (w : ℕ → ℕ) (x : ℕ) : ℝ := psum w x / x

/-- The angle of the target. -/
noncomputable def ang (x : ℕ) : ℝ := log (log (x + 20))

/-- The target slope. -/
noncomputable def slope (x : ℕ) : ℝ := 29 / 2 + sin (ang x) / 2

lemma log_ge (x : ℕ) : 5 / 2 ≤ log ((x : ℝ) + 20) := by
  have h1 : log ((2 : ℝ) ^ 4) ≤ log ((x : ℝ) + 20) :=
    log_le_log (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) x; linarith)
  rw [log_pow] at h1
  have := log_two_gt_d9
  push_cast at h1; linarith

/-- `log b - log a ≤ (b - a) / a`. -/
lemma log_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : log b - log a ≤ (b - a) / a := by
  have := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at this
  rwa [sub_div, div_self ha.ne']

lemma ang_mono {x y : ℕ} (h : x ≤ y) : ang x ≤ ang y := by
  have h1 := log_ge x
  have h2 : (x : ℝ) ≤ y := by exact_mod_cast h
  have h3 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  exact log_le_log (by linarith) (log_le_log (by linarith) (by linarith))

lemma ang_sub {x y : ℕ} : ang y - ang x ≤ (log ((y : ℝ) + 20) - log (x + 20)) / log (x + 20) :=
  log_sub_le (by linarith [log_ge x]) (by linarith [log_ge y])

lemma slope_sub {x y : ℕ} (h : x ≤ y) : |slope y - slope x| ≤ (ang y - ang x) / 2 := by
  have h1 := abs_sin_sub_sin_le (ang y) (ang x)
  rw [abs_of_nonneg (sub_nonneg.mpr (ang_mono h))] at h1
  rw [slope, slope, show 29 / 2 + sin (ang y) / 2 - (29 / 2 + sin (ang x) / 2) = (sin (ang y) - sin (ang x)) / 2 by ring,
    abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

/-- The target. -/
noncomputable def target (x : ℕ) : ℝ := x * slope x

lemma target_diff (x : ℕ) : 69 / 5 ≤ target (x + 1) - target x ∧ target (x + 1) - target x ≤ 76 / 5 := by
  have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have h1 := slope_sub (Nat.le_succ x)
  have h2 := ang_sub (x := x) (y := x + 1)
  have h3 := log_ge x
  have h4 : log (((x + 1 : ℕ) : ℝ) + 20) - log (x + 20) ≤ 1 / (x + 20) := by
    refine (log_sub_le (by linarith) (by push_cast; linarith)).trans (le_of_eq ?_)
    push_cast; ring
  have h5 : (x : ℝ) * (ang (x + 1) - ang x) ≤ 2 / 5 := by
    have h6 : ang (x + 1) - ang x ≤ (1 / (x + 20)) / (5 / 2) :=
      h2.trans (div_le_div₀ (by positivity) h4 (by norm_num) h3)
    refine (mul_le_mul_of_nonneg_left h6 x0).trans ?_
    rw [show (x : ℝ) * (1 / (x + 20) / (5 / 2)) = x / (x + 20) * (2 / 5) by ring]
    have : (x : ℝ) / (x + 20) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  have e : target (x + 1) - target x = slope (x + 1) + x * (slope (x + 1) - slope x) := by
    rw [target, target]; push_cast; ring
  have h7 : |(x : ℝ) * (slope (x + 1) - slope x)| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_nonneg x0]
    have := mul_le_mul_of_nonneg_left h1 x0
    simp only [Nat.succ_eq_add_one] at this
    linarith
  have h8 := neg_one_le_sin (ang (x + 1))
  have h9 := sin_le_one (ang (x + 1))
  obtain ⟨h10, h11⟩ := abs_le.mp h7
  rw [e, slope]; rw [slope] at h10 h11
  constructor <;> linarith

lemma tendsto_log_cast : Tendsto (fun x : ℕ => log ((x : ℝ) + 20)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma tendsto_ang : Tendsto ang atTop atTop := tendsto_log_atTop.comp tendsto_log_cast

/-- A sequence that tends to infinity in steps that tend to zero comes close to every angle, again and again. -/
lemma angles {a : ℕ → ℝ} (h1 : Tendsto a atTop atTop) (h2 : Tendsto (fun j => a (j + 1) - a j) atTop (𝓝 0))
    (φ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ᶠ j in atTop, |sin (a j) - sin φ| < ε := by
  rw [frequently_atTop]
  intro N
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h2.eventually_lt_const hε)
  set J' := max N J
  obtain ⟨k, hk⟩ := exists_nat_gt ((a J' - φ) / (2 * π))
  rw [div_lt_iff₀ two_pi_pos] at hk
  obtain ⟨m, hm1, hm2⟩ := ((h1.eventually_ge_atTop (φ + k * (2 * π))).and (eventually_ge_atTop J')).exists
  have hex : ∃ m, J' ≤ m ∧ φ + k * (2 * π) ≤ a m := ⟨m, hm2, hm1⟩
  classical
  obtain ⟨g1, g2⟩ := Nat.find_spec hex
  have g3 := fun i hi => Nat.find_min hex (m := i) hi
  set n := Nat.find hex
  have hn : J' < n := by
    refine lt_of_le_of_ne g1 fun e => ?_
    rw [← e] at g2; linarith
  have g4 : a (n - 1) < φ + k * (2 * π) := by
    by_contra hne
    exact g3 (n - 1) (by omega) ⟨by omega, not_lt.mp hne⟩
  have g5 := hJ (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at g5
  refine ⟨n, by omega, ?_⟩
  have g6 := abs_sin_sub_sin_le (a n) (φ + k * (2 * π))
  rw [sin_add_nat_mul_two_pi, abs_of_nonneg (show 0 ≤ a n - (φ + k * (2 * π)) by linarith)] at g6
  linarith

/-- **Theorem C, the mean.** There is a self-reader on 9, 12, 31 with distinct columns and the colours of
`theorem_C` for which the change of the mean from `x` to `P x` tends to zero, while the limit points of the means at
`n_0 = 2, n_{j+1} = P n_j` are exactly the points of `[14, 15]`. -/
theorem theorem_C_means : ∃ w : ℕ → ℕ, SelfReader w ∧ Set.range w = {9, 12, 31} ∧
    (∃ T : ℕ → ℝ, (∀ x, 69 / 5 ≤ T (x + 1) - T x ∧ T (x + 1) - T x ≤ 76 / 5) ∧
      ∃ C : ℝ, ∀ x, |(psum w x : ℝ) - T x| ≤ C) ∧
    (∀ x y, SameCol w x y → x = y) ∧
    (∀ x, w (psum w x) = if x % 2 = 0 then 9 else if (psum w)^[3] x % 2 = 0 then 12 else 31) ∧
    Tendsto (fun x => mean w (psum w x) - mean w x) atTop (𝓝 0) ∧
    {c | MapClusterPt c atTop fun j => mean w ((psum w)^[j] 2)} = Set.Icc 14 15 := by
  obtain ⟨w, hs, hr, ⟨C, hC⟩, hc, hcol⟩ := theorem_C target target_diff
  have hw : ∀ i, 1 ≤ w i ∧ w i ≤ 31 := fun i => by
    have : w i ∈ ({9, 12, 31} : Set ℕ) := hr ▸ Set.mem_range_self i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  have w9 : ∀ i, 9 ≤ w i := fun i => by
    have : w i ∈ ({9, 12, 31} : Set ℕ) := hr ▸ Set.mem_range_self i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this; omega
  have hP : ∀ x, psum w x ≤ 31 * x := fun x => by
    induction x with
    | zero => simp
    | succ x ih => have := (hw x).2; rw [psum_succ]; omega
  have hle := le_psum hs.1
  have tP : Tendsto (psum w) atTop atTop := (psum_lt hs.1).tendsto_atTop
  -- the mean and the slope of the target
  have dm : Tendsto (fun x => mean w x - slope x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have e : mean w x - slope x = (psum w x - target x) / x := by
      rw [mean, target]; field_simp
    rw [e, norm_eq_abs, abs_div, abs_of_pos hx']
    exact div_le_div_of_nonneg_right (hC x) hx'.le
  -- one step changes the angle little
  have da : Tendsto (fun x => ang (psum w x) - ang x) atTop (𝓝 0) := by
    refine squeeze_zero (fun x => sub_nonneg.mpr (ang_mono (hle x))) (fun x => ?_)
      (tendsto_log_cast.const_div_atTop (log 31))
    refine ang_sub.trans (div_le_div_of_nonneg_right ?_ (by linarith [log_ge x]))
    have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    have h1 : (psum w x : ℝ) ≤ 31 * x := by exact_mod_cast hP x
    have p0 : (0 : ℝ) ≤ psum w x := Nat.cast_nonneg _
    rw [sub_le_iff_le_add, ← log_mul (by norm_num) (by linarith)]
    exact log_le_log (by linarith) (by linarith)
  have ds : Tendsto (fun x => slope (psum w x) - slope x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun x => ?_) (by simpa using da.div_const 2)
    exact slope_sub (hle x)
  have tn : Tendsto (fun j => (psum w)^[j] 2) atTop atTop := by
    refine StrictMono.tendsto_atTop (strictMono_nat_of_lt_succ fun j => ?_)
    rw [Function.iterate_succ_apply']
    refine lt_psum hs.1 ((by norm_num : 2 ≤ 9).trans (w9 0)) ?_
    exact lt_of_lt_of_le (by norm_num) (Function.id_le_iterate_of_id_le hle j 2)
  refine ⟨w, hs, hr, ⟨target, target_diff, C, hC⟩, hc, hcol, ?_, ?_⟩
  · have := ((dm.comp tP).add ds).sub dm
    simp only [add_zero, sub_zero] at this
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]; ring
  · have dn := dm.comp tn
    ext c
    rw [Set.mem_ofPred_eq, mapClusterPt_iff_frequently]
    constructor
    · intro hcl
      have near : ∀ ε > 0, ∃ s : ℝ, s ∈ Set.Icc (14 : ℝ) 15 ∧ |c - s| < ε := by
        intro ε hε
        obtain ⟨j, h1, h2⟩ := ((hcl _ (Metric.ball_mem_nhds c (half_pos hε))).and_eventually
          (dn.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))).exists
        rw [Metric.mem_ball, dist_eq] at h1
        rw [dist_eq] at h2
        simp only [Function.comp_apply, sub_zero] at h2
        refine ⟨slope ((psum w)^[j] 2), ?_, ?_⟩
        · have := neg_one_le_sin (ang ((psum w)^[j] 2))
          have := sin_le_one (ang ((psum w)^[j] 2))
          rw [slope]; constructor <;> linarith
        · rw [abs_lt] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      constructor
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨s, h1, h2⟩ := near ε hε
        rw [abs_lt] at h2; linarith [h1.1, h2.1]
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        obtain ⟨s, h1, h2⟩ := near ε hε
        rw [abs_lt] at h2; linarith [h1.2, h2.2]
    · intro hc s hs
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hs
      have hfr := angles (tendsto_ang.comp tn) (by
        refine (da.comp tn).congr fun j => ?_
        simp only [Function.comp_apply, Function.iterate_succ_apply']) (arcsin (2 * c - 29)) (half_pos hε)
      refine (hfr.and_eventually (dn.eventually (Metric.ball_mem_nhds 0 (half_pos hε)))).mono fun j hj => hb ?_
      obtain ⟨h1, h2⟩ := hj
      rw [sin_arcsin (by linarith [hc.1]) (by linarith [hc.2])] at h1
      rw [Metric.mem_ball, dist_eq]
      rw [dist_eq] at h2
      simp only [Function.comp_apply, sub_zero, slope] at h1 h2
      rw [abs_lt] at *
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Imitations.Internal
