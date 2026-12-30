module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Uniform density zero
-/

namespace Imitations.Internal

open Finset Classical

/-- A set of heights has uniform density zero: the largest number of its elements in `r` consecutive heights is `o(r)`. -/
def UniformZero (B : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ a : ℕ, (((Ico a (a + r)).filter B).card : ℝ) ≤ ε * r

/-- A set covered by clusters of bounded length whose distances grow has uniform density zero. -/
theorem uniformZero_of_clusters {B : ℕ → Prop} {l : ℕ → ℕ} (hl : ∀ i, l i + 1 + i ≤ l (i + 1))
    (hB : ∀ j, B j → ∃ i, l i ≤ j + 2 ∧ j < l i + 22) : UniformZero B := by
  have hm : StrictMono l := strictMono_nat_of_lt_succ fun i => by have := hl i; omega
  have count : ∀ R > 0, ∀ a r, ((Ico a (a + r)).filter B).card ≤ 24 * (R + (r + 24) / R + 2) := by
    intro R hR a r
    set I := (range (a + r + 3)).filter fun i => a < l i + 22 ∧ l i < a + r + 2 with hI
    have h1 : (Ico a (a + r)).filter B ⊆ I.biUnion fun i => Ico (l i - 2) (l i + 22) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      have hj3 := mem_Ico.1 hj1
      obtain ⟨i, h2, h3⟩ := hB j hj2
      have h4 := hm.le_apply (x := i)
      exact mem_biUnion.2 ⟨i, mem_filter.2 ⟨mem_range.2 (by omega), by omega, by omega⟩, mem_Ico.2 ⟨by omega, by omega⟩⟩
    have h2 : (I.biUnion fun i => Ico (l i - 2) (l i + 22)).card ≤ I.card * 24 :=
      card_biUnion_le_card_mul _ _ _ fun i _ => by rw [Nat.card_Ico]; omega
    have h3 : (I.filter fun i => R ≤ i).card ≤ (Icc ((a - 22) / R) ((a + r + 2) / R)).card := by
      refine card_le_card_of_injOn (fun i => l i / R) (fun i hi => ?_) fun i hi i' hi' h => ?_
      · have h4 := mem_filter.1 (mem_filter.1 (mem_coe.1 hi)).1
        exact mem_coe.2 (mem_Icc.2 ⟨Nat.div_le_div_right (by omega), Nat.div_le_div_right (by omega)⟩)
      · have key : ∀ i i', R ≤ i → i < i' → l i / R < l i' / R := by
          intro i i' h5 h6
          have h7 := hl i
          have h8 := hm.monotone (show i + 1 ≤ i' from h6)
          calc l i / R < l i / R + 1 := Nat.lt_succ_self _
            _ = (l i + R) / R := (Nat.add_div_right _ hR).symm
            _ ≤ _ := Nat.div_le_div_right (by omega)
        have h5 := (mem_filter.1 (mem_coe.1 hi)).2
        have h6 := (mem_filter.1 (mem_coe.1 hi')).2
        simp only at h
        rcases lt_trichotomy i i' with h7 | h7 | h7
        · exact absurd h (key i i' h5 h7).ne
        · exact h7
        · exact absurd h (key i' i h6 h7).ne'
    have h4 : (I.filter fun i => ¬ R ≤ i).card ≤ R := by
      have : (I.filter fun i => ¬ R ≤ i) ⊆ range R := fun i hi => mem_range.2 (not_le.1 (mem_filter.1 hi).2)
      exact (card_le_card this).trans (card_range R).le
    have h5 : (a + r + 2) / R ≤ (a - 22) / R + (r + 24) / R + 1 := by
      have e1 := Nat.div_add_mod (a - 22) R
      have e2 := Nat.div_add_mod (r + 24) R
      have m1 := Nat.mod_lt (a - 22) hR
      have m2 := Nat.mod_lt (r + 24) hR
      rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hR]
      have : ((a - 22) / R + (r + 24) / R + 1).succ * R = R * ((a - 22) / R) + R * ((r + 24) / R) + 2 * R := by
        rw [Nat.succ_eq_add_one]; ring
      rw [this]; omega
    have h6 := card_filter_add_card_filter_not (s := I) (fun i => R ≤ i)
    rw [Nat.card_Icc] at h3
    have h7 := card_le_card h1
    have h8 := Nat.zero_le ((r + 24) / R)
    generalize (r + 24) / R = f at *
    generalize (a - 22) / R = e at *
    generalize (a + r + 2) / R = g at *
    omega
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_gt (48 / ε)
  have hR0 : (0 : ℝ) < R := lt_trans (by positivity) hR
  obtain ⟨r₀, hr⟩ := exists_nat_gt (48 * (R + 26) / ε)
  refine ⟨r₀, fun r hr' a => ?_⟩
  have h1 : (((Ico a (a + r)).filter B).card : ℝ) ≤ 24 * (R + ((r + 24 : ℕ) : ℝ) / R + 2) := by
    have h2 : (((Ico a (a + r)).filter B).card : ℝ) ≤ ((24 * (R + (r + 24) / R + 2) : ℕ) : ℝ) := by
      exact_mod_cast count R (by exact_mod_cast hR0) a r
    refine h2.trans ?_
    have h3 : (((r + 24) / R : ℕ) : ℝ) ≤ ((r + 24 : ℕ) : ℝ) / R := Nat.cast_div_le
    push_cast at h3 ⊢
    linarith
  have h2 : (r₀ : ℝ) ≤ r := by exact_mod_cast hr'
  rw [div_lt_iff₀ hε] at hR hr
  have h3 : ((r + 24 : ℕ) : ℝ) / R ≤ ε * r / 48 + 24 := by
    push_cast
    rw [div_le_iff₀ hR0]
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by exact_mod_cast hR0)
    have : (r : ℝ) * 48 ≤ r * (R * ε) := mul_le_mul_of_nonneg_left hR.le (Nat.cast_nonneg r)
    nlinarith
  have h4 : (r₀ : ℝ) * ε ≤ r * ε := mul_le_mul_of_nonneg_right h2 hε.le
  linarith

end Imitations.Internal
