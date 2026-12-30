module

public import Imitations.Moves

@[expose] public section

/-!
# Permutations of binary strings that preserve prefixes

Their order is a power of two, so an odd power generates the same cyclic group. With that the letter moves of
Theorem D are transitive at every depth.
-/

namespace Imitations.Internal

/-- `g` translates the first digit and acts on the tail in the same way, for each first digit. -/
def Tree : (h : ℕ) → Equiv.Perm (Str 2 h) → Prop
  | 0, _ => True
  | h + 1, g => ∃ (c : ZMod 2) (V : ZMod 2 → Equiv.Perm (Str 2 h)), (∀ s, Tree h (V s)) ∧
      ∀ s v, g (cons s v) = cons (s + c) (V s v)

lemma tree_one (h : ℕ) : Tree h 1 := by
  induction h with
  | zero => trivial
  | succ h ih => exact ⟨0, fun _ => 1, fun _ => ih, fun s v => by simp⟩

lemma tree_mul {h : ℕ} {a b : Equiv.Perm (Str 2 h)} (ha : Tree h a) (hb : Tree h b) : Tree h (a * b) := by
  induction h with
  | zero => trivial
  | succ h ih =>
    obtain ⟨c, V, h1, h2⟩ := ha
    obtain ⟨c', V', h3, h4⟩ := hb
    exact ⟨c' + c, fun s => V (s + c') * V' s, fun s => ih (h1 _) (h3 _), fun s v => by
      rw [Equiv.Perm.mul_apply, h4, h2, add_assoc]; rfl⟩

lemma tree_pow {h : ℕ} {a : Equiv.Perm (Str 2 h)} (ha : Tree h a) (n : ℕ) : Tree h (a ^ n) := by
  induction n with
  | zero => exact tree_one h
  | succ n ih => rw [pow_succ]; exact tree_mul ih ha

lemma tree_mv (f : ℕ → ZMod 2 → ℕ) (h a : ℕ) : Tree h (mv f h a) := by
  induction h generalizing a with
  | zero => trivial
  | succ h ih => exact ⟨1, fun s => mv f h (f a s) ^ a, fun s => tree_pow (ih _) a, fun s v => mv_succ f h a s v⟩

lemma tree_order {h : ℕ} {a : Equiv.Perm (Str 2 h)} (ha : Tree h a) : a ^ 2 ^ h = 1 := by
  induction h with
  | zero => exact Equiv.ext fun _ => rfl
  | succ h ih =>
    obtain ⟨c, V, h1, h2⟩ := ha
    have hc : ∀ s c : ZMod 2, s + c + c = s := by decide
    have h3 : ∀ s v, (a ^ 2) (cons s v) = cons s ((V (s + c) * V s) v) := fun s v => by
      rw [pow_two, Equiv.Perm.mul_apply, h2, h2, hc]; rfl
    have h4 : ∀ n s v, ((a ^ 2) ^ n) (cons s v) = cons s (((V (s + c) * V s) ^ n) v) := by
      intro n s v
      induction n with
      | zero => rfl
      | succ n ihn => rw [pow_succ', Equiv.Perm.mul_apply, ihn, h3, pow_succ']; rfl
    refine Equiv.ext fun u => ?_
    obtain ⟨s, v, rfl⟩ := exists_cons u
    rw [pow_succ', pow_mul, h4, ih (tree_mul (h1 _) (h1 _))]; rfl

/-- If an odd power of a move lies in a subgroup, then so does the move. -/
lemma odd_mem {f : ℕ → ZMod 2 → ℕ} {h a n : ℕ} {S : Subgroup (Equiv.Perm (Str 2 h))} (hn : n % 2 = 1)
    (hs : mv f h a ^ n ∈ S) : mv f h a ∈ S := by
  have h1 : orderOf (mv f h a) ∣ 2 ^ h := orderOf_dvd_of_pow_eq_one (tree_order (tree_mv f h a))
  have h2 : n.Coprime (orderOf (mv f h a)) :=
    Nat.Coprime.coprime_dvd_right h1 (Nat.Coprime.pow_right h (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hn)))
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h2
  rw [← hm]; exact pow_mem hs m

lemma Transitive.mono {q h : ℕ} {f : ℕ → ZMod q → ℕ} {A B : Set ℕ} (hT : Transitive f A h) (hAB : A ⊆ B) :
    Transitive f B h := fun u v => by
  obtain ⟨l, h1, h2⟩ := hT u v
  exact ⟨l, fun a ha => hAB (h1 a ha), h2⟩

/-- The two colours of a letter, for an even and an odd index. -/
def tD (a : ℕ) : ℕ × ℕ :=
  if a = 2 then (2, 1) else if a = 1 then (45, 99) else if a = 3 then (75, 90) else if a = 5 then (45, 54)
  else if a = 9 then (33, 22) else if a = 11 then (27, 18)
  else if a = 75 ∨ a = 90 ∨ a = 45 ∨ a = 54 then (3, 5) else (9, 11)

/-- The rule of Theorem D. -/
def fD (a : ℕ) (s : ZMod 2) : ℕ := if s = 0 then (tD a).1 else (tD a).2

/-- The twelve letters used for the action. -/
def A12 : Finset ℕ := {3, 5, 9, 11, 75, 90, 45, 54, 33, 22, 27, 18}

theorem transitive_D (h : ℕ) : Transitive fD (A12 : Set ℕ) h := by
  have mem : ∀ a, a ∈ A12 → a ∈ (A12 : Set ℕ) := fun a ha => ha
  refine transitive_all ⟨3, mem 3 (by decide)⟩ (fun h => ?_) h
  have big : ∀ s, mv fD h (fD 45 s) ∈ L fD (A12 : Set ℕ) h s ∧ mv fD h (fD 33 s) ∈ L fD (A12 : Set ℕ) h s := by
    intro s
    have e1 : fD 54 s = fD 45 s := by revert s; decide
    have e2 : fD 33 s = fD 22 s := by revert s; decide
    have h1 := cross (f := fD) (h := h) (mem 54 (by decide)) (mem 45 (by decide)) s
    have h2 := cross (f := fD) (h := h) (mem 33 (by decide)) (mem 22 (by decide)) s
    rw [e1, show 54 = 45 + 9 from rfl, pow_add, inv_mul_cancel_left] at h1
    rw [e2, show 33 = 22 + 11 from rfl, pow_add, inv_mul_cancel_left] at h2
    exact ⟨odd_mem (by norm_num) h1, by rw [e2]; exact odd_mem (by norm_num) h2⟩
  have small : ∀ s, ∀ a ∈ A12, a % 2 = 1 → mv fD h (fD a s) ∈ L fD (A12 : Set ℕ) h s := by
    intro s a ha h1
    have h2 := cross (f := fD) (h := h) (mem a ha) (mem 45 (by decide)) s
    have h3 := mul_mem (pow_mem (big s).1 45) h2
    rw [mul_inv_cancel_left] at h3
    exact odd_mem h1 h3
  have move : ∀ s, ∀ x ∈ L fD (A12 : Set ℕ) h (s + 1), x ∈ L fD (A12 : Set ℕ) h s := fun s x hx =>
    transport' (g := mv fD (h + 1) 45) (V := mv fD h (fD 45 s) ^ 45) (mv_mem (mem 45 (by decide)))
      (fun v => mv_succ fD h 45 s v) (pow_mem (big s).1 45) hx
  have all : ∀ s t, ∀ a ∈ A12, a % 2 = 1 → mv fD h (fD a t) ∈ L fD (A12 : Set ℕ) h s := by
    intro s t a ha h1
    have : t = s ∨ t = s + 1 := by revert s t; decide
    rcases this with rfl | rfl
    · exact small _ a ha h1
    · exact move s _ (small _ a ha h1)
  intro s c hc
  have : ∀ c ∈ A12, ∃ a ∈ A12, a % 2 = 1 ∧ ∃ t, fD a t = c := by decide
  obtain ⟨a, ha, h1, t, rfl⟩ := this c hc
  exact all s t a ha h1

end Imitations.Internal
