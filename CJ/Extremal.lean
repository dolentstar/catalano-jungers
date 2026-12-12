import CJ.Conjecture

/-! Equality cases in the threshold bound, indexed by original source labels. -/
namespace CJ
open Finset

variable {n d : ℕ} [NeZero n]

lemma lengths (hn : 3 ≤ n) (x : G n) :
    L x = 1 + 2 * min (x - 1).val (n - 1 - (x - 1).val) := by
  letI : Fact (1 < n) := ⟨by omega⟩
  by_cases h : x = 0
  · subst x
    have e : (-1 : G n).val = n - 1 := by rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
    simp [L, D, e]
  · have g : 1 ≤ x.val := by have := mt (ZMod.val_eq_zero x).mp h; omega
    have e : D (1 - x) = D (x - 1) := by rw [← dneg (1 - x), neg_sub]
    unfold L
    rw [e]
    unfold D
    rw [ZMod.val_sub (by rw [ZMod.val_one]; exact g), ZMod.val_one]
    omega

lemma advance (a : G n) (hd : 2 * d < n) :
    (a + (d : G n)).val = if a.val + d < n then a.val + d else a.val + d - n := by
  rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega : d < n)]
  have := a.val_lt
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

lemma crossing (hn : 3 ≤ n) (hd : 2 * d < n) (hp : 0 < d) (x : G n) :
    F (d : G n) x + F (d : G n) (x + d) = 2 * d ↔ n ≤ (x - 1).val + d := by
  have ht := (x - 1).val_lt
  have e : D (d : G n) = d := by
    unfold D
    rw [ZMod.val_natCast_of_lt (by omega : d < n)]
    omega
  unfold F
  rw [e, lengths hn, lengths hn, show x + (d : G n) - 1 = x - 1 + d by ring, advance _ hd]
  split <;> omega

def hit (p u : G n) := if P p u n = B n (D u) then 1 else 0

lemma both (hn : 3 ≤ n) (hd : 2 * d < n) (hp : 0 < d) (hu : IsUnit (d : G n)) (p : G n) :
    hit p d + hit p (-(d : G n)) = if L (2 * p) < 2 * d then 1 else 0 := by
  have e : D (d : G n) = d := by
    unfold D
    rw [ZMod.val_natCast_of_lt (by omega : d < n)]
    omega
  have f : F (-(d : G n)) = F (d : G n) := by funext x; simp [F, dneg]
  have z := crossing hn hd hp (2 * p - d)
  rw [sub_add_cancel, add_comm (F _ _), show 2 * p - (d : G n) - 1 = 2 * p - 1 - d by ring] at z
  have v := advance (2 * p - 1 - d : G n) hd
  rw [sub_add_cancel] at v
  have a := (2 * p - 1).val_lt
  have b := (2 * p - 1 - (d : G n)).val_lt
  unfold hit
  simp only [(bound hn hu p).2, (bound hn hu.neg p).2]
  simp only [f, dneg, e, crossing hn hd hp, ← sub_eq_add_neg, z, lengths hn]
  split at v <;> split_ifs <;> omega

end CJ

namespace CJ
open Finset

variable {n d : ℕ} [NeZero n]

lemma label (hn : 3 ≤ n) {i : ℕ} (hi : valid n i) :
    L (2 * xi n i) = 1 + 2 * min (i - 1) (n - i) := by
  unfold valid at hi
  rw [lengths hn]
  unfold xi
  split
  · have eq : 2 * (↑(i / 2) : G n) - 1 = ↑(i - 1) := by
      rw [two_mul, ← Nat.cast_add, show i / 2 + i / 2 = i by omega,
          Nat.cast_sub hi.1, Nat.cast_one]
    rw [eq, ZMod.val_natCast_of_lt (by omega : i - 1 < n)]
    omega
  · have eq : 2 * (-(↑(i / 2) : G n)) - 1 = ↑(n - i) := by
      rw [Nat.cast_sub hi.2, ZMod.natCast_self]
      have hh := congrArg (fun r : ℕ => (r : G n)) (show i = i / 2 + i / 2 + 1 by omega)
      dsimp only at hh
      rw [hh]
      push_cast
      ring
    rw [eq, ZMod.val_natCast_of_lt (by omega : n - i < n)]
    omega

theorem sources (hn : 3 ≤ n) (hd : 2 * d < n) (hp : 0 < d) (hu : IsUnit (d : G n))
    {i : ℕ} (hi : valid n i) :
    hit (xi n i) d + hit (xi n i) (-(d : G n)) =
      if i ≤ d ∨ n - d < i then 1 else 0 := by
  rw [both hn hd hp hu, label hn hi]
  unfold valid at hi
  split_ifs <;> omega

/-- Count the two possible orientations over all original source labels. -/
theorem count (hn : 3 ≤ n) (hd : 2 * d < n) (hp : 0 < d) (hu : IsUnit (d : G n)) :
    (∑ r ∈ range n, (hit (xi n (r + 1)) d + hit (xi n (r + 1)) (-(d : G n)))) = 2 * d := by
  let f (r : ℕ) := if r < d ∨ n - d ≤ r then 1 else 0
  have splitSum : (∑ r ∈ range n, f r) = 2 * d := by
    conv => lhs; arg 1; arg 1; rw [show n = d + (n - 2 * d) + d by omega]
    rw [sum_range_add, sum_range_add]
    have a : (∑ r ∈ range d, f r) = ∑ _r ∈ range d, (1 : ℕ) := by
      apply sum_congr rfl
      intro r hr
      exact if_pos (.inl (mem_range.mp hr))
    have b : (∑ r ∈ range (n - 2 * d), f (d + r)) = 0 := by
      apply sum_eq_zero
      intro r hr
      have := mem_range.mp hr
      exact if_neg (by omega)
    have c : (∑ r ∈ range d, f (d + (n - 2 * d) + r)) = ∑ _r ∈ range d, (1 : ℕ) := by
      apply sum_congr rfl
      intro r _
      exact if_pos (.inr (by omega))
    rw [a, b, c]
    simp [two_mul]
  refine Eq.trans (sum_congr rfl ?_) splitSum
  intro r hr
  have := mem_range.mp hr
  rw [sources hn hd hp hu (by unfold valid; omega)]
  unfold f
  split_ifs <;> omega

end CJ

namespace CJ

variable {n d : ℕ} [NeZero n]

omit [NeZero n] in
lemma strict {r : ℕ} (h : r < d) (hd : 2 * d < n) : B n r < B n d := by
  apply lt_of_lt_of_le _ (increasing (show r + 1 ≤ d by omega) (by omega))
  let a := n - 1 - (r + 1)
  have e : r < a := by unfold a; omega
  unfold B
  rw [show n - 1 - r = a + 1 by unfold a; omega]
  change n - 1 + 2 * r * (a + 1) < n - 1 + 2 * (r + 1) * a
  nlinarith

theorem onlySteps (hn : 3 ≤ n) (hg : good n d) (p u : G n) (hu : IsUnit u)
    (h : P p u n = B n d) : u = ↑d ∨ u= -(d : G n) := by
  have g := goodMax hn hg hu
  have b := (bound hn hu p).1
  have hd : 2 * d < n := by unfold good at hg; omega
  have t : D u = d := by
    by_cases q : D u < d
    · have := strict q hd
      omega
    omega
  unfold D at t
  rcases le_total u.val (n - u.val) with e|e
  · rw [min_eq_left e] at t
    left
    rw [← t, ZMod.natCast_zmod_val]
  · rw [min_eq_right e] at t
    right
    rw [← t, Nat.cast_sub u.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub, neg_neg]

end CJ
