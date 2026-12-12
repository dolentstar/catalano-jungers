import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! ## Distances of rotations and reflections -/
namespace CJ

variable {n : ℕ} [NeZero n]
abbrev G (n : ℕ) := ZMod n

def D (x : G n) := min x.val (n - x.val)

def L (x : G n) := 1 + 2 * min (D x) (D (1 - x))

def F (u x : G n) := min (2 * D u) (L x)

lemma dneg (x : G n) : D (-x) = D x := by
  by_cases h : x = 0
  · simp [h]
  letI : NeZero x := ⟨h⟩
  have := x.val_lt
  unfold D
  rw [ZMod.val_neg_of_ne_zero]
  omega

lemma dstep (hn : 3 ≤ n) (x : G n) : D (1 - x) ≤ D x + 1 := by
  letI : Fact (1 < n) := ⟨by omega⟩
  by_cases h : x = 0
  · simp [h, D, ZMod.val_one]
  have h1 : 1 ≤ x.val := by have := mt (ZMod.val_eq_zero x).mp h; omega
  rw [← dneg (1 - x), neg_sub]
  unfold D
  rw [ZMod.val_sub (by rw [ZMod.val_one]; exact h1), ZMod.val_one]
  omega

lemma dstep' (hn : 3 ≤ n) (x : G n) : D x ≤ D (1 - x) + 1 := by
  simpa using dstep hn (1 - x)

def cost (b : Bool) (x : G n) := if b then L x else 2 * D x

lemma edge (hn : 3 ≤ n) (b : Bool) (x a : G n) (ha : a = 0 ∨ a = 1) :
    cost (!b) (a - x) ≤ cost b x + 1 := by
  have h := dstep hn x
  have g := dstep' hn x
  have j := dstep' hn (-x)
  rw [dneg] at j
  rcases ha with rfl|rfl <;> cases b <;>
    simp only [cost, L, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true, if_false,
      zero_sub, dneg, sub_sub_cancel] <;> omega

end CJ

/-! ## Cyclic intervals and reverse traces -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

def arc (u x : G n) (k : ℕ) (y : G n) : Prop :=
  ∃ r : ℕ, r < k ∧ y = x + r * u

lemma arcFull (hu : IsUnit u) (x y : G n) : arc u x n y := by
  let z := (y - x) * u⁻¹
  refine ⟨z.val, z.val_lt, ?_⟩
  rw [ZMod.natCast_zmod_val]
  dsimp [z]
  rw [mul_assoc, mul_comm u⁻¹, ZMod.mul_inv_of_unit _ hu, mul_one]
  ring

omit [NeZero n] in
lemma missing (hu : IsUnit u) (x : G n) {k : ℕ} (hk : k < n) :
    ¬ arc u x k (x + k * u) := by
  rintro ⟨r, hr, e⟩
  have he := hu.mul_right_cancel (add_left_cancel e)
  have := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt (by omega : r < n)] at this
  omega

omit [NeZero n] in
lemma flipArc {k : ℕ} (hk : 1 ≤ k) (a x y : G n) :
    arc u x k (a - y) ↔ arc u (a - x - ↑(k - 1) * u) k y := by
  have aux (r : ℕ) (hr : r < k) : (↑(k - 1) : G n) = ↑(k - 1 - r) + (r : G n) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by omega)]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨k - 1 - r, by omega, ?_⟩
    rw [aux r hr, show y = a - (x + r * u) by rw [← h]; ring]
    ring
  · rintro ⟨r, hr, h⟩
    refine ⟨k - 1 - r, by omega, ?_⟩
    rw [h, aux r hr]
    ring

def merge (p u x : G n) := if x = p then p + u else x

omit [NeZero n] in
lemma grow {k : ℕ} (hk : 1 ≤ k) (y : G n) :
    arc u p (k + 1) y → arc u (p + u) k (merge p u y) := by
  rintro ⟨r, hr, rfl⟩
  unfold merge
  split
  · exact ⟨0, by omega, by simp⟩
  · cases r with
    | zero => simp_all
    | succ r =>
      refine ⟨r, by omega, ?_⟩
      push_cast
      ring

omit [NeZero n] in
lemma grow' {k : ℕ} (y : G n) :
    arc u (p + u) k (merge p u y) → arc u p (k + 1) y := by
  by_cases h : y = p
  · exact fun _ => ⟨0, by omega, by simp [h]⟩
  simp only [merge, if_neg h]
  rintro ⟨r, hr, rfl⟩
  refine ⟨r + 1, by omega, ?_⟩
  push_cast
  ring

omit [NeZero n] in
lemma forced {x : G n} {k : ℕ} (h : arc u x k (p + u)) (g : ¬ arc u x k p) :
    x = p + u := by
  obtain ⟨r, hr, e⟩ := h
  cases r with
  | zero => simpa using e.symm
  | succ r =>
    exfalso
    apply g
    refine ⟨r, by omega, ?_⟩
    push_cast at e
    rw [show p = p + u - u by ring, e]
    ring

-- A trace of exact preimages, starting at an arbitrary singleton.
inductive Back (p u : G n) : (G n → Prop) → ℕ → Prop
| start (y : G n) : Back p u (fun x => x = y) 0
| mirror {s l} (a : G n) (ha : a = 0 ∨ a = 1) (h : Back p u s l) :
    Back p u (fun x => s (a - x)) (l + 1)
| collapse {s l} (h : Back p u s l) : Back p u (fun x => s (merge p u x)) (l + 1)

def Can (p u : G n) (s : G n → Prop) (l : ℕ) :=
  ∃ t m, Back p u t m ∧ m ≤ l ∧ ∀ x, s x → t x

def center (p u : G n) (k : ℕ) := 2 * p + k * u
/-- Minimum cost of the first k − 1 strict growths in a reverse trace. -/
def P (p u : G n) (k : ℕ) :=
  k - 1 + ∑ i ∈ Finset.range (k - 2), F u (center p u (i + 2))

omit [NeZero n] in
lemma stepP {k : ℕ} (h : 2 ≤ k) :
    P p u (k + 1) = P p u k + F u (center p u k) + 1 := by
  unfold P
  rw [show k + 1 - 2 = k - 2 + 1 by omega, Finset.sum_range_succ, Nat.sub_add_cancel h]
  omega

end CJ

/-! ## Lower bound for all words by interval containment -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

def base (p u : G n) (k : ℕ) (b : Bool) (c : G n) :=
  if b then c - p - ↑(k - 1) * u else p + c

def bill (p u : G n) (k : ℕ) (b : Bool) (c : G n) :=
  P p u k + if k = 1 then 0 else cost b c

omit [NeZero n] in
lemma baseFlip (k : ℕ) (b : Bool) (a c : G n) :
    base p u k (!b) (a - c) = a - base p u k b c - ↑(k - 1) * u := by
  cases b <;> simp [base] <;> ring

omit [NeZero n] in
lemma payment {k : ℕ} (hk : k ≥ 1) {b : Bool} {c : G n}
    (h : base p u k b c = p + u) :
    P p u (k + 1) ≤ bill p u k b c + 1 := by
  by_cases e : k = 1
  · simp [e, bill, P]
  rw [stepP (by omega : 2 ≤ k), bill, if_neg e]
  have hcost : F u (center p u k) ≤ cost b c := by
    cases b
    · simp [base] at h
      rw [h]
      exact min_le_left _ _
    · simp [base] at h
      have he : c = center p u k := by
        rw [Nat.cast_sub hk, Nat.cast_one] at h
        unfold center
        rw [show c = (c - p - (↑k - 1) * u) + p + (↑k - 1) * u by ring, h]
        ring
      rw [he]
      exact min_le_right _ _
  omega

/-- A reverse trace is covered by a transported interval within the same budget. -/
theorem cover (hn : 3 ≤ n) (hu : IsUnit u) {s l} (t : Back p u s l) :
    ∃ k b c, 1 ≤ k ∧ k ≤ n ∧ bill p u k b c ≤ l ∧
      ∀ x, s x → arc u (base p u k b c) k x := by
  induction t with
  | start y =>
    refine ⟨1, false, y - p, by omega, by omega, by simp [bill, P], ?_⟩
    intro x h
    exact ⟨0, by omega, by simp [base, h]⟩
  | @mirror s l a ha t ih =>
    obtain ⟨k, b, c, hk, kn, w, H⟩ := ih
    refine ⟨k, !b, a - c, hk, kn, ?_, ?_⟩
    · have he := edge hn b c a ha
      unfold bill at *
      by_cases hh : k = 1 <;> simp only [hh, if_true, if_false] at w ⊢ <;> omega
    · intro x hx
      rw [baseFlip]
      exact (flipArc hk a _ x).mp (H _ hx)
  | @collapse s l t ih =>
    obtain ⟨k, b, c, hk, kn, w, H⟩ := ih
    by_cases h : arc u (base p u k b c) k (p + u) ∧ ¬arc u (base p u k b c) k p
    · have eq := forced h.1 h.2
      have lt : k < n := by
        by_cases hle : k = n
        case neg => omega
        have := h.2
        rw [hle] at this
        exact False.elim <| this (arcFull hu _ _)
      refine ⟨k + 1, false, 0, by omega, by omega, ?_, ?_⟩
      · have := payment hk eq
        simp [bill, cost, D, show k + 1 ≠ 1 by omega]
        omega
      · intro x hx
        have he := H _ hx
        rw [eq] at he
        simp only [base, Bool.false_eq_true, if_false, add_zero]
        exact grow' x he
    · refine ⟨k, b, c, hk, kn, by omega, ?_⟩
      intro x hx
      have he := H _ hx
      by_cases e : x = p
      · subst x
        simp [merge] at he
        exact Classical.byContradiction fun g => h ⟨he, g⟩
      · simpa [merge, e] using he

theorem lower (hn : 3 ≤ n) (hu : IsUnit u) {l} (t : Can p u (fun _ => True) l) :
    P p u n ≤ l := by
  obtain ⟨s, m, t, hm, h⟩ := t
  obtain ⟨k, b, c, hk, kn, w, H⟩ := cover hn hu t
  have he : k = n := by
    by_contra g
    exact missing hu (base p u k b c) (by omega : k < n) (H _ (h _ trivial))
  subst k
  unfold bill at w
  omega

end CJ

/-! ## Construction achieving the bound -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u x : G n} {k l : ℕ}

omit [NeZero n] in
lemma mono {s : G n → Prop} {m : ℕ} (h : Can p u s l) (e : l ≤ m) :
    Can p u s m := by
  obtain ⟨t, j, hj, g, H⟩ := h
  exact ⟨t, j, hj, by omega, H⟩

omit [NeZero n] in
lemma mirrorArc (hk : k ≥ 1) (a : G n) (ha : a = 0 ∨ a = 1)
    (h : Can p u (arc u x k) l) :
    Can p u (arc u (a - x - ↑(k - 1) * u) k) (l + 1) := by
  obtain ⟨t, j, hj, g, H⟩ := h
  exact ⟨_, _, Back.mirror a ha hj, by omega, fun y hy => H _ ((flipArc hk a x y).mpr hy)⟩

omit [NeZero n] in
lemma pairArc (hk : k ≥ 1) (a b : G n) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : Can p u (arc u x k) l) :
    Can p u (arc u (x + (b - a)) k) (l + 2) := by
  have t := mirrorArc hk b hb (mirrorArc hk a ha h)
  convert t using 2
  ring

omit [NeZero n] in
lemma moves (hk : k ≥ 1) (a b : G n) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : Can p u (arc u x k) l) (r : ℕ) :
    Can p u (arc u (x + r * (b - a)) k) (l + 2 * r) := by
  induction r with
  | zero => simpa
  | succ r ih =>
    rw [show l + 2 * (r + 1) = l + 2 * r + 2 by omega, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact pairArc hk a b ha hb ih

lemma turn (hk : k ≥ 1) (h : Can p u (arc u x k) l) (v : G n) :
    Can p u (arc u (x + v) k) (l + 2 * D v) := by
  unfold D
  rcases le_total v.val (n - v.val) with e|e
  · rw [min_eq_left e]
    simpa using moves hk 0 1 (.inl rfl) (.inr rfl) h v.val
  · rw [min_eq_right e]
    have hv := v.val_lt
    simpa [Nat.cast_sub hv.le, ZMod.natCast_self] using moves hk 1 0 (.inr rfl) (.inl rfl) h (n - v.val)

lemma reflect (hk : k ≥ 1) (h : Can p u (arc u x k) l) (c : G n) :
    Can p u (arc u (c - x - ↑(k - 1) * u) k) (l + L c) := by
  unfold L
  rcases le_total (D c) (D (1 - c)) with e|e
  · rw [min_eq_left e, ← add_assoc]
    have t := turn hk (mirrorArc hk 0 (.inl rfl) h) c
    convert t using 2
    ring
  · rw [min_eq_right e, ← add_assoc, ← dneg (1 - c), neg_sub]
    have t := turn hk (mirrorArc hk 1 (.inr rfl) h) (c - 1)
    convert t using 2
    ring

omit [NeZero n] in
lemma addOne (hk : k ≥ 1) (h : Can p u (arc u (p + u) k) l) :
    Can p u (arc u p (k + 1)) (l + 1) := by
  obtain ⟨t, j, hj, g, H⟩ := h
  exact ⟨_, _, Back.collapse hj, by omega, fun y hy => H _ (grow hk y hy)⟩

lemma build (hk : 2 ≤ k) : Can p u (arc u p k) (P p u k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : Can p u (arc u (p + u) 1) 0 := by
      refine ⟨_, _, Back.start (p + u), le_rfl, ?_⟩
      rintro y ⟨r, hr, rfl⟩
      simp [show r = 0 by omega]
    simpa [P] using addOne (by omega) h
  | succ k hk ih =>
    rw [stepP hk]
    apply addOne (by omega)
    unfold F
    rcases le_total (2 * D u) (L (center p u k)) with e|e
    · rw [min_eq_left e]
      exact turn (by omega) ih u
    · rw [min_eq_right e]
      have h := reflect (by omega) ih (center p u k)
      rw [show center p u k - p - ↑(k - 1) * u = p + u by
        unfold center
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring] at h
      exact h

theorem upper (hn : 3 ≤ n) (hu : IsUnit u) : Can p u (fun _ => True) (P p u n) := by
  obtain ⟨t, m, h, g, H⟩ := build (p := p) (u := u) (by omega : 2 ≤ n)
  exact ⟨_, _, h, g, fun x _ => H x (arcFull hu p x)⟩

end CJ
