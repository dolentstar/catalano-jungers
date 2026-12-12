import CJ.Intervals

/-! ## Sum of truncated reflection costs -/
namespace CJ
open Finset

variable {n : ℕ} [NeZero n] {p u : G n}

def loss (d i : ℕ) := 2 * d - (2 * i + 1)

lemma sumloss (m d : ℕ) (h : d ≤ m) :
    ∑ i ∈ range m, loss d i = d * d := by
  induction d generalizing m with
  | zero => simp [loss]
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']
      have e : (fun i => loss (d + 1) (i + 1)) = loss d := by
        funext i
        unfold loss
        omega
      rw [e, ih m (by omega), show loss (d + 1) 0 = 2 * d + 1 by unfold loss; omega]
      ring

lemma affsum (p u : G n) (hu : IsUnit u) (f : ℕ → ℕ) :
    ∑ i ∈ range n, f (p + i * u).val = ∑ i ∈ range n, f i := by
  refine sum_bij (fun i _ => (p + i * u).val) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_range.mpr (ZMod.val_lt _)
  · intro i hi j hj h
    have e := hu.mul_right_cancel (add_left_cancel (ZMod.val_injective n h))
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (mem_range.mp hi), ZMod.val_natCast_of_lt (mem_range.mp hj)] at this
  · intro j hj
    obtain ⟨i, hi, e⟩ := arcFull hu p (j : G n)
    exact ⟨i, mem_range.mpr hi, by dsimp; rw [← e, ZMod.val_natCast_of_lt (mem_range.mp hj)]⟩
  · intros; rfl

lemma balance (hn : 3 ≤ n) (x : G n) :
    F u x + loss (D u) (x - 1).val + loss (D u) (-x).val = 2 * D u := by
  letI : Fact (1 < n) := ⟨by omega⟩
  have ht := u.val_lt
  by_cases h : x = 0
  · subst x
    have he : (-1 : G n).val = n - 1 := by rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
    simp only [F, L, D, loss, sub_zero, zero_sub, neg_zero, ZMod.val_zero, he, ZMod.val_one]
    omega
  · letI : NeZero x := ⟨h⟩
    have hx := x.val_lt
    have hp : 1 ≤ x.val := by have := mt (ZMod.val_eq_zero x).mp h; omega
    have he : D (1 - x) = D (x - 1) := by rw [← dneg (1 - x), neg_sub]
    unfold F L loss
    rw [he]
    unfold D
    rw [ZMod.val_neg_of_ne_zero x, ZMod.val_sub (by rw [ZMod.val_one]; exact hp), ZMod.val_one]
    omega

theorem total (hn : 3 ≤ n) (hu : IsUnit u) (p : G n) :
    (∑ i ∈ range n, F u (center p u i)) + D u * D u + D u * D u = n * (2 * D u) := by
  have h := sum_congr (s₁ := range n) rfl (fun i _ => balance (u := u) hn (center p u i))
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul] at h
  have e : ∀ i, center p u i - 1 = (2 * p - 1) + i * u := by intro i; unfold center; ring
  have g : ∀ i, -(center p u i) = -(2 * p) + i * (-u) := by intro i; unfold center; ring
  have hd : D u ≤ n := by unfold D; omega
  simp only [e, g] at h
  rw [affsum _ u hu, affsum _ (-u) hu.neg, sumloss _ _ hd] at h
  exact h

end CJ

/-! ## Closed formula and universal upper bound -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

lemma walking (hn : 3 ≤ n) (x : G n) (r : ℕ) :
    D (x + (r : G n)) ≤ D x + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := dstep hn (-(x + r))
    rw [dneg, sub_neg_eq_add, add_comm 1] at h
    rw [Nat.cast_succ, ← add_assoc]
    omega

lemma triangle (hn : 3 ≤ n) (x y : G n) : D (x + y) ≤ D x + D y := by
  have a := walking hn x y.val
  rw [ZMod.natCast_zmod_val] at a
  by_cases e : y = 0
  · simp [e, D]
  letI : NeZero y := ⟨e⟩
  have b := walking hn (-x) (-y).val
  rw [ZMod.natCast_zmod_val, ← neg_add, dneg, dneg, ZMod.val_neg_of_ne_zero] at b
  unfold D at *
  omega

lemma gap (hn : 3 ≤ n) (u x : G n) :
    2 * D u ≤ F u x + F u (x + u) := by
  have h := triangle hn (-x) (x + u)
  rw [neg_add_cancel_left, dneg] at h
  have e := triangle hn (1 - x) (-(1 - (x + u)))
  rw [show (1 - x)+ -(1 - (x + u)) = u by ring, dneg] at e
  have a := dstep' hn x
  have b := dstep' hn (x + u)
  unfold F L
  omega
open Finset

def B (n d : ℕ) := n - 1 + 2 * d * (n - 1 - d)

lemma formula (hn : 3 ≤ n) (hu : IsUnit u) (p : G n) :
    P p u n + F u (2 * p) + F u (2 * p + u) + 2 * D u * D u = n - 1 + n * (2 * D u) := by
  have h := total hn hu p
  conv at h =>
    lhs; lhs; lhs
    arg 1; arg 1; rw [show n = n - 2 + 1 + 1 by omega]
  rw [sum_range_succ', sum_range_succ'] at h
  simp only [center, zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at h
  unfold P center
  simp only [show ∀ i : ℕ, i + 1 + 1 = i + 2 from fun _ => rfl] at h
  rw [mul_assoc 2]
  omega

lemma bound (hn : 3 ≤ n) (hu : IsUnit u) (p : G n) :
    P p u n ≤ B n (D u) ∧ (P p u n = B n (D u) ↔ F u (2 * p) + F u (2 * p + u) = 2 * D u) := by
  have h := formula hn hu p
  have g := gap hn u (2 * p)
  have hd : D u ≤ n - 1 := by have := u.val_lt; unfold D; omega
  have t : B n (D u) + 2 * D u + 2 * D u * D u = n - 1 + n * (2 * D u) := by
    unfold B
    rw [Nat.mul_sub, Nat.mul_sub]
    have a := Nat.mul_le_mul_left (2 * D u) hd
    rw [Nat.mul_sub] at a
    rw [mul_one] at a ⊢
    rw [mul_comm n]
    have q := Nat.mul_le_mul_left (2 * D u) (by omega : 1 ≤ n)
    rw [mul_one] at q
    omega
  omega

omit [NeZero n] in
lemma increasing {d e : ℕ} (a : d ≤ e) (b : 2 * e ≤ n) : B n d ≤ B n e := by
  by_cases h : d = e
  · rw [h]
  have h₁ : n - 1 - d = n - 1 - e + (e - d) := by omega
  have h₂ : e = d + (e - d) := by omega
  have h₃ : d ≤ n - 1 - e := by omega
  unfold B
  rw [h₁, mul_add]
  have g := Nat.mul_le_mul_right (e - d) h₃
  have q : 2 * e * (n - 1 - e) = 2 * d * (n - 1 - e) + 2 * (n - 1 - e) * (e - d) := by
    rw [show 2 * e = 2 * (d + (e - d)) by omega]
    ring
  rw [q, mul_assoc 2 d (e - d), mul_assoc 2 (n - 1 - e)]
  omega

end CJ

/-! ## Necessary unit condition and largest admissible step -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

omit [NeZero n] in
lemma offset (x p u : G n) : ∃ z : G n, merge p u x = x + z * u := by
  by_cases e : x = p
  · exact ⟨1, by simp [merge, e]⟩
  · exact ⟨0, by simp [merge, e]⟩

omit [NeZero n] in
lemma common {s l} (t : Back p u s l) :
    ∀ x y, s x → s y → ∃ z : G n, x - y = z * u := by
  induction t with
  | start a =>
    intro x y g h
    exact ⟨0, by simp [g, h]⟩
  | mirror a ha t ih =>
    intro x y g h
    obtain ⟨z, e⟩ := ih _ _ h g
    exact ⟨z, by rw [← e]; ring⟩
  | collapse t ih =>
    intro x y g h
    obtain ⟨z, e⟩ := ih _ _ g h
    obtain ⟨i, hi⟩ := offset x p u
    obtain ⟨j, hj⟩ := offset y p u
    rw [hi, hj] at e
    refine ⟨z - i + j, ?_⟩
    rw [add_mul, sub_mul, ← e]
    ring

omit [NeZero n] in
lemma necessary {l} (h : Can p u (fun _ => True) l) : IsUnit u := by
  obtain ⟨s, m, t, _, g⟩ := h
  obtain ⟨z, hz⟩ := common t 1 0 (g _ trivial) (g _ trivial)
  rw [sub_zero] at hz
  exact ⟨⟨u, z, by rw [mul_comm, hz.symm], hz.symm⟩, rfl⟩

def good (n d : ℕ) := n = 2 * d + 1 ∨ ((n = 2 * d + 2 ∨ n = 2 * d + 4) ∧ d % 2 = 1)

omit [NeZero n] in
lemma goodUnit {d : ℕ} (h : good n d) : IsUnit (d : G n) := by
  rw [ZMod.isUnit_iff_coprime]
  change d.gcd n = 1
  let g := d.gcd n
  have a : g ∣ d := Nat.gcd_dvd_left d n
  have b : g ∣ n := Nat.gcd_dvd_right d n
  have t : g ∣ n - 2 * d := Nat.dvd_sub b (dvd_mul_of_dvd_right a 2)
  unfold good at h
  have le : g ≤ n - 2 * d := Nat.le_of_dvd (by omega) t
  change g = 1
  have : g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 ∨ g = 4 := by omega
  rcases this with e|e|e|e|e <;> rw [e] at a t ⊢ <;> omega

lemma goodMax {d : ℕ} (hn : 3 ≤ n) (h : good n d) (hu : IsUnit u) : D u ≤ d := by
  have hu' : IsUnit ((D u : ℕ) : G n) := by
    unfold D
    rcases le_total u.val (n - u.val) with e|e
    · rw [min_eq_left e, ZMod.natCast_zmod_val]; exact hu
    · rw [min_eq_right e, Nat.cast_sub u.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      exact hu.neg
  rw [ZMod.isUnit_iff_coprime] at hu'
  change (D u).gcd n = 1 at hu'
  have ht : 2 * D u ≤ n := by unfold D; omega
  have he : n ≠ 2 * D u := by
    intro e
    have hh : D u ∣ n := ⟨2, e.trans (mul_comm _ _)⟩
    have hd := Nat.dvd_gcd (dvd_refl (D u)) hh
    rw [hu'] at hd
    have := Nat.le_of_dvd (by decide : 0 < 1) hd
    omega
  unfold good at h
  by_cases g : D u ≤ d
  · exact g
  have hh := Nat.dvd_gcd (by omega : 2 ∣ D u) (by omega : 2 ∣ n)
  rw [hu'] at hh
  omega

end CJ

/-! ## Equality conditions for extremality -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

def Wins (p u : G n) (l : ℕ) : Prop :=
  Can p u (fun _ => True) l ∧
  (∀ m, Can p u (fun _ => True) m → l ≤ m) ∧
  ∀ (q v : G n) m, Can q v (fun _ => True) m → Can q v (fun _ => True) l

theorem winner (hn : 3 ≤ n) {d : ℕ} (hg : good n d)
    (hs : (u = ↑d ∨ u = -(d : G n)))
    (he : (2 * p = 0 ∧ 2 * p + u = d) ∨ (2 * p = d ∧ 2 * p + u = 0) ∨
      (2 * p = 1 - (d : G n) ∧ 2 * p + u = 1)) :
    Wins p u (B n d) := by
  have hd : 1 ≤ d ∧ 2 * d < n := by unfold good at hg; omega
  have hunit := goodUnit hg
  have hu : IsUnit u := hs.elim (fun h => h.symm ▸ hunit) (fun h => h.symm ▸ hunit.neg)
  have hD : D (d : G n) = d := by
    unfold D
    rw [ZMod.val_natCast_of_lt (by omega : d < n)]
    omega
  have du : D u = d := by rcases hs with e|e <;> simp [e, dneg, hD]
  have z : L (0 : G n) = 1 := by simp [L, D]
  have o : L (1 : G n) = 1 := by simp [L, D]
  have t : D (1 - (d : G n)) ≤ d - 1 := by
    rw [← dneg, neg_sub, ← Nat.cast_one (R := G n), ← Nat.cast_sub hd.1]
    unfold D
    rw [ZMod.val_natCast_of_lt (by omega : d - 1 < n)]
    omega
  have r : L (d : G n) ≤ 2 * d - 1 := by unfold L; omega
  have s : L (1 - (d : G n)) ≤ 2 * d - 1 := by unfold L; omega
  have e : F u (2 * p) + F u (2 * p + u) = 2 * D u := by
    have := gap hn u (2 * p)
    unfold F at *
    rcases he with ⟨a, b⟩|⟨a, b⟩|⟨a, b⟩ <;> rw [b, a] at this ⊢ <;> omega
  have eq := (bound hn hu p).2.mpr e
  rw [du] at eq
  rw [← eq]
  refine ⟨upper hn hu, fun _ h => lower hn hu h, ?_⟩
  intro q v m h
  have hv := necessary h
  apply mono (upper hn hv)
  rw [eq]
  exact ((bound hn hv q).1).trans (increasing (goodMax hn hg hv) (by omega))

lemma simpleB {d s : ℕ} (hd : d ≥ 1) (hs : s ≥ 1) (e : n = 2 * d + s) :
    2 * B n d + s * s + 2 = n * n + 2 * s := by
  subst n
  unfold B
  rw [show 2 * d + s - 1 - d = d + (s - 1) by omega, show 2 * d + s - 1 = 2 * d + (s - 1) by omega]
  have q : s = s - 1 + 1 := by omega
  nlinarith [congrArg (fun x : ℕ => x * x) q, congrArg (fun x : ℕ => d * x) q]

end CJ

/-! ## Four witnesses in cyclic coordinates -/
namespace CJ

variable {n : ℕ} [NeZero n]

def xi (n i : ℕ) : G n := if i % 2 = 0 then ↑(i / 2) else -↑(i / 2)

def Champion (n i j l : ℕ) [NeZero n] := Wins (xi n i) (xi n j - xi n i) l

lemma evenWin {d : ℕ} (hn : 3 ≤ n) (hg : good n d) :
    Champion n 1 (2 * d) (B n d) := by
  have e : xi n 1 = 0 := by simp [xi]
  have f : xi n (2 * d) = ↑d := by simp [xi, show 2 * d / 2 = d by omega]
  unfold Champion
  rw [e, f, sub_zero]
  exact winner hn hg (.inl rfl) (.inl (by simp))

theorem E {k : ℕ} (hk : k ≥ 2) (h : n = 4 * k) :
    Champion n 1 (n - 2) ((n * n - 2) / 2) := by
  have t := simpleB (d := 2 * k - 1) (s := 2) (by omega) (by omega) (by omega : n = 2 * (2 * k - 1) + 2)
  rw [show (n * n - 2) / 2 = B n (2 * k - 1) by omega, show n - 2 = 2 * (2 * k - 1) by omega]
  exact evenWin (by omega) (by unfold good; omega)

theorem E' {k : ℕ} (hk : k ≥ 2) (h : n = 4 * k + 2) :
    Champion n 1 (n - 4) ((n * n - 10) / 2) := by
  have t := simpleB (d := 2 * k - 1) (s := 4) (by omega) (by omega) (by omega : n = 2 * (2 * k - 1) + 4)
  rw [show (n * n - 10) / 2 = B n (2 * k - 1) by omega, show n - 4 = 2 * (2 * k - 1) by omega]
  exact evenWin (by omega) (by unfold good; omega)

theorem O {k : ℕ} (hk : k ≥ 1) (h : n = 4 * k + 1) :
    Champion n ((n - 1) / 2) ((n + 1) / 2) ((n * n - 1) / 2) := by
  have t := simpleB (d := 2 * k) (s := 1) (by omega) (by omega) (by omega : n = 2 * (2 * k) + 1)
  have e : xi n ((n - 1) / 2) = k := by
    unfold xi
    rw [if_pos (by omega), show (n - 1) / 2 / 2 = k by omega]
  have f : xi n ((n + 1) / 2) = -(k : G n) := by
    unfold xi
    rw [if_neg (by omega), show (n + 1) / 2 / 2 = k by omega]
  unfold Champion
  rw [e, f, show (n * n - 1) / 2 = B n (2 * k) by omega]
  apply winner (by omega) (by unfold good; omega)
  · right; push_cast; ring
  · right; left; push_cast; constructor <;> ring

theorem O' {k : ℕ} (hk : k ≥ 1) (h : n = 4 * k + 3) :
    Champion n ((n - 1) / 2) ((n + 1) / 2) ((n * n - 1) / 2) := by
  have t := simpleB (d := 2 * k + 1) (s := 1) (by omega) (by omega) (by omega : n = 2 * (2 * k + 1) + 1)
  have e : xi n ((n - 1) / 2) = -(k : G n) := by
    unfold xi
    rw [if_neg (by omega), show (n - 1) / 2 / 2 = k by omega]
  have f : xi n ((n + 1) / 2) = ↑(k + 1) := by
    unfold xi
    rw [if_pos (by omega), show (n + 1) / 2 / 2 = k + 1 by omega]
  unfold Champion
  rw [e, f, show (n * n - 1) / 2 = B n (2 * k + 1) by omega]
  apply winner (by omega) (by unfold good; omega)
  · left; push_cast; ring
  · right; right; push_cast; constructor <;> ring

end CJ
