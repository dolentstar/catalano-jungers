import CJ.Conjecture

/-! ## Exact subset costs by interval covers -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}
-- Exact cost characterization for arbitrary subsets, including the empty set.
theorem subsets (hn : 3 ≤ n) (hu : IsUnit u) (s : G n → Prop) (l : ℕ) :
    Can p u s l ↔ ∃ k b c, 1 ≤ k ∧ k ≤ n ∧ bill p u k b c ≤ l ∧
      ∀ x, s x → arc u (base p u k b c) k x := by
  constructor
  · rintro ⟨t, m, h, g, H⟩
    obtain ⟨k, b, c, hk, kn, w, A⟩ := cover hn hu h
    exact ⟨k, b, c, hk, kn, w.trans g, fun x hx => A x (H _ hx)⟩
  · rintro ⟨k, b, c, hk, kn, w, A⟩
    by_cases e : k = 1
    · subst k
      refine ⟨_, _, Back.start (base p u 1 b c), Nat.zero_le _, ?_⟩
      intro x hx
      obtain ⟨r, hr, h⟩ := A x hx
      simpa [show r = 0 by omega] using h
    have H := build (p := p) (u := u) (by omega : 2 ≤ k)
    have g : Can p u (arc u (base p u k b c) k) (bill p u k b c) := by
      rw [bill, if_neg e]
      cases b
      · exact turn hk H c
      · exact reflect hk H c
    obtain ⟨t, m, h, j, g⟩ := g
    exact ⟨t, m, h, j.trans w, fun x hx => g x (A _ hx)⟩

end CJ

/-! ## General pair bound via distinct remaining costs -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

def PairMin (p u x y : G n) (l : ℕ) :=
  (∃ w : List Letter, w.length = l ∧ run (geo p u) w x = run (geo p u) w y) ∧
  ∀ w : List Letter, run (geo p u) w x = run (geo p u) w y → l ≤ w.length

omit [NeZero n] in
lemma pairSymm {x y : G n} {l} (h : PairMin p u x y l) : PairMin p u y x l := by
  obtain ⟨⟨w, e, g⟩, H⟩ := h
  exact ⟨⟨w, e, g.symm⟩, fun v t => H v t.symm⟩

lemma pairLevels {x y : G n} {l} (h : PairMin p u x y l) {i : ℕ} (hi : i < l) :
    ∃ a b : G n, a.val < b.val ∧ PairMin p u a b (i + 1) := by
  induction l generalizing x y with
  | zero => omega
  | succ l ih =>
    by_cases he : i = l
    · subst i
      have g : x.val ≠ y.val := by
        intro e
        have := h.2 [] (ZMod.val_injective n e)
        simp at this
      rcases lt_or_gt_of_ne g with e|e
      · exact ⟨x, y, e, h⟩
      · exact ⟨y, x, e, pairSymm h⟩
    obtain ⟨⟨w, e, g⟩, H⟩ := h
    cases w with
    | nil => simp at e
    | cons c w =>
      apply ih (x := geo p u c x) (y := geo p u c y) _ (by omega)
      refine ⟨⟨w, by simpa using e, g⟩, ?_⟩
      intro v t
      have := H (c::v) t
      simpa using this

def pack (a b : ℕ) := b * (b - 1) / 2 + a

lemma pack_lt {a b m : ℕ} (e : a < b) (h : b < m) : pack a b < m * (m - 1) / 2 := by
  have g : b * (b - 1) + 2 * b ≤ m * (m - 1) := by
    have := Nat.mul_le_mul (by omega : b + 1 ≤ m) (by omega : b ≤ m - 1)
    have q : b * (b - 1) + b = b * b := by
      calc
        _ = b * (b - 1 + 1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ b)]
    nlinarith
  unfold pack
  omega

lemma unpack {a b c d : ℕ} (h : a < b) (g : c < d) (e : pack a b = pack c d) :
    a = c ∧ b = d := by
  rcases lt_trichotomy b d with t|t|t
  · have := pack_lt h t
    unfold pack at *
    omega
  · subst d
    unfold pack at e
    omega
  · have := pack_lt g t
    unfold pack at *
    omega

lemma pairBound {x y : G n} {l} (h : PairMin p u x y l) : l ≤ n * (n - 1) / 2 := by
  have H (i : Fin l) := pairLevels h i.isLt
  choose a b hab hm using H
  let f : Fin l → Fin (n * (n - 1) / 2) :=
    fun i => ⟨pack (a i).val (b i).val, pack_lt (hab i) (b i).val_lt⟩
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨s, t⟩ := unpack (hab i) (hab j) (congrArg Fin.val e)
    have g := hm i
    rw [ZMod.val_injective n s, ZMod.val_injective n t] at g
    obtain ⟨⟨w, hw, ew⟩, H1⟩ := g
    obtain ⟨⟨v, hv, ev⟩, H2⟩ := hm j
    have := H1 v ev
    have := H2 w ew
    apply Fin.ext
    omega
  simpa using Fintype.card_le_of_injective f inj

end CJ

/-! ## Arithmetic for Cardoso’s bound -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

def cardBound (n m : ℕ) :=
  let r := (n - 1) / m
  (n - 1) * (n - 1) - r * (2 * n - m * (r + 1) - 1)

omit [NeZero n] in
lemma pairCard (hn : 3 ≤ n) : n * (n - 1) / 2 ≤ cardBound n 2 := by
  let r := (n - 1) / 2
  have t : n = 2 * r + 1 ∨ n = 2 * r + 2 := by unfold r; omega
  change n * (n - 1) / 2 ≤ (n - 1) * (n - 1) - r * (2 * n - 2 * (r + 1) - 1)
  have e : n * (n - 1) + 2 * (r * (2 * n - 2 * (r + 1) - 1)) = 2 * ((n - 1) * (n - 1)) := by
    rcases t with h|h
    · rw [show 2 * n - 2 * (r + 1) - 1 = 2 * r - 1 by omega, show n - 1 = 2 * r by omega, h]
      have g : r * (2 * r - 1) + r = r * (2 * r) := by
        calc
          _ = r * (2 * r - 1 + 1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * r)]
      nlinarith
    · rw [show 2 * n - 2 * (r + 1) - 1 = 2 * r + 1 by omega, show n - 1 = 2 * r + 1 by omega, h]
      ring
  omega

omit [NeZero n] in
lemma tripleCard (hn : 3 ≤ n) {m : ℕ} (hm : 3 ≤ m) :
    n * n / 2 ≤ cardBound n m := by
  let r := (n - 1) / m
  let z := n - 1
  let a := 2 * n - m * (r + 1) - 1
  change n * n / 2 ≤ z * z - r * a
  have h : 3 * (z * z) + 1 ≥ 2 * (n * n) - 2 * n + 3 * (r * a) := by
    have e : n = z + 1 := by unfold z; omega
    have q := Nat.mul_le_mul_right (r + 1) hm
    by_cases g : a = 0
    · rw [g, mul_zero]
      rw [e]
      rw [show 2 * ((z + 1) * (z + 1)) - 2 * (z + 1) = 2 * z * z + 2 * z by
        exact Nat.sub_eq_of_eq_add (by ring)]
      nlinarith [show 2 ≤ z by omega]
    have b : a + 3 * (r + 1) + 1 ≤ 2 * n := by unfold a at *; omega
    have t := Nat.mul_le_mul_left r b
    rw [e] at t ⊢
    rw [show 2 * ((z + 1) * (z + 1)) - 2 * (z + 1) = 2 * z * z + 2 * z by
      exact Nat.sub_eq_of_eq_add (by ring)]
    have aux : z * z + (3 * r + 1) * (3 * r + 1) ≥ 2 * z * (3 * r + 1) := by
      rcases le_total z (3 * r + 1) with j|j
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le j
        rw [hk]
        nlinarith
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le j
        rw [hk]
        nlinarith
    nlinarith
  by_cases e : n = 3
  · rw [e] at h ⊢
    omega
  have : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
  omega

lemma half (hn : 3 ≤ n) (hu : IsUnit u) (p : G n) : P p u n ≤ n * n / 2 := by
  have h := (bound hn hu p).1
  let d := D u
  have hd : 2 * d ≤ n := by unfold d D; omega
  have c : 2 * B n d + (n - 1 - 2 * d) * (n - 1 - 2 * d) ≤ n * n := by
    unfold B
    by_cases g : n = 2 * d
    · have t : n - 1 - 2 * d = 0 := by omega
      rw [t, show n - 1 - d = d - 1 by omega]
      have a : d * (d - 1) + d = d * d := by
        calc
          _ = d * (d - 1 + 1) := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]
      have b : n * n = 4 * (d * d) := by nlinarith
      nlinarith [show n - 1 + 1 = n by omega]
    · let r := n - 1 - 2 * d
      have e : n = r + 2 * d + 1 := by unfold r; omega
      change 2 * (n - 1 + 2 * d * (n - 1 - d)) + r * r ≤ n * n
      rw [show n - 1 - d = r + d by omega, show n - 1 = r + 2 * d by omega]
      nlinarith
  change P p u n ≤ B n d at h
  omega

end CJ

/-! ## Cardoso’s conjecture restricted to this family -/
namespace CJ

variable {n : ℕ} [NeZero n] {p u : G n}

theorem CardosoFamily (hn : 3 ≤ n) (hu : IsUnit u) (p : G n) (s : Finset (G n))
    (hs : s.Nonempty) : Can p u (fun x => x ∈ s) (cardBound n s.card) := by
  classical
  have hp := Finset.card_pos.mpr hs
  by_cases e : s.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp e
    exact ⟨_, _, Back.start x, Nat.zero_le _, fun _ g => Finset.mem_singleton.mp g⟩
  have H := upper (p := p) hn hu
  by_cases g : s.card = 2
  · obtain ⟨x, y, h, rfl⟩ := Finset.card_eq_two.mp g
    obtain ⟨t, m, T, _, G⟩ := H
    obtain ⟨w, z, _, E⟩ := wordBack T
    let A (l : ℕ) := ∃ v : List Letter, v.length = l ∧ run (geo p u) v x = run (geo p u) v y
    have hex : ∃ l, A l := ⟨w.length, w, rfl, (E _ (G x trivial)).trans (E _ (G y trivial)).symm⟩
    have hh : PairMin p u x y (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun v q => Nat.find_min' hex ⟨v, rfl, q⟩⟩
    obtain ⟨v, hv, eq⟩ := hh.1
    refine ⟨_, _, backWord v (run (geo p u) v y), ?_, ?_⟩
    · rw [hv, g]
      exact (pairBound hh).trans (pairCard hn)
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl|rfl
      · exact eq
      · rfl
  obtain ⟨t, m, T, j, G⟩ := H
  exact ⟨_, _, T, j.trans ((half hn hu p).trans (tripleCard hn (by omega))), fun x _ => G x trivial⟩

end CJ
