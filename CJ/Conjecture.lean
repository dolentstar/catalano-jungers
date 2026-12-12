import CJ.Threshold

/-! ## Original labels and transition functions from equations (4) and (6) -/
namespace CJ

variable {n : ℕ} [NeZero n] {i j : ℕ}

inductive Letter | a | b | t

def valid (n x : ℕ) := 1 ≤ x ∧ x ≤ n

def step (n i j : ℕ) (c : Letter) (x : ℕ) :=
  match c with
  | .a => if x = 1 then 1 else if x % 2 = 0 then (if x = n then n else x + 1) else x - 1
  | .b => if x % 2 = 0 then x - 1 else (if x = n then n else x + 1)
  | .t => if x = i then j else x

def geo (p u : G n) (c : Letter) (x : G n) :=
  match c with
  | .a => 0 - x
  | .b => 1 - x
  | .t => merge p u x

def run {α : Type} (f : Letter → α → α) (w : List Letter) (x : α) : α :=
  w.foldl (fun y c => f c y) x

def Reset (n i j l : ℕ) :=
  ∃ (w : List Letter) (y : ℕ), w.length ≤ l ∧ ∀ x, valid n x → run (step n i j) w x = y

def ExactMax (n i j l : ℕ) :=
  Reset n i j l ∧ (∀ m, Reset n i j m → l ≤ m) ∧
  ∀ r s, valid n r → valid n s → ∀ m, Reset n r s m → Reset n r s l

omit [NeZero n] in
lemma stepValid (hj : valid n j) (c : Letter) (hx : valid n i) (r : ℕ) :
    valid n (step n r j c i) := by
  unfold valid at *
  cases c <;> simp only [step] <;> split_ifs <;> omega

lemma xiVal (h : valid n i) :
    (xi n i).val = if i % 2 = 0 then i / 2 else if i = 1 then 0 else n - i / 2 := by
  unfold valid at h
  unfold xi
  have t := ZMod.val_natCast_of_lt (by omega : i / 2 < n)
  split_ifs with a b
  · exact t
  · simp [b]
  · have hh : (↑(i / 2) : G n) ≠ 0 := by
      intro e
      rw [e, ZMod.val_zero] at t
      omega
    letI : NeZero (↑(i / 2) : G n) := ⟨hh⟩
    rw [ZMod.val_neg_of_ne_zero, t]

lemma xiInj (hi : valid n i) (hj : valid n j) (e : xi n i = xi n j) : i = j := by
  have h := congrArg ZMod.val e
  rw [xiVal hi, xiVal hj] at h
  unfold valid at *
  split_ifs at h <;> omega

lemma xiSurj (y : G n) : ∃ x, valid n x ∧ xi n x = y := by
  have h := y.val_lt
  let x := if y.val = 0 then 1 else if 2 * y.val ≤ n then 2 * y.val else 2 * (n - y.val) + 1
  have g : valid n x := by unfold valid x; split_ifs <;> omega
  refine ⟨x, g, ZMod.val_injective n ?_⟩
  rw [xiVal g]
  unfold x
  split_ifs <;> omega

omit [NeZero n] in
lemma a_coord {x : ℕ} (hx : valid n x) :
    xi n (step n i j .a x) = 0 - xi n x := by
  unfold valid at hx
  simp only [step, xi, zero_sub]
  by_cases e : x = 1
  · simp [e]
  rw [if_neg e]
  split_ifs <;> try omega
  all_goals try simp only [neg_neg]
  all_goals try rw [show (x - 1) / 2 = x / 2 by omega]
  all_goals try rw [show (x + 1) / 2 = x / 2 by omega]
  all_goals rw [show n / 2 = x / 2 by omega]
  all_goals
    have q : (↑(x / 2) : G n) + ↑(x / 2) = 0 := by
      rw [← Nat.cast_add, show x / 2 + x / 2 = n by omega, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left q

omit [NeZero n] in
lemma b_coord {x : ℕ} (hx : valid n x) :
    xi n (step n i j .b x) = 1 - xi n x := by
  unfold valid at hx
  simp only [step, xi]
  split_ifs <;> try omega
  all_goals try
    rw [show (x - 1) / 2 = x / 2 - 1 by omega, Nat.cast_sub (by omega : 1 ≤ x / 2), Nat.cast_one]
    ring
  all_goals try
    rw [show (x + 1) / 2 = x / 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
    ring
  all_goals
    have q : (↑(x / 2) : G n) + ↑(x / 2) + 1 = 0 := by
      rw [← Nat.cast_add, ← Nat.cast_succ, show (x / 2 + x / 2).succ = n by omega, ZMod.natCast_self]
    rw [show n / 2 = x / 2 by omega]
    rw [show (1 : G n) = -(↑(x / 2) + ↑(x / 2)) by exact eq_neg_of_add_eq_zero_right q]
    ring

end CJ

/-! ## Equivalence with forward words and Conjecture 16 -/
namespace CJ

variable {n : ℕ} [NeZero n] {i j : ℕ} {p u : G n}

lemma simulate (hi : valid n i) (hj : valid n j) (w : List Letter) {x : ℕ} (hx : valid n x) :
    valid n (run (step n i j) w x) ∧ xi n (run (step n i j) w x) =
    run (geo (xi n i) (xi n j - xi n i)) w (xi n x) := by
  induction w generalizing x with
  | nil => exact ⟨hx, rfl⟩
  | cons c w ih =>
    have e : xi n (step n i j c x) = geo (xi n i) (xi n j - xi n i) c (xi n x) := by
      cases c with
      | a => exact a_coord hx
      | b => exact b_coord hx
      | t =>
        by_cases g : x = i
        · simp [geo, step, merge, g]
        · have h : xi n x ≠ xi n i := fun t => g (xiInj hx hi t)
          simp [geo, step, merge, h, g]
    have h := ih (stepValid hj c hx i)
    rw [e] at h
    exact h

omit [NeZero n] in
lemma backWord (w : List Letter) (y : G n) :
    Back p u (fun x => run (geo p u) w x = y) w.length := by
  induction w with
  | nil => exact Back.start y
  | cons c w ih =>
    cases c with
    | a => exact Back.mirror 0 (.inl rfl) ih
    | b => exact Back.mirror 1 (.inr rfl) ih
    | t => exact Back.collapse ih

omit [NeZero n] in
lemma wordBack {s l} (t : Back p u s l) :
    ∃ (w : List Letter) (y : G n), w.length = l ∧ ∀ x, s x → run (geo p u) w x = y := by
  induction t with
  | start y => exact ⟨[], y, rfl, fun _ e => e⟩
  | mirror a ha t ih =>
    obtain ⟨w, y, rfl, H⟩ := ih
    rcases ha with rfl|rfl
    · exact ⟨.a::w, y, rfl, fun _ g => H _ g⟩
    · exact ⟨.b::w, y, rfl, fun _ g => H _ g⟩
  | collapse t ih =>
    obtain ⟨w, y, rfl, H⟩ := ih
    exact ⟨.t::w, y, rfl, fun _ g => H _ g⟩

theorem equivalent (hi : valid n i) (hj : valid n j) (l : ℕ) :
    Reset n i j l ↔ Can (xi n i) (xi n j - xi n i) (fun _ => True) l := by
  constructor
  · rintro ⟨w, y, g, H⟩
    refine ⟨_, _, backWord w (xi n y), g, ?_⟩
    intro z _
    obtain ⟨x, hx, rfl⟩ := xiSurj z
    exact (simulate hi hj w hx).2.symm.trans (congrArg (xi n) (H x hx))
  · rintro ⟨s, m, t, g, H⟩
    obtain ⟨w, y, rfl, h⟩ := wordBack t
    obtain ⟨z, hz, rfl⟩ := xiSurj y
    refine ⟨w, z, g, ?_⟩
    intro x hx
    obtain ⟨a, b⟩ := simulate hi hj w hx
    exact xiInj a hz (b.trans (h _ (H _ trivial)))
/-- An exact decision criterion for a reset budget on the original labels. -/
theorem reset_iff (hn : 3 ≤ n) (hi : valid n i) (hj : valid n j) (l : ℕ) :
    Reset n i j l ↔ IsUnit (xi n j - xi n i) ∧ P (xi n i) (xi n j - xi n i) n ≤ l := by
  rw [equivalent hi hj]
  exact ⟨fun h => ⟨necessary h, lower hn (necessary h) h⟩,
    fun ⟨hu, h⟩ => mono (upper hn hu) h⟩

lemma orig {l : ℕ} (hi : valid n i) (hj : valid n j) (h : Champion n i j l) :
    ExactMax n i j l := by
  refine ⟨(equivalent hi hj l).mpr h.1, fun m t => h.2.1 m ((equivalent hi hj m).mp t), ?_⟩
  intro r s hr hs m t
  exact (equivalent hr hs l).mpr (h.2.2 _ _ m ((equivalent hr hs m).mp t))

/-- Catalano and Jungers, MFCS 2018, Conjecture 16. -/
theorem Conjecture16 (n k : ℕ) [NeZero n] :
    (2 ≤ k → n = 4 * k → ExactMax n 1 (n - 2) ((n * n - 2) / 2)) ∧
    (2 ≤ k → n = 4 * k + 2 → ExactMax n 1 (n - 4) ((n * n - 10) / 2)) ∧
    (1 ≤ k → n = 4 * k + 1 → ExactMax n ((n - 1) / 2) ((n + 1) / 2) ((n * n - 1) / 2)) ∧
    (1 ≤ k → n = 4 * k + 3 → ExactMax n ((n - 1) / 2) ((n + 1) / 2) ((n * n - 1) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hk h
  · exact orig (by unfold valid; omega) (by unfold valid; omega) (E hk h)
  · exact orig (by unfold valid; omega) (by unfold valid; omega) (E' hk h)
  · exact orig (by unfold valid; omega) (by unfold valid; omega) (O hk h)
  · exact orig (by unfold valid; omega) (by unfold valid; omega) (O' hk h)

end CJ

/-! ## Exclusion of equation (5) -/
namespace CJ

variable {n i j x y : ℕ}
-- The even cycle in equation (5).
def cyc (n i j : ℕ) (c : Letter) (x : ℕ) :=
  match c with
  | .a => if x = 1 then n else if x = n then 1 else if x % 2 = 0 then x + 1 else x - 1
  | .b => if x % 2 = 0 then x - 1 else x + 1
  | .t => if x = i then j else x

def related (n i j x y : ℕ) :=
  if i % 2 = j % 2 then x % 2 = y % 2 else
  x = y ∨ (x % 2 ≠ y % 2 ∧ (x + y = i + j ∨ x + y + n = i + j ∨ x + y = i + j + n))

set_option maxHeartbeats 1500000 in
lemma cycStep (hn : n % 2 = 0) (hi : valid n i) (hj : valid n j)
    (hx : valid n x) (hy : valid n y) (c : Letter) :
    valid n (cyc n i j c x) ∧ valid n (cyc n i j c y) ∧
    (related n i j (cyc n i j c x) (cyc n i j c y) → related n i j x y) := by
  unfold valid at *
  cases c <;> simp only [cyc, related] <;> split_ifs <;> omega

lemma cycWord (hn : n % 2 = 0) (hi : valid n i) (hj : valid n j)
    (hx : valid n x) (hy : valid n y) (w : List Letter)
    (h : run (cyc n i j) w x = run (cyc n i j) w y) : related n i j x y := by
  induction w generalizing x y with
  | nil =>
    change x = y at h
    simp [related, h]
  | cons c w ih =>
    obtain ⟨a, b, t⟩ := cycStep hn hi hj hx hy c
    exact t (ih a b h)

theorem noCycle (hn : n % 2 = 0) (hn' : 4 ≤ n) (hi : valid n i) (hj : valid n j)
    (w : List Letter) (z : ℕ) : ¬ ∀ x, valid n x → run (cyc n i j) w x = z := by
  intro H
  have g (a b : ℕ) (ha : valid n a) (hb : valid n b) :=
    cycWord hn hi hj ha hb w ((H a ha).trans (H b hb).symm)
  have f := g 1 2 (by unfold valid; omega) (by unfold valid; omega)
  have e := g 1 3 (by unfold valid; omega) (by unfold valid; omega)
  unfold related at *
  split_ifs at f e; omega

end CJ
