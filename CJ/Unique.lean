import CJ.Extremal

namespace CJ
variable {n : ℕ} [NeZero n] {p u : G n}

private lemma shortStep (hn : 3 ≤ n) (hu : IsUnit u) : 2 * D u < n := by
  obtain ⟨d,hg⟩ : ∃ d, good n d := by
    unfold good
    exact ⟨if n%2 = 1 then n/2 else if n%4 = 0 then n/2-1 else n/2-2,
      by split_ifs <;> omega⟩
  have := goodMax hn hg hu
  unfold good at hg
  omega

private lemma oneWay (hn : 3 ≤ n) (b : Bool) (x : G n) (h : cost b x < n)
    (e : cost (!b) (1-x) + 1 = cost b x) :
    cost (!b) (-x) + 1 ≠ cost b x := by
  letI : Fact (1 < n) := ⟨by omega⟩
  have hx := x.val_lt
  by_cases z : x = 0
  · subst x
    cases b <;> simp [cost,L,D,ZMod.val_one] at *; omega
  have hp : 1 ≤ x.val := by have := mt (ZMod.val_eq_zero x).mp z; omega
  have sub : (x-1).val = x.val - 1 := by
    rw [ZMod.val_sub (by rw [ZMod.val_one]; exact hp), ZMod.val_one]
  have symm (y : G n) : L (1-y) = L y := by unfold L; rw [sub_sub_cancel, min_comm]
  cases b
  · simp only [cost,Bool.not_false, if_true,Bool.false_eq_true,if_false] at *
    rw [symm, lengths hn, sub] at e
    rw [← symm (-x), sub_neg_eq_add, lengths hn, add_sub_cancel_left]
    unfold D at *
    omega
  · simp only [cost,Bool.not_true, if_true,Bool.false_eq_true,if_false,dneg] at *
    rw [← dneg (1-x), neg_sub] at e
    rw [lengths hn, sub] at e h ⊢
    unfold D at *
    rw [sub] at e
    omega

-- Reconstruct the word from a tight cover. The fuel equals its length.
private def decode (p u : G n) : ℕ → ℕ → Bool → G n → List Letter
  | 0, _, _, _ => []
  | l+1, k, b, x =>
    if cost b x = 0 then
      .t :: (if 2 * D u ≤ L (center p u (k-1)) then decode p u l (k-1) false u
             else decode p u l (k-1) true (center p u (k-1)))
    else if cost (!b) (-x) + 1 = cost b x then .a :: decode p u l k (!b) (-x)
    else .b :: decode p u l k (!b) (1-x)

private def Tight (p u : G n) (w : List Letter) (k : ℕ) (b : Bool) (c : G n) :=
  bill p u k b c = w.length → (k = 1 ∨ cost b c < n) →
    w = decode p u w.length k b c

variable {w : List Letter} {k : ℕ} {b : Bool} {c : G n}

private lemma tightFlip (hn : 3 ≤ n) (a : G n) (r : Letter)
    (ha : (a = 0 ∧ r = .a) ∨ (a = 1 ∧ r = .b))
    (le : bill p u k b c ≤ w.length) (ih : Tight p u w k b c) :
    bill p u k (!b) (a-c) ≤ (r::w).length ∧ Tight p u (r::w) k (!b) (a-c) := by
  have he := edge hn b c a (ha.imp And.left And.left)
  simp only [List.length_cons, Tight]
  unfold Tight at ih
  unfold bill at *
  by_cases hk : k = 1
  · simp only [hk, if_true] at le ⊢
    exact ⟨by omega, fun _ => by omega⟩
  simp only [if_neg hk] at le ih ⊢
  refine ⟨by omega, ?_⟩
  intro eq lt
  have e : cost b c + 1 = cost (!b) (a-c) := by omega
  have h := ih (by omega) (.inr (by omega))
  rw [decode, if_neg (by omega), Bool.not_not]
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [zero_sub, neg_neg] at e ⊢
    rw [if_pos e, ← h]
  · have g := oneWay hn (!b) (1-c) (lt.resolve_left hk) (by simpa using e)
    simp only [Bool.not_not] at g
    rw [if_neg g, sub_sub_cancel, ← h]

private lemma tightGrow (hn : 3 ≤ n) (hu : IsUnit u) (hk : 1 ≤ k)
    (eq : base p u k b c = p+u) (le : bill p u k b c ≤ w.length)
    (ih : Tight p u w k b c) : Tight p u (.t::w) (k+1) false 0 := by
  intro h _
  have pay := payment hk eq
  have tight : P p u (k+1) = w.length + 1 := by simpa [bill,cost,D,show k+1 ≠ 1 by omega] using h
  have e : bill p u k b c = w.length := by omega
  simp only [List.length_cons, decode, show cost false (0 : G n) = 0 by simp [cost,D],
    if_true, Nat.add_sub_cancel]
  by_cases one : k = 1
  · subst k
    have z : w.length = 0 := by simpa [bill,P] using e.symm
    rw [z]
    split <;> rw [decode, List.length_eq_zero_iff.mp z]
  rw [stepP (by omega : 2 ≤ k)] at tight
  rw [bill, if_neg one] at e
  have small := shortStep hn hu
  have fc : cost b c = F u (center p u k) := by omega
  have lt : cost b c < n := by rw [fc]; exact lt_of_le_of_lt (min_le_left _ _) small
  have hw := ih (by rw [bill, if_neg one]; exact e) (.inr lt)
  unfold F at fc
  cases b
  · simp [base] at eq
    subst c
    change 2 * D u = _ at fc
    rw [if_pos (by omega), ← hw]
  · simp [base] at eq
    rw [Nat.cast_sub hk, Nat.cast_one] at eq
    have hc : c = center p u k := by
      unfold center
      rw [show c = (c - p - (↑k - 1) * u) + p + (↑k - 1) * u by ring, eq]
      ring
    subst c
    change L _ = _ at fc
    rw [if_neg (by unfold L at fc ⊢; omega), ← hw]

private lemma traceCover (hn : 3 ≤ n) (hu : IsUnit u) (p y : G n) (w : List Letter) :
    ∃ k b c, 1 ≤ k ∧ k ≤ n ∧ bill p u k b c ≤ w.length ∧ Tight p u w k b c ∧
      ∀ x, run (geo p u) w x = y → arc u (base p u k b c) k x := by
  induction w with
  | nil =>
    refine ⟨1,false,y-p,by omega,by omega,by simp [bill,P],fun _ _ => rfl,?_⟩
    intro x h
    change x = y at h
    exact ⟨0,by omega,by simp [h,base]⟩
  | cons r w ih =>
    obtain ⟨k,b,c,hk,kn,le,tight,H⟩ := ih
    have flip (a : G n)
        (e : ∀ x, geo p u r x = a-x) :
        ∀ x, run (geo p u) (r::w) x = y → arc u (base p u k (!b) (a-c)) k x := by
      intro x hx
      rw [baseFlip]
      apply (flipArc hk a _ x).mp
      rw [← e]
      exact H _ hx
    cases r with
    | a =>
      have t := tightFlip hn 0 .a (.inl ⟨rfl,rfl⟩) le tight
      exact ⟨k,!b,0-c,hk,kn,t.1,t.2,flip 0 (fun _ => rfl)⟩
    | b =>
      have t := tightFlip hn 1 .b (.inr ⟨rfl,rfl⟩) le tight
      exact ⟨k,!b,1-c,hk,kn,t.1,t.2,flip 1 (fun _ => rfl)⟩
    | t =>
      by_cases h : arc u (base p u k b c) k (p+u) ∧ ¬arc u (base p u k b c) k p
      · have eq := forced h.1 h.2
        have lt : k < n := by
          by_contra g
          have e : k = n := by omega
          subst k
          exact h.2 (arcFull hu _ _)
        refine ⟨k+1,false,0,by omega,lt,?_,tightGrow hn hu hk eq le tight,?_⟩
        · have := payment hk eq
          simp [bill,cost,D,show k+1 ≠ 1 by omega]
          omega
        · intro x hx
          have he := H (merge p u x) hx
          rw [eq] at he
          simpa [base] using grow' x he
      · refine ⟨k,b,c,hk,kn,le.trans (Nat.le_succ _),?_,?_⟩
        · intro e
          simp only [List.length_cons] at e
          omega
        · intro x hx
          have he := H (merge p u x) hx
          by_cases e : x = p
          · subst x
            simp [merge] at he
            exact Classical.byContradiction fun g => h ⟨he,g⟩
          · simpa [merge,e] using he

private lemma recover (hn : 3 ≤ n) (hu : IsUnit u) (len : w.length ≤ P p u n)
    (y : G n) (h : ∀ x, run (geo p u) w x = y) :
    w = decode p u (P p u n) n false 0 := by
  obtain ⟨k,b,c,hk,kn,le,tight,H⟩ := traceCover hn hu p y w
  have eq : k = n := by
    by_contra g
    exact missing hu (base p u k b c) (by omega : k < n) (H _ (h _))
  subst k
  rw [bill, if_neg (by omega : n ≠ 1)] at le
  have z : cost b c = 0 := by omega
  have hw := tight (by rw [bill,if_neg (by omega : n ≠ 1)]; omega) (.inr (by omega))
  rw [show w.length = P p u n by omega] at hw
  cases b
  · have := c.val_lt
    change 2 * D c = 0 at z
    unfold D at z
    have eq := (ZMod.val_eq_zero c).mp (by omega)
    exact eq ▸ hw
  · simp [cost,L] at z

/-- A shortest reset word in the original three-letter alphabet. -/
def Shortest (n i j : ℕ) (w : List Letter) : Prop :=
  (∃ y, ∀ x, valid n x → run (step n i j) w x = y) ∧
  ∀ l, Reset n i j l → w.length ≤ l

theorem uniqueShortest {i j : ℕ} (hn : 3 ≤ n) (hi : valid n i) (hj : valid n j)
    (sync : ∃ l, Reset n i j l) : ∃! w, Shortest n i j w := by
  obtain ⟨l,h⟩ := sync
  have hu := ((reset_iff hn hi hj l).mp h).1
  let m := P (xi n i) (xi n j - xi n i) n
  have ex : Reset n i j m := (reset_iff hn hi hj m).mpr ⟨hu,le_rfl⟩
  have canonical (v : List Letter) (hv : Shortest n i j v) :
      v = decode (xi n i) (xi n j - xi n i) m n false 0 := by
    obtain ⟨⟨y,hy⟩,minimal⟩ := hv
    apply recover hn hu (minimal m ex) (xi n y)
    intro x
    obtain ⟨r,hr,rfl⟩ := xiSurj x
    rw [← (simulate hi hj v hr).2, hy r hr]
  obtain ⟨v,y,le,hy⟩ := ex
  have hv : Shortest n i j v :=
    ⟨⟨y,hy⟩,fun r h => le.trans ((reset_iff hn hi hj r).mp h).2⟩
  exact ⟨v,hv,fun w hw => (canonical w hw).trans (canonical v hv).symm⟩

end CJ
