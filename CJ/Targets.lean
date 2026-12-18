import CJ.Extremal

namespace CJ
variable {n d i j : ℕ} [NeZero n]

omit [NeZero n] in
private lemma endpoint (hi : valid n i) :
    (2 * xi n i - 1).val = if i % 2 = 0 then i - 1 else n - i := by
  unfold valid at hi
  unfold xi
  split
  · rw [two_mul, ← Nat.cast_add, show i / 2 + i / 2 = i by omega,
        ← Nat.cast_one (R := G n), ← Nat.cast_sub hi.1, ZMod.val_natCast_of_lt (by omega)]
  · have eq : 2 * (-(↑(i / 2) : G n)) - 1 = ↑(n - i) := by
      rw [Nat.cast_sub hi.2, ZMod.natCast_self]
      have hh := congrArg (fun r : ℕ => (r : G n)) (show i = i / 2 + i / 2 + 1 by omega)
      dsimp only at hh
      rw [hh]
      push_cast
      ring
    rw [eq, ZMod.val_natCast_of_lt (by omega)]

private lemma signed (hn : 3 ≤ n) (hg : good n d) (p u : G n) :
    IsUnit u ∧ P p u n = B n d ↔
    (u = ↑d ∧ n ≤ (2*p-1).val + d) ∨ (u = -(d : G n) ∧ (2*p-1).val < d) := by
  have hd : 2*d < n := by unfold good at hg; omega
  have hp : 0 < d := by unfold good at hg; omega
  have hu := goodUnit hg
  have hD : D (d : G n) = d := by
    unfold D
    rw [ZMod.val_natCast_of_lt (by omega : d < n)]
    omega
  have a := (bound hn hu p).2
  rw [hD, crossing hn hd hp] at a
  have b := (bound hn hu.neg p).2
  have f : F (-(d : G n)) = F (d : G n) := by funext x; simp [F, dneg]
  rw [dneg, hD, f, ← sub_eq_add_neg, add_comm (F _ _)] at b
  have z := crossing hn hd hp (2*p-d)
  rw [sub_add_cancel, show 2*p-(d : G n)-1 = 2*p-1-d by ring] at z
  have v := advance (2*p-1-d : G n) hd
  rw [sub_add_cancel] at v
  have t := (2*p-1-(d : G n)).val_lt
  have neg : P p (-(d : G n)) n = B n d ↔ (2*p-1).val < d := by
    rw [b, z]
    split at v <;> omega
  constructor
  · rintro ⟨unit, eq⟩
    rcases onlySteps hn hg p u unit eq with rfl|rfl
    · exact .inl ⟨rfl, a.mp eq⟩
    · exact .inr ⟨rfl, neg.mp eq⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact ⟨hu, a.mpr h⟩
    · exact ⟨hu.neg, neg.mpr h⟩

set_option maxHeartbeats 1500000 in
theorem targets (hn : 3 ≤ n) (hg : good n d) (hi : valid n i) (hj : valid n j) :
    ExactMax n i j (B n d) ↔
    (i ≤ d ∧ j = 2*d+1-i) ∨ (n-d < i ∧ j = 2*n+1-2*d-i) := by
  have hd : 2*d < n := by unfold good at hg; omega
  rw [show ExactMax n i j (B n d) ↔ IsUnit (xi n j - xi n i) ∧
        P (xi n i) (xi n j - xi n i) n = B n d from by
    simp only [ExactMax, reset_iff hn hi hj]
    constructor
    · rintro ⟨⟨h,e⟩,m,_⟩
      exact ⟨h,le_antisymm e (m _ ⟨h,le_rfl⟩)⟩
    · rintro ⟨h,e⟩
      refine ⟨⟨h,e.le⟩, fun _ l => e.ge.trans l.2, ?_⟩
      intro r s hr hs m hm
      obtain ⟨unit,_⟩ := (reset_iff hn hr hs m).mp hm
      exact (reset_iff hn hr hs _).mpr ⟨unit, (bound hn unit _).1.trans
        (increasing (goodMax hn hg unit) hd.le)⟩, signed hn hg, endpoint hi]
  have pos : xi n j - xi n i = ↑d ↔ (xi n j).val = (xi n i + d).val := by
    rw [sub_eq_iff_eq_add, add_comm, (ZMod.val_injective n).eq_iff]
  have neg : xi n j - xi n i = -(d : G n) ↔ (xi n i).val = (xi n j + d).val := by
    rw [← neg_inj, neg_sub, neg_neg, sub_eq_iff_eq_add, add_comm, (ZMod.val_injective n).eq_iff]
  rw [pos, neg, advance _ hd, advance _ hd, xiVal hi, xiVal hj]
  clear pos neg hg hn
  unfold valid at *
  split_ifs <;> omega

end CJ
