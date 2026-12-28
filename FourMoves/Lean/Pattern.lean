import Rows

namespace FourMoves

set_option maxHeartbeats 1400000

variable {m k t j r n : Nat}

theorem bounds (m t j : Nat) : 2 ≤ U m t j ∧ U m t j ≤ 3 := by
  have := u_range m t j
  omega

def Zone (m k r : Nat) : Prop :=
  (1 ≤ r ∧ r < k) ∨ (2*k+m ≤ r ∧ r < 3*k)

/-- The opening already has the permanent loss pattern from 3k onward. -/
theorem loss_cell (hm : 2 ≤ m) (hk : 2*m ≤ k) (late : t ≠ 0 ∨ 3*k ≤ r) :
    cell m k t r = 0 ↔ Zone m k r := by
  unfold Zone cell
  have h1 := bounds m t 0
  have h2 := bounds m t (r-2*k)
  have h3 := bounds m t (r-3*k)
  have h4 := bounds m t (r-4*k)
  simp only [head, V]
  repeat' split
  all_goals omega

theorem lossLate (hm : 2 ≤ m) (hk : 2*m ≤ k) (hn : 3*k ≤ n) :
    Loss (word m k) n ↔ Zone m k (n % P m k) := by
  apply loss_cell hm hk
  by_cases h : n / P m k = 0
  · have eq := decompose n m k
    rw [h, Nat.zero_mul, Nat.zero_add] at eq
    exact .inr (eq.symm ▸ hn)
  · exact .inl h

theorem noFourCell (m k t r : Nat) :
    cell m k t r = 4 ↔ t = 1 ∧ r = 0 := by
  have h1 := bounds m t 0
  have h2 := bounds m t (r-2*k)
  have h3 := bounds m t (r-3*k)
  have h4 := bounds m t (r-4*k)
  simp only [cell, head, V]
  repeat' split
  all_goals omega

theorem uniqueFour (hm : 2 ≤ m) (hk : 2*m ≤ k) (n : Nat) :
    word m k n = 4 ↔ n = P m k := by
  unfold word
  rw [noFourCell]
  constructor
  · rintro ⟨a,b⟩
    have h := decompose n m k
    rw [a,b,Nat.one_mul,Nat.add_zero] at h
    exact h.symm
  · rintro rfl
    exact ⟨Nat.div_self (ppos hm hk), Nat.mod_self _⟩

theorem mark (hm : 2 ≤ m) (hk : 2*m ≤ k) (ht : 1 ≤ t) :
    word m k (t*P m k+2*k) = 3 ↔ (t-1) % m = 0 := by
  rw [at_cell (show 2*k < P m k by unfold P; omega)]
  have eq : cell m k t (2*k) = U m t 0 := by
    simp (disch := omega) only [cell, if_pos, if_neg, if_true, if_false, Nat.sub_self]
  rw [eq, U, if_neg (show t ≠ 0 by omega)]
  split <;> omega

theorem cellRepeat (hm : 2 ≤ m) (ht : 1 ≤ t) (late : 1 < t ∨ 0 < r) (k : Nat) :
    cell m k (t+m) r = cell m k t r := by
  have ht0 : t ≠ 0 := by omega
  have htm0 : t+m ≠ 0 := by omega
  have htm1 : t+m ≠ 1 := by omega
  by_cases hr : r = 0
  · subst r
    simp [cell, head, ht0, htm0, htm1, show t ≠ 1 by omega, u_repeat hm ht]
  · simp only [cell, if_neg hr, V, if_neg ht0, if_neg htm0, u_repeat hm ht]

theorem repeatWord (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    Period (word m k) (P m k + 1) (m*P m k) := by
  have hp := ppos hm hk
  refine ⟨Nat.mul_pos (by omega) hp, ?_⟩
  intro n hn
  let t := n / P m k
  let r := n % P m k
  have hr : r < P m k := Nat.mod_lt _ hp
  have eq : t * P m k + r = n := decompose n m k
  have ht : 1 ≤ t := by
    by_cases h : t = 0
    · rw [h,Nat.zero_mul] at eq
      omega
    · exact Nat.pos_of_ne_zero h
  have late : 1 < t ∨ 0 < r := by
    by_cases h : t = 1
    · rw [h,Nat.one_mul] at eq
      omega
    · omega
  rw [show n+m*P m k = (t+m)*P m k+r by rw [Nat.add_mul]; omega, at_cell hr]
  exact cellRepeat hm ht late k

theorem repeatLoss (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    Period (Loss (word m k)) (3*k) (P m k) := by
  refine ⟨ppos hm hk, ?_⟩
  intro n hn
  apply propext
  rw [lossLate hm hk (by omega), lossLate hm hk hn, Nat.add_mod_right]

end FourMoves
