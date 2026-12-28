import Gaps

namespace FourMoves

set_option maxHeartbeats 1400000
variable {m k j : Nat}

/-- The exceptional first position of the second block, then cyclic wrap. -/
theorem band0 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) :
    Local m k (t+1) 0 := by
  have a : back m k (t+1) 0 k = V m t (m-1) := by position
  have b : back m k (t+1) 0 (k+m) = if t = 0 then 2 else 0 := by position
  have c : back m k (t+1) 0 (3*k-1) = 1 := by position
  have d : back m k (t+1) 0 (3*k+m) = 0 := by position
  unfold Local
  rw [a, b, c, d, show cell m k (t+1) 0 = head m (t+1) by position]
  by_cases ht : t = 0
  · subst t
    simp [V, U, head]
    mex_arith
  · have h := u_range m t (m-1)
    simp only [V, head, if_neg ht, if_neg (show t+1 ≠ 0 by omega),
      if_neg (show t+1 ≠ 1 by omega), u_wrap hm (show 1 ≤ t by omega)]
    mex_arith

theorem band2 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) :
    Local m k (t+1) k := by
  have a : back m k (t+1) k k = head m (t+1) := by position
  have b : back m k (t+1) k (k+m) = if t = 0 then 3 else 1 := by position
  have c : back m k (t+1) k (3*k-1) = 0 := by position
  have d : back m k (t+1) k (3*k+m) = 1 := by position
  have e : cell m k (t+1) k = V m (t+1) 0 := by position
  unfold Local
  rw [a, b, c, d, e]
  by_cases ht : t = 0
  · subst t
    simp [head, V, U]
    mex_arith
  · have h := u_range m (t+1) 0
    simp only [V, head, if_neg ht, if_neg (show t+1 ≠ 0 by omega),
      if_neg (show t+1 ≠ 1 by omega)]
    mex_arith

theorem band4start (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) :
    Local m k (t+1) (2*k) := by
  have a : back m k (t+1) (2*k) k = V m (t+1) 0 := by position
  have b : back m k (t+1) (2*k) (k+m) = 0 := by position
  have c : back m k (t+1) (2*k) (3*k-1) = 1 := by position
  have d : back m k (t+1) (2*k) (3*k+m) = if t = 0 then 2 else 0 := by position
  have e : cell m k (t+1) (2*k) = U m (t+1) 0 := by position
  unfold Local
  rw [a, b, c, d, e]
  by_cases ht : t = 0
  · subst t
    simp [V, U]
    mex_arith
  · have h := u_range m (t+1) 0
    rw [if_neg ht, V]
    mex_arith

/-- The other correction. All three equalities must hold for the value 3. -/
theorem edgeB (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : 1 ≤ j) (hi : j < m) :
    back m k (t+1) (2*k+j) (3*k-1) =
      if t = 0 ∧ k = 2*m ∧ j = m-1 then 3 else 1 := by
  by_cases h : k = 2*m ∧ j = m-1
  · simp only [h, and_true]
    position
  · rw [if_neg (show ¬(t = 0 ∧ k = 2*m ∧ j = m-1) by omega)]
    position

theorem band4rest (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : 1 ≤ j) (hi : j < m) : Local m k (t+1) (2*k+j) := by
  have a : back m k (t+1) (2*k+j) k = 1 := by position
  have b : back m k (t+1) (2*k+j) (k+m) = 0 := by position
  have d : back m k (t+1) (2*k+j) (3*k+m) = V m t (j-1) := by position
  have e : cell m k (t+1) (2*k+j) = U m (t+1) j := by position
  unfold Local
  rw [a, b, edgeB hm hk t lo hi, d, e, u_right hm lo hi t, V]
  split
  · rename_i h
    rw [h.1]
    simp [U]
    mex_arith
  · have h := u_range m t (j-1)
    mex_arith

end FourMoves
