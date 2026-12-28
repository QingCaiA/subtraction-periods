import Opening

namespace FourMoves

set_option maxHeartbeats 1400000

/- First select the current or previous block, then determine the band.
   The last step only splits the 2/3 labels when their exact value is immaterial. -/
macro "position" : tactic => `(tactic|
  (try simp (disch := omega) only [back, P, Nat.add_sub_cancel, if_pos, if_neg, if_true, if_false]
   try simp (disch := omega) only [cell, Nat.add_sub_cancel, if_pos, if_neg, if_true, if_false]
   try (congr 1 <;> omega)))

macro "small_value" : tactic => `(tactic|
  (position
   try simp only [head, U, V, if_true, if_false, Nat.add_sub_cancel]
   repeat' first | omega | split))

theorem check_zero {a b c d x : Nat} (hx : x = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) : Check a b c d x := by
  mex_arith

theorem check_one {a b c d x : Nat} (hx : x = 1)
    (ha : a = 0) (hb : b ≠ 1) (hc : c ≠ 1) (hd : d ≠ 1) : Check a b c d x := by
  mex_arith

variable {m k r j : Nat}

theorem band1 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : 1 ≤ r) (hi : r < k) : Local m k (t+1) r := by
  unfold Local
  apply check_zero <;> small_value

theorem band3 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : k < r) (hi : r < 2*k) : Local m k (t+1) r := by
  unfold Local
  apply check_one <;> small_value

theorem band5 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : 2*k+m ≤ r) (hi : r < 3*k) : Local m k (t+1) r := by
  unfold Local
  apply check_zero <;> small_value

theorem band7 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat)
    (lo : 3*k+m ≤ r) (hi : r < 4*k) : Local m k (t+1) r := by
  unfold Local
  apply check_one <;> small_value

end FourMoves
