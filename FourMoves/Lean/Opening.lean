import Cells

namespace FourMoves

set_option maxHeartbeats 2200000

/-- Check the absence and the coverage clauses separately. -/
macro "mex_arith" : tactic => `(tactic|
  (unfold Check Mex
   refine ⟨by omega, by omega, ?_⟩
   intro y hy
   omega))

macro "opening_band" : tactic => `(tactic|
  (simp (disch := omega) only [Local, back, P, if_true, if_false, if_pos, if_neg]
   simp (disch := omega) only [cell, head, V, U, if_pos, if_neg, if_true, if_false]
   repeat' first | (solve | mex_arith) | split))

variable {m k r j : Nat}

/-- The predecessor at 4k−1 that changes bands at k=2m. -/
theorem edgeA (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    back m k 0 (4*k-1) (k+m) = if k = 2*m then 2 else 0 := by
  by_cases h : k = 2*m <;>
    simp (disch := omega) only [back, cell, P, head, V, U, if_pos, if_neg, if_true, if_false]

theorem firstBlock (hm : 2 ≤ m) (hk : 2*m ≤ k) (hr : r < P m k) :
    Local m k 0 r := by
  unfold P at hr
  by_cases h₁ : r < k
  · opening_band
  by_cases h₂ : r < 2*k
  · opening_band
  by_cases h₃ : r < 2*k+m
  · opening_band
  by_cases h₄ : r < 3*k-1
  · opening_band
  by_cases h₅ : r = 3*k-1
  · opening_band
  by_cases h₆ : r < 3*k+m
  · opening_band
  by_cases h₇ : r < 4*k-1
  · opening_band
  by_cases h₈ : r = 4*k-1
  · subst r
    unfold Local
    rw [edgeA hm hk]
    by_cases he : k = 2*m <;> opening_band
  · opening_band

end FourMoves
