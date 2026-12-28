import Edges

namespace FourMoves

set_option maxHeartbeats 1400000
variable {m k j r : Nat}

theorem band6 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) (hi : j < m) :
    Local m k (t+1) (3*k+j) := by
  have a : back m k (t+1) (3*k+j) k = U m (t+1) j := by position
  have b : back m k (t+1) (3*k+j) (k+m) = 1 := by position
  have c : back m k (t+1) (3*k+j) (3*k-1) = 0 := by position
  have e : cell m k (t+1) (3*k+j) = V m (t+1) j := by position
  unfold Local
  rw [a, b, c, e, V]
  by_cases hj : j = 0
  · subst j
    have d : back m k (t+1) (3*k+0) (3*k+m) = if t=0 then 3 else 1 := by position
    rw [d]
    split
    · rename_i ht
      rw [ht, u_first]
      mex_arith
    · have h := u_range m (t+1) 0
      mex_arith
  · have d : back m k (t+1) (3*k+j) (3*k+m) = U m t (j-1) := by position
    rw [d, u_right hm (by omega) hi t]
    have h := u_range m t (j-1)
    mex_arith

theorem band8 (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) (hi : j < m-1) :
    Local m k (t+1) (4*k+j) := by
  have a : back m k (t+1) (4*k+j) k = V m (t+1) j := by position
  have b : back m k (t+1) (4*k+j) (k+m) = 0 := by position
  have c : back m k (t+1) (4*k+j) (3*k-1) = 1 := by position
  have d : back m k (t+1) (4*k+j) (3*k+m) = 0 := by position
  have e : cell m k (t+1) (4*k+j) = U m (t+1) j := by position
  unfold Local
  rw [a, b, c, d, e, V]
  have h := u_range m (t+1) j
  mex_arith

theorem laterBlocks (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) (hr : r < P m k) :
    Local m k (t+1) r := by
  unfold P at hr
  by_cases h₀ : r = 0
  · subst r
    exact band0 hm hk t
  by_cases h₁ : r < k
  · exact band1 hm hk t (by omega) h₁
  by_cases h₂ : r = k
  · subst r
    exact band2 hm hk t
  by_cases h₃ : r < 2*k
  · exact band3 hm hk t (by omega) h₃
  by_cases h₄ : r = 2*k
  · subst r
    exact band4start hm hk t
  by_cases h₅ : r < 2*k+m
  · have hh := band4rest hm hk t (j:=r-2*k) (by omega) (by omega)
    rw [show 2*k+(r-2*k)=r by omega] at hh
    exact hh
  by_cases h₆ : r < 3*k
  · exact band5 hm hk t (by omega) h₆
  by_cases h₇ : r < 3*k+m
  · have hh := band6 hm hk t (j:=r-3*k) (by omega)
    rw [show 3*k+(r-3*k)=r by omega] at hh
    exact hh
  by_cases h₈ : r < 4*k
  · exact band7 hm hk t (by omega) h₈
  · have hh := band8 hm hk t (j:=r-4*k) (by omega)
    rw [show 4*k+(r-4*k)=r by omega] at hh
    exact hh

theorem allCells (hm : 2 ≤ m) (hk : 2*m ≤ k) (t : Nat) (hr : r < P m k) :
    Local m k t r := by
  cases t with
  | zero => exact firstBlock hm hk hr
  | succ t => exact laterBlocks hm hk t hr

/-- Local equations at every n prove the actual mex recurrence from zero. -/
theorem word_sg (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    IsSG (moves m k) (word m k) := by
  intro n
  have hr := Nat.mod_lt n (ppos hm hk)
  have h := liftCheck hm hk hr (allCells hm hk (n / P m k) hr)
  rw [decompose] at h
  exact h

end FourMoves
