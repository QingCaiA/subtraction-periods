import Game

namespace FourMoves

/- Block 0 is the genuine opening. U also describes its constant 2-bands. -/
def U (m t j : Nat) : Nat :=
  if t = 0 then 2 else if (t-1) % m = j then 3 else 2

def V (m t j : Nat) : Nat := 5 - U m t j

def head (m t : Nat) : Nat :=
  if t = 0 then 0 else if t = 1 then 4 else U m t 0

/-- The two tables written in the same coordinates. -/
def cell (m k t r : Nat) : Nat :=
  if r = 0 then head m t
  else if r < k then 0
  else if r = k then (if t = 0 then 1 else V m t 0)
  else if r < 2*k then 1
  else if r < 2*k+m then U m t (r-2*k)
  else if r < 3*k-1 then 0
  else if r < 3*k then (if t = 0 then 2 else 0)
  else if r < 3*k+m then V m t (r-3*k)
  else if r < 4*k-1 then 1
  else if r < 4*k then (if t = 0 then 3 else 1)
  else U m t (r-4*k)

def word (m k n : Nat) : Nat := cell m k (n / P m k) (n % P m k)

/-- 5 is a dummy for an illegal move. Its irrelevance is proved in liftCheck. -/
def back (m k t r s : Nat) : Nat :=
  if s ≤ r then cell m k t (r-s)
  else if t = 0 then 5
  else cell m k (t-1) (P m k + r - s)

def Check (a b c d x : Nat) : Prop :=
  x < 5 ∧ Mex (fun y => a = y ∨ b = y ∨ c = y ∨ d = y) x

def Local (m k t r : Nat) : Prop :=
  Check (back m k t r k) (back m k t r (k+m))
    (back m k t r (3*k-1)) (back m k t r (3*k+m)) (cell m k t r)

variable {m k t r j : Nat}

theorem u_range (m t j : Nat) : U m t j = 2 ∨ U m t j = 3 := by
  unfold U
  split <;> first | omega | (split <;> omega)

theorem u_first (m : Nat) : U m 1 0 = 3 := by simp [U]

theorem u_right (hm : 2 ≤ m) (h1 : 1 ≤ j) (hj : j < m) (t : Nat) :
    U m (t+1) j = U m t (j-1) := by
  by_cases ht : t = 0
  · subst t
    simp [U, show 0 ≠ j by omega]
  have h : (t-1) % m < m := Nat.mod_lt _ (by omega)
  have h' : t % m = ((t-1) % m + 1) % m := by
    rw [Nat.mod_add_mod, show t-1+1=t by omega]
  have iff : t % m = j ↔ (t-1) % m = j-1 := by
    rw [h']
    by_cases hlast : (t-1) % m + 1 = m
    · rw [hlast, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  simp [U, ht, iff]

theorem u_wrap (hm : 2 ≤ m) (ht : 1 ≤ t) :
    U m (t+1) 0 = U m t (m-1) := by
  have h : (t-1) % m < m := Nat.mod_lt _ (by omega)
  have h' : t % m = ((t-1) % m + 1) % m := by
    rw [Nat.mod_add_mod, show t-1+1=t by omega]
  have iff : t % m = 0 ↔ (t-1) % m = m-1 := by
    rw [h']
    by_cases hlast : (t-1) % m + 1 = m
    · rw [hlast, Nat.mod_self]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  simp [U, show t ≠ 0 by omega, iff]

theorem u_repeat (hm : 2 ≤ m) (ht : 1 ≤ t) (j : Nat) :
    U m (t+m) j = U m t j := by
  simp [U, show t+m ≠ 0 by omega, show t ≠ 0 by omega,
    show t+m-1=t-1+m by omega, Nat.add_mod_right]

theorem at_cell (hr : r < P m k) (t : Nat) :
    word m k (t * P m k + r) = cell m k t r := by
  unfold word
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr,
      Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hr, Nat.zero_add]

theorem decompose (n m k : Nat) : (n / P m k)*P m k + n % P m k = n := by
  rw [Nat.mul_comm, Nat.div_add_mod]

theorem back_spec {s y : Nat} (hs : s < P m k) (hr : r < P m k)
    (hy : y < 5) :
    back m k t r s = y ↔ s ≤ t * P m k + r ∧ word m k (t * P m k + r - s) = y := by
  unfold back
  split
  · rename_i h
    rw [show t * P m k + r - s = t * P m k + (r-s) by omega,
        at_cell (by omega)]
    exact (and_iff_right (by omega)).symm
  · rename_i h
    split
    · rename_i h0
      subst t
      rw [Nat.zero_mul]
      omega
    · rename_i ht
      have ht' : t * P m k = (t-1) * P m k + P m k := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, show t-1+1=t by omega]
      rw [show t * P m k + r - s = (t-1) * P m k + (P m k+r-s) by omega,
          at_cell (by omega)]
      exact (and_iff_right (by omega)).symm

theorem liftCheck (hm : 2 ≤ m) (hk : 2*m ≤ k) (hr : r < P m k)
    (hc : Local m k t r) :
    Mex (Reach (moves m k) (word m k) (t*P m k+r)) (word m k (t*P m k+r)) := by
  rw [at_cell hr]
  have h := sorted hm hk
  have cor (y) (hy : y < 5) :
      Reach (moves m k) (word m k) (t*P m k+r) y ↔
        back m k t r k = y ∨ back m k t r (k+m) = y ∨
        back m k t r (3*k-1) = y ∨ back m k t r (3*k+m) = y := by
    rw [back_spec (by omega) hr hy, back_spec (by omega) hr hy,
        back_spec (by omega) hr hy, back_spec (by omega) hr hy]
    constructor
    · rintro ⟨s, hs, hv⟩
      rcases hs with rfl | rfl | rfl | rfl
      · exact .inl hv
      · exact .inr (.inl hv)
      · exact .inr (.inr (.inl hv))
      · exact .inr (.inr (.inr hv))
    · rintro (hv|hv|hv|hv)
      · exact ⟨k, .inl rfl, hv⟩
      · exact ⟨k+m, .inr (.inl rfl), hv⟩
      · exact ⟨3*k-1, .inr (.inr (.inl rfl)), hv⟩
      · exact ⟨3*k+m, .inr (.inr (.inr rfl)), hv⟩
  exact ⟨fun e => hc.2.1 ((cor _ hc.1).mp e),
    fun y hy => (cor _ (Nat.lt_trans hy hc.1)).mpr (hc.2.2 y hy)⟩

end FourMoves
