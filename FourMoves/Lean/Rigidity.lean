import Pattern

namespace FourMoves

variable {m k N q : Nat}

/-- Two losses at distance k-2 have no room in the shorter interval.
    This also accounts for the possible wrap of q+1. -/
theorem anchor (hm : 2 ≤ m) (hk : 2*m ≤ k)
    (h₁ : Zone m k ((q+1) % P m k))
    (h₂ : Zone m k ((q+(k-1)) % P m k)) : P m k ∣ q := by
  have hp := ppos hm hk
  have he : P m k = 4*k+m-1 := rfl
  have hr := Nat.mod_lt q hp
  rw [← Nat.mod_add_mod] at h₁ h₂
  unfold Zone at h₁ h₂
  have hlt : q % P m k + 1 < P m k := by
    by_cases h : q % P m k + 1 = P m k
    · rw [h, Nat.mod_self] at h₁
      omega
    · omega
  rw [Nat.mod_eq_of_lt hlt] at h₁
  have hl : q % P m k + (k-1) < P m k := by omega
  rw [Nat.mod_eq_of_lt hl] at h₂
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem loss_dvd (hm : 2 ≤ m) (hk : 2*m ≤ k)
    (h : Period (Loss (word m k)) N q) : P m k ∣ q := by
  have hp := ppos hm hk
  have he : P m k = 4*k+m-1 := rfl
  let t := N + 1
  have hN : N ≤ t * P m k :=
    Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right _ hp)
  have hK : 3*k ≤ t * P m k :=
    Nat.le_trans (by omega : 3*k ≤ P m k) (Nat.le_mul_of_pos_left _ (Nat.succ_pos N))
  have carry (i : Nat) (hi : i < P m k) (hz : Zone m k i) :
      Zone m k ((q+i) % P m k) := by
    have hold : Loss (word m k) (t*P m k+i) := by
      rw [lossLate hm hk (by omega), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
      exact hz
    have moved : Loss (word m k) (t*P m k+i+q) := by
      rw [h.2 _ (by omega)]
      exact hold
    rw [lossLate hm hk (by omega), Nat.add_assoc, Nat.add_comm i q,
        Nat.mul_add_mod_self_right] at moved
    exact moved
  exact anchor hm hk (carry 1 (by omega) (by unfold Zone; omega))
    (carry (k-1) (by omega) (by unfold Zone; omega))

/-- The column 2k in a late block t ≡ 1 (mod m) contains the label 3. -/
theorem sg_dvd (hm : 2 ≤ m) (hk : 2*m ≤ k)
    (h : Period (word m k) N q) : m * P m k ∣ q := by
  obtain ⟨b, hb⟩ := loss_dvd hm hk h.loss
  rw [Nat.mul_comm] at hb
  let t := m*(N+1)+1
  have ht : 1 ≤ t := Nat.succ_pos _
  have ht' : t - 1 = m*(N+1) := Nat.add_sub_cancel _ _
  have hN : N ≤ t*P m k := by
    have h1 := Nat.le_mul_of_pos_left (N+1) (show 0 < m by omega)
    exact Nat.le_trans (by unfold t; omega : N ≤ t) (Nat.le_mul_of_pos_right _ (ppos hm hk))
  have h3 : word m k (t*P m k+2*k) = 3 := by
    apply (mark hm hk ht).mpr
    rw [ht', Nat.mul_mod_right]
  have hmoved : word m k ((t+b)*P m k+2*k) = 3 := by
    rw [show (t+b)*P m k+2*k = t*P m k+2*k+q by rw [Nat.add_mul]; omega]
    exact (h.2 _ (by omega)).trans h3
  have rem := (mark hm hk (t:=t+b) (by omega)).mp hmoved
  rw [show t+b-1 = m*(N+1)+b by omega, Nat.mul_add_mod_self_left] at rem
  rw [hb]
  exact Nat.mul_dvd_mul_right (Nat.dvd_of_mod_eq_zero rem) _

end FourMoves
