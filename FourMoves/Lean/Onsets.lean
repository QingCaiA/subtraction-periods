import Rigidity

namespace FourMoves

variable {m k N q : Nat}

/-- At 3k−1 the opening has 2, and every subsequent block has 0. -/
theorem mismatchLoss (hm : 2 ≤ m) (hk : 2*m ≤ k) (b : Nat) (hb : 0 < b) :
    word m k (3*k-1) = 2 ∧ word m k (3*k-1 + b*P m k) = 0 := by
  have hr : 3*k-1 < P m k := by unfold P; omega
  constructor
  · have h := at_cell hr 0
    rw [Nat.zero_mul, Nat.zero_add] at h
    rw [h]
    simp (disch := omega) only [cell, if_pos, if_neg, if_true, if_false]
  · rw [Nat.add_comm, at_cell hr]
    apply (loss_cell hm hk (.inl (Nat.ne_of_gt hb))).mpr
    unfold Zone
    omega

theorem loss_start (hm : 2 ≤ m) (hk : 2*m ≤ k)
    (h : Period (Loss (word m k)) N q) : 3*k ≤ N := by
  by_cases he : 3*k ≤ N
  · exact he
  obtain ⟨b,hb⟩ := loss_dvd hm hk h
  rw [Nat.mul_comm] at hb
  have hp : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.zero_mul] at hb
    exact (Nat.ne_of_gt h.1) hb
  have hshift := h.2 (3*k-1) (by omega)
  rw [hb] at hshift
  have mismatch := mismatchLoss hm hk b hp
  have h0 : Loss (word m k) (3*k-1) := hshift ▸ mismatch.2
  unfold Loss at h0
  omega

theorem sg_start (hm : 2 ≤ m) (hk : 2*m ≤ k)
    (h : Period (word m k) N q) : P m k + 1 ≤ N := by
  by_cases he : P m k + 1 ≤ N
  · exact he
  have hshift := h.2 (P m k) (by omega)
  have h4 := (uniqueFour hm hk _).mpr rfl
  have heq := (uniqueFour hm hk _).mp (hshift.trans h4)
  have := h.1
  omega

theorem loss_spectrum (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    Spectrum (Loss (word m k)) (3*k) (P m k) := by
  intro N q
  exact ⟨fun h => ⟨loss_start hm hk h, h.1, loss_dvd hm hk h⟩,
    fun ⟨hN,hq,hd⟩ => (repeatLoss hm hk).multiple hN hq hd⟩

theorem sg_spectrum (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    Spectrum (word m k) (P m k+1) (m*P m k) := by
  intro N q
  exact ⟨fun h => ⟨sg_start hm hk h, h.1, sg_dvd hm hk h⟩,
    fun ⟨hN,hq,hd⟩ => (repeatWord hm hk).multiple hN hq hd⟩

end FourMoves
