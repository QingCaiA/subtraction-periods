import Boundary

/- Total entry point. All results below use only Std and the supplied files. -/
namespace FourMoves

def Solved (S : Rule) (g : Nat → Nat) (a p b q : Nat) : Prop :=
  ExactlyFour S ∧ Positive S ∧ IsSG S g ∧ IsOutcome S (Loss g) ∧
  (∀ f, IsSG S f → f = g) ∧ (∀ o, IsOutcome S o → o = Loss g) ∧
  Spectrum (Loss g) a p ∧ Spectrum g b q ∧ Exact (Loss g) a p ∧ Exact g b q

/-- The two parameters are unrestricted subject to the stated inequalities. -/
theorem family {m k : Nat} (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    Solved (moves m k) (word m k) (3*k) (P m k) (P m k+1) (m * P m k) := by
  have hs := pos hm hk
  have hg := word_sg hm hk
  have ho := hg.outcome
  have h1 := loss_spectrum hm hk
  have h2 := sg_spectrum hm hk
  have hp := ppos hm hk
  exact ⟨size hm hk, hs, hg, ho, fun _ hf => hf.unique hs hg, fun _ hf => hf.unique hs ho,
    h1, h2, h1.exact hp, h2.exact (Nat.mul_pos (by omega) hp)⟩

theorem identifies {m k : Nat} (hm : 2 ≤ m) (hk : 2*m ≤ k)
    {g : Nat → Nat} {o : Nat → Prop} (hg : IsSG (moves m k) g)
    (ho : IsOutcome (moves m k) o) :
    (∀ t r, r < P m k → g (t * P m k + r) = cell m k t r) ∧
    (∀ N q, Period o N q ↔ 3*k ≤ N ∧ 0 < q ∧ P m k ∣ q) ∧
    (∀ N q, Period g N q ↔ P m k+1 ≤ N ∧ 0 < q ∧ m * P m k ∣ q) := by
  have h := word_sg hm hk
  rw [hg.unique (pos hm hk) h, ho.unique (pos hm hk) h.outcome]
  exact ⟨fun t _ hr => at_cell hr t, loss_spectrum hm hk, sg_spectrum hm hk⟩

theorem ratio {m k : Nat} (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    P m k < m * P m k ∧ (m * P m k) / P m k = m := by
  have hp := ppos hm hk
  have h := Nat.mul_le_mul_right (P m k) hm
  exact ⟨by omega, Nat.mul_div_cancel _ hp⟩

/-- A completely explicit four-move realization, including both minima. -/
theorem everyMultiplier (m : Nat) (hm : 2 ≤ m) :
    ∃ g, Solved (fun s => s = 2*m ∨ s = 3*m ∨ s = 6*m-1 ∨ s = 7*m)
      g (6*m) (9*m-1) (9*m) (m * (9*m-1)) ∧
      (9*m-1 < m * (9*m-1)) ∧ (m * (9*m-1)) / (9*m-1) = m := by
  have s : moves m (2*m) = (fun s => s = 2*m ∨ s = 3*m ∨ s = 6*m-1 ∨ s = 7*m) := by
    funext x
    apply propext
    unfold moves
    omega
  have p : P m (2*m) = 9*m-1 := by unfold P; omega
  have h := family hm (Nat.le_refl (2*m))
  have q := ratio hm (Nat.le_refl (2*m))
  rw [s,p,show 3*(2*m)=6*m by omega, show 9*m-1+1=9*m by omega] at h
  rw [p] at q
  exact ⟨word m (2*m), h, q⟩

/-- The smallest move can be made larger than any prescribed bound. -/
theorem unbounded (m : Nat) (hm : 2 ≤ m) (L : Nat) :
    ∃ k, L < k ∧ moves m k k ∧ (∀ s, moves m k s → k ≤ s) ∧
      Solved (moves m k) (word m k) (3*k) (P m k) (P m k+1) (m * P m k) := by
  let k := 2*m+L+1
  have hk : 2*m ≤ k := by unfold k; omega
  refine ⟨k, by unfold k; omega, .inl rfl, ?_, family hm hk⟩
  intro s hs
  unfold moves at hs
  omega

/-- Corrected domain for the historical multiplier-three subfamily. -/
theorem three (k : Nat) (hk : 5 ≤ k) :
    ∃ g, Solved (moves 3 k) g (3*k) (4*k+2)
      (if k = 5 then 35 else 4*k+3) (12*k+6) := by
  by_cases h : k = 5
  · subst k
    have hpos : Positive (moves 3 5) := by
      intro s hs
      unfold moves at hs
      omega
    have four : ExactlyFour (moves 3 5) :=
      ⟨5,8,14,18,by decide,by decide,by decide,by decide,fun _ => Iff.rfl⟩
    exact ⟨sample, four, hpos, sampleSG, sampleSG.outcome, fun _ hf => hf.unique hpos sampleSG,
      fun _ ho => ho.unique hpos sampleSG.outcome, sampleLoss, sampleGrundy,
      sampleLoss.exact (by decide), sampleGrundy.exact (by decide)⟩
  · have hf := family (m:=3) (k:=k) (by decide) (by omega)
    rw [show P 3 k = 4*k+2 by unfold P; omega,
        show 3*(4*k+2)=12*k+6 by omega] at hf
    rw [if_neg h]
    exact ⟨word 3 k, hf⟩

/-- Single unconditional entry, with the explicit construction and the full spectra. -/
theorem joint :
    (∀ m k : Nat, 2 ≤ m → 2*m ≤ k →
      Solved (moves m k) (word m k) (3*k) (P m k) (P m k+1) (m * P m k) ∧
      (∀ t r, r < P m k → word m k (t * P m k + r) = cell m k t r) ∧
      P m k < m * P m k ∧ (m * P m k) / P m k = m) ∧
    (∀ m : Nat, 2 ≤ m → ∃ g, Solved
      (fun s => s = 2*m ∨ s = 3*m ∨ s = 6*m-1 ∨ s = 7*m)
      g (6*m) (9*m-1) (9*m) (m * (9*m-1)) ∧
      (9*m-1 < m * (9*m-1)) ∧ (m * (9*m-1)) / (9*m-1) = m) ∧
    (∀ m : Nat, 2 ≤ m → ∀ L, ∃ k, L < k ∧ moves m k k ∧
      (∀ s, moves m k s → k ≤ s) ∧
      Solved (moves m k) (word m k) (3*k) (P m k) (P m k+1) (m * P m k)) ∧
    (∀ k : Nat, 5 ≤ k → ∃ g, Solved (moves 3 k) g (3*k) (4*k+2)
      (if k = 5 then 35 else 4*k+3) (12*k+6)) ∧
    (IsSG (moves 3 5) sample ∧ sample 34 = 2 ∧ sample 100 = 4 ∧ ¬ Period sample 23 66) :=
  ⟨fun _ _ hm hk => ⟨family hm hk, fun t _ hr => at_cell hr t, ratio hm hk⟩,
    everyMultiplier, unbounded, three,
    ⟨sampleSG, by decide +kernel, by decide +kernel, boundary.2.2.2.2.2.1⟩⟩

end FourMoves
