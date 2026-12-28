import Onsets

/- Separate test of the published lower endpoint n=5 for multiplier 3.
   The two-parameter proof above never uses this test. -/
namespace FourMoves

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

/-- A period can be moved to the starting point of any other period. -/
theorem transport {α : Sort u} {f : Nat → α} {A p N q : Nat}
    (ha : Period f A p) (hn : Period f N q) : Period f A q := by
  let b := p*(N+1)
  have big : N ≤ b := Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_left _ ha.1)
  have hb : Period f A b := ha.multiple (Nat.le_refl A)
    (Nat.mul_pos ha.1 (Nat.succ_pos _)) ⟨N+1,rfl⟩
  refine ⟨hn.1, ?_⟩
  intro n h
  calc
    f (n+q) = f (n+q+b) := (hb.2 _ (by omega)).symm
    _ = f (n+b+q) := by rw [Nat.add_right_comm]
    _ = f (n+b) := hn.2 _ (by omega)
    _ = f n := hb.2 n h

theorem reduce_shift {α : Sort u} {f : Nat → α} {A p N q : Nat}
    (ha : Period f A p) (hn : Period f N q) (i : Nat) (hi : A ≤ i) :
    f (i + q % p) = f i := by
  have hiq := (transport ha hn).2 i hi
  by_cases h : q / p = 0
  · have eq := Nat.mod_add_div q p
    rw [h,Nat.mul_zero,Nat.add_zero] at eq
    rw [eq,hiq]
  have hp := ha.multiple (Nat.le_refl A) (Nat.mul_pos ha.1 (Nat.pos_of_ne_zero h))
    (show p ∣ p*(q/p) from ⟨q/p,rfl⟩)
  have hh := hp.2 (i+q%p) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div] at hh
  exact hh.symm.trans hiq

/-- The units digit is heap zero. Digits 35..100 are repeated indefinitely. -/
def sample (n : Nat) : Nat :=
  let i := if n < 35 then n else 35 + (n-35) % 66
  42311112000032211233003221111300002341132300232111130000223113320022311112000042431333202221111100000 / (10^i) % 10

def option5 (n s : Nat) : Nat := if s ≤ n then sample (n-s) else 5

def test5 (n : Nat) : Prop :=
  Check (option5 n 5) (option5 n 8) (option5 n 14) (option5 n 18) (sample n)

instance decTest5 (n : Nat) : Decidable (test5 n) := by
  unfold test5 Check Mex
  infer_instance

theorem finite5 : ∀ n : Nat, n < 119 → test5 n := by decide +kernel

theorem cycle5 : Period sample 35 66 := by
  refine ⟨by omega, ?_⟩
  intro n hn
  simp only [sample, if_neg (show ¬n+66<35 by omega), if_neg (show ¬n<35 by omega),
    show n+66-35=n-35+66 by omega, Nat.add_mod_right]

theorem checks5 (n : Nat) : test5 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 119
    · exact finite5 n h
    have old := ih (n-66) (by omega)
    have shift (s : Nat) (hs : s ≤ 18) : option5 n s = option5 (n-66) s := by
      rw [option5, option5, if_pos (by omega), if_pos (by omega),
          show n-s=n-66-s+66 by omega, cycle5.2 _ (by omega)]
    have eq : sample n = sample (n-66) := by
      have h' := cycle5.2 (n-66) (by omega)
      rw [show n-66+66=n by omega] at h'
      exact h'
    unfold test5
    rw [shift 5 (by omega),shift 8 (by omega),shift 14 (by omega),shift 18 (by omega),eq]
    exact old

theorem sampleSG : IsSG (moves 3 5) sample := by
  intro n
  have hc := checks5 n
  have e (s y : Nat) (hy : y < 5) : option5 n s = y ↔ s ≤ n ∧ sample (n-s) = y := by
    unfold option5
    split <;> omega
  have cor (y : Nat) (hy : y < 5) :
      Reach (moves 3 5) sample n y ↔ option5 n 5 = y ∨ option5 n 8 = y ∨
        option5 n 14 = y ∨ option5 n 18 = y := by
    rw [e _ _ hy,e _ _ hy,e _ _ hy,e _ _ hy]
    constructor
    · rintro ⟨s,hs,h⟩
      change s = 5 ∨ s = 8 ∨ s = 14 ∨ s = 18 at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    · rintro (h|h|h|h)
      · exact ⟨5,.inl rfl,h⟩
      · exact ⟨8,.inr (.inl rfl),h⟩
      · exact ⟨14,.inr (.inr (.inl rfl)),h⟩
      · exact ⟨18,.inr (.inr (.inr rfl)),h⟩
  exact ⟨fun h => hc.2.1 ((cor _ hc.1).mp h),
     fun j hj => (cor j (Nat.lt_trans hj hc.1)).mpr (hc.2.2 j hj)⟩

theorem outcome5 : Period (Loss sample) 15 22 := by
  have finite : ∀ n : Nat, n < 101 → 15 ≤ n →
      (sample (n+22) = 0 ↔ sample n = 0) := by decide +kernel
  refine ⟨by omega, ?_⟩
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 101
    · exact propext (finite n h hn)
    have e := ih (n-66) (by omega) (by omega)
    have e₁ := cycle5.loss.2 (n-66) (by omega)
    have e₂ := cycle5.loss.2 (n-66+22) (by omega)
    rw [show n-66+66=n by omega] at e₁
    rw [show n-66+22+66=n+22 by omega] at e₂
    exact e₂.trans (e.trans e₁.symm)

theorem sampleLoss : Spectrum (Loss sample) 15 22 := by
  intro N q
  constructor
  · intro h
    have early : 15 ≤ N := by
      by_cases he : 15 ≤ N
      · exact he
      have eq := (transport h outcome5).2 14 (by omega)
      have hz : Loss sample (14+22) := by unfold Loss; decide +kernel
      rw [eq] at hz
      exact False.elim ((show ¬ Loss sample 14 by unfold Loss; decide +kernel) hz)
    have test : ∀ i : Nat, i < 22 → sample (23+i) = 0 →
        sample (26+i) = 0 → i = 0 := by decide +kernel
    have z (i : Nat) (hi : 15 ≤ i) (hz : sample i = 0) : sample (i+q%22) = 0 := by
      change Loss sample (i+q%22)
      rw [reduce_shift outcome5 h i hi]
      exact hz
    exact ⟨early, h.1, Nat.dvd_of_mod_eq_zero (test _ (Nat.mod_lt _ (by decide))
      (z 23 (by decide) (by decide +kernel)) (z 26 (by decide) (by decide +kernel)))⟩
  · rintro ⟨a,b,c⟩
    exact outcome5.multiple a b c

theorem sampleGrundy : Spectrum sample 35 66 := by
  intro N q
  constructor
  · intro h
    have early : 35 ≤ N := by
      by_cases he : 35 ≤ N
      · exact he
      have eq := (transport h cycle5).2 34 (by omega)
      exact False.elim ((show sample (34+66) ≠ sample 34 by decide +kernel) eq)
    have test : ∀ i : Nat, i < 66 → sample (45+i) = sample 45 →
        sample (48+i) = sample 48 → sample (37+i) = sample 37 → i = 0 := by decide +kernel
    exact ⟨early, h.1, Nat.dvd_of_mod_eq_zero (test _ (Nat.mod_lt _ (by decide))
      (reduce_shift cycle5 h 45 (by decide)) (reduce_shift cycle5 h 48 (by decide))
      (reduce_shift cycle5 h 37 (by decide)))⟩
  · rintro ⟨a,b,c⟩
    exact cycle5.multiple a b c

/-- The numerical claim refuted here is outside the range k ≥ 2m. -/
theorem boundary :
    IsSG (moves 3 5) sample ∧ IsOutcome (moves 3 5) (Loss sample) ∧
    (∀ f, IsSG (moves 3 5) f → f = sample) ∧
    sample 34 = 2 ∧ sample 100 = 4 ∧ ¬ Period sample 23 66 ∧
    Spectrum (Loss sample) 15 22 ∧ Spectrum sample 35 66 ∧
    Exact (Loss sample) 15 22 ∧ Exact sample 35 66 := by
  have pos5 : Positive (moves 3 5) := by
    intro s hs
    unfold moves at hs
    omega
  refine ⟨sampleSG, sampleSG.outcome, fun _ hf => hf.unique pos5 sampleSG,
    by decide +kernel, by decide +kernel, ?_, sampleLoss, sampleGrundy,
    sampleLoss.exact (by decide), sampleGrundy.exact (by decide)⟩
  intro h
  have := ((sampleGrundy _ _).mp h).1
  omega

end FourMoves
