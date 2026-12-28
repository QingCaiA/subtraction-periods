import Std

/- The actual rules. A move s is legal exactly when S s and s ≤ n.
   All functions start at heap zero. No seed or sink is used. -/
namespace FourMoves

abbrev Rule := Nat → Prop

def Positive (S : Rule) : Prop := ∀ s, S s → 0 < s

def ExactlyFour (S : Rule) : Prop :=
  ∃ a b c d : Nat, 0 < a ∧ a < b ∧ b < c ∧ c < d ∧
    ∀ s, S s ↔ s = a ∨ s = b ∨ s = c ∨ s = d

def moves (m k s : Nat) : Prop :=
  s = k ∨ s = k + m ∨ s = 3*k - 1 ∨ s = 3*k + m

def P (m k : Nat) := 4*k + m - 1

def Reach (S : Rule) (g : Nat → Nat) (n y : Nat) : Prop :=
  ∃ s, S s ∧ s ≤ n ∧ g (n - s) = y

def Mex (R : Nat → Prop) (x : Nat) : Prop :=
  ¬R x ∧ ∀ y, y < x → R y

def IsSG (S : Rule) (g : Nat → Nat) : Prop :=
  ∀ n, Mex (Reach S g n) (g n)

/-- True marks a loss for the player to move. -/
def Loss (g : Nat → Nat) (n : Nat) : Prop := g n = 0

def IsOutcome (S : Rule) (o : Nat → Prop) : Prop :=
  ∀ n, o n ↔ ¬∃ s, S s ∧ s ≤ n ∧ o (n-s)

def Period {α : Sort u} (f : Nat → α) (N q : Nat) : Prop :=
  0 < q ∧ ∀ n, N ≤ n → f (n + q) = f n

/-- Both minima. The second bound quantifies over every period. -/
def Exact {α : Sort u} (f : Nat → α) (a p : Nat) : Prop :=
  Period f a p ∧ ∀ N q, Period f N q → a ≤ N ∧ p ≤ q

/-- Complete description of all possible onsets and periods. -/
def Spectrum {α : Sort u} (f : Nat → α) (a p : Nat) : Prop :=
  ∀ N q, Period f N q ↔ a ≤ N ∧ 0 < q ∧ p ∣ q

theorem Spectrum.exact {α : Sort u} {f : Nat → α} {a p : Nat}
    (h : Spectrum f a p) (hp : 0 < p) : Exact f a p := by
  refine ⟨(h _ _).mpr ⟨Nat.le_refl _, hp, Nat.dvd_refl _⟩, ?_⟩
  intro N q hq
  obtain ⟨ha, hpos, hd⟩ := (h N q).mp hq
  exact ⟨ha, Nat.le_of_dvd hpos hd⟩

theorem Period.multiple {α : Sort u} {f : Nat → α} {A p N q : Nat}
    (h : Period f A p) (hN : A ≤ N) (hq : 0 < q) (hd : p ∣ q) :
    Period f N q := by
  refine ⟨hq, ?_⟩
  obtain ⟨t, rfl⟩ := hd
  intro n hn
  clear hq
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h.2 _ (by omega), ih]

theorem Period.loss {g : Nat → Nat} {N q : Nat} (h : Period g N q) :
    Period (Loss g) N q := by
  refine ⟨h.1, fun n hn => ?_⟩
  unfold Loss
  rw [h.2 n hn]

theorem IsSG.outcome {S g} (h : IsSG S g) : IsOutcome S (Loss g) := by
  intro n
  change g n = 0 ↔ ¬ Reach S g n 0
  constructor
  · intro h0
    rw [← h0]
    exact (h n).1
  · intro hr
    apply Classical.byContradiction
    intro hne
    exact hr ((h n).2 0 (by omega))

theorem IsSG.unique {S g g'} (hs : Positive S) (hg : IsSG S g) (hg' : IsSG S g') :
    g = g' := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have eq (y) : Reach S g n y ↔ Reach S g' n y := by
      unfold Reach
      constructor
      · rintro ⟨s, h, le, he⟩
        have := hs s h
        exact ⟨s, h, le, (ih (n-s) (by omega)).symm.trans he⟩
      · rintro ⟨s, h, le, he⟩
        have := hs s h
        exact ⟨s, h, le, (ih (n-s) (by omega)).trans he⟩
    have h₁ : ¬g n < g' n := fun lt => (hg n).1 ((eq _).mpr ((hg' n).2 _ lt))
    have h₂ : ¬g' n < g n := fun lt => (hg' n).1 ((eq _).mp ((hg n).2 _ lt))
    omega

theorem IsOutcome.unique {S o o'} (hs : Positive S) (h : IsOutcome S o)
    (h' : IsOutcome S o') : o = o' := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply propext
    rw [h n, h' n]
    apply not_congr
    constructor
    · rintro ⟨s, hm, le, v⟩
      have := hs s hm
      exact ⟨s, hm, le, (ih (n-s) (by omega)) ▸ v⟩
    · rintro ⟨s, hm, le, v⟩
      have := hs s hm
      exact ⟨s, hm, le, (ih (n-s) (by omega)).symm ▸ v⟩

variable {m k : Nat}

theorem sorted (hm : 2 ≤ m) (hk : 2*m ≤ k) :
    0 < k ∧ k < k+m ∧ k+m < 3*k-1 ∧ 3*k-1 < 3*k+m ∧ 3*k+m < P m k := by
  unfold P
  omega

theorem size (hm : 2 ≤ m) (hk : 2*m ≤ k) : ExactlyFour (moves m k) :=
  ⟨k, k+m, 3*k-1, 3*k+m, (sorted hm hk).1, (sorted hm hk).2.1,
    (sorted hm hk).2.2.1, (sorted hm hk).2.2.2.1, fun _ => Iff.rfl⟩

theorem pos (hm : 2 ≤ m) (hk : 2*m ≤ k) : Positive (moves m k) := by
  intro s hs
  unfold moves at hs
  omega

theorem ppos (hm : 2 ≤ m) (hk : 2*m ≤ k) : 0 < P m k := by
  unfold P
  omega

end FourMoves
