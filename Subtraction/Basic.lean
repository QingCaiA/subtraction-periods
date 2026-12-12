import Std

/-! Normal play on one heap. A move is legal exactly when the heap contains
at least that many tokens. The two clauses of IsSG specify mex directly. -/
namespace Subtraction

def Positive (S : List Nat) : Prop := ∀ s ∈ S, 0 < s

def IsSG (S : List Nat) (g : Nat → Nat) : Prop :=
  ∀ n : Nat, (∀ s ∈ S, s ≤ n → g (n - s) ≠ g n) ∧
    (∀ v < g n, ∃ s ∈ S, s ≤ n ∧ g (n - s) = v)

def Outcome (g : Nat → Nat) (n : Nat) : Prop := g n = 0

def Tail {α : Sort u} (f : Nat → α) (b p : Nat) : Prop :=
  ∀ n, b ≤ n → f (n + p) = f n

def Period {α : Sort u} (f : Nat → α) (p : Nat) : Prop :=
  0 < p ∧ ∃ b, Tail f b p

def Least {α : Sort u} (f : Nat → α) (p : Nat) : Prop :=
  Period f p ∧ ∀ d, Period f d → p ≤ d

def Onset {α : Sort u} (f : Nat → α) (b p : Nat) : Prop :=
  Tail f b p ∧ ∀ a d, 0 < d → Tail f a d → b ≤ a

theorem unique_sg {S : List Nat} {g h : Nat → Nat} (pos : Positive S)
    (a : IsSG S g) (b : IsSG S h) : g = h := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.lt_trichotomy (g n) (h n) with lt | eq | gt
    · obtain ⟨s, hs, le, e⟩ := (b n).2 _ lt
      exact ((a n).1 s hs le ((ih (n - s) (by have := pos s hs; omega)).trans e)).elim
    · exact eq
    · obtain ⟨s, hs, le, e⟩ := (a n).2 _ gt
      exact ((b n).1 s hs le ((ih (n - s) (by have := pos s hs; omega)).symm.trans e)).elim

theorem at_tail {α : Sort u} {f : Nat → α} {b p d : Nat}
    (hp : 0 < p) (ht : Tail f b p) (hd : Period f d) : Tail f b d := by
  obtain ⟨_, a, h⟩ := hd
  intro n hn
  suffices ∀ t, a ≤ n+t → f (n+d) = f n from this a (by omega)
  -- A period on a later tail propagates backwards by the known shift p.
  intro t
  induction t generalizing n with
  | zero =>
      intro h0
      exact h _ (by omega)
  | succ t ih =>
      intro ht'
      rw [← ht (n+d) (by omega), ← ht n (by omega), Nat.add_right_comm n d p]
      exact ih (n+p) (by omega) (by omega)

theorem onset_of_boundary {α : Sort u} {f : Nat → α} {b p : Nat}
    (t : Tail f b p) (e : f (b-1+p) ≠ f (b-1)) : Onset f b p := by
  refine ⟨t, ?_⟩
  intro a d hd ht
  apply Classical.byContradiction
  intro h
  apply e
  rw [← ht (b-1+p) (by omega), ← ht (b-1) (by omega),
    Nat.add_right_comm (b-1) p d, t (b-1+d) (by omega)]

end Subtraction
