import Subtraction.Basic

/-! Terminal positions in sink play are represented by zero. -/
namespace Subtraction.Sink

def IsSinkSG (S : List Nat) (g : Nat → Nat) : Prop :=
  g 0 = 0 ∧ ∀ n, 0 < n →
    (∀ s ∈ S, g (n - s) ≠ g n) ∧
    (∀ v < g n, ∃ s ∈ S, g (n - s) = v)

theorem unique_sink_sg {S : List Nat} {g h : Nat → Nat} (pos : Positive S)
    (a : IsSinkSG S g) (b : IsSinkSG S h) : g = h := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : 0 < n
    · rcases Nat.lt_trichotomy (g n) (h n) with lt | eq | gt
      · obtain ⟨s, hs, e⟩ := (b.2 n hn).2 _ lt
        exact ((a.2 n hn).1 s hs ((ih (n - s) (by have := pos s hs; omega)).trans e)).elim
      · exact eq
      · obtain ⟨s, hs, e⟩ := (a.2 n hn).2 _ gt
        exact ((b.2 n hn).1 s hs ((ih (n - s) (by have := pos s hs; omega)).symm.trans e)).elim
    · have : n = 0 := by omega
      rw [this, a.1, b.1]

end Subtraction.Sink
