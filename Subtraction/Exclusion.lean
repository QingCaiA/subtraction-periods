import Subtraction.Rigidity

/-!
When the least move is 2 modulo 4, a four-periodic outcome tail
rules out a least Grundy period of eight.  No restriction is put
on the initial segment, the phase, or the number of legal moves.
-/

namespace Subtraction.Exclusion
open Rigidity

variable {S : List Nat} {g : Nat → Nat} {d a b M : Nat}

private theorem same_low_layers (hp : Positive S) (hg : IsSG S g)
    (hd : Minimum S d) (ho : Tail (Outcome g) b 4)
    {x y : Nat} (hx : b+d ≤ x) (hy : b+d ≤ y)
    (hc : x % 4 = y % 4) :
    (g x = 0 ↔ g y = 0) ∧ (g x = 1 ↔ g y = 1) := by
  exact ⟨Iff.of_eq (residue_eq ho (by omega) (by omega) hc),
    Iff.of_eq (residue_eq (ones_tail hp hg hd ho) hx hy hc)⟩

private theorem residual_move (hp : Positive S) (hg : IsSG S g)
    (hd : Minimum S d) (hd4 : d % 4 = 2)
    (ho : Tail (Outcome g) b 4) {x s : Nat} (hs : s ∈ S)
    (hx : b+d ≤ x-s) (h₁ : 2 ≤ g x) (h₂ : 2 ≤ g (x-s)) :
    s % 4 = 2 := by
  obtain ⟨m, hm⟩ := bound_exists S
  obtain ⟨z, hz, _, hzero⟩ := zero_in_window hg hm b
  have diff (n : Nat) (hn : b+d ≤ n) (h : 2 ≤ g n) : n % 2 ≠ z % 2 := by
    have holes := (hole_iff hp hg hd (by omega)).mpr h
    have hne : n % 4 ≠ z % 4 :=
      fun e => holes.1 ((residue_eq ho (by omega) hz e).mpr hzero)
    have hne' : (n-d) % 4 ≠ z % 4 :=
      fun e => holes.2 ((residue_eq ho (by omega) hz e).mpr hzero)
    omega
  have hnx := diff x (by omega) h₁
  have hns := diff (x-s) hx h₂
  have hno := no_move_multiple hg ho hs
  have hdpos := hp d hd.1
  omega

/-- A strict difference between two opposite lifts of a residue modulo
four forces an option witnessing the smaller value. Translating both
positions by this option exposes a second strict difference, impossible
because two steps of size 2 modulo 4 return to the same residue. -/
private theorem not_larger (hp : Positive S) (hg : IsSG S g)
    (hd : Minimum S d) (hd4 : d % 4 = 2)
    (ho : Tail (Outcome g) b 4) (h8 : Tail g a 8)
    (hM : ∀ s ∈ S, s ≤ M)
    {x y : Nat} (hx : a+b+d+2*M ≤ x) (hy : a+b+d+2*M ≤ y)
    (hc : x % 4 = y % 4) : ¬ g y < g x := by
  intro hlt
  have hne : x % 8 ≠ y % 8 := by
    intro he
    have := residue_eq h8 (x := x) (y := y) (by omega) (by omega) he
    omega
  have hl := same_low_layers hp hg hd ho (by omega) (by omega) hc
  have hgy : 2 ≤ g y := by omega
  obtain ⟨s, hs, _, hsg⟩ := (hg x).2 (g y) hlt
  have hsm := hM s hs
  have hs4 := residual_move hp hg hd hd4 ho (x := x) hs
    (by omega) (by omega) (by omega)
  have hl' := same_low_layers hp hg hd ho (x := x-s) (y := y-s)
    (by omega) (by omega) (by omega)
  have hgs : 2 ≤ g (y-s) := by omega
  have hny := (hg y).1 s hs (by omega)
  rcases Nat.lt_or_gt_of_ne hny with lt | gt
  · obtain ⟨t, ht, _, htg⟩ := (hg (x-s)).2 (g (y-s)) (by omega)
    have htm := hM t ht
    have ht4 := residual_move hp hg hd hd4 ho (x := x-s) ht
      (by omega) (by omega) (by omega)
    by_cases he : (x-s-t) % 8 = x % 8
    · have := residue_eq h8 (by omega) (by omega) he
      omega
    · have he' : (x-s-t) % 8 = y % 8 := by omega
      have := residue_eq h8 (by omega) (by omega) he'
      omega
  · obtain ⟨t, ht, _, htg⟩ := (hg (y-s)).2 (g y) gt
    have htm := hM t ht
    have ht4 := residual_move hp hg hd hd4 ho (x := y-s) ht
      (by omega) (by omega) (by omega)
    by_cases he : (y-s-t) % 8 = x % 8
    · have := residue_eq h8 (by omega) (by omega) he
      omega
    · have he' : (y-t) % 8 = (x-s) % 8 := by omega
      exact (hg y).1 t ht (by omega)
        ((residue_eq h8 (by omega) (by omega) he').trans hsg)

theorem four_of_eight (hp : Positive S) (hg : IsSG S g)
    (hd : Minimum S d) (hd4 : d % 4 = 2)
    (ho : Period (Outcome g) 4) (h8 : Period g 8) : Period g 4 := by
  obtain ⟨_, b, hb⟩ := ho
  obtain ⟨_, a, ha⟩ := h8
  obtain ⟨M, hM⟩ := bound_exists S
  refine ⟨by decide, a+b+d+2*M, ?_⟩
  intro n hn
  have he : (n+4) % 4 = n % 4 := by omega
  have h₁ := not_larger hp hg hd hd4 hb ha hM (by omega) hn he
  have h₂ := not_larger hp hg hd hd4 hb ha hM hn (by omega) he.symm
  omega

end Subtraction.Exclusion
