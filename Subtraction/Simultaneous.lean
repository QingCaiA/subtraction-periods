import Subtraction.Sink
import Subtraction.Wall

/-!
# A simultaneous family for both terminal rules

Keep the eight short moves of the sink family unchanged. The exact wall word
below then has a *fixed* initial segment, independent of the added move. Its
zero set is fixed on all heaps. Both conventions have the same two least
periods, even though their onsets differ.
-/
namespace Subtraction.Simultaneous
open Wall (check atMove of_window)
open Sink (moves base)

private def initial : List Nat := [0,0,1,1,2,0,0,1,1,2,2,3,3,0,2,1,3,3,4,4,5,5,2,4,3,5,5,6,6,0,7,1,2,0,6,1,2,0,7]

private def block (r : Nat) : Nat :=
  if r < 32 then [2,0,3,1,2,0,3,1,4,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,4,1][r]?.getD 0
  else [2,0,3,1][r%4]?.getD 0

def wall (p n : Nat) : Nat :=
  if n < 39 then initial[n]?.getD 0 else block (n % p)

def losses (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 5 ∨ n = 6 ∨ n = 13 ∨ (26 ≤ n ∧ n % 4 = 1)

theorem wall_tail (p : Nat) : Tail (wall p) 39 p := by
  intro n hn
  simp [wall, show ¬ n + p < 39 by omega, show ¬ n < 39 by omega]

private theorem left (p x : Nat) (h : x < p) : wall (p+4) x = wall p x := by
  simp [wall, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show x < p+4 by omega)]

private theorem middle (p x : Nat) (h : 39 ≤ x) (hi : x < p+p) :
    wall (p+4) (x+4) = wall p x := by
  simp only [wall, ite_eq_right (show ¬ x+4 < 39 by omega), ite_eq_right (show ¬ x < 39 by omega)]
  by_cases hx : x < p
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show x+4 < p+4 by omega)]
    simp [block, show ¬ x < 32 by omega, show ¬ x+4 < 32 by omega]
  · rw [Nat.mod_eq_sub_mod (show p+4 ≤ x+4 by omega),
        Nat.mod_eq_sub_mod (show p ≤ x by omega), show x+4-(p+4) = x-p by omega,
        Nat.mod_eq_of_lt (show x-p < p+4 by omega), Nat.mod_eq_of_lt (show x-p < p by omega)]

private theorem right (p x : Nat) (hp : 72 ≤ p) (h : p+39 ≤ x) (hi : x < 2*p+37) :
    wall (p+4) (x+8) = wall p x := by
  calc
    _ = wall (p+4) (x-p+4) := by
        rw [show x+8 = x-p+4+(p+4) by omega, wall_tail _ _ (by omega)]
    _ = wall p (x-p) := middle _ _ (by omega) (by omega)
    _ = wall p x := by simpa [Nat.sub_add_cancel (show p ≤ x by omega)] using
                          (wall_tail p (x-p) (by omega)).symm

private theorem transfer (p n : Nat) (hp : 72 ≤ p) (hn : n < 2*(p+4)+37) :
    ∃ m < 2*p+37, check (moves (p+4)) (wall (p+4)) n = check (moves p) (wall p) m := by
  suffices h : ∃ m < 2*p+37, wall (p+4) n = wall p m ∧
      atMove (wall (p+4)) n (p+4-2) = atMove (wall p) m (p-2) ∧
      ∀ s ≤ 21, atMove (wall (p+4)) n s = atMove (wall p) m s by
    obtain ⟨m, hm, now, long, short⟩ := h
    have same : base.filterMap (atMove (wall (p+4)) n) = base.filterMap (atMove (wall p) m) := by
      simp only [base, List.filterMap_cons, List.filterMap_nil, short 2 (by decide),
        short 3 (by decide), short 9 (by decide), short 11 (by decide), short 15 (by decide),
        short 17 (by decide), short 19 (by decide), short 21 (by decide)]
    exact ⟨m, hm, by simp only [check, moves, List.filterMap_cons, same, now, long]⟩
  by_cases hn₀ : n < 64
  · refine ⟨n, by omega, left _ _ (by omega), ?_, ?_⟩
    · simp only [atMove, ite_eq_right (show ¬ p+4-2 ≤ n by omega), ite_eq_right (show ¬ p-2 ≤ n by omega)]
    · intro s _
      simp only [atMove, left p (n-s) (by omega)]
  by_cases hn₁ : n < p+68
  · refine ⟨n-4, by omega, ?_, ?_, ?_⟩
    · simpa [Nat.sub_add_cancel (show 4 ≤ n by omega)] using
        middle p (n-4) (by omega) (by omega)
    · simp only [atMove, show p+4-2 ≤ n ↔ p-2 ≤ n-4 by omega,
        show n-(p+4-2) = n-4-(p-2) by omega, left p (n-4-(p-2)) (by omega)]
    · intro s hs
      simp only [atMove, ite_eq_left (show s ≤ n by omega), ite_eq_left (show s ≤ n-4 by omega),
        show n-s = n-4-s+4 by omega, middle p (n-4-s) (by omega) (by omega)]
  · refine ⟨n-8, by omega, ?_, ?_, ?_⟩
    · simpa [Nat.sub_add_cancel (show 8 ≤ n by omega)] using
        right p (n-8) hp (by omega) (by omega)
    · simp only [atMove, ite_eq_left (show p+4-2 ≤ n by omega), ite_eq_left (show p-2 ≤ n-8 by omega),
        show n-(p+4-2) = n-8-(p-2)+4 by omega, middle p (n-8-(p-2)) (by omega) (by omega)]
    · intro s hs
      simp only [atMove, ite_eq_left (show s ≤ n by omega), ite_eq_left (show s ≤ n-8 by omega),
        show n-s = n-8-s+8 by omega, right p (n-8-s) hp (by omega) (by omega)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem start : ∀ k : Fin 19, 11 ≤ k.val →
    ∀ n : Fin (2*(4*k.val)+37), check (moves (4*k.val)) (wall (4*k.val)) n.val := by
  decide +kernel

private theorem all_checks (k : Nat) (hk : 11 ≤ k) :
    ∀ n < 2*(4*k)+37, check (moves (4*k)) (wall (4*k)) n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hn
    by_cases h : k < 19
    · exact start ⟨k,h⟩ hk ⟨n,hn⟩
    have he : 4*k = 4*(k-1)+4 := by omega
    rw [he] at hn ⊢
    obtain ⟨m, hm, e⟩ := transfer (4*(k-1)) n (by omega) hn
    rw [e]
    exact ih (k-1) (by omega) (by omega) m hm

theorem family_sg (k : Nat) (hk : 11 ≤ k) : IsSG (moves (4*k)) (wall (4*k)) := by
  apply of_window (M := 4*k-2) (by omega) (wall_tail _)
  · intro s hs
    simp [moves, base] at hs
    omega
  · intro n hn
    exact all_checks _ hk _ (by omega)


private theorem block_zero (r : Nat) : block r = 0 ↔ r % 4 = 1 := by
  by_cases h : r < 32
  · have e : ∀ j : Fin 32, block j.val = 0 ↔ j.val % 4 = 1 := by decide +kernel
    exact e ⟨r,h⟩
  have e : ∀ j : Fin 4, [2,0,3,1][j.val]?.getD 0 = 0 ↔ j.val = 1 := by decide
  simpa [block, h] using e ⟨r % 4,by omega⟩

private theorem mark (r : Nat) (h : r%4 = 0) (he : block r = 4) : r = 8 := by
  by_cases hr : r < 32
  · have e : ∀ j : Fin 32, j.val % 4 = 0 → block j.val = 4 → j.val = 8 := by decide +kernel
    exact e ⟨r,hr⟩ h he
  simp [block, hr, h] at he

theorem fixed_outcomes (k : Nat) : Outcome (wall (4*k)) = losses := by
  funext n
  apply propext
  by_cases h : n < 39
  · have e : ∀ j : Fin 39, initial[j.val]?.getD 0 = 0 ↔
        j.val = 0 ∨ j.val = 1 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 13 ∨
        (26 ≤ j.val ∧ j.val % 4 = 1) := by decide +kernel
    simpa [Outcome, wall, h, losses] using e ⟨n,h⟩
  unfold Outcome wall losses
  rw [ite_eq_right h, block_zero, Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 4 k)]
  omega

private theorem losses_tail : Tail losses 26 4 := by
  intro n hn
  apply propext
  unfold losses
  omega

private theorem loss_multiple (d : Nat) (hd : Period losses d) : d % 4 = 0 := by
  have e := at_tail (by decide : 0 < 4) losses_tail hd 29 (by decide)
  have h : losses (29+d) := by rw [e]; unfold losses; omega
  unfold losses at h
  omega

theorem wall_outcome_period (k : Nat) :
    Least (Outcome (wall (4*k))) 4 ∧ Onset (Outcome (wall (4*k))) 26 4 := by
  rw [fixed_outcomes]
  constructor
  · refine ⟨⟨by decide, _, losses_tail⟩, ?_⟩
    intro d hd
    have := loss_multiple _ hd
    have := hd.1
    omega
  · apply onset_of_boundary losses_tail
    intro h
    have x : losses (26 - 1) := by rw [← h]; unfold losses; omega
    unfold losses at x
    omega

theorem wall_period (k : Nat) (hk : 11 ≤ k) :
    Least (wall (4*k)) (4*k) ∧ Onset (wall (4*k)) 39 (4*k) := by
  let p := 4*k
  have hp : 44 ≤ p := by unfold p; omega
  constructor
  · refine ⟨⟨by omega, _, wall_tail _⟩, ?_⟩
    intro d hd
    by_cases hge : p ≤ d
    · exact hge
    have h4 : d % 4 = 0 := by
      apply loss_multiple
      rw [← fixed_outcomes k]
      obtain ⟨h1, a, t⟩ := hd
      exact ⟨h1, a, fun n hn => by unfold Outcome; rw [t n hn]⟩
    have e := at_tail (by omega : 0 < p) (wall_tail p) hd (8+p) (by omega)
    simp only [wall, ite_eq_right (show ¬8+d+p < 39 by omega),
      ite_eq_right (show ¬8+p < 39 by omega), Nat.add_right_comm 8 p d,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show 8 < p by omega)] at e
    have x : (8+d)%p % 4 = 0 := by
      rw [Nat.mod_mod_of_dvd _ (show 4 ∣ p from Nat.dvd_mul_right 4 k)]
      omega
    have hz := mark _ x (e.trans (show block 8 = 4 by decide))
    have hpos := hd.1
    by_cases h' : 8+d < p
    · rw [Nat.mod_eq_of_lt h'] at hz
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hz
    omega
  · apply onset_of_boundary (wall_tail p)
    simp only [wall, ite_eq_right (show ¬39-1+p < 39 by omega),
      ite_eq_left (show 39-1 < 39 by decide), Nat.add_mod_right,
      Nat.mod_eq_of_lt (show 39-1 < p by omega)]
    decide

/-- Changing only the added move gives both conventions their specified
periods. The entire wall outcome function, including transient heaps, is
unchanged. -/
theorem simultaneous (k : Nat) (hk : 11 ≤ k) :
    let p := 4*k
    Positive (moves p) ∧ (moves p).Nodup ∧ (moves p).length = 9 ∧
    IsSG (moves p) (wall p) ∧ Outcome (wall p) = losses ∧
    Least (Outcome (wall p)) 4 ∧ Onset (Outcome (wall p)) 26 4 ∧
    Least (wall p) p ∧ Onset (wall p) 39 p ∧
    Sink.IsSinkSG (moves p) (Sink.word p) ∧
    Least (Outcome (Sink.word p)) 4 ∧ Onset (Outcome (Sink.word p)) (p+25) 4 ∧
    Least (Sink.word p) p ∧ Onset (Sink.word p) (2*p+36) p := by
  obtain ⟨pos, len, sg, o, g⟩ := Sink.family k hk
  refine ⟨pos, ?_, len, family_sg k hk, fixed_outcomes k,
    (wall_outcome_period k).1, (wall_outcome_period k).2,
    (wall_period k hk).1, (wall_period k hk).2, sg, o,
    (Sink.family_outcome_period k hk).2, g, (Sink.family_period k hk).2⟩
  simp [moves, base, List.nodup_cons]
  omega

/-! For small multipliers, one ruleset still works under both conventions.
The finite check below certifies a prefix and one full cycle in each case.
All period and mex properties are then propagated to every heap. -/

private def periodic (head loop : List Nat) (n : Nat) :=
  if n < head.length then head[n]?.getD 0
  else loop[(n - head.length) % loop.length]?.getD 0

private structure Pair where
  rules : List Nat
  start : Nat
  w : Nat → Nat
  s : Nat → Nat

private def small : Nat → Pair
  | 1 => ⟨[1,2,3], 0,
      periodic [] [0,1,2,3],
      periodic [] [0,1,2,3]⟩
  | 2 => ⟨[7,9,10,17,25,31,41], 261,
      periodic [0,0,0,0,0,0,0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,0,3,3,3,4,4,4,1,4,4,4,5,5,5,0,0,0,3,6,6,6,1,1,1,4,3,5,0,0,0,0,3,4,6,1,1,1,1,2,2,2,2,0,0,2,3,3,3,0,1,1,3,2,4,4,1,4,6,4,3,2,5,0,0,0,3,0,3,2,1,1,1,4,1,2,5,2,0,0,3,3,3,0,3,1,1,4,2,2,1,0,4,2,5,3,3,0,1,0,3,2,0,4,1,4,1,2,3,1,5,4,2,0,3,0,3,0,0,3,1,0,1,2,1,1,4,2,1,0,3,2,3,5,3,2,1,0,3,2,4,0,6,6,1,0,3,2,1,5,2,2,1,0,3,2,4,0,3,4,1,0,3,2,1,0,3,5,1,0,3,2,1,0,2,4,1,0,3,2,1,0,3,4,1,0,3,2,1,0,2,4,1,0,3,2,1,0,2,4,1,0,3,2,1,0,2,4,1,0,3,2,1,0,2,3,1,0,3,2,1,0,2,4] [1,0,3,2,1,0,2,3],
      periodic [0,1,1,1,1,1,1,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,4,4,4,1,4,4,4,5,5,5,2,5,5,5,6,6,6,1,1,1,0,0,0,0,0,0,0,5,4,6,1,1,1,1,2,5,2,2,2,2,2,3,2,3,0,1,1,3,4,3,4,1,4,6,4,3,4,5,0,0,0,3,5,3,6,1,1,1,4,1,4,0,0,0,0,3,2,3,5,3,1,1,2,3,2,1,0,0,2,5,2,3,0,1,4,3,2,3,4,1,4,1,2,3,1,5,0,0,0,3,0,3,4,4,2,1,2,1,2,1,1,0,0,1,4,3,0,3,4,3,2,1,2,3,0,5,2,5,2,1,0,3,0,1,2,0,4,1,4,3,2,4,2,3,6,1,0,3,0,1,0,0,4,1,0,2,2,1,2,3,2,1,0,3,4,1,6,3,4,1,0,3,5,1,0,3,2,1,0,2,4,1,2,3,2,1,0,3,4,1,0,3,4,1,0,2,4,1,0,3,2,1,0,2,4,1,0,3,2,1,0,2,4,1,0,3,2,1,0,2,3,1,0,3,2,1,0,2,4] [1,0,3,2,1,0,2,3]⟩
  | 3 => ⟨[2,5,10,11,22], 41,
      periodic [0,0,1,1,0,2,1,0,0,1,1,2,2,3,3] [4,0,3,1,2,0,3,1,4,0,2,1],
      periodic [0,1,1,2,2,1,3,2,1,1,2,2,3,3,4,4,5,1,4,2,3,1,4,0,0,1,3,0,2,1,0,0,3,1,2,2,5,1,3,0,5] [1,2,0,3,1,4,0,2,1,3,0,4]⟩
  | 4 => ⟨[2,7,9,13,14], 53,
      periodic [0,0,1,1,0,0,1,1,2,2,3,3,2,2,3,3,0,4,1,5,0,0,1,1,0,4,1,5,2,2,3] [3,0,2,1,3,0,4,1,2,0,3,1,4,0,2,1],
      periodic [0,1,1,2,2,1,1,2,2,3,3,4,4,3,3,0,0,1,5,0,0,1,1,2,2,1,5,2,2,3,3,0,4,1,3,0,0,1,4,0,3,1,4,2,2,1,3,0,2,1,3,0,5] [1,2,0,3,1,4,0,2,1,3,0,2,1,3,0,4]⟩
  | 5 => ⟨[2,3,5,7,9,10,13,15,18], 43,
      periodic [0,0,1,1,2,2,3,3,4,4,5,5,0,6,1,7,2,6,3,7,0,6,1,7] [0,4,1,2,0,3,1,4,0,2,1,3,0,4,1,2,0,3,1,5],
      periodic [0,1,1,2,2,3,3,4,4,5,5,6,6,1,7,2,8,3,7,0,0,1,7,2,4,1,5,2,3,1,4,0,5,1,3,2,4,1,5,0,3,1,6] [0,4,1,2,0,3,1,4,0,2,1,3,0,4,1,2,0,3,1,5]⟩
  | 6 => ⟨[2,5,6,7,9,15,18,22], 41,
      periodic [0,0,1,1,0,2,1,3,2,2,3,3,0,4,1,5,4,4,5,2,0,3,1,6,0,7] [1,4,0,2,1,3,0,2,1,3,0,4,1,5,0,4,1,2,0,3,1,5,0,6],
      periodic [0,1,1,2,2,1,3,2,4,3,3,4,4,1,5,2,6,5,5,6,3,1,4,0,0,1,7,0,2,1,3,2,2,1,3,0,4,1,5,4,6] [1,2,0,3,1,5,0,6,1,4,0,2,1,3,0,2,1,3,0,4,1,5,0,4]⟩
  | 7 => ⟨[2,3,5,14,26], 85,
      periodic [0,0,1,1,2,2,3,0,0,1,1,2,2,3,3,4,0,0,1,1,2,2,3,0,0,1,1,2,2,3,3,4,0,5] [1,4,0,3,1,2,0,3,1,2,0,3,1,4,0,2,1,4,0,3,1,2,0,3,1,2,0,3],
      periodic [0,1,1,2,2,3,3,4,1,1,2,2,3,3,4,4,5,1,1,2,2,3,3,4,1,1,2,0,0,3,3,4,2,1,0,0,5,1,2,2,3,1,4,0,0,1,3,2,2,1,0,0,3,1,2,2,5,1,3,0,4,1,3,0,4,1,2,0,3,1,2,0,4,1,3,0,2,1,5,0,3,1,2,0,4] [1,2,0,4,1,3,0,4,1,2,0,3,1,2,0,4,1,3,0,2,1,5,0,3,1,2,0,3]⟩
  | 8 => ⟨[2,3,6,13,26], 41,
      periodic [0,0,1,1,2,0,3,1,2,0,0,1,1,2,3,3] [4,0,2,1,4,0,2,1,3,0,5,1,4,0,5,1,2,0,3,1,2,0,3,1,2,0,3,1,4,0,3,1],
      periodic [0,1,1,2,2,3,1,4,2,3,1,1,2,2,3,4,4,5,1,3,2,5,1,3,2,4,1,0,0,5,1,2,0,3,1,2,0,0,1,4,2] [3,1,4,0,2,1,4,0,2,1,3,0,5,1,3,0,4,1,2,0,4,1,2,0,3,1,2,0,3,1,4,0]⟩
  | 9 => ⟨[2,9,11,14,18,19,22], 61,
      periodic [0,0,1,1,0,0,1,1,0,2,1,3,2,2,3,3,2,2,3,3,4,0,5,1,4,0,5,1,0,0,1,1,4,0,5,1,4,2,5,3] [2,0,3,1,2,0,3,1,4,0,2,1,3,0,5,1,4,0,5,1,2,0,3,1,4,0,5,1,4,0,2,1,3,0,5,1],
      periodic [0,1,1,2,2,1,1,2,2,1,3,2,4,3,3,4,4,3,3,4,4,5,1,0,0,5,1,0,0,1,1,0,2,5,1,2,2,5,3,2,2,3,1,4,0,3,1,4,0,5,1,0,0,3,1,4,0,5,1,4,2] [3,1,2,0,3,1,2,0,3,1,4,0,2,1,4,0,3,1,4,0,3,1,2,0,3,1,4,0,3,1,4,0,2,1,4,0]⟩
  | 10 => ⟨[2,3,5,6,17,31,34], 107,
      periodic [0,0,1,1,2,2,3,3,0,0,1,1,2,2,3,3,0,4,1,5,0,4,1,2,0,3,1,2,0,3,1,2,4,3,5,5,0,6,1,4,4,2,2,3,0,5,1,3,0,2,1,3,0,2,1,3,0,5,1,4,0,5,1,2,0,3,1,2,0,3,1,2,0,3,1,4,0,5,1,2,0,5] [1,3,0,4,1,3,0,2,1,3,0,2,1,3,0,4,1,5,0,4,1,2,0,3,1,2,0,3,1,2,0,3,1,2,0,4,1,2,0,4],
      periodic [0,1,1,2,2,3,3,4,4,1,1,2,2,3,3,4,4,1,5,2,6,1,5,2,3,1,4,2,3,1,4,2,3,5,4,0,0,1,6,2,5,5,3,0,0,1,3,2,4,1,3,0,4,1,3,0,4,1,6,0,2,1,5,0,3,1,4,2,2,1,4,0,3,1,4,2,2,1,4,0,5,1,3,0,5,1,2,0,4,1,2,0,3,1,5,0,3,1,4,0,2,1,4,0,2,1,4] [0,2,1,3,0,2,1,3,0,2,1,3,0,4,1,3,0,4,1,2,0,4,1,2,0,3,1,5,0,3,1,4,0,2,1,4,0,2,1,3]⟩
  | _ => ⟨[], 0, id, id⟩

private theorem periodic_tail (head loop : List Nat) (b p : Nat)
    (hb : head.length ≤ b) (hp : loop.length = p) :
    Tail (periodic head loop) b p := by
  intro n hn
  simp [periodic, show ¬ n+p < head.length by omega, show ¬ n < head.length by omega,
    show n+p-head.length = n-head.length+p by omega, hp]

private def goodPeriod (g : Nat → Nat) (b p : Nat) : Prop :=
    (∀ r : Fin p, (g (b+r.val+4) = 0 ↔ g (b+r.val) = 0)) ∧
    (∀ d : Fin 4, 0 < d.val →
       ∃ r : Fin p, ¬ (g (b+r.val+d.val) = 0 ↔ g (b+r.val) = 0)) ∧
    (∀ d : Fin p, 0 < d.val → ∃ r : Fin p, g (b+r.val+d.val) ≠ g (b+r.val))

private instance (g : Nat → Nat) (b p : Nat) : Decidable (goodPeriod g b p) := by
  unfold goodPeriod
  infer_instance

private def verified (k : Nat) (c : Pair) : Prop :=
  let p := 4*k
  let b := c.start
  c.rules.Nodup ∧ (2 ≤ c.rules.length ∧ c.rules.length ≤ 9) ∧
    (∀ s ∈ c.rules, 0 < s ∧ s ≤ 41) ∧
    c.s 0 = 0 ∧
    (∀ n : Fin (b+41+p), check c.rules c.w n.val ∧
      (0 < n.val → Sink.mexCheck (c.s n.val) (c.rules.map (fun s => c.s (n.val-s))))) ∧
    goodPeriod c.w b p ∧ goodPeriod c.s b p

private instance (k : Nat) (c : Pair) : Decidable (verified k c) := by
  unfold verified
  dsimp only
  infer_instance

set_option maxRecDepth 5000 in
set_option maxHeartbeats 9000000 in
private theorem finite_checks : ∀ k : Fin 11, 0 < k.val → verified k.val (small k.val) := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem tails (k : Nat) (hk : 0 < k) (h : k < 11) :
    Tail (small k).w (small k).start (4*k) ∧ Tail (small k).s (small k).start (4*k) := by
  have e : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [small] <;> constructor <;> apply periodic_tail <;> decide +kernel

private theorem valid_period {g : Nat → Nat} {b p : Nat} (hp : 0 < p)
    (t : Tail g b p) (v : goodPeriod g b p) : Least (Outcome g) 4 ∧ Least g p := by
  obtain ⟨loc, diff, gd⟩ := v
  have o : Tail (Outcome g) b 4 := by
    intro n hn
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < b+p
      · have e := loc ⟨n-b,by omega⟩
        have eq : b+(n-b) = n := by omega
        simp only [eq] at e
        exact propext e
      have e := ih (n-p) (by omega) (by omega)
      unfold Outcome at *
      rw [← t (n-p+4) (by omega), ← t (n-p) (by omega),
        show n-p+4+p=n+4 by omega, show n-p+p=n by omega] at e
      exact e
  refine ⟨⟨⟨by decide, b, o⟩, ?_⟩, ⟨⟨hp, b, t⟩, ?_⟩⟩
  · intro d hd
    by_cases h : 4 ≤ d
    · exact h
    obtain ⟨r, hr⟩ := diff ⟨d,by omega⟩ hd.1
    exact (hr (Iff.of_eq (at_tail (by decide : 0 < 4) o hd (b+r.val) (by omega)))).elim
  · intro d hd
    by_cases h : p ≤ d
    · exact h
    obtain ⟨r, hr⟩ := gd ⟨d,by omega⟩ hd.1
    exact (hr (at_tail hp t hd (b+r.val) (by omega))).elim

private theorem sink_window {g : Nat → Nat} {S : List Nat} {b p : Nat}
    (hp : 0 < p) (ht : Tail g b p) (hm : ∀ s ∈ S, s ≤ 41)
    (z : g 0 = 0)
    (hc : ∀ n, n < b+41+p → 0 < n → Sink.mexCheck (g n) (S.map (fun s => g (n-s)))) :
    Sink.IsSinkSG S g := by
  refine ⟨z, ?_⟩
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < b + 41 + p
    · have hmex := Sink.mexCheck_sound (hc n h hn)
      exact ⟨fun s hs e => hmex.1 (List.mem_map.mpr ⟨s,hs,e⟩),
        fun v hv => List.mem_map.mp (hmex.2 v hv)⟩
    have shift (x : Nat) (hx : b + p ≤ x) : g (x-p) = g x := by
      simpa [Nat.sub_add_cancel (show p ≤ x by omega)] using (ht (x-p) (by omega)).symm
    have H := ih (n-p) (by omega) (by omega)
    constructor
    · intro s hs e
      have := hm s hs
      apply H.1 s hs
      rw [show n-p-s=n-s-p by omega, shift (n-s) (by omega), shift n (by omega), e]
    · intro v hv
      obtain ⟨s, hs, e⟩ := H.2 v (by rwa [shift n (by omega)])
      have := hm s hs
      rw [show n-p-s=n-s-p by omega, shift (n-s) (by omega)] at e
      exact ⟨s, hs, e⟩

/-- Every multiplier is attained simultaneously in both conventions by
a single ruleset of at most nine distinct positive moves. -/
theorem realize (k : Nat) (hk : 0 < k) :
    ∃ S : List Nat, ∃ w s : Nat → Nat, Positive S ∧ S.Nodup ∧ (2 ≤ S.length ∧ S.length ≤ 9) ∧
      IsSG S w ∧ Sink.IsSinkSG S s ∧
      Least (Outcome w) 4 ∧ Least w (4*k) ∧
      Least (Outcome s) 4 ∧ Least s (4*k) := by
  by_cases large : 11 ≤ k
  · obtain ⟨pos, nd, len, hw, _, wo, _, wp, _, hs, so, _, sp, _⟩ := simultaneous k large
    exact ⟨_, _, _, pos, nd, ⟨by omega, Nat.le_of_eq len⟩, hw, hs, wo, wp, so, sp⟩
  · have h : verified k (small k) := finite_checks ⟨k,by omega⟩ hk
    obtain ⟨nd, bound, hs, z, mx, ow, os⟩ := h
    obtain ⟨tw, ts⟩ := tails k hk (by omega)
    have hp : 0 < 4*k := by omega
    have maxStep : ∀ s ∈ (small k).rules, s ≤ 41 := fun s hs' => (hs s hs').2
    have w := of_window hp tw maxStep (fun n hn => (mx ⟨n,hn⟩).1)
    have s := sink_window hp ts maxStep z (fun n hn => (mx ⟨n,hn⟩).2)
    obtain ⟨lo, lg⟩ := valid_period hp tw ow
    exact ⟨_, _, _, fun a e => (hs a e).1, nd, bound, w, s, lo, lg, valid_period hp ts os⟩

end Subtraction.Simultaneous
