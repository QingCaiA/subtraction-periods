import Subtraction.Basic

/-! Certify the mex rule on a window, then transport the checks
to arbitrary lengths by inserting a four-letter block. -/
namespace Subtraction.Wall

def base : List Nat := [2,5,7,9,11,13,19,21]
def moves (p : Nat) : List Nat := (p-2) :: base

def losses (n : Nat) : Prop :=
  n = 0 ∨ n = 1 ∨ n = 4 ∨ n = 16 ∨ (21 ≤ n ∧ n % 4 = 0)

private def prefixWord : List Nat :=
  [0,0,1,1, 0,2,1,3, 2,2,3,3, 4,4,5,5, 0,6,1,7, 6,6,7,2, 0,3,1,4, 0,5]

def tile (r : Nat) : Nat :=
  if r < 24 then
    [0,3,1,4, 0,2,1,3, 0,2,1,3, 0,2,1,3, 0,2,1,3, 0,4,1,2][r]?.getD 0
  else [0,3,1,2][r%4]?.getD 0

def word (p n : Nat) : Nat :=
  if n < 30 then prefixWord[n]?.getD 0 else tile (n % p)

def Local (S : List Nat) (g : Nat → Nat) (n : Nat) : Prop :=
  (∀ s ∈ S, s ≤ n → g (n-s) ≠ g n) ∧
    (∀ v < g n, ∃ s ∈ S, s ≤ n ∧ g (n-s) = v)

def atMove (g : Nat → Nat) (n s : Nat) : Option Nat :=
  if s ≤ n then some (g (n-s)) else none

def check (S : List Nat) (g : Nat → Nat) (n : Nat) : Bool :=
  let entries := S.filterMap (atMove g n)
  !entries.contains (g n) && (List.range (g n)).all entries.contains

theorem check_sound {S : List Nat} {g : Nat → Nat} {n : Nat}
    (hc : check S g n) : Local S g n := by
  have h : g n ∉ S.filterMap (atMove g n) ∧
      ∀ v < g n, v ∈ S.filterMap (atMove g n) := by
    simpa [check, List.all_eq_true, ← Bool.not_eq_true] using hc
  constructor
  · intro s hs le e
    apply h.1
    exact List.mem_filterMap.mpr ⟨s, hs, by simp [atMove, le, e]⟩
  · intro v hv
    obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp (h.2 v hv)
    unfold atMove at he
    split at he
    · exact ⟨s, hs, by assumption, Option.some.inj he⟩
    · contradiction

theorem of_window {S : List Nat} {g : Nat → Nat} {b p M : Nat}
    (hp : 0 < p) (ht : Tail g b p) (hm : ∀ s ∈ S, s ≤ M)
    (hc : ∀ n, n < b + M + p → check S g n) : IsSG S g := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < b + M + p
    · exact check_sound (hc n h)
    have shift (x : Nat) (hx : b + p ≤ x) : g (x-p) = g x := by
      simpa [Nat.sub_add_cancel (show p ≤ x by omega)] using (ht (x-p) (by omega)).symm
    have H := ih (n-p) (by omega)
    constructor
    · intro s hs _ e
      have := hm s hs
      apply H.1 s hs (by omega)
      rw [show n-p-s=n-s-p by omega, shift (n-s) (by omega), shift n (by omega), e]
    · intro v hv
      obtain ⟨s, hs, _, e⟩ := H.2 v (by rwa [shift n (by omega)])
      have := hm s hs
      rw [show n-p-s=n-s-p by omega, shift (n-s) (by omega)] at e
      exact ⟨s, hs, by omega, e⟩

theorem word_tail (p : Nat) : Tail (word p) 30 p := by
  intro n hn
  simp [word, show ¬ n + p < 30 by omega, show ¬ n < 30 by omega]

private theorem left (p x : Nat) (h : x < p) : word (p+4) x = word p x := by
  simp [word, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show x < p+4 by omega)]

private theorem middle (p x : Nat) (h : 30 ≤ x) (hi : x < p+p) :
    word (p+4) (x+4) = word p x := by
  simp only [word, ite_eq_right (show ¬ x+4 < 30 by omega), ite_eq_right (show ¬ x < 30 by omega)]
  by_cases hx : x < p
  · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show x+4 < p+4 by omega)]
    simp [tile, show ¬ x < 24 by omega, show ¬ x+4 < 24 by omega]
  · rw [Nat.mod_eq_sub_mod (show p+4 ≤ x+4 by omega),
        Nat.mod_eq_sub_mod (show p ≤ x by omega), show x+4-(p+4) = x-p by omega,
        Nat.mod_eq_of_lt (show x-p < p+4 by omega), Nat.mod_eq_of_lt (show x-p < p by omega)]

private theorem right (p x : Nat) (hp : 60 ≤ p) (h : p+30 ≤ x) (hi : x < 2*p+28) :
    word (p+4) (x+8) = word p x := by
  calc
    _ = word (p+4) (x-p+4) := by
        rw [show x+8 = x-p+4+(p+4) by omega, word_tail _ _ (by omega)]
    _ = word p (x-p) := middle _ _ (by omega) (by omega)
    _ = word p x := by simpa [Nat.sub_add_cancel (show p ≤ x by omega)] using
                          (word_tail p (x-p) (by omega)).symm

private theorem transfer (p n : Nat) (hp : 60 ≤ p) (hn : n < 2*(p+4)+28) :
    ∃ m < 2*p+28, check (moves (p+4)) (word (p+4)) n = check (moves p) (word p) m := by
  suffices h : ∃ m < 2*p+28, word (p+4) n = word p m ∧
      atMove (word (p+4)) n (p+4-2) = atMove (word p) m (p-2) ∧
      ∀ s ≤ 21, atMove (word (p+4)) n s = atMove (word p) m s by
    obtain ⟨m, hm, now, long, short⟩ := h
    have same : base.filterMap (atMove (word (p+4)) n) = base.filterMap (atMove (word p) m) := by
      simp only [base, List.filterMap_cons, List.filterMap_nil, short 2 (by decide),
        short 5 (by decide), short 7 (by decide), short 9 (by decide), short 11 (by decide),
        short 13 (by decide), short 19 (by decide), short 21 (by decide)]
    exact ⟨m, hm, by simp only [check, moves, List.filterMap_cons, same, now, long]⟩
  by_cases hn₀ : n < 55
  · refine ⟨n, by omega, left _ _ (by omega), ?_, ?_⟩
    · simp only [atMove, ite_eq_right (show ¬ p+4-2 ≤ n by omega), ite_eq_right (show ¬ p-2 ≤ n by omega)]
    · intro s _
      simp only [atMove, left p (n-s) (by omega)]
  by_cases hn₁ : n < p+59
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
private theorem start : ∀ k : Fin 16, 8 ≤ k.val →
    ∀ n : Fin (2*(4*k.val)+28), check (moves (4*k.val)) (word (4*k.val)) n.val := by
  decide +kernel

private theorem all_checks (k : Nat) (hk : 8 ≤ k) :
    ∀ n < 2*(4*k)+28, check (moves (4*k)) (word (4*k)) n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro n hn
    by_cases h : k < 16
    · exact start ⟨k,h⟩ hk ⟨n,hn⟩
    have he : 4*k = 4*(k-1)+4 := by omega
    rw [he] at hn ⊢
    obtain ⟨m, hm, e⟩ := transfer (4*(k-1)) n (by omega) hn
    rw [e]
    exact ih (k-1) (by omega) (by omega) m hm

theorem family_sg (k : Nat) (hk : 8 ≤ k) : IsSG (moves (4*k)) (word (4*k)) := by
  apply of_window (M := 4*k-2) (by omega) (word_tail _)
  · intro s hs
    simp [moves, base] at hs
    omega
  · intro n hn
    exact all_checks _ hk _ (by omega)

end Subtraction.Wall
