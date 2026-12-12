import Subtraction.SinkBasic

/-!
# Subtraction to a nonpositive heap

Every positive heap allows all moves. The target of an overshoot is terminal,
represented by zero. We work in blocks of length p and give the complete
Grundy word including the initial blocks. The certificate uses the kernel to
check bounded local mex identities. An arithmetic reduction proves that these
identities suffice at all lengths and all heap sizes.
-/
namespace Subtraction.Sink

def base : List Nat := [2,3,9,11,15,17,19,21]
def moves (p : Nat) := (p - 2) :: base

private def first : List Nat :=
  [0,1,1,2, 2,3,1,1, 2,2,3,3, 4,4,1,3, 2,4,4,5,
   5,6,6,3, 5,4,6,6, 7,7,1,8, 2,3,1,7, 2,3,1,8]
private def second : List Nat :=
  [0,3,1,4, 0,0,1,3, 2,4,1,3, 0,4,1,3, 2,4,1,3,
   2,2,1,3, 5,4,1,3, 0,4,1,5, 0,3,1,4, 0,3,1,4]
private def third : List Nat :=
  [0,3,1,2, 0,4,1,2, 0,4,1,2, 0,4,1,2, 0,4,1,3,
   0,2,1,3, 0,2,1,3, 0,2,1,4, 0,2,1,4, 0,2,1,4]
private def cycle : List Nat :=
  [0,3,1,2, 0,3,1,2, 0,3,1,2, 0,3,1,2, 0,4,1,3,
   0,2,1,3, 0,2,1,3, 0,2,1,3, 0,2,1,3, 0,2,1,4]

def digit (p i r : Nat) : Nat :=
  if i = 0 ∧ r + 1 = p then 0
  else if r < 40 then
    (if i = 0 then first else if i = 1 then second else if i = 2 then third else cycle)[r]?.getD 0
  else (if i = 0 then [2,3,1,4] else [0,3,1,2])[r % 4]?.getD 0

def word (p n : Nat) := digit p (n / p) (n % p)

private def back (p i r s : Nat) : Nat :=
  if s ≤ r then digit p i (r - s)
  else if i = 0 then 0
  else digit p (i-1) (r+p-s)

private def localList (p i r : Nat) := (moves p).map (back p i r)

def mexCheck (x : Nat) (L : List Nat) : Bool :=
  !L.contains x && (List.range x).all L.contains

theorem mexCheck_sound {x : Nat} {L : List Nat} (h : mexCheck x L) :
    x ∉ L ∧ ∀ v < x, v ∈ L := by
  simpa [mexCheck, List.all_eq_true, ← Bool.not_eq_true] using h

private def check (p i r : Nat) : Bool :=
  (i == 0 && r == 0) || mexCheck (digit p i r) (localList p i r)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem bounded : ∀ k : Fin 18, 11 ≤ k.val →
    ∀ i : Fin 5, ∀ r : Fin (4*k.val), check (4*k.val) i.val r.val := by
  decide +kernel

private theorem digit_shift (p i x : Nat) (hx : 40 ≤ x) :
    digit (p + 4) i (x + 4) = digit p i x := by
  simp [digit, show ¬ x < 40 by omega, show ¬ x + 4 < 40 by omega]

private theorem digit_left (p i x : Nat) (hx : x + 1 < p) :
    digit (p + 4) i x = digit p i x := by
  simp [digit, show x ≠ p + 3 by omega, show x + 1 ≠ p by omega]

private theorem check_left (p i r : Nat) (hp : 68 ≤ p) (hr : r < 65) :
    check (p + 4) i r = check p i r := by
  have m : localList (p + 4) i r = localList p i r := by
    simp only [localList, moves, List.map_cons, List.cons.injEq]
    constructor
    · simp only [back, ite_eq_right (show ¬ p + 4 - 2 ≤ r by omega),
        ite_eq_right (show ¬ p - 2 ≤ r by omega), show r + (p+4) - (p+4-2) = r + 2 by omega,
        show r + p - (p-2) = r + 2 by omega, digit_left p (i-1) (r+2) (by omega)]
    · apply List.map_congr_left
      intro s hs
      have h : s ≤ 21 := by simp [base] at hs; omega
      unfold back
      split
      · exact digit_left _ _ _ (by omega)
      · split
        · rfl
        · rw [show r + (p+4) - s = r + p - s + 4 by omega]
          exact digit_shift _ _ _ (by omega)
  rw [check, check, m, digit_left p i r (by omega)]

private theorem check_right (p i r : Nat) (hp : 68 ≤ p) (hr : 61 ≤ r) (hrp : r < p) :
    check (p+4) i (r+4) = check p i r := by
  have m : localList (p+4) i (r+4) = localList p i r := by
    simp only [localList, moves, List.map_cons, List.cons.injEq]
    constructor
    · simp only [back, show p+4-2 ≤ r+4 ↔ p-2 ≤ r by omega]
      split
      · rw [show r + 4 - (p + 4 - 2) = r - (p-2) by omega]
        exact digit_left _ _ _ (by omega)
      · split
        · rfl
        · rw [show r+4+(p+4)-(p+4-2) = r+p-(p-2)+4 by omega]
          exact digit_shift _ _ _ (by omega)
    · apply List.map_congr_left
      intro s hs
      have h : s ≤ 21 := by simp [base] at hs; omega
      simp only [back, ite_eq_left (show s ≤ r + 4 by omega), ite_eq_left (show s ≤ r by omega),
        show r+4-s = r-s+4 by omega]
      exact digit_shift _ _ _ (by omega)
  rw [check, check, m, digit_shift p i r (by omega)]
  simp [show r ≠ 0 by omega]

private theorem check_wide (k i r : Nat) (hk : 11 ≤ k) (hi : i < 5) (hr : r < 4*k) :
    check (4*k) i r := by
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    by_cases small : k < 18
    · exact bounded ⟨k, small⟩ hk ⟨i, hi⟩ ⟨r, hr⟩
    rw [show 4*k = 4*(k-1)+4 by omega]
    by_cases left : r < 65
    · rw [check_left _ _ r (by omega) left]
      exact ih (k-1) (by omega) r (by omega) (by omega)
    · rw [show r = r-4+4 by omega, check_right _ _ _ (by omega) (by omega) (by omega)]
      exact ih (k-1) (by omega) (r-4) (by omega) (by omega)

private theorem check_all (k i r : Nat) (hk : 11 ≤ k) (hr : r < 4*k) :
    check (4*k) i r := by
  by_cases hi : i < 5
  · exact check_wide _ _ _ hk hi hr
  have hd : ∀ s, digit (4*k) i s = digit (4*k) 4 s := by
    intro s
    simp [digit, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hd' : ∀ s, digit (4*k) (i-1) s = digit (4*k) (4-1) s := by
    intro s
    simp [digit, show i-1 ≠ 0 by omega, show i-1 ≠ 1 by omega, show i-1 ≠ 2 by omega]
  have e : back (4*k) i r = back (4*k) 4 r := by
    funext s
    simp only [back, hd, hd', ite_eq_right (show i ≠ 0 by omega), ite_eq_right (show (4:Nat) ≠ 0 by decide)]
  unfold check localList
  rw [e, hd, show (i == 0) = (4 == 0) by simp [show i ≠ 0 by omega]]
  exact check_wide k 4 r hk (by decide) hr

private theorem address (p i r : Nat) (hr : r < p) :
    word p (r + p*i) = digit p i r := by
  simp [word, Nat.add_mul_div_left r i (by omega : 0 < p), Nat.div_eq_of_lt hr,
    Nat.mod_eq_of_lt hr]

private theorem initial (p : Nat) (hp : 44 ≤ p) : word p 0 = 0 := by
  simp [word, digit, show 1 ≠ p by omega, first]

private theorem back_eq (p i r s : Nat) (hp : 44 ≤ p) (hr : r < p) (hs : s ≤ p) :
    back p i r s = word p (r + p*i - s) := by
  unfold back
  split
  · rw [show r+p*i-s = r-s+p*i by omega, address _ _ _ (by omega)]
  · split
    · subst i
      rw [Nat.mul_zero, Nat.add_zero, show r-s = 0 by omega, initial p hp]
    · have e : p*i = p*(i-1) + p := by
        rw [← Nat.mul_succ, show (i - 1).succ = i by omega]
      rw [show r+p*i-s = r+p-s + p*(i-1) by omega, address _ _ _ (by omega)]

theorem family_sg (k : Nat) (hk : 11 ≤ k) : IsSinkSG (moves (4*k)) (word (4*k)) := by
  let p := 4*k
  have hp : 44 ≤ p := by unfold p; omega
  refine ⟨initial p hp, ?_⟩
  intro n hn
  let r := n % p
  let i := n / p
  have hr : r < p := Nat.mod_lt _ (by omega)
  have e : r + p*i = n := Nat.mod_add_div n p
  have h : check p i r := check_all k i r hk hr
  have h' : ¬ (i = 0 ∧ r = 0) := by
    intro ⟨hi, hr'⟩
    rw [hi, hr', Nat.mul_zero] at e
    omega
  have eq : localList p i r = (moves p).map (fun s => word p (n-s)) := by
    apply List.map_congr_left
    intro s hs
    have hem : s ≤ p := by simp [moves, base] at hs; omega
    rw [back_eq p i r s hp hr hem, e]
  have valid : mexCheck (word p n) ((moves p).map (fun s => word p (n-s))) := by
    rw [← eq]
    change mexCheck (digit p i r) _
    simpa [check, h'] using h
  have hm := mexCheck_sound valid
  constructor
  · intro s hs ee
    exact hm.1 (List.mem_map.mpr ⟨s, hs, ee⟩)
  · intro v hv
    exact List.mem_map.mp (hm.2 v hv)

private theorem far_digit (p i r : Nat) (hi : 3 ≤ i) :
    digit p i r = digit p 3 r := by
  simp [digit, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]

private theorem middle_digit (p r : Nat) (hr : 36 ≤ r) :
    digit p 2 r = digit p 3 r := by
  by_cases h : r < 40
  · have bounded' : ∀ j : Fin 40, 36 ≤ j.val →
        third[j.val]?.getD 0 = cycle[j.val]?.getD 0 := by decide +kernel
    simpa [digit, h] using bounded' ⟨r,h⟩ hr
  simp [digit, h]

private theorem word_cycle (p n : Nat) (hp : 44 ≤ p) (hn : 2*p + 36 ≤ n) :
    word p n = digit p 3 (n % p) := by
  have h2 : 2 ≤ n / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases h : 3 ≤ n / p
  · exact far_digit p _ _ h
  have hh : n / p = 2 := by omega
  have e := Nat.div_add_mod' n p
  rw [hh] at e
  unfold word
  rw [hh, middle_digit p _ (by omega)]

private theorem outcome_digit (p i r : Nat) (hi : 1 ≤ i)
    (hr : i = 1 → 25 ≤ r) : digit p i r = 0 ↔ r % 4 = 0 := by
  by_cases h : r < 40
  · have b : ∀ j : Fin 40,
        (25 ≤ j.val → (second[j.val]?.getD 0 = 0 ↔ j.val % 4 = 0)) ∧
        (third[j.val]?.getD 0 = 0 ↔ j.val % 4 = 0) ∧
        (cycle[j.val]?.getD 0 = 0 ↔ j.val % 4 = 0) := by decide +kernel
    have bb := b ⟨r,h⟩
    rcases Nat.eq_or_lt_of_le hi with eq | lt
    · subst i
      simpa [digit, h] using bb.1 (hr rfl)
    rcases Nat.eq_or_lt_of_le (show 2 ≤ i by omega) with eq | gt
    · subst i
      simpa [digit, h] using bb.2.1
    · rw [far_digit _ _ _ (by omega)]
      simpa [digit, h] using bb.2.2
  have b : ∀ j : Fin 4, [0,3,1,2][j.val]?.getD 0 = 0 ↔ j.val = 0 := by decide
  simpa [digit, h, show i ≠ 0 by omega] using b ⟨r % 4,by omega⟩

theorem family_outcome (k n : Nat) (hk : 11 ≤ k) (hn : 4*k + 25 ≤ n) :
    Outcome (word (4*k)) n ↔ n % 4 = 0 := by
  have h1 : 1 ≤ n / (4*k) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr : n / (4*k) = 1 → 25 ≤ n % (4*k) := by
    intro hi
    have e := Nat.div_add_mod' n (4*k)
    rw [hi, Nat.one_mul] at e
    omega
  exact (outcome_digit (4*k) _ _ h1 hr).trans (by rw [Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 4 k)])

private theorem marker (p r : Nat) (hr : r % 4 = 1)
    (hv : digit p 3 r = 4) : r = 17 := by
  by_cases h : r < 40
  · have b : ∀ j : Fin 40,
        j.val % 4 = 1 → cycle[j.val]?.getD 0 = 4 → j.val = 17 := by decide +kernel
    exact b ⟨r,h⟩ hr (by simpa [digit, h] using hv)
  simp [digit, h, hr] at hv

theorem family_outcome_period (k : Nat) (hk : 11 ≤ k) :
    Least (Outcome (word (4*k))) 4 ∧ Onset (Outcome (word (4*k))) (4*k+25) 4 := by
  have t : Tail (Outcome (word (4*k))) (4*k+25) 4 := by
    intro n hn
    apply propext
    rw [family_outcome k _ hk (by omega), family_outcome k n hk hn, Nat.add_mod_right]
  constructor
  · refine ⟨⟨by decide, _, t⟩, ?_⟩
    intro d hd
    have h := at_tail (by decide : 0 < 4) t hd (4*k+28) (by omega)
    have x : Outcome (word (4*k)) (4*k+28+d) := by
      rw [h]
      exact (family_outcome k _ hk (by omega)).mpr (by omega)
    have := (family_outcome k _ hk (by omega)).mp x
    have := hd.1
    omega
  · apply onset_of_boundary t
    rw [show 4*k+25-1 = 4*k+24 by omega]
    intro he
    have hx : Outcome (word (4*k)) (4*k+24) := by
      rw [← he]
      exact (family_outcome k _ hk (by omega)).mpr (by omega)
    unfold Outcome at hx
    rw [show 4*k+24 = 24+4*k*1 by omega, address _ _ _ (by omega)] at hx
    simp [digit, second] at hx

theorem family_period (k : Nat) (hk : 11 ≤ k) :
    Least (word (4*k)) (4*k) ∧ Onset (word (4*k)) (2*(4*k)+36) (4*k) := by
  let p := 4*k
  have hp : 44 ≤ p := by unfold p; omega
  have t : Tail (word p) (2*p+36) p := by
    intro n hn
    rw [word_cycle p _ hp (by omega), word_cycle p n hp hn, Nat.add_mod_right]
  constructor
  · refine ⟨⟨by omega, _, t⟩, ?_⟩
    intro d hd
    apply Classical.byContradiction
    intro h
    have hw : Period (Outcome (word p)) d := by
      obtain ⟨h1, a, t'⟩ := hd
      exact ⟨h1, a, fun n hn => by unfold Outcome; rw [t' n hn]⟩
    have h0 := at_tail (by decide : 0 < 4) (family_outcome_period k hk).2.1 hw
    have hd4 : d % 4 = 0 := by
      have e := h0 (4*k+28) (by omega)
      have hz : Outcome (word p) (4*k+28+d) := by
        rw [e]
        exact (family_outcome k _ hk (by omega)).mpr (by omega)
      have := (family_outcome k _ hk (by omega)).mp hz
      omega
    have hm := at_tail (by omega : 0 < p) t hd (17+p*3) (by omega)
    rw [word_cycle p _ hp (by omega), address _ _ _ (by omega),
      show 17+p*3+d = 17+d+p*3 by omega, Nat.add_mul_mod_self_left] at hm
    have hv : digit p 3 ((17+d)%p) = 4 := hm.trans (by simp [digit, cycle])
    have he : ((17+d)%p) % 4 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (show 4 ∣ p from Nat.dvd_mul_right 4 k)]
      omega
    have hz := marker _ _ he hv
    have hpos := hd.1
    by_cases h' : 17+d < p
    · rw [Nat.mod_eq_of_lt h'] at hz
      omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hz
    omega
  · apply onset_of_boundary t
    rw [show 2*p+36-1 = 35 + p*2 by omega, show 35+p*2+p = 35+p*3 by omega,
      address _ _ _ (by omega), address _ _ _ (by omega)]
    simp [digit, third, cycle]

theorem family (k : Nat) (hk : 11 ≤ k) :
    Positive (moves (4*k)) ∧ (moves (4*k)).length = 9 ∧
    IsSinkSG (moves (4*k)) (word (4*k)) ∧
    Least (Outcome (word (4*k))) 4 ∧ Least (word (4*k)) (4*k) := by
  refine ⟨?_, rfl, family_sg k hk, (family_outcome_period k hk).1, (family_period k hk).1⟩
  intro s hs
  simp [moves, base] at hs
  omega

end Subtraction.Sink
