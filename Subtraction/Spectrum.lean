import Subtraction.Wall
import Subtraction.Exclusion

namespace Subtraction

theorem period_of_values {g : Nat → Nat} {p : Nat} (h : Period g p) :
    Period (Outcome g) p := by
  obtain ⟨hp, b, t⟩ := h
  exact ⟨hp, b, fun n hn => by unfold Outcome; rw [t n hn]⟩

theorem least_dvd {α : Sort u} {f : Nat → α} {p d : Nat}
    (hp : Least f p) (hd : Period f d) : p ∣ d := by
  obtain ⟨⟨pos, b, t⟩, hmin⟩ := hp
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : d % p = 0
  · exact hz
  have small : Period f (d%p) := by
    refine ⟨by omega, b, ?_⟩
    intro n hn
    have eq : (n + d%p) % p = (n+d) % p := by simp
    exact (Rigidity.residue_eq t (by omega) (by omega) eq).trans (at_tail pos t hd n hn)
  exact False.elim ((Nat.not_le.mpr (Nat.mod_lt d pos)) (hmin _ small))

namespace Wall

instance decLoss (n : Nat) : Decidable (losses n) := by unfold losses; infer_instance

theorem losses_period : Least losses 4 ∧ Onset losses 21 4 := by
  have t : Tail losses 21 4 := by
    intro n hn
    apply propext
    unfold losses
    omega
  constructor
  · refine ⟨⟨by decide, 21, t⟩, ?_⟩
    intro d hd
    have x : losses (24+d) := by rw [at_tail (by decide) t hd 24 (by decide)]; decide
    have := hd.1
    unfold losses at x
    omega
  · apply onset_of_boundary t
    intro e
    exact (show ¬ losses 20 by decide) (e.mp (by decide))

private theorem tile_facts (r : Nat) :
    (tile r = 0 ↔ r % 4 = 0) ∧ (tile r = 4 → r % 4 = 3 → r = 3) := by
  by_cases h : r < 24
  · have all : ∀ j : Fin 24, (tile j.val = 0 ↔ j.val % 4 = 0) ∧
        (tile j.val = 4 → j.val % 4 = 3 → j.val = 3) := by decide +kernel
    exact all ⟨r,h⟩
  have all : ∀ j : Fin 4, ([0,3,1,2][j.val]?.getD 0 = 0 ↔ j.val = 0) ∧
      [0,3,1,2][j.val]?.getD 0 ≠ 4 := by decide
  have a := all ⟨r%4,by omega⟩
  rw [tile, ite_eq_right h]
  exact ⟨a.1, fun e => (a.2 e).elim⟩

theorem family_outcome (k : Nat) : Outcome (word (4*k)) = losses := by
  funext n
  apply propext
  unfold Outcome
  by_cases h : n < 30
  · have all : ∀ j : Fin 30, word 32 j.val = 0 ↔ losses j.val := by decide +kernel
    have e : word (4*k) n = word 32 n := by simp [word, h]
    rw [e]
    exact all ⟨n,h⟩
  rw [word, ite_eq_right h, (tile_facts _).1, Nat.mod_mod_of_dvd n (Nat.dvd_mul_right 4 k)]
  unfold losses
  omega

theorem family_period (k : Nat) (hk : 8 ≤ k) :
    Least (word (4*k)) (4*k) ∧ Onset (word (4*k)) 30 (4*k) := by
  let p := 4*k
  have hp : 32 ≤ p := by unfold p; omega
  have t := word_tail p
  constructor
  · refine ⟨⟨by omega, 30, t⟩, ?_⟩
    intro d hd
    by_cases big : p ≤ d
    · exact big
    have hw := period_of_values hd
    rw [family_outcome] at hw
    have hd4 := least_dvd losses_period.1 hw
    have hm := at_tail (by omega : 0 < p) t hd (3+p) (by omega)
    rw [word, word, ite_eq_right (show ¬ 3+p+d < 30 by omega),
      ite_eq_right (show ¬ 3+p < 30 by omega), show 3+p+d=3+d+p by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (show 3 < p by omega)] at hm
    have hs : 3+d < p := by unfold p at *; omega
    rw [Nat.mod_eq_of_lt hs] at hm
    have hz := (tile_facts (3+d)).2 (hm.trans (by decide)) (by omega)
    have := hd.1
    omega
  · apply onset_of_boundary t
    change word p (29+p) ≠ word p 29
    rw [word, ite_eq_right (show ¬ 29+p < 30 by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt (show 29 < p by omega)]
    change tile 29 ≠ 5
    decide


/-! The short periods use explicit certificates. For multiplier two
we switch to a different outcome, since the fixed outcome forbids it. -/

private structure Certificate where
  rules : List Nat
  head : List Nat
  loop : List Nat

private def table : Nat → Certificate
  | 1 => ⟨base,
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,2,0,3,1,4,0,5,1,2],
      [0,3,1,2]⟩
  | 2 => ⟨[3,5,10,11,14],
      [0,0,0,1,1,1,2,2,0,0,3,1,1,2,2,2,3,0,3,4,1,0,2,4,1,0,5,4,1,0,2,2],
      [1,0,3,3,1,0,2,2]⟩
  | 3 => ⟨[2,5,7,9,10,11,13,19,22],
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,2,0,3,1,4,0,2,1,3],
      [0,3,1,4,0,2,1,3,0,4,1,2]⟩
  | 4 => ⟨moves 16,
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,7,0,2,1,3,0,4,1,2],
      [0,3,1,2,0,3,1,4,0,2,1,3,0,4,1,2]⟩
  | 5 => ⟨moves 20,
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,7,0,2,1,3,0,4,1,2],
      [0,3,1,4,0,2,1,3,0,4,1,2,0,3,1,2,0,3,1,2]⟩
  | 6 => ⟨moves 24,
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,2,0,3,1,4,0,5,1,8],
      [0,3,1,2,0,3,1,4,0,2,1,3,0,2,1,3,0,2,1,3,0,4,1,2]⟩
  | 7 => ⟨moves 28,
      [0,0,1,1,0,2,1,3,2,2,3,3,4,4,5,5,0,6,1,7,6,6,7,2,0,3,1,4,0,5,1,8],
      [0,3,1,4,0,2,1,3,0,2,1,3,0,2,1,3,0,2,1,3,0,4,1,2,0,3,1,2]⟩
  | _ => ⟨[], [], []⟩

private def Certificate.val (c : Certificate) (n : Nat) : Nat :=
  if n < 32 then c.head[n]?.getD 0 else c.loop[n % c.loop.length]?.getD 0

def profile (k n : Nat) : Prop :=
  if k = 2 then n ∈ [0,1,2,8,9] ∨ (17 ≤ n ∧ n%4=1) else losses n

instance decProfile (k n : Nat) : Decidable (profile k n) := by
  unfold profile
  split <;> infer_instance

theorem profile_period (k : Nat) : Least (profile k) 4 := by
  by_cases h : k = 2
  · have t : Tail (profile k) 32 4 := by
      intro n hn
      apply propext
      simp [profile, h]
      omega
    refine ⟨⟨by decide, _, t⟩, ?_⟩
    intro d hd
    have x : profile k (33+d) := by
      rw [at_tail (by decide) t hd 33 (by decide), h]
      decide
    have := hd.1
    simp [profile, h] at x
    omega
  · have e : profile k = losses := by funext n; simp [profile, h]
    rw [e]
    exact losses_period.1

private def verified (k : Nat) (c : Certificate) : Prop :=
  c.loop.length = 4*k ∧ (4 ≤ k → c.rules = moves (4*k)) ∧
  c.rules.Nodup ∧ c.rules.length ≤ 9 ∧ (∀ s ∈ c.rules, 0 < s ∧ s ≤ 26) ∧
  (∀ n : Fin (32+26+4*k), check c.rules c.val n.val) ∧
  (∀ n : Fin (32+4*k), c.val n.val = 0 ↔ profile k n.val) ∧
  (∀ d : Fin (4*k), 0 < d.val → ∃ r : Fin (4*k), c.val (32+r.val+d.val) ≠ c.val (32+r.val))

private instance decVerified (k : Nat) (c : Certificate) : Decidable (verified k c) := by
  unfold verified
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem small : ∀ k : Fin 8, 0 < k.val → verified k.val (table k.val) := by
  decide +kernel

/-- Uniform realizations with short preperiods. The profile at k=2 is
the exceptional outcome, different from the common profile at all other k. -/
theorem realize (k : Nat) (hk : 0 < k) :
    ∃ S : List Nat, ∃ g : Nat → Nat, Positive S ∧ S.Nodup ∧ S.length ≤ 9 ∧
      IsSG S g ∧ Outcome g = profile k ∧ Least g (4*k) ∧ Tail g 32 (4*k) ∧
      (4 ≤ k → S = moves (4*k)) := by
  by_cases big : 8 ≤ k
  · refine ⟨moves (4*k), word (4*k), ?_, ?_, by exact Nat.le_refl 9, family_sg k big,
      ?_, (family_period k big).1, fun n hn => word_tail _ _ (by omega), fun _ => rfl⟩
    · intro s hs
      simp [moves, base] at hs
      omega
    · simp [moves, base, List.nodup_cons]
      omega
    · rw [family_outcome]
      funext n
      simp [profile, show k ≠ 2 by omega]
  let c := table k
  have ok : verified k c := small ⟨k,by omega⟩ hk
  obtain ⟨len, rule, nd, size, bounds, checks, zeros, minchecks⟩ := ok
  have t : Tail c.val 32 (4*k) := by
    intro n hn
    simp [Certificate.val, len, show ¬ n+4*k < 32 by omega, show ¬ n < 32 by omega]
  have pos : 0 < 4*k := by omega
  refine ⟨c.rules, c.val, fun s hs => (bounds s hs).1, nd, size,
    of_window pos t (fun s hs => (bounds s hs).2) (fun n hn => checks ⟨n,hn⟩),
    ?_, ⟨⟨pos, 32, t⟩, ?_⟩, t, rule⟩
  · funext n
    apply propext
    unfold Outcome
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases h : n < 32+4*k
      · exact zeros ⟨n,h⟩
      have e : profile k n ↔ profile k (n-4*k) := by
        unfold profile losses
        split
        · simp
          omega
        · omega
      rw [e, ← ih (n-4*k) (by omega), ← t (n-4*k) (by omega),
        Nat.sub_add_cancel (show 4*k ≤ n by omega)]
  · intro d hd
    by_cases h : 4*k ≤ d
    · exact h
    obtain ⟨r, hr⟩ := minchecks ⟨d,by omega⟩ hd.1
    exact (hr (at_tail pos t hd (32+r.val) (by omega))).elim


/-- The outcome fixes the least move, despite not fixing the nim-sequence. -/
theorem forced_minimum {S : List Nat} {g : Nat → Nat} (pos : Positive S)
    (sg : IsSG S g) (eq : Outcome g = losses) : Rigidity.Minimum S 2 := by
  have h0 : g 0 = 0 := show Outcome g 0 by rw [eq]; decide
  have h1 : g 1 = 0 := show Outcome g 1 by rw [eq]; decide
  have h2 : g 2 ≠ 0 := show ¬ Outcome g 2 by rw [eq]; decide
  have low : ∀ s ∈ S, 2 ≤ s := by
    intro s hs
    have := pos s hs
    by_cases e : s = 1
    · subst s
      exact ((sg 1).1 1 hs (by decide) (h0.trans h1.symm)).elim
    · omega
  obtain ⟨s, hs, le, _⟩ := (sg 2).2 0 (by omega)
  exact ⟨(Nat.le_antisymm le (low _ hs)) ▸ hs, low⟩

theorem fixed_realization (p : Nat) (hp : 0 < p) (dv : 4 ∣ p) (ne : p ≠ 8) :
    ∃ S : List Nat, ∃ g : Nat → Nat, Positive S ∧ S.Nodup ∧ S.length ≤ 9 ∧
      IsSG S g ∧ Outcome g = losses ∧ Least g p ∧ Tail g 32 p ∧
      (16 ≤ p → S = moves p) := by
  obtain ⟨k, rfl⟩ := dv
  obtain ⟨S, g, pos, nd, size, sg, out, per, t, eq⟩ := realize k (by omega)
  refine ⟨S,g,pos,nd,size,sg,?_,per,t,fun _ => eq (by omega)⟩
  rw [out]
  funext n
  simp [profile, show k ≠ 2 by omega]

/-- Complete spectrum over ALL finite positive move sets with the given
outcome at every heap. The left side imposes no bound on moves or onsets. -/
theorem fixed_spectrum (p : Nat) :
    (∃ S : List Nat, ∃ g : Nat → Nat, Positive S ∧ IsSG S g ∧
      Outcome g = losses ∧ Least g p) ↔ 0 < p ∧ 4 ∣ p ∧ p ≠ 8 := by
  constructor
  · rintro ⟨S, g, pos, sg, eq, h⟩
    have o : Least (Outcome g) 4 := by rw [eq]; exact losses_period.1
    refine ⟨h.1.1, least_dvd o (period_of_values h.1), ?_⟩
    rintro rfl
    have e := Exclusion.four_of_eight pos sg (forced_minimum pos sg eq) (by decide) o.1 h.1
    have := h.2 4 e
    omega
  · rintro ⟨hp,dv,ne⟩
    obtain ⟨S,g,pos,_,_,sg,out,per,_⟩ := fixed_realization _ hp dv ne
    exact ⟨S,g,pos,sg,out,per⟩

/-- The same spectrum if the full outcome requirement is relaxed to its
least period together with a congruence on the minimum move. -/
theorem min_two_spectrum (p : Nat) :
    (∃ S : List Nat, ∃ g : Nat → Nat, ∃ d, Positive S ∧ IsSG S g ∧
      Rigidity.Minimum S d ∧ d%4 = 2 ∧ Least (Outcome g) 4 ∧ Least g p)
      ↔ 0 < p ∧ 4 ∣ p ∧ p ≠ 8 := by
  constructor
  · rintro ⟨S,g,d,pos,sg,m,md,o,h⟩
    refine ⟨h.1.1, least_dvd o (period_of_values h.1), ?_⟩
    rintro rfl
    have := h.2 4 (Exclusion.four_of_eight pos sg m md o.1 h.1)
    omega
  · intro ok
    obtain ⟨S,g,pos,sg,out,h⟩ := (fixed_spectrum p).mpr ok
    exact ⟨S,g,2,pos,sg,forced_minimum pos sg out,by decide,by rw [out]; exact losses_period.1,h⟩

end Wall
end Subtraction
