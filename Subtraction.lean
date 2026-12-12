import Subtraction.Spectrum
import Subtraction.Simultaneous
import Subtraction.Finite

/-!
# Period spectra for subtraction games

See also Wall.fixed_spectrum, Wall.min_two_spectrum, Sink.fixed_tail_finite,
Simultaneous.simultaneous, Rigidity.dense_tail and SinkRigidity.dense_tail.
-/
namespace Subtraction

private theorem nonempty_of_four {S : List Nat} {w : Nat → Nat}
    (hw : IsSG S w) (q : Least (Outcome w) 4) : S ≠ [] := by
  intro e
  have all (n : Nat) : w n = 0 := by
    by_cases h : w n = 0
    · exact h
    obtain ⟨s, hs, _⟩ := (hw n).2 0 (by omega)
    simp [e] at hs
  have one : Period (Outcome w) 1 := by
    exact ⟨by decide, 0, fun n _ => by simp [Outcome, all]⟩
  have := q.2 _ one
  omega

/-- Exact common spectrum at outcome period four. -/
theorem joint_spectrum (p : Nat) :
    (∃ S : List Nat, ∃ w s : Nat → Nat,
      Positive S ∧ S ≠ [] ∧ S.Nodup ∧ (2 ≤ S.length ∧ S.length ≤ 9) ∧
      IsSG S w ∧ Sink.IsSinkSG S s ∧
      Least (Outcome w) 4 ∧ Least w p ∧ Least (Outcome s) 4 ∧ Least s p)
    ↔ 0 < p ∧ 4 ∣ p := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,o,h,_⟩
    exact ⟨h.1.1, least_dvd o (period_of_values h.1)⟩
  · rintro ⟨hp,k,rfl⟩
    obtain ⟨S,w,s,pos,nd,size,hw,hs,o,h,other⟩ := Simultaneous.realize k (by omega)
    exact ⟨S,w,s,pos,nonempty_of_four hw o,nd,size,hw,hs,o,h,other⟩

def Separation (rule : List Nat → (Nat → Nat) → Prop) (q : Nat) : Prop :=
  ∃ S g, Positive S ∧ S ≠ [] ∧ rule S g ∧ Least (Outcome g) q ∧ ¬ Period g q

/-- The minimal outcome period allowing separation is four for each rule. -/
theorem threshold :
    Separation IsSG 4 ∧ Separation Sink.IsSinkSG 4 ∧
    ∀ q, q < 4 → ¬ Separation IsSG q ∧ ¬ Separation Sink.IsSinkSG q := by
  obtain ⟨S,w,s,pos,ne,_,_,hw,hs,ow,pw,os,ps⟩ := (joint_spectrum 8).mpr (by decide)
  refine ⟨⟨S,w,pos,ne,hw,ow,fun h => by have := pw.2 _ h; omega⟩,
    ⟨S,s,pos,ne,hs,os,fun h => by have := ps.2 _ h; omega⟩, ?_⟩
  intro q h
  constructor
  · rintro ⟨T,g,pt,nt,hg,o,e⟩
    exact e (Rigidity.small_period pt nt hg o.1 (by omega))
  · rintro ⟨T,g,pt,nt,hg,o,e⟩
    exact e (SinkRigidity.small_period pt nt hg o.1 (by omega))

/-- Even both exact onsets can be kept constant with the complete outcome. -/
theorem wall_unbounded (B : Nat) :
    ∃ p > B, ∃ S : List Nat, ∃ g : Nat → Nat,
      S = Wall.moves p ∧ Positive S ∧ S.Nodup ∧ S.length = 9 ∧ IsSG S g ∧
      Outcome g = Wall.losses ∧ Least (Outcome g) 4 ∧ Onset (Outcome g) 21 4 ∧
      Least g p ∧ Onset g 30 p := by
  let k := B + 8
  have hk : 8 ≤ k := by unfold k; omega
  have eq := Wall.family_outcome k
  refine ⟨4*k, by unfold k; omega, _, _, rfl, ?_, ?_, rfl, Wall.family_sg k hk,
    eq, ?_, ?_, Wall.family_period k hk⟩
  · intro s hs
    simp [Wall.moves, Wall.base] at hs
    omega
  · simp [Wall.moves, Wall.base, List.nodup_cons]
    omega
  · rw [eq]; exact Wall.losses_period.1
  · rw [eq]; exact Wall.losses_period.2

/-- In the original indexing the first observed heap has one token.
The bit is true for a win. -/
def win (g : Nat → Nat) (i : Nat) : Bool := decide (g (i+1) ≠ 0)

theorem drop_zero {α : Sort u} (f : Nat → α) (p : Nat) :
    Period (fun i => f (i+1)) p ↔ Period f p := by
  constructor
  · rintro ⟨hp, b, t⟩
    refine ⟨hp, b+1, ?_⟩
    intro n hn
    have e : f (n-1+p+1) = f (n-1+1) := t (n-1) (by omega)
    rwa [show n-1+p+1=n+p by omega, show n-1+1=n by omega] at e
  · rintro ⟨hp, b, t⟩
    refine ⟨hp, b, ?_⟩
    intro i hi
    exact (congrArg f (show i+p+1=i+1+p by omega)).trans (t _ (by omega))

theorem win_period (g : Nat → Nat) (p : Nat) :
    Period (win g) p ↔ Period (Outcome g) p := by
  rw [← drop_zero (Outcome g)]
  have bit (i j : Nat) : win g i = win g j ↔ Outcome g (i+1) = Outcome g (j+1) := by
    by_cases a : g (i+1) = 0 <;> by_cases b : g (j+1) = 0 <;>
      simp [win, Outcome, a, b]
  unfold Period Tail
  simp only [bit]

theorem original_heaps (k : Nat) (hk : 0 < k) :
    ∃ S : List Nat, ∃ g : Nat → Nat, Positive S ∧ S.Nodup ∧
      2 ≤ S.length ∧ S.length ≤ 9 ∧ Sink.IsSinkSG S g ∧
      Least (win g) 4 ∧ Least (fun i => g (i+1)) (4*k) := by
  obtain ⟨S,_,g,pos,nd,⟨lo,hi⟩,_,sg,_,_,o,h⟩ := Simultaneous.realize k hk
  refine ⟨S,g,pos,nd,lo,hi,sg,?_,?_⟩
  · simpa only [Least, win_period] using (show Least (Outcome g) 4 from o)
  · simpa only [Least, drop_zero] using (show Least g (4*k) from h)

end Subtraction
