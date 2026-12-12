import Subtraction.SinkRigidity

/-! An obstruction to keeping the complete outcome fixed under sink play. -/
namespace Subtraction.Sink
open SinkRigidity Rigidity

private theorem same_rules {S T : List Nat} {g : Nat → Nat}
    (e : ∀ s, s ∈ S ↔ s ∈ T) (hg : IsSinkSG S g) : IsSinkSG T g := by
  refine ⟨hg.1, fun n hn => ⟨?_, ?_⟩⟩
  · exact fun s hs => (hg.2 n hn).1 s ((e _).mpr hs)
  · intro v hv
    obtain ⟨s, hs, he⟩ := (hg.2 n hn).2 _ hv
    exact ⟨s, (e _).mp hs, he⟩

/-- If membership above m has been fixed, the remaining m decisions
give a list of at most 2^m possible least periods. -/
private theorem finite_choices (m : Nat) (R : Nat → Prop) :
    ∃ ps : List Nat, ps.length ≤ 2^m ∧
    ∀ S : List Nat, Positive S → (∀ s > m, s ∈ S ↔ R s) →
    ∀ g p, IsSinkSG S g → Least g p → p ∈ ps := by
  induction m generalizing R with
  | zero =>
    by_cases ex : ∃ S : List Nat, Positive S ∧ (∀ s > 0, s ∈ S ↔ R s) ∧
        ∃ g p, IsSinkSG S g ∧ Least g p
    · obtain ⟨S, pos, h, g, p, sg, lp⟩ := ex
      refine ⟨[p], by simp, ?_⟩
      intro T pt ht f q sf lq
      have e : ∀ s, s ∈ S ↔ s ∈ T := by
        intro s
        exact ⟨fun a => (ht s (pos s a)).mpr ((h s (pos s a)).mp a),
          fun a => (h s (pt s a)).mpr ((ht s (pt s a)).mp a)⟩
      have eq := unique_sink_sg pt (same_rules e sg) sf
      subst f
      have := Nat.le_antisymm (lq.2 _ lp.1) (lp.2 _ lq.1)
      simp [this]
    · refine ⟨[], by simp, ?_⟩
      exact fun S pos h g p sg lp => (ex ⟨S,pos,h,g,p,sg,lp⟩).elim
  | succ m ih =>
    obtain ⟨yes, hy, y⟩ := ih (fun s => s = m+1 ∨ R s)
    obtain ⟨no, hn, n⟩ := ih (fun s => s ≠ m+1 ∧ R s)
    refine ⟨yes ++ no, ?_, ?_⟩
    · rw [List.length_append, Nat.pow_succ]
      omega
    intro S pos h g p sg lp
    rw [List.mem_append]
    by_cases step : m+1 ∈ S
    · refine Or.inl (y S pos ?_ g p sg lp)
      intro s hs
      by_cases he : s = m+1
      · simp [he, step]
      · simp [he, h s (by omega)]
    · refine Or.inr (n S pos ?_ g p sg lp)
      intro s hs
      by_cases he : s = m+1
      · simp [he, step]
      · simp [he, h s (by omega)]

theorem first_loss {S : List Nat} {g : Nat → Nat} {M : Nat}
    (pos : Positive S) (sg : IsSinkSG S g) (mx : Maximum S M) :
    g (M+1) = 0 ∧ ∀ n, 0 < n → g n = 0 → M < n := by
  constructor
  · by_cases h : g (M+1) = 0
    · exact h
    obtain ⟨s, hs, he⟩ := (sg.2 (M+1) (by omega)).2 0 (by omega)
    have := mx.2 _ hs
    have := pos s hs
    exact (initial_nonzero sg mx (by omega) (by omega) he).elim
  · intro n hn he
    exact Nat.lt_of_not_ge fun le => initial_nonzero sg mx hn le he

theorem finite_at_loss (n : Nat) (hn : 0 < n) :
    ∃ ps : List Nat, ps.length ≤ 2^(n-1) ∧
      ∀ S g p, Positive S → IsSinkSG S g → Outcome g n → Least g p → p ∈ ps := by
  obtain ⟨ps,hps,h⟩ := finite_choices (n-1) (fun _ => False)
  refine ⟨ps,hps,?_⟩
  intro S g p pos sg hz lp
  refine h S pos ?_ g p sg lp
  intro s hs
  refine ⟨fun a => ?_, False.elim⟩
  have he := (sg.2 n hn).1 s a
  rw [Nat.sub_eq_zero_of_le (show n ≤ s by omega), sg.1] at he
  exact he (Eq.symm hz)

theorem fixed_finite (F : Nat → Prop) :
    ∃ ps : List Nat, ∀ S g p, Positive S → S ≠ [] → IsSinkSG S g →
      Outcome g = F → Least g p → p ∈ ps := by
  by_cases ex : ∃ n, 0 < n ∧ F n
  · obtain ⟨n, hn, hF⟩ := ex
    obtain ⟨ps,_,h⟩ := finite_at_loss n hn
    exact ⟨ps, fun S g p pos _ sg e => h S g p pos sg (by rw [e]; exact hF)⟩
  · refine ⟨[], ?_⟩
    intro S g p pos ne sg e _
    obtain ⟨M, mx⟩ := maximum_exists ne
    exact (ex ⟨M+1, by omega, by rw [← e]; exact (first_loss pos sg mx).1⟩).elim

theorem fixed_tail_finite (b q : Nat) (hq : 0 < q) :
    ∃ ps : List Nat, ps.length ≤ 2^(b+q-1) ∧
      ∀ S g p, Positive S → S ≠ [] → IsSinkSG S g →
      Tail (Outcome g) b q → Least g p → p ∈ ps := by
  obtain ⟨ps,hps,h⟩ := finite_choices (b+q-1) (fun _ => False)
  refine ⟨ps,hps,?_⟩
  intro S g p pos ne sg t lp
  obtain ⟨M, mx⟩ := maximum_exists ne
  obtain ⟨n, hn, hz⟩ := zero_after sg mx (b+1)
  obtain ⟨i, hi, hi', e⟩ := representative hn hq
  have h0 : g i = 0 := (residue_eq t (by omega) (by omega) e).mpr hz
  have := (first_loss pos sg mx).2 i (by omega) h0
  refine h S pos ?_ g p sg lp
  intro s hs
  exact ⟨fun a => by have := mx.2 _ a; omega, False.elim⟩

end Subtraction.Sink
