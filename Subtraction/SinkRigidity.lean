import Subtraction.Rigidity
import Subtraction.SinkBasic

/-!
# The two lowest layers for subtraction to a nonpositive heap

For a positive position, the 1-layer is a backward shift of the 0-layer
by the *largest* move. The argument is internal to the sink game and does
not require a chosen ordinary-play sequence.
-/
namespace Subtraction.SinkRigidity

open Subtraction.Rigidity Subtraction.Sink

variable {S : List Nat} {g f : Nat → Nat} {b p M : Nat}

def Maximum (S : List Nat) (M : Nat) : Prop :=
  M ∈ S ∧ ∀ s ∈ S, s ≤ M

theorem maximum_exists (hne : S ≠ []) : ∃ M, Maximum S M := by
  induction S with
  | nil => contradiction
  | cons a S ih =>
    by_cases h : S = []
    · subst S
      exact ⟨a, by simp [Maximum]⟩
    obtain ⟨m, hm, hl⟩ := ih h
    by_cases ham : m ≤ a
    · refine ⟨a, by simp, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact Nat.le_refl _
      · exact Nat.le_trans (hl _ hmem) ham
    · refine ⟨m, List.mem_cons_of_mem a hm, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · omega
      · exact hl _ hmem

theorem initial_nonzero (hg : IsSinkSG S g) (hM : Maximum S M)
    {n : Nat} (hn : 0 < n) (hnM : n ≤ M) : g n ≠ 0 := by
  have h := (hg.2 n hn).1 M hM.1
  rw [Nat.sub_eq_zero_of_le hnM, hg.1] at h
  exact Ne.symm h

/-- Shift of the 0-layer from ordinary play to sink play. -/
theorem zero_shift (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hf : IsSG S f) (n : Nat) : g (n+M+1) = 0 ↔ f n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro hs
      apply Classical.byContradiction
      intro hn
      obtain ⟨s, hmem, hsn, hval⟩ := (hf n).2 0 (by omega)
      have := hp _ hmem
      have he := (ih (n-s) (by omega)).mpr hval
      apply (hg.2 (n+M+1) (by omega)).1 s hmem
      rwa [hs, show n+M+1-s = n-s+M+1 by omega]
    · intro hf0
      apply Classical.byContradiction
      intro hn
      obtain ⟨s, hmem, hval⟩ := (hg.2 (n+M+1) (by omega)).2 0 (by omega)
      have := hp _ hmem
      have hsm := hM.2 s hmem
      by_cases hsn : s ≤ n
      · rw [show n+M+1-s = n-s+M+1 by omega] at hval
        have he := (ih (n-s) (by omega)).mp hval
        exact (hf n).1 s hmem hsn (he.trans hf0.symm)
      · exact initial_nonzero hg hM (by omega) (by omega) hval

/-- Internal sink pairing, valid for every positive heap. -/
theorem pairing (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (n : Nat) (hn : 0 < n) : g n = 1 ↔ g (n+M) = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    constructor
    · intro he
      apply Classical.byContradiction
      intro hz
      obtain ⟨s, hs, hv⟩ := (hg.2 (n+M) (by omega)).2 0 (by omega)
      have := hp _ hs
      have hsm := hM.2 s hs
      by_cases hsn : s < n
      · rw [show n+M-s = n-s+M by omega] at hv
        have h1 := (ih (n-s) (by omega) (by omega)).mpr hv
        exact (hg.2 n hn).1 s hs (h1.trans he.symm)
      · exact initial_nonzero hg hM (by omega) (by omega) hv
    · intro hz
      have hne := (hg.2 (n+M) (by omega)).1 M hM.1
      rw [Nat.add_sub_cancel, hz] at hne
      apply Classical.byContradiction
      intro he
      obtain ⟨s, hs, hv⟩ := (hg.2 n hn).2 1 (by omega)
      have hpos := hp _ hs
      have hzero := hg.1
      have hsn : s < n := by
        by_cases hh : n ≤ s
        · rw [Nat.sub_eq_zero_of_le hh] at hv
          omega
        · omega
      have h1 := (ih (n-s) (by omega) (by omega)).mp hv
      apply (hg.2 (n+M) (by omega)).1 s hs
      rwa [hz, show n+M-s = n-s+M by omega]

theorem one_shift (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hf : IsSG S f) (n : Nat) : g (n+1) = 1 ↔ f n = 0 := by
  rw [pairing hp hg hM _ (by omega), show n+1+M = n+M+1 by omega]
  exact zero_shift hp hg hM hf n

theorem ones_tail (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hb : 0 < b) (h : Tail (Outcome g) b p) :
    Tail (fun n => g n = 1) b p := by
  intro n hn
  change (g (n+p) = 1) = (g n = 1)
  rw [propext (pairing hp hg hM _ (by omega)), propext (pairing hp hg hM n (by omega)),
      show n+p+M = n+M+p by omega]
  exact h (n+M) (by omega)

theorem hits_pair (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hb : 0 < b) (h : Tail (Outcome g) b p) :
    hits g 1 b p = hits g 0 b p := by
  rw [← hits_shift h M]
  clear h
  induction p with
  | zero => rfl
  | succ p ih =>
    have ht : g (b+p) = 1 ↔ g (b+M+p) = 0 := by
      rw [pairing hp hg hM _ (by omega), show b+p+M = b+M+p by omega]
    simp only [hits, ih, ht]

theorem zero_after (hg : IsSinkSG S g) (hM : Maximum S M) (b : Nat) :
    ∃ n, b ≤ n ∧ g n = 0 := by
  by_cases h : g (b+M+1) = 0
  · exact ⟨b+M+1, by omega, h⟩
  obtain ⟨s, hs, he⟩ := (hg.2 (b+M+1) (by omega)).2 0 (by omega)
  have := hM.2 s hs
  exact ⟨b+M+1-s, by omega, he⟩

theorem no_move_multiple (hg : IsSinkSG S g) (hM : Maximum S M)
    (h : Tail (Outcome g) b p) {s : Nat} (hs : s ∈ S) : s % p ≠ 0 := by
  obtain ⟨n, hn, hz⟩ := zero_after hg hM (b+1)
  intro he
  have hr : (n + s) % p = n % p := by
    rw [Nat.add_mod, he, Nat.add_zero, Nat.mod_mod]
  have ho : Outcome g (n+s) := (residue_eq h (by omega) (by omega) hr).mpr hz
  have hne := (hg.2 (n+s) (by omega)).1 s hs
  rw [Nat.add_sub_cancel] at hne
  exact hne (hz.trans (Eq.symm ho))

theorem dense_tail (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hb : 0 < b) (h : Tail (Outcome g) b p) (hpos : 0 < p)
    (hc : p ≤ 2 * hits g 0 b p + 1) :
    (∀ n, b+M ≤ n → g n ≤ 2) ∧ Tail g (b+M) p := by
  have ht := ones_tail hp hg hM hb h
  have he := hits_pair hp hg hM hb h
  have hh := dense_layers hpos h ht (by omega)
  have hle : ∀ n, b+M ≤ n → g n ≤ 2 := by
    intro n hn
    apply Classical.byContradiction
    intro hx
    obtain ⟨s, hs, hv⟩ := (hg.2 n (by omega)).2 2 (by omega)
    have := hM.2 _ hs
    have hm := hh (n-s) n (by omega) (by omega) (by omega) (by omega)
    have e1 := Nat.mod_add_div (n-s) p
    have e2 := Nat.mod_add_div n p
    apply no_move_multiple hg hM h hs
    have ha : s = p * (n/p - (n-s)/p) := by
      rw [Nat.mul_sub]
      omega
    rw [ha, Nat.mul_mod_right]
  refine ⟨hle, ?_⟩
  intro n hn
  have hz : g (n+p) = 0 ↔ g n = 0 := Iff.of_eq (h n (by omega))
  have ho : g (n+p) = 1 ↔ g n = 1 := Iff.of_eq (ht n (by omega))
  have := hle n hn
  have := hle (n+p) (by omega)
  omega

private theorem hits_pos {i : Nat} (hi : b ≤ i) (hi' : i < b+p) (hz : g i = 0) :
    0 < hits g 0 b p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rw [hits]
    by_cases he : i = b+p
    · subst i
      simp [hz]
    · have := ih (by omega)
      omega

theorem small_tail (hp : Positive S) (hg : IsSinkSG S g) (hM : Maximum S M)
    (hb : 0 < b) (h : Tail (Outcome g) b p) (hpos : 0 < p) (hsmall : p ≤ 3) :
    (∀ n, b+M ≤ n → g n ≤ 2) ∧ Tail g (b+M) p := by
  obtain ⟨n, hn, hz⟩ := zero_after hg hM b
  obtain ⟨i, hi, hi', he⟩ := representative hn hpos
  have h0 : g i = 0 := (residue_eq h hi hn he).mpr hz
  have := hits_pos hi hi' h0
  exact dense_tail hp hg hM hb h hpos (by omega)

theorem small_period (hp : Positive S) (hne : S ≠ []) (hg : IsSinkSG S g)
    (h : Period (Outcome g) p) (hsmall : p ≤ 3) : Period g p := by
  obtain ⟨M, hM⟩ := maximum_exists hne
  obtain ⟨hpos, b, hb⟩ := h
  have hb' : Tail (Outcome g) (b+1) p := fun n hn => hb n (by omega)
  exact ⟨hpos, b+1+M, (small_tail hp hg hM (by omega) hb' hpos hsmall).2⟩

theorem small_least (hp : Positive S) (hne : S ≠ []) (hg : IsSinkSG S g)
    (h : Least (Outcome g) p) (hsmall : p ≤ 3) : Least g p := by
  refine ⟨small_period hp hne hg h.1 hsmall, ?_⟩
  rintro d ⟨hd, b, hb⟩
  apply h.2 d
  refine ⟨hd, b, ?_⟩
  intro n hn
  unfold Outcome
  rw [hb n hn]

end Subtraction.SinkRigidity
