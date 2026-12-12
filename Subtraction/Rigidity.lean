import Subtraction.Basic

/-!
Translation of individual Grundy layers and a criterion that transfers an
outcome period to the entire Grundy sequence. All tails include the start.
-/

namespace Subtraction.Rigidity

variable {S : List Nat} {g : Nat → Nat} {d b p M : Nat}

def Minimum (S : List Nat) (d : Nat) : Prop :=
  d ∈ S ∧ ∀ s ∈ S, d ≤ s

theorem minimum_exists (hne : S ≠ []) : ∃ d, Minimum S d := by
  induction S with
  | nil => contradiction
  | cons a S ih =>
    by_cases h : S = []
    · subst S
      exact ⟨a, by simp [Minimum]⟩
    obtain ⟨d, hd, hl⟩ := ih h
    by_cases had : a ≤ d
    · refine ⟨a, by simp, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_trans had (hl _ hm)
    · refine ⟨d, List.mem_cons_of_mem a hd, ?_⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · omega
      · exact hl _ hm

theorem bound_exists (S : List Nat) : ∃ M, ∀ s ∈ S, s ≤ M := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons a S ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max a M, ?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hm
    · omega
    · have := hM _ hm
      omega

/-- A translate of the losing set is exactly the `k`-layer iff its points
avoid all lower layers and the initial gap lies entirely below `k`. -/
theorem translated_layer_iff (hp : Positive S) (hg : IsSG S g) (k t : Nat) :
    (∀ m, g m = k ↔ t ≤ m ∧ g (m - t) = 0) ↔
    (∀ m, m < t → g m < k) ∧ (∀ n, g n = 0 → k ≤ g (n+t)) := by
  constructor
  · intro he
    constructor
    · intro m hm
      by_cases h : g m = k
      · have := ((he m).mp h).1
        omega
      apply Classical.byContradiction; intro hge
      obtain ⟨s, _, _, hs⟩ := (hg m).2 k (by omega)
      have := ((he _).mp hs).1
      omega
    · intro n hn
      exact Nat.le_of_eq ((he (n+t)).mpr ⟨by omega, by simpa using hn⟩).symm
  · rintro ⟨hgap, havoid⟩ m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      constructor
      · intro he
        have ht : t ≤ m := by
          apply Classical.byContradiction; intro hh
          have := hgap m (by omega)
          omega
        refine ⟨ht, ?_⟩
        apply Classical.byContradiction; intro hn
        obtain ⟨s, hs, hms, hv⟩ := (hg (m-t)).2 0 (by omega)
        have hpos := hp s hs
        apply (hg m).1 s hs (by omega)
        rw [he]
        exact (ih (m-s) (by omega)).mpr ⟨by omega, by
          rwa [show m - s - t = m - t - s by omega]⟩
      · rintro ⟨ht, hz⟩
        have hle := havoid (m-t) hz
        rw [Nat.sub_add_cancel ht] at hle
        apply Classical.byContradiction; intro hh
        obtain ⟨s, hs, hms, hv⟩ := (hg m).2 k (by omega)
        have hpos := hp s hs
        obtain ⟨hmt, hs0⟩ := (ih (m-s) (by omega)).mp hv
        apply (hg (m-t)).1 s hs (by omega)
        rwa [hz, show m - t - s = m - s - t by omega]

/-- Ferguson's pairing for the first two layers. -/
theorem ferguson (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d) (n : Nat) :
    g n = 1 ↔ d ≤ n ∧ g (n-d) = 0 := by
  apply (translated_layer_iff hp hg 1 d).mpr _ n
  constructor
  · intro m hm
    apply Classical.byContradiction; intro hh
    obtain ⟨s, hs, hsm, _⟩ := (hg m).2 0 (by omega)
    have := hd.2 s hs
    omega
  · intro m hm
    have h := (hg (m+d)).1 d hd.1 (by omega)
    rw [Nat.add_sub_cancel, hm] at h
    omega

section Tails
variable {α : Sort u} {f : Nat → α}

theorem periodic_multiple (h : Tail f b p) {x : Nat} (hx : b ≤ x) (i : Nat) :
    f (x + p*i) = f x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega)]
    exact ih

theorem residue_eq (h : Tail f b p) {x y : Nat}
    (hx : b ≤ x) (hy : b ≤ y) (he : x % p = y % p) : f x = f y := by
  have h1 := Nat.mod_add_div x p
  have h2 := Nat.mod_add_div y p
  calc
    f x = f (x + p*(y/p)) := (periodic_multiple h hx _).symm
    _ = f (y + p*(x/p)) := congrArg f (by omega)
    _ = f y := periodic_multiple h hy _
end Tails

/-- Every window of `M+1` consecutive positions contains a losing one. -/
theorem zero_in_window (hg : IsSG S g) (hM : ∀ s ∈ S, s ≤ M) (l : Nat) :
    ∃ n, l ≤ n ∧ n ≤ l + M ∧ g n = 0 := by
  by_cases he : g (l+M) = 0
  · exact ⟨l+M, by omega, by omega, he⟩
  obtain ⟨s, hs, _, hv⟩ := (hg (l+M)).2 0 (by omega)
  have := hM s hs
  exact ⟨l+M-s, by omega, by omega, hv⟩

theorem no_move_multiple (hg : IsSG S g) (h : Tail (Outcome g) b p)
    {s : Nat} (hs : s ∈ S) : s % p ≠ 0 := by
  obtain ⟨M, hM⟩ := bound_exists S
  obtain ⟨n, hn, _, hz⟩ := zero_in_window hg hM b
  intro he
  have hr : (n + s) % p = n % p := by
    rw [Nat.add_mod, he, Nat.add_zero, Nat.mod_mod]
  have ho : Outcome g (n+s) := (residue_eq h (by omega) hn hr).mpr hz
  have hne := (hg (n+s)).1 s hs (by omega)
  rw [Nat.add_sub_cancel] at hne
  exact hne (hz.trans (Eq.symm ho))

theorem ones_tail (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (h : Tail (Outcome g) b p) :
    Tail (fun n => g n = 1) (b+d) p := by
  intro n hn
  change (g (n + p) = 1) = (g n = 1)
  have he : (g (n-d+p) = 0) = (g (n-d) = 0) := h (n-d) (by omega)
  rw [propext (ferguson hp hg hd _), propext (ferguson hp hg hd n),
      show n+p-d = n-d+p by omega, he]
  exact propext (and_congr (by omega) Iff.rfl)

/-- A position outside the losing set and its translate by the least move.
We only use this predicate at `n ≥ d`. -/
def Hole (g : Nat → Nat) (d n : Nat) : Prop :=
  ¬ Outcome g n ∧ ¬ Outcome g (n-d)

theorem hole_iff (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    {n : Nat} (hn : d ≤ n) : Hole g d n ↔ 2 ≤ g n := by
  have := ferguson hp hg hd n
  unfold Hole Outcome
  omega

def OneHole (g : Nat → Nat) (b p d : Nat) : Prop :=
  ∀ i j, b+d ≤ i → b+d ≤ j → Hole g d i → Hole g d j → i % p = j % p

/-- An outcome-only criterion: the residual positions at and beyond `b+d`
contain no pair separated by an allowed move. -/
def Independent (S : List Nat) (g : Nat → Nat) (b d : Nat) : Prop :=
  ∀ i, b+d ≤ i → ∀ s ∈ S, Hole g d i → ¬ Hole g d (i+s)

theorem one_hole_independent (hg : IsSG S g) (h : Tail (Outcome g) b p)
    (hh : OneHole g b p d) : Independent S g b d := by
  intro i hi s hs h1 h2
  have he := hh i (i+s) hi (by omega) h1 h2
  have e1 := Nat.mod_add_div i p
  have e2 := Nat.mod_add_div (i+s) p
  apply no_move_multiple hg h hs
  have hx : s = p * ((i+s)/p - i/p) := by
    rw [Nat.mul_sub]
    omega
  rw [hx, Nat.mul_mod_right]

theorem independent_tail (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (hM : ∀ s ∈ S, s ≤ M) (h : Tail (Outcome g) b p) (hi : Independent S g b d) :
    (∀ n, b+d+M ≤ n → g n ≤ 2) ∧ Tail g (b+d+M) p := by
  have hle : ∀ n, b+d+M ≤ n → g n ≤ 2 := by
    intro n hn
    apply Classical.byContradiction
    intro hx
    obtain ⟨s, hs, hsn, hv⟩ := (hg n).2 2 (by omega)
    have := hM s hs
    have h1 := (hole_iff hp hg hd (n := n-s) (by omega)).mpr (by omega)
    have h2 := (hole_iff hp hg hd (n := n) (by omega)).mpr (by omega)
    exact hi (n-s) (by omega) s hs h1 (by rwa [Nat.sub_add_cancel hsn])
  refine ⟨hle, ?_⟩
  intro n hn
  have hz : g (n+p) = 0 ↔ g n = 0 := Iff.of_eq (h n (by omega))
  have ho : g (n+p) = 1 ↔ g n = 1 := Iff.of_eq (ones_tail hp hg hd h n (by omega))
  have := hle n hn
  have := hle (n+p) (by omega)
  omega

theorem one_hole_tail (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (hM : ∀ s ∈ S, s ≤ M) (h : Tail (Outcome g) b p) (hh : OneHole g b p d) :
    (∀ n, b+d+M ≤ n → g n ≤ 2) ∧ Tail g (b+d+M) p :=
  independent_tail hp hg hd hM h (one_hole_independent hg h hh)

theorem small_one_hole (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (h : Tail (Outcome g) b p) (hpos : 0 < p) (hsmall : p ≤ 3) : OneHole g b p d := by
  obtain ⟨M, hM⟩ := bound_exists S
  obtain ⟨u, hu, _, hz⟩ := zero_in_window hg hM (b+d)
  have ho : g (u+d) = 1 := (ferguson hp hg hd _).mpr ⟨by omega, by simpa using hz⟩
  have hne : u % p ≠ (u+d) % p := by
    intro ee
    have hh : Outcome g (u+d) := (residue_eq h (by omega) (by omega) ee).mp hz
    unfold Outcome at hh
    omega
  have aux (i : Nat) (hi : b+d ≤ i) (hx : Hole g d i) :
      i % p ≠ u % p ∧ i % p ≠ (u+d) % p := by
    constructor
    · intro ee
      exact hx.1 ((residue_eq h (by omega) (by omega) ee).mpr hz)
    · intro ee
      have hi1 : g i = 1 :=
        (residue_eq (ones_tail hp hg hd h) hi (by omega) ee).mpr ho
      have := (hole_iff hp hg hd (by omega)).mp hx
      omega
  intro i j hi hj h1 h2
  have ai := aux i hi h1
  have aj := aux j hj h2
  have r1 := Nat.mod_lt i hpos
  have r2 := Nat.mod_lt j hpos
  have r3 := Nat.mod_lt u hpos
  have r4 := Nat.mod_lt (u+d) hpos
  omega

theorem small_tail (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (hM : ∀ s ∈ S, s ≤ M) (h : Tail (Outcome g) b p) (hpos : 0 < p) (hsmall : p ≤ 3) :
    (∀ n, b+d+M ≤ n → g n ≤ 2) ∧ Tail g (b+d+M) p :=
  one_hole_tail hp hg hd hM h (small_one_hole hp hg hd h hpos hsmall)

theorem small_period (hp : Positive S) (hne : S ≠ []) (hg : IsSG S g)
    (h : Period (Outcome g) p) (hsmall : p ≤ 3) : Period g p := by
  obtain ⟨d, hd⟩ := minimum_exists hne
  obtain ⟨M, hM⟩ := bound_exists S
  obtain ⟨hpos, b, hb⟩ := h
  exact ⟨hpos, b+d+M, (small_tail hp hg hd hM hb hpos hsmall).2⟩

theorem small_least (hp : Positive S) (hne : S ≠ []) (hg : IsSG S g)
    (h : Least (Outcome g) p) (hsmall : p ≤ 3) : Least g p := by
  refine ⟨small_period hp hne hg h.1 hsmall, ?_⟩
  rintro d ⟨hd, b, hb⟩
  apply h.2 d
  refine ⟨hd, b, ?_⟩
  intro n hn
  unfold Outcome
  rw [hb n hn]


/-! ## Counting residual classes in one period -/

/-- Number of occurrences of `v` in the interval `[b,b+len)`. -/
def hits (g : Nat → Nat) (v b : Nat) : Nat → Nat
  | 0 => 0
  | len+1 => hits g v b len + (if g (b+len) = v then 1 else 0)

private theorem hits_start (g : Nat → Nat) (v b len : Nat) :
    hits g v b (len+1) = (if g b = v then 1 else 0) + hits g v (b+1) len := by
  induction len with
  | zero => simp [hits]
  | succ len ih =>
    rw [hits, ih, hits, show b+(len+1) = b+1+len by omega]
    omega

theorem hits_shift (h : Tail (Outcome g) b p) (a : Nat) :
    hits g 0 (b+a) p = hits g 0 b p := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have ht : (g (b+a+p) = 0) = (g (b+a) = 0) := h (b+a) (by omega)
    have hh := hits_start g 0 (b+a) p
    simp only [hits, ht] at hh
    rw [← Nat.add_assoc]
    omega

theorem hits_pair (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (b p : Nat) : hits g 1 (b+d) p = hits g 0 b p := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have ht : g (b+d+p) = 1 ↔ g (b+p) = 0 := by
      rw [ferguson hp hg hd _, show b+d+p-d = b+p by omega]
      exact and_iff_right (by omega)
    simp only [hits, ih, ht]

private theorem hits_capacity (g : Nat → Nat) (b p i j : Nat)
    (hi : b ≤ i) (hj : b ≤ j) (hdiff : i ≠ j) (h1 : 2 ≤ g i) (h2 : 2 ≤ g j) :
    hits g 0 b p + hits g 1 b p +
      (if i < b+p then 1 else 0) + (if j < b+p then 1 else 0) ≤ p := by
  induction p with
  | zero => simp [hits, Nat.not_lt.mpr hi, Nat.not_lt.mpr hj]
  | succ p ih =>
    rw [hits, hits]
    have hi' : i = b+p → 2 ≤ g (b+p) := fun he => he ▸ h1
    have hj' : j = b+p → 2 ≤ g (b+p) := fun he => he ▸ h2
    split at ih <;> split at ih <;> split <;> split <;> split <;> split <;> omega

theorem representative {n : Nat} (hn : b ≤ n) (hpos : 0 < p) :
    ∃ i, b ≤ i ∧ i < b+p ∧ i % p = n % p := by
  have := Nat.mod_lt (n-b) hpos
  refine ⟨b+(n-b)%p, by omega, by omega, ?_⟩
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le hn]

/-- If at most one place is left after accounting for zeros and ones,
all values at least two belong to the same residue class. -/
theorem dense_layers (hpos : 0 < p) (hz : Tail (Outcome g) b p)
    (ho : Tail (fun n => g n = 1) b p)
    (hc : p ≤ hits g 0 b p + hits g 1 b p + 1) :
    ∀ i j, b ≤ i → b ≤ j → 2 ≤ g i → 2 ≤ g j → i % p = j % p := by
  have repr (n : Nat) (hn : b ≤ n) (hv : 2 ≤ g n) :
      ∃ i, b ≤ i ∧ i < b+p ∧ i % p = n % p ∧ 2 ≤ g i := by
    obtain ⟨i, hi, hip, he⟩ := representative hn hpos
    have z : g i = 0 ↔ g n = 0 := Iff.of_eq (residue_eq hz hi hn he)
    have o : g i = 1 ↔ g n = 1 := Iff.of_eq (residue_eq ho hi hn he)
    exact ⟨i, hi, hip, he, by omega⟩
  intro i j hi hj h1 h2
  obtain ⟨u, hu, hu', he, hv⟩ := repr i hi h1
  obtain ⟨v, hw, hw', hf, hx⟩ := repr j hj h2
  by_cases hdiff : u = v
  · rwa [← he, hdiff]
  have cap := hits_capacity g b p u v hu hw hdiff hv hx
  rw [ite_eq_left hu', ite_eq_left hw'] at cap
  omega

theorem dense_one_hole (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (h : Tail (Outcome g) b p) (hpos : 0 < p) (hc : p ≤ 2 * hits g 0 b p + 1) :
    OneHole g b p d := by
  have hz : Tail (Outcome g) (b+d) p := fun n hn => h n (by omega)
  have he := hits_shift h d
  have hf := hits_pair hp hg hd b p
  intro i j hi hj h1 h2
  exact dense_layers hpos hz (ones_tail hp hg hd h) (by omega) i j hi hj
    ((hole_iff hp hg hd (by omega)).mp h1) ((hole_iff hp hg hd (by omega)).mp h2)

theorem dense_tail (hp : Positive S) (hg : IsSG S g) (hd : Minimum S d)
    (hM : ∀ s ∈ S, s ≤ M) (h : Tail (Outcome g) b p)
    (hpos : 0 < p) (hc : p ≤ 2 * hits g 0 b p + 1) :
    (∀ n, b+d+M ≤ n → g n ≤ 2) ∧ Tail g (b+d+M) p :=
  one_hole_tail hp hg hd hM h (dense_one_hole hp hg hd h hpos hc)

end Subtraction.Rigidity
