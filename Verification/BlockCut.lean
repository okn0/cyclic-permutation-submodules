import BlockSums

/-! Edge expansion bounds disagreements of the normalised row coefficients.
A code is a label for a value. Zero is reserved for the zero coefficient. -/
namespace Logic.Incidence

abbrev Colouring := Nat → Bool → Nat
abbrev Flag := Nat → Bool → Bool

def both (h : Nat → Bool) (f : Flag) (x : Nat) : Nat :=
  if h x then bit (f x false) + bit (f x true) else 0
def cutAt (h : Nat → Bool) (f : Flag) (x : Nat) : Nat :=
  bit (h x && (f x false != f x true))
def size (xs : List Nat) (h : Nat → Bool) := amount xs (fun x => bit (h x))
def volume (xs : List Nat) (h : Nat → Bool) (f : Flag) := amount xs (both h f)
def cut (xs : List Nat) (h : Nat → Bool) (f : Flag) := amount xs (cutAt h f)

def expands (xs : List Nat) (h : Nat → Bool) (f : Flag) : Prop :=
  volume xs h f ≤ size xs h → volume xs h f ≤ 20 * cut xs h f

def level (u : Colouring) (c : Nat) : Flag := fun x r => u x r == c
def nonzero (u : Colouring) : Flag := fun x r => u x r != 0
def diff (h : Nat → Bool) (u : Colouring) (x : Nat) :=
  bit (h x && (u x false != u x true))

variable {xs cs : List Nat} {h : Nat → Bool} {u : Colouring}

theorem twoLevels {c : Nat} (pos : c ≠ 0) :
    volume xs h (level u c) + volume xs h (level u 0) ≤ 2 * size xs h := by
  unfold volume size
  rw [← add,← scale]
  apply cmp
  intro x _
  unfold both level
  cases h x <;> simp only [Bool.false_eq_true,if_false,if_true,bitF,bitT]
  · omega
  · simp only [bit,beq_iff_eq]
    split <;> split <;> split <;> split <;> omega

theorem colourOnce (nd : cs.Nodup) (a : Nat) :
    amount cs (fun c => bit (a == c)) ≤ 1 := by
  apply isolated nd
  intro i _ j _ p q
  simp only [beq_iff_eq] at p q
  omega

theorem covers (all : ∀ x ∈ xs, h x = true → ∀ r, u x r ≠ 0 → u x r ∈ cs) :
    volume xs h (nonzero u) ≤ amount cs (fun c => volume xs h (level u c)) := by
  unfold volume
  rw [transpose cs xs]
  apply cmp
  intro x hx
  by_cases he : h x = true
  · have side (r : Bool) : bit (nonzero u x r) ≤ amount cs (fun c => bit (u x r == c)) := by
      by_cases hz : u x r = 0
      · simp [nonzero,hz]
      · have z := atLeast (f := fun c => u x r == c) (all x hx he r hz) (by simp)
        rw [bitIf (nonzero u x r) (bne_iff_ne.mpr hz)]; omega
    simp only [both,he,if_true,level,add]
    exact Nat.add_le_add (side false) (side true)
  · simp [both,he]

theorem coloursCut (nd : cs.Nodup) :
    amount cs (fun c => cut xs h (level u c)) ≤ 2 * amount xs (diff h u) := by
  unfold cut
  rw [transpose cs xs, ← scale]
  apply cmp
  intro x _
  by_cases he : h x = true
  · by_cases eq : u x false = u x true
    · simp [cutAt,level,diff,eq]
    · have subs : amount cs (fun c => cutAt h (level u c) x) ≤
          amount cs (fun c => bit (u x false == c)) +
          amount cs (fun c => bit (u x true == c)) := by
        rw [← add]
        apply cmp
        intro c _
        simp only [cutAt,level,he]
        cases (u x false == c) <;> cases (u x true == c) <;> decide
      have z := colourOnce nd (u x false)
      have y := colourOnce nd (u x true)
      have d : diff h u x = 1 := by rw [diff,he, bne_iff_ne.mpr eq]; rfl
      omega
  · have t : h x = false := by simp_all
    simp [cutAt,t,diff]

theorem differences (nd : cs.Nodup) (pos : ∀ c ∈ cs, c ≠ 0)
    (all : ∀ x ∈ xs, h x = true → ∀ r, u x r ≠ 0 → u x r ∈ cs)
    (minimal : ∀ c ∈ cs, volume xs h (level u c) ≤ volume xs h (level u 0))
    (ex : ∀ c ∈ cs, expands xs h (level u c)) :
    volume xs h (nonzero u) ≤ 40 * amount xs (diff h u) := by
  have levels : amount cs (fun c => volume xs h (level u c)) ≤
          20 * amount cs (fun c => cut xs h (level u c)) := by
    rw [← scale]
    apply cmp
    intro c hc
    apply ex c hc
    have := minimal c hc
    have := twoLevels (u := u) (xs := xs) (h := h) (pos c hc)
    omega
  have a := covers all
  have b := coloursCut (xs := xs) (h := h) (u := u) nd
  omega

end Logic.Incidence
