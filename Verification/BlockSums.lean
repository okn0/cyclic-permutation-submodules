import Std

/-! Incidence sums, used for the two double counts in the localisation argument.
No bound is imposed on the number of rows, points, blocks or colours. -/
namespace Logic.Incidence
variable {α β : Type}

def amount (xs : List α) (w : α → Nat) : Nat := (xs.map w).sum

@[simp] theorem nilAmt (f : α → Nat) : amount [] f = 0 := rfl
@[simp] theorem consAmt (x : α) (xs : List α) (f : α → Nat) :
    amount (x::xs) f = f x + amount xs f := rfl

theorem cmp {xs : List α} {f g : α → Nat} (p : ∀ x ∈ xs, f x ≤ g x) :
    amount xs f ≤ amount xs g := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [consAmt,consAmt]
    exact Nat.add_le_add (p a (by simp)) (ih (fun x hx => p x (by simp [hx])))

theorem same {xs : List α} {f g : α → Nat} (p : ∀ x ∈ xs, f x = g x) :
    amount xs f = amount xs g :=
  Nat.le_antisymm (cmp fun x hx => Nat.le_of_eq (p x hx)) (cmp fun x hx => Nat.le_of_eq (p x hx).symm)

@[simp] theorem zeros (xs : List α) : amount xs (fun _ => 0) = 0 := by
  induction xs <;> simp_all

theorem add (xs : List α) (f g : α → Nat) :
    amount xs (fun y => f y + g y) = amount xs f + amount xs g := by
  induction xs <;> simp_all <;> omega

theorem scale (xs : List α) (k : Nat) (f : α → Nat) :
    amount xs (fun y => k * f y) = k * amount xs f := by
  induction xs with
  | nil => simp
  | cons y ys ih => rw [consAmt,consAmt,ih,Nat.mul_add]

theorem transpose (xs : List α) (ys : List β) (f : α → β → Nat) :
    amount xs (fun x => amount ys (f x)) =
    amount ys (fun y => amount xs (fun x => f x y)) := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [consAmt]
    rw [add, ih]

def bit (b : Bool) : Nat := if b then 1 else 0
@[simp] theorem bitT : bit true = 1 := rfl
@[simp] theorem bitF : bit false = 0 := rfl

theorem bitIf (b : Bool) (h : b = true) : bit b = 1 := by rw [h,bitT]

theorem byIndicator {xs : List α} {p q : α → Bool}
    (imp : ∀ x ∈ xs, p x = true → q x = true) :
    amount xs (fun x => bit (p x)) ≤ amount xs (fun x => bit (q x)) := by
  apply cmp
  intro x hx
  cases e : p x
  · exact Nat.zero_le _
  · rw [imp x hx e]; exact Nat.le_refl _

theorem atLeast {xs : List α} {f : α → Bool} {x : α}
    (mem : x ∈ xs) (yes : f x = true) :
    0 < amount xs (fun y => bit (f y)) := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [consAmt]
    rcases List.mem_cons.mp mem with h|h
    · subst x; rw [yes,bitT]; omega
    · have := ih h; omega

theorem isolated {xs : List α} {f : α → Bool}
    (nd : xs.Nodup) (uniq : ∀ x ∈ xs, ∀ y ∈ xs, f x = true → f y = true → x = y) :
    amount xs (fun y => bit (f y)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨outside, rest⟩ := List.nodup_cons.mp nd
    rw [consAmt]
    cases e : f x with
    | false =>
      simp only [bitF, Nat.zero_add]
      exact ih rest fun a ha b hb => uniq a (by simp [ha]) b (by simp [hb])
    | true =>
      have small : amount xs (fun y => bit (f y)) = amount xs (fun _ => 0) := by
        apply same
        intro y hy
        cases ey : f y
        · rfl
        · exact False.elim (outside ((uniq y (by simp [hy]) x (by simp) ey e) ▸ hy))
      rw [small,zeros,bitT]; omega

end Logic.Incidence
