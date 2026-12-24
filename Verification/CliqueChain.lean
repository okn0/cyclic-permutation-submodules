import Std

/-!
The argument about strong ends in the clique action.
Fix a preclosed trace Z containing the two ends and the anchor.
The gate at i is Z ∩ B_i, the cell at i is Z in copy i+1 off the anchor.
The assumptions below are the free union identity at empty gates and
the two directed trace inequalities. The proof does not assume that any
pair of distant gates is disjoint. Counts are unbounded.
-/

namespace Logic.CliqueChain

structure Trace (α : Type) (r a h : Nat) where
  gate : Nat → α → Prop
  cell : Nat → α → Prop
  label : α → Nat
  small : ∀ i x, gate i x → label x < r
  dropLabel : ∀ i x, i < h → gate i x → gate (i+1) x → i % r ≠ label x
  intoLeft : ∀ i x, i < h → gate i x → cell i x
  intoRight : ∀ i x, i < h → gate (i+1) x → cell i x
  left : Nat → Nat
  right : Nat → Nat
  startL : left 0 = a + r
  startR : right h = a + r
  incL : ∀ i, i < h → left i ≤ left (i+1)
  incR : ∀ i, i < h → right (i+1) ≤ right i
  flatL : ∀ i, i < h → left i = left (i+1) → ∀ x, cell i x → gate i x
  flatR : ∀ i, i < h → right i = right (i+1) → ∀ x, cell i x → gate (i+1) x
  split : ∀ i, i ≤ h → (∀ x, ¬ gate i x) → left h + a = left i + right i

namespace Trace
variable {α : Type} {r a h : Nat} (z : Trace α r a h)

theorem monoL (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) : z.left i ≤ z.left j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · exact Nat.le_of_eq (by rw [e])
    · exact Nat.le_trans (ih (by omega) (by omega)) (z.incL j hj)

theorem monoR (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) : z.right j ≤ z.right i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j+1
    · exact Nat.le_of_eq (by rw [e])
    · exact Nat.le_trans (z.incR j hj) (ih (by omega) (by omega))

theorem back (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) (eq : z.left i = z.left j)
    (x : α) (atj : z.gate j x) : z.gate i x := by
  induction j with
  | zero => have : i = 0 := by omega
            rwa [this]
  | succ j ih =>
    by_cases e : i = j+1
    · rwa [e]
    · have ij := z.monoL i j (by omega) (by omega)
      have step := z.incL j hj
      have g := z.flatL j hj (by omega) x (z.intoRight j x hj atj)
      exact ih (by omega) (by omega) (by omega) g

theorem forth (i j : Nat) (hij : i ≤ j) (hj : j ≤ h) (eq : z.right i = z.right j)
    (x : α) (ati : z.gate i x) : z.gate j x := by
  induction j with
  | zero => have : i = 0 := by omega
            rwa [← this]
  | succ j ih =>
    by_cases e : i = j+1
    · rwa [← e]
    · have ij := z.monoR i j (by omega) (by omega)
      have step := z.incR j hj
      have g := ih (by omega) (by omega) (by omega)
      exact z.flatR j hj (by omega) x (z.intoLeft j x hj g)

theorem gain (j : Nat) (hj : (j+1)*r ≤ h) (x : α) (atEnd : z.gate ((j+1)*r) x) :
    z.left (j*r) < z.left ((j+1)*r) := by
  have k := z.small _ _ atEnd
  have bound : (j+1)*r = j*r + r := Nat.succ_mul j r
  let i := j*r + z.label x
  have before : j*r ≤ i := by unfold i; omega
  have inside : i < (j+1)*r := by unfold i; omega
  have lo := z.monoL (j*r) i before (by omega)
  have mid := z.incL i (by omega)
  have hi := z.monoL (i+1) ((j+1)*r) inside hj
  apply Classical.byContradiction
  intro bad
  have g := z.back (i+1) ((j+1)*r) inside hj (by omega) x atEnd
  have f := z.flatL i (by omega) (by omega) x (z.intoRight i x (by omega) g)
  exact z.dropLabel i x (by omega) f g (Nat.mul_add_mod_of_lt k)

theorem paid (j : Nat) (hj : j*r ≤ h)
    (hit : ∀ i, i ≤ h → ∃ x, z.gate i x) : a + r + j ≤ z.left (j*r) := by
  induction j with
  | zero => simp [z.startL]
  | succ j ih =>
    have prev : j*r ≤ j.succ*r := Nat.mul_le_mul_right _ (Nat.le_succ _)
    obtain ⟨x, hx⟩ := hit _ hj
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih (Nat.le_trans prev hj))
      (z.gain j hj x hx))

theorem atCut (i : Nat) (hi : i ≤ h) (cut : ∀ x, ¬ z.gate i x) :
    a + 2*r ≤ z.left h ∧
    (z.left h ≤ a + 2*r → ∀ j, j < h → ∀ x, z.cell j x → z.gate 0 x ∨ z.gate h x) := by
  have split := z.split i hi cut
  have dl := z.monoL 0 i (Nat.zero_le _) hi
  have dr := z.monoR i h hi (Nat.le_refl _)
  have l := z.startL
  have s := z.startR
  refine ⟨by omega, ?_⟩
  intro small j hj x hx
  by_cases first : j < i
  · have p := z.monoL 0 j (Nat.zero_le _) (by omega)
    have q := z.incL j hj
    have d := z.monoL (j+1) i first hi
    exact Or.inl (z.back 0 j (Nat.zero_le _) (by omega) (by omega)
       x (z.flatL j hj (by omega) x hx))
  · have p := z.monoR i j (by omega) (by omega)
    have q := z.incR j hj
    have d := z.monoR (j+1) h hj (Nat.le_refl _)
    exact Or.inr (z.forth (j+1) h hj (Nat.le_refl _) (by omega)
       x (z.flatR j hj (by omega) x hx))

theorem strongEnds (long : (r+1)*r ≤ h) :
    a + 2*r ≤ z.left h ∧
    (z.left h ≤ a + 2*r → ∀ j, j < h → ∀ x, z.cell j x → z.gate 0 x ∨ z.gate h x) := by
  by_cases cut : ∃ i, i ≤ h ∧ ∀ x, ¬ z.gate i x
  · obtain ⟨i, hi, empty⟩ := cut
    exact z.atCut i hi empty
  · have hit : ∀ i, i ≤ h → ∃ x, z.gate i x := by
      intro i hi
      apply Classical.byContradiction
      intro missing
      exact cut ⟨i, hi, fun x hx => missing ⟨x,hx⟩⟩
    have bound := Nat.le_trans (z.paid (r+1) long hit) (z.monoL _ h long (Nat.le_refl _))
    exact ⟨by omega, fun small => by omega⟩

/-- In a free chain the copies containing a fixed point form an interval.
Only the two special cases for the end gates are used. -/
theorem separateEnds (hr : 0 < r) (long : (r+1)*r ≤ h)
    (fromL : ∀ i j x, i ≤ j → j < h → z.gate 0 x → z.cell j x → z.gate (i+1) x)
    (fromR : ∀ i j x, j ≤ i → i < h → z.gate h x → z.cell j x → z.gate i x)
    (j : Nat) (hj : j < h) (x y : α) (left : z.gate 0 x) (right : z.gate h y)
    (here : z.cell j x) (also : z.cell j y) : False := by
  have twice := Nat.le_trans (Nat.mul_le_mul_right r (show 2 ≤ r+1 by omega)) long
  by_cases first : r ≤ j
  · let i := z.label x
    have bound : i < r := z.small _ _ left
    have curr : z.gate i x := by
      by_cases e : i = 0
      · rwa [e]
      · obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero e
        exact hk.symm ▸ fromL k j x (by omega) hj left here
    exact z.dropLabel i x (by omega) curr (fromL i j x (by omega) hj left here)
      (Nat.mod_eq_of_lt bound)
  · let i := r + z.label y
    have bound := z.small _ _ right
    have low : j ≤ i := by unfold i; omega
    have high : i < h := by unfold i; omega
    have post : z.gate (i+1) y := by
      by_cases e : i+1 = h
      · rwa [e]
      · exact fromR (i+1) j y (by omega) (by omega) right also
    have value : i % r = z.label y := by
      unfold i
      rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt bound]
    exact z.dropLabel i y high (fromR i j y low high right also) post value

#print axioms strongEnds
#print axioms separateEnds
end Trace
end Logic.CliqueChain
