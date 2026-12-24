import BlockCut

/-! In a new block, distinguish old incidences, uncharged incidences
and differing coefficients on two new rows. Gaps measure twice the
cost missing from the overlap. -/
namespace Logic.Incidence

structure Stage where
  hit : Nat → Bool
  s : Nat → Bool
  early : Nat → Bool
  paid : Flag
  u : Colouring
  tags : List Nat
  b : Nat
  credit : Nat

namespace Stage

variable (a : Stage) (xs : List Nat)

def gap (x : Nat) : Nat := 2 * bit (a.s x) - both a.hit a.paid x
def fresh (x : Nat) : Bool :=
  a.hit x && !a.early x && (a.u x false != 0) &&
    (a.u x true != 0) && (a.u x false != a.u x true)
def loss := amount xs a.gap
def hits := size xs a.fresh

structure Geometry : Prop where
  oldSmall : size xs a.early ≤ a.b
  small : 262144 * a.b ≤ size xs a.hit
  positive : 10000 * a.credit ≤ a.b
  located : ∀ x ∈ xs, a.s x = true → a.hit x = true
  charged : ∀ x ∈ xs, a.hit x = true → ∀ k, a.paid x k = true → a.s x = true
  classify : ∀ x ∈ xs, a.hit x = true → a.early x = false →
    ∀ k, a.paid x k = nonzero a.u x k
  distinct : a.tags.Nodup
  nonempty : ∀ c ∈ a.tags, c ≠ 0
  coversAll : ∀ x ∈ xs, a.hit x = true → ∀ k, a.u x k ≠ 0 → a.u x k ∈ a.tags
  cuts : ∀ c ∈ a.tags, expands xs a.hit (level a.u c)
  paidCut : expands xs a.hit a.paid

structure Legal : Prop extends Geometry a xs where
  minCost : ∀ c ∈ a.tags, volume xs a.hit (level a.u c) ≤ volume xs a.hit (level a.u 0)

variable {a xs}

theorem volumeGap (L : a.Legal xs) :
    volume xs a.hit a.paid + a.loss xs = 2 * size xs a.s := by
  unfold volume loss size
  rw [← add,← scale]
  apply same
  intro x hx
  unfold gap
  have sub : both a.hit a.paid x ≤ 2 * bit (a.s x) := by
    unfold both
    cases e : a.hit x with
    | false => simp
    | true =>
      cases d : a.s x with
      | false =>
        have f (k) : a.paid x k = false := by
          cases z : a.paid x k with
          | false => rfl
          | true => have := L.charged x hx e k z; simp [d] at this
        simp [f]
      | true =>
        cases a.paid x true <;> cases a.paid x false <;> decide
  omega

theorem boundaryGap (L : a.Legal xs) :
    cut xs a.hit a.paid ≤ a.loss xs := by
  unfold cut loss
  apply cmp
  intro x hx
  unfold gap cutAt both
  cases e : a.hit x with
  | false => simp
  | true =>
    have f := L.charged x hx e false
    have t := L.charged x hx e true
    cases ef : a.paid x false <;> cases et : a.paid x true <;>
      cases es : a.s x <;> simp_all

theorem earlyCost (L : a.Legal xs) :
    volume xs a.hit a.paid ≤ volume xs a.hit (nonzero a.u) + 2 * a.b := by
  have aux : volume xs a.hit a.paid ≤ volume xs a.hit (nonzero a.u) +
        2 * size xs a.early := by
    unfold volume size
    rw [← scale,← add]
    apply cmp
    intro x hx
    unfold both
    cases e : a.hit x with
    | false => simp
    | true =>
      cases d : a.early x with
      | false => simp [L.classify x hx e d]
      | true =>
        simp only [if_true,bitT]
        cases a.paid x false <;> cases a.paid x true <;> simp <;> omega
  have := L.oldSmall
  omega

theorem diffGap (L : a.Legal xs) :
    amount xs (diff a.hit a.u) ≤ a.b + a.loss xs + a.hits xs := by
  have aux : amount xs (diff a.hit a.u) ≤ size xs a.early + a.loss xs + a.hits xs := by
    unfold loss hits size
    rw [← add,← add]
    apply cmp
    intro x hx
    unfold diff
    cases e : a.hit x with
    | false => simp
    | true =>
      by_cases eq : a.u x false = a.u x true
      · simp [eq]
      · rw [bne_iff_ne.mpr eq]
        cases d : a.early x with
        | true => simp; omega
        | false =>
          have cf := L.classify x hx e d false
          have ct := L.classify x hx e d true
          have f := L.charged x hx e false
          have t := L.charged x hx e true
          rw [cf] at f
          rw [ct] at t
          unfold gap both fresh
          simp only [e,d,cf,ct,nonzero,bne_iff_ne.mpr eq] at f t ⊢
          cases ef : (a.u x false != 0) <;> cases et : (a.u x true != 0) <;>
            cases es : a.s x <;> simp_all [bne_iff_ne] <;> omega
  have := L.oldSmall
  omega

theorem bound (L : a.Legal xs) : size xs a.s ≤ 100 * (a.loss xs + a.hits xs) := by
  have q := volumeGap L
  by_cases h : 2 * size xs a.s ≤ size xs a.hit
  · have c := L.paidCut (by omega)
    have := boundaryGap L
    omega
  · have r := L.small
    have v := earlyCost L
    have y := diffGap L
    have z := differences L.distinct L.nonempty L.coversAll L.minCost L.cuts
    omega

end Stage
end Logic.Incidence
