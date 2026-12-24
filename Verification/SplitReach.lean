import Std

/-! One token versus two. Bags are lists modulo permutation. All steps
    consume tokens actually present. The only global hypothesis is directed
    connectivity by following the first output of a legal split. -/
namespace Logic.SplitReach
variable {α : Type}
variable (rule : α → α → α → Prop)

inductive Walk : α → α → Prop
  | refl (x) : Walk x x
  | step {x y z t} : rule x y z → Walk y t → Walk x t

inductive Reach : List α → List α → Prop
  | shuffle {a b} : a.Perm b → Reach a b
  | split {x y z} : rule x y z → Reach [x] [y,z]
  | symm {a b} : Reach a b → Reach b a
  | trans {a b c} : Reach a b → Reach b c → Reach a c
  | context {a b} (c) : Reach a b → Reach (a ++ c) (b ++ c)

variable {rule}

theorem prepend {a b : List α} (c : List α) (h : Reach rule a b) :
    Reach rule (c ++ a) (c ++ b) :=
  .trans (.shuffle List.perm_append_comm)
    (.trans (.context c h) (.shuffle List.perm_append_comm))

theorem path {a b : α} (h : Walk rule a b) : ∃ t, Reach rule [a] (b :: t) := by
  induction h with
  | refl => exact ⟨[], .shuffle (.refl _)⟩
  | @step x y z r h _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [z], .trans (.split h) (.context [z] ht)⟩

structure Productive (r : α → α → α → Prop) : Prop where
  fires : ∀ x, ∃ y z, r x y z
  paths : ∀ x y, Walk r x y

namespace Productive
variable (p : Productive rule)
include p

theorem extra (x y : α) : ∃ z t, Reach rule [x] (y :: z :: t) := by
  obtain ⟨u,z,h⟩ := p.fires x
  obtain ⟨t,ht⟩ := path (p.paths u y)
  have s : Reach rule [x] (y :: (t ++ [z])) :=
    .trans (.split h) (.context [z] ht)
  exact ⟨z, t, .trans s (.shuffle (.cons y List.perm_append_comm))⟩

theorem supply (x : α) (B : List α) :
    ∃ y t, Reach rule [x] (B ++ y :: t) := by
  induction B generalizing x with
  | nil => exact ⟨x, [], .shuffle (.refl _)⟩
  | cons b bs ih =>
    obtain ⟨z, rest, start⟩ := p.extra x b
    obtain ⟨y, t, more⟩ := ih z
    refine ⟨y, t ++ rest, .trans start ?_⟩
    have h := prepend [b] (.context rest more)
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h

theorem absorb (x : α) (a B : List α) :
    ∃ y t, Reach rule (x :: a) (B ++ y :: t) := by
  obtain ⟨y,t,h⟩ := p.supply x B
  refine ⟨y, t ++ a, ?_⟩
  simpa only [List.cons_append, List.nil_append, List.append_assoc] using
    Reach.context a h

theorem neutral (s : α) :
    ∃ e t, ∀ x a, Reach rule ((x :: a) ++ (e :: t)) (x :: a) := by
  obtain ⟨e,t,h⟩ := p.supply s [s]
  refine ⟨e,t,?_⟩
  intro x a
  obtain ⟨y,u,hx⟩ := p.absorb x a [s]
  have mid : Reach rule (([s] ++ y :: u) ++ (e :: t)) ([s] ++ y :: u) := by
    apply Reach.trans _ (.context (y::u) (.symm h))
    apply Reach.shuffle
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left [s] List.perm_append_comm
  exact .trans (.context _ hx) (.trans mid (.symm hx))

theorem cancel (x y : α) (a b c : List α)
    (h : Reach rule ((x :: a) ++ c) ((y :: b) ++ c)) :
    Reach rule (x :: a) (y :: b) := by
  obtain ⟨e,t,u⟩ := p.neutral x
  obtain ⟨z,r,hz⟩ := p.absorb e t c
  have h' := Reach.context (z :: r) h
  rw [List.append_assoc, List.append_assoc] at h'
  exact .trans (.symm (u x a)) (.trans (prepend _ hz)
    (.trans h' (.trans (prepend _ (.symm hz)) (u y b))))

end Productive

/-- Formal equivalence adds unrestricted cancellation to the legal rules.
    Thus its quotient is the universal cancellative commutative monoid. -/
inductive Formal (r : α → α → α → Prop) : List α → List α → Prop
  | legal {a b} : Reach r a b → Formal r a b
  | symm {a b} : Formal r a b → Formal r b a
  | trans {a b c} : Formal r a b → Formal r b c → Formal r a c
  | context {a b} (c) : Formal r a b → Formal r (a ++ c) (b ++ c)
  | cancel {a b c} : Formal r (a ++ c) (b ++ c) → Formal r a b

theorem withToken (p : Productive rule) (s : α) {A B}
    (h : Formal rule A B) : Reach rule (s :: A) (s :: B) := by
  induction h with
  | legal h => exact prepend [s] h
  | symm _ ih => exact .symm ih
  | trans _ _ h1 h2 => exact .trans h1 h2
  | context c _ ih => exact .context c ih
  | @cancel a b c _ ih => exact p.cancel s s a b c ih

theorem nonempty_iff (p : Productive rule) (x y : α) (a b : List α) :
    Reach rule (x :: a) (y :: b) ↔ Formal rule (x :: a) (y :: b) := by
  refine ⟨Formal.legal, ?_⟩
  intro h
  apply p.cancel x y a b [x]
  apply Reach.trans (.shuffle List.perm_append_comm)
  have back : ([x] ++ (y :: b)).Perm ((y :: b) ++ [x]) := List.perm_append_comm
  exact .trans (withToken p x h) (.shuffle back)

#print axioms Productive.cancel
#print axioms nonempty_iff
end Logic.SplitReach
