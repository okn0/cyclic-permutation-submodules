import BlockLoss
import BlockOverlap

/-! Combining the vertex and block double counts. The excess at a vertex
is doubled, so one differing pair off the previous blocks uses at least
one unit. The lemma is independent of the field and of numerical cutoffs. -/
namespace Logic.Incidence

structure Ledger where
  hs : List Nat
  xs : List Nat
  a : Nat → Stage
  seed : Nat → Bool
  degree : Nat → Nat
  inside : Nat → Bool

namespace Ledger
variable (d : Ledger)

def hit : Mask := fun i => (d.a i).hit
def excess (x : Nat) := d.degree x - if d.inside x then 0 else 2
def b (i : Nat) := (d.a i).b
def w (i : Nat) := (d.a i).loss d.xs
def t (i : Nat) := (d.a i).credit
def g (i : Nat) := (d.a i).hits d.xs
def s (i : Nat) := size d.xs (d.a i).s

structure Plan : Prop where
  nd : d.hs.Nodup
  stuck : ∀ i ∈ d.hs, d.b i ≤ amount d.xs (fun x => bit (meet d.hs d.hit d.seed i x))
  overlap : ∀ i ∈ d.hs, (d.a i).s = seen d.hs d.hit d.seed i
  includes : ∀ i ∈ d.hs, ∀ x ∈ d.xs, (d.a i).hit x = true →
    earlier d.hs d.hit i x = true → (d.a i).early x = true

structure Legal : Prop extends Plan d where
  stages : ∀ i ∈ d.hs, (d.a i).Legal d.xs
  third : ∀ i ∈ d.hs, ∀ x ∈ d.xs, (d.a i).fresh x = true →
    d.inside x = false ∧ 3 ≤ d.degree x

variable {d}

theorem firstOnly (L : d.Legal) {x i j : Nat} (hx : x ∈ d.xs)
    (hi : i ∈ d.hs) (hj : j ∈ d.hs) (lt : i < j)
    (fi : (d.a i).fresh x = true) (fj : (d.a j).fresh x = true) : False := by
  simp only [Stage.fresh, Bool.and_eq_true, Bool.not_eq_true'] at fi fj
  have early : earlier d.hs d.hit j x = true :=
    List.any_eq_true.mpr ⟨i,hi,by simp [hit,lt,fi.1.1.1.1]⟩
  have := L.includes j hj x hx fj.1.1.1.1 early
  simp [fj.1.1.1.2] at this

theorem charge (L : d.Legal) :
    amount d.hs d.g ≤ amount d.xs d.excess := by
  unfold g Stage.hits size
  rw [transpose d.hs d.xs]
  apply cmp
  intro x hx
  have uniq : amount d.hs (fun i => bit ((d.a i).fresh x)) ≤ 1 := by
    apply isolated L.nd
    intro i hi j hj fi fj
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · exact False.elim (firstOnly L hx hi hj lt fi fj)
    · exact eq
    · exact False.elim (firstOnly L hx hj hi gt fj fi)
  by_cases receives : ∃ i ∈ d.hs, (d.a i).fresh x = true
  · obtain ⟨i,hi,fi⟩ := receives
    obtain ⟨out,deg⟩ := L.third i hi x hx fi
    rw [excess,out]
    simp only [Bool.false_eq_true,if_false]
    omega
  · have zero : amount d.hs (fun i => bit ((d.a i).fresh x)) =
        amount d.hs (fun _ => 0) := by
      apply same
      intro i hi
      cases e : (d.a i).fresh x
      · rfl
      · exact False.elim (receives ⟨i,hi,e⟩)
    rw [zero,zeros]
    exact Nat.zero_le _

theorem combined (L : d.Legal) :
    50 * amount d.hs d.t ≤ amount d.hs d.w + amount d.xs d.excess := by
  have budgets : 10000 * amount d.hs d.t ≤ amount d.hs d.b := by
    rw [← scale]
    exact cmp fun i hi => (L.stages i hi).positive
  have total : amount d.hs d.b ≤ 2 * amount d.hs d.s := by
    have a := contact_sum L.nd d.b L.stuck
    have e : amount d.hs d.s =
        amount d.hs (fun i => amount d.xs (fun x => bit (seen d.hs d.hit d.seed i x))) := by
      apply same
      intro i hi
      rw [s,L.overlap i hi]
      rfl
    rwa [e]
  have result : amount d.hs d.s ≤ 100 * (amount d.hs d.w + amount d.hs d.g) := by
    rw [← add,← scale]
    exact cmp fun i hi => Stage.bound (L.stages i hi)
  have := charge L
  omega

theorem no_external (L : d.Legal) {da dy : Nat}
    (account : 2*dy + amount d.hs d.w + amount d.xs d.excess ≤
                2*da + 2 * amount d.hs d.t)
    (strong : da < dy) : False := by
  have := combined L
  omega

end Ledger
end Logic.Incidence
