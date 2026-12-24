import BlockLocal

/-!
Predimension accounting without a balance-inequality hypothesis.

For x in the preclosure Y we list the distinct rows of Y through x.
A marked incidence belongs to A or to the exterior support F. A new
incidence at a block is one of its two unpaid rows, so it is neither
marked nor in an earlier block. These are local, pointwise conditions.
-/

namespace Logic.Incidence.Ledger

structure Rows (d : Ledger) where
  around : Nat → List Nat
  base : Nat → Nat → Bool
  used : Nat → Nat → Bool
  slot : Nat → Nat → Bool → Nat

namespace Rows
variable {d : Ledger} (r : Rows d)

def issue (x i : Nat) (k : Bool) :=
  (d.a i).hit x && !(d.a i).paid x k

def assigns (x i j : Nat) : Bool :=
  (issue (d := d) x i false && (r.slot x i false == j)) ||
  (issue (d := d) x i true && (r.slot x i true == j))

def oldCount (x : Nat) := amount (r.around x) (fun j => bit (r.base x j))
def count (x : Nat) := amount (r.around x) (fun _ => 1)
def points := amount d.xs (fun _ => 1)
def anchors := amount d.xs (fun x => bit (d.inside x))

structure Layout : Prop where
  nd : ∀ x ∈ d.xs, (r.around x).Nodup
  usedCount : ∀ x ∈ d.xs, d.degree x = amount (r.around x) (fun j => bit (r.used x j))
  disjoint : ∀ x ∈ d.xs, ∀ j ∈ r.around x, r.base x j = true → r.used x j = false
  through : ∀ x ∈ d.xs, ∀ i ∈ d.hs, (d.a i).hit x = true →
    ∀ k, r.slot x i k ∈ r.around x
  two : ∀ x ∈ d.xs, ∀ i ∈ d.hs, (d.a i).hit x = true →
    r.slot x i false ≠ r.slot x i true
  unmarked : ∀ x ∈ d.xs, ∀ i ∈ d.hs, ∀ k, issue (d := d) x i k = true →
    r.base x (r.slot x i k) = false ∧ r.used x (r.slot x i k) = false
  fresh : ∀ x ∈ d.xs, ∀ i ∈ d.hs, ∀ j ∈ d.hs, i < j → (d.a i).hit x = true →
    ∀ k l, issue (d := d) x j k = true → r.slot x j k ≠ r.slot x i l
  cover : ∀ x ∈ d.xs, d.seed x = false → ∃ i ∈ d.hs, (d.a i).hit x = true

structure Valid : Prop extends Layout r where
  double : ∀ x ∈ d.xs, d.seed x = true → d.inside x = false → 2 ≤ d.degree x

variable {r} {x i j : Nat}

theorem issuance (h : r.assigns x i j = true) :
    ∃ k, issue (d := d) x i k = true ∧ r.slot x i k = j := by
  simp only [assigns,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem notEarlier (V : r.Valid) (hx : x ∈ d.xs) {l : Nat}
    (hi : i ∈ d.hs) (hl : l ∈ d.hs) (lt : i < l)
    (p : r.assigns x i j = true) (q : r.assigns x l j = true) : False := by
  obtain ⟨k,hk,ek⟩ := issuance p
  obtain ⟨u,hu,eu⟩ := issuance q
  simp [issue] at hk
  exact V.fresh x hx i hi l hl lt hk.1 u k hu (eu.trans ek.symm)

theorem neverTwice (L : d.Legal) (V : r.Valid) (hx : x ∈ d.xs)
    (hj : j ∈ r.around x) :
    bit (r.base x j) + bit (r.used x j) +
      amount d.hs (fun i => bit (r.assigns x i j)) ≤ 1 := by
  have atmost : amount d.hs (fun i => bit (r.assigns x i j)) ≤ 1 := by
    apply isolated L.nd
    intro i hi l hl p q
    rcases Nat.lt_trichotomy i l with f|eq|g
    · exact False.elim (notEarlier V hx hi hl f p q)
    · exact eq
    · exact False.elim (notEarlier V hx hl hi g q p)
  by_cases any : ∃ i ∈ d.hs, r.assigns x i j = true
  · obtain ⟨i,hi,h⟩ := any
    obtain ⟨k,hk,e⟩ := issuance h
    have zero := V.unmarked x hx i hi k hk
    rw [e] at zero
    simpa [zero.1,zero.2] using atmost
  · have e : amount d.hs (fun i => bit (r.assigns x i j)) = amount d.hs (fun _ => 0) := by
      apply same
      intro i hi
      cases e : r.assigns x i j
      · rfl
      · exact False.elim (any ⟨i,hi,e⟩)
    rw [e,zeros]
    cases hb : r.base x j
    · cases r.used x j <;> decide
    · rw [V.disjoint x hx j hj hb]
      decide

theorem oneHit (xs : List Nat) (nd : xs.Nodup) (u : Nat) (a : Bool)
    (inRow : a = true → u ∈ xs) :
    amount xs (fun j => bit (a && (u == j))) = bit a := by
  cases a with
  | false => simp
  | true =>
    have pos := atLeast (f := fun j => true && (u == j)) (inRow rfl) (by simp)
    have upper : amount xs (fun j => bit (true && (u == j))) ≤ 1 := by
      apply isolated nd
      intro y _ z _ p q
      simp at p q
      exact p.symm.trans q
    rw [bitT]
    omega

theorem atBlock (V : r.Valid) (hx : x ∈ d.xs) (hi : i ∈ d.hs) :
    amount (r.around x) (fun j => bit (r.assigns x i j)) +
      both (d.a i).hit (d.a i).paid x = 2 * bit ((d.a i).hit x) := by
  have use (k) := oneHit _ (V.nd x hx) (r.slot x i k) (issue (d := d) x i k) (by
    intro a
    simp [issue] at a
    exact V.through x hx i hi a.1 k)
  have f (j : Nat) : bit (r.assigns x i j) =
      bit (issue (d := d) x i false && (r.slot x i false == j)) +
      bit (issue (d := d) x i true && (r.slot x i true == j)) := by
    unfold assigns
    cases a : issue (d := d) x i false <;> cases b : issue (d := d) x i true <;>
      simp only [Bool.false_and, Bool.true_and,Bool.false_or,Bool.or_false,
        bitF,Nat.add_zero,Nat.zero_add] <;> try rfl
    simp [issue] at a
    have diff := V.two x hx i hi a.1
    by_cases t : r.slot x i false = j
    · have n : r.slot x i true ≠ j := fun e => diff (t.trans e.symm)
      simp [beq_eq_false_iff_ne.mpr n]
    · simp [beq_eq_false_iff_ne.mpr t]
  rw [same (fun j _ => f j),add,use false,use true]
  unfold issue both
  cases (d.a i).hit x <;> cases (d.a i).paid x true <;> cases (d.a i).paid x false <;> decide

theorem spent (L : d.Legal) (V : r.Valid) (hx : x ∈ d.xs) :
    r.oldCount x + d.degree x +
      amount d.hs (fun i => amount (r.around x) (fun j => bit (r.assigns x i j))) ≤ r.count x := by
  unfold oldCount count
  rw [V.usedCount x hx,transpose d.hs (r.around x),← add,← add]
  apply cmp
  exact fun _ hj => neverTwice L V hx hj

def born (x i : Nat) : Bool := (d.a i).hit x && !(d.a i).s x

theorem first (L : d.Legal) (V : r.Valid) (hx : x ∈ d.xs) (h : d.seed x = false) :
    0 < amount d.hs (fun i => bit (born (d := d) x i)) := by
  let xs := d.hs.filter (fun j => d.hit j x)
  obtain ⟨j,hj,p⟩ := V.cover x hx h
  have mem : j ∈ xs := List.mem_filter.mpr ⟨hj,p⟩
  cases eq : xs.min? with
  | none =>
    rw [List.min?_eq_none_iff.mp eq] at mem
    simp at mem
  | some i =>
    obtain ⟨m,f⟩ := List.min?_eq_some_iff.mp eq
    obtain ⟨hi,q⟩ := List.mem_filter.mp m
    have no : earlier d.hs d.hit i x = false := by
      cases e : earlier d.hs d.hit i x with
      | false => rfl
      | true =>
        obtain ⟨k,hk,t⟩ := List.any_eq_true.mp e
        simp only [Bool.and_eq_true,decide_eq_true_eq] at t
        have := f k (List.mem_filter.mpr ⟨hk,t.2⟩)
        omega
    apply atLeast hi
    change d.hit i x = true at q
    simp [born, L.overlap i hi,seen,old,h,no,hit] at q ⊢
    exact q

theorem costAt (L : d.Legal) (V : r.Valid) (hx : x ∈ d.xs) (hi : i ∈ d.hs) :
    amount (r.around x) (fun j => bit (r.assigns x i j)) =
      (d.a i).gap x + 2 * bit (born (d := d) x i) := by
  have q := atBlock V hx hi
  unfold Stage.gap born
  cases e : (d.a i).hit x with
  | false =>
    have outside : (d.a i).s x = false := by
      cases s : (d.a i).s x with
      | false => rfl
      | true => have := (L.stages i hi).located x hx s; simp [e] at this
    simp [e, outside] at q ⊢
    omega
  | true =>
    rw [e,bitT] at q
    cases s : (d.a i).s x with
    | true => simp; omega
    | false =>
      have never (k) : (d.a i).paid x k = false := by
        cases u : (d.a i).paid x k with
        | false => rfl
        | true => have := (L.stages i hi).charged x hx e k u; simp [s] at this
      simp [both,e,never] at q ⊢
      omega

theorem localCost (L : d.Legal) (V : r.Valid) (hx : x ∈ d.xs) :
    2*1 + r.oldCount x + d.excess x + amount d.hs (fun i => (d.a i).gap x)
       ≤ 2*bit (d.inside x) + r.count x := by
  have budget := spent L V hx
  rw [same (fun i hi => costAt L V hx hi),add,scale] at budget
  unfold excess
  cases ins : d.inside x with
  | true => simp; omega
  | false =>
    simp only [Bool.false_eq_true,if_false,bitF]
    cases seed : d.seed x with
    | false => have := first L V hx seed; omega
    | true => have := V.double x hx seed ins; omega

theorem account (L : d.Legal) (V : r.Valid) {da dy pa : Nat}
    (oldDef : 2*da + amount d.xs r.oldCount = 2*anchors (d:=d) + 2*pa)
    (newDef : 2*dy + amount d.xs r.count =
      2*points (d:=d) + 2*(pa + amount d.hs d.t)) :
    2*dy + amount d.hs d.w + amount d.xs d.excess ≤
      2*da + 2 * amount d.hs d.t := by
  have h := cmp (fun x hx => localCost L V (x := x) hx)
  rw [add,add,add,scale,transpose d.xs d.hs,add,scale] at h
  change 2 * points (d:=d) + amount d.xs r.oldCount + amount d.xs d.excess +
    amount d.hs d.w ≤ 2 * anchors (d:=d) + amount d.xs r.count at h
  omega

theorem impossible (L : d.Legal) (V : r.Valid) {da dy pa : Nat}
    (oldDef : 2*da + amount d.xs r.oldCount = 2*anchors (d:=d) + 2*pa)
    (newDef : 2*dy + amount d.xs r.count =
      2*points (d:=d) + 2*(pa + amount d.hs d.t)) (strong : da < dy) : False :=
  no_external L (account L V oldDef newDef) strong

end Rows
end Logic.Incidence.Ledger
