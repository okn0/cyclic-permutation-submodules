import BlockAccount

/-!
Only equations with one or two incident nonzero coefficients are needed
for the excess estimate. Encode the two sides with opposite signs, using
the same zero-preserving coding at each edge. The cancellation argument
works even if an edge sign has been applied to both incident coefficients.
-/
namespace Logic.Incidence
namespace Stage

def remaining (a : Stage) (outside : Flag) (c : Nat) : Flag :=
  fun x k => outside x k && (a.u x k != c)

structure Minimal (a : Stage) (xs : List Nat) (outside : Flag) : Prop where
  oldZero : ∀ x ∈ xs, a.hit x = true → ∀ k, outside x k = false → a.u x k = 0
  shifts : ∀ c ∈ a.tags, volume xs a.hit (a.remaining outside 0) ≤
    volume xs a.hit (a.remaining outside c)

theorem minComparison {a : Stage} {xs : List Nat} {o : Flag} (m : a.Minimal xs o)
    (c : Nat) (hc : c ∈ a.tags) :
    volume xs a.hit (level a.u c) ≤ volume xs a.hit (level a.u 0) := by
  have h : volume xs a.hit (level a.u c) + volume xs a.hit (a.remaining o c) ≤
      volume xs a.hit (level a.u 0) + volume xs a.hit (a.remaining o 0) := by
    unfold volume
    rw [← add,← add]
    apply cmp
    intro x hx
    cases p : a.hit x with
    | false => simp [both,p]
    | true =>
      have side (k : Bool) : bit (level a.u c x k) + bit (a.remaining o c x k) ≤
          bit (level a.u 0 x k) + bit (a.remaining o 0 x k) := by
        cases eq : o x k with
        | false =>
          simp [level,remaining,eq,m.oldZero x hx p k eq,bit]
          split <;> omega
        | true =>
          simp only [level,remaining,eq,Bool.true_and,bit,beq_iff_eq,bne_iff_ne]
          repeat' split
          all_goals omega
      have r := side false
      have s := side true
      simp only [both,p,if_true]
      omega
  have := m.shifts c hc
  omega

end Stage
namespace Ledger.Rows

variable {d : Ledger} {r : Rows d} {α : Type} [Zero α] [Neg α] [Add α]

def active (r : Rows d) (x : Nat) := (r.around x).filter (r.used x)

theorem activeCount (l : r.Layout) {x : Nat} (hx : x ∈ d.xs) :
    d.degree x = (r.active x).length := by
  rw [l.usedCount x hx,active]
  generalize r.around x = xs
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases p : r.used x y <;> simp [p,ih,Nat.add_comm]

structure Coeff (r : Rows d) (v : Nat → Nat → α) (tag : Nat → Nat → α → Nat) : Prop where
  unit : ∀ a : α, a + 0 = a
  inv : ∀ a b : α, a + b = 0 → a = -b
  comm : ∀ a b : α, a + b = b + a
  negZero : -(0:α) = 0
  colourZero : ∀ x i, tag x i 0 = 0
  live : ∀ x ∈ d.xs, ∀ j ∈ r.active x, v x j ≠ 0
  absent : ∀ x ∈ d.xs, ∀ j ∈ r.around x, r.used x j = false → v x j = 0
  seedRow : ∀ x ∈ d.xs, d.seed x = true → d.inside x = false → r.active x ≠ []
  sum : ∀ x ∈ d.xs, d.inside x = false →
      ((r.active x).map (v x)).foldr (· + ·) 0 = 0
  old : ∀ i ∈ d.hs, ∀ x ∈ d.xs, (d.a i).hit x = true →
    d.inside x = true → (d.a i).early x = true
  left : ∀ i ∈ d.hs, ∀ x ∈ d.xs, (d.a i).hit x = true →
    (d.a i).early x = false → (d.a i).u x false = tag x i (v x (r.slot x i false))
  right : ∀ i ∈ d.hs, ∀ x ∈ d.xs, (d.a i).hit x = true →
    (d.a i).early x = false → (d.a i).u x true = tag x i (-(v x (r.slot x i true)))

variable {v : Nat → Nat → α} {tag : Nat → Nat → α → Nat}

theorem twice (l : r.Layout) (p : r.Coeff v tag)
    (x : Nat) (hx : x ∈ d.xs) (seed : d.seed x = true) (out : d.inside x = false) :
    2 ≤ d.degree x := by
  have s := p.sum x hx out
  rw [activeCount l hx]
  cases q : r.active x with
  | nil => exact False.elim (p.seedRow x hx seed out q)
  | cons j js =>
    cases js with
    | nil =>
      rw [q] at s
      have h := p.live x hx j (by simp [q])
      simp [p.unit,h] at s
    | cons => simp

theorem pairCancel (p : r.Coeff v tag) {x : Nat} (hx : x ∈ d.xs) (out : d.inside x = false)
    {j k : Nat} (m : j ∈ r.active x) (n : k ∈ r.active x)
    (diff : j ≠ k) (h : (r.active x).length < 3) : v x j = -(v x k) := by
  have s := p.sum x hx out
  have eq : r.active x = [j,k] ∨ r.active x = [k,j] := by
    generalize r.active x = zs at *
    cases zs with
    | nil => simp at m
    | cons a zs =>
      cases zs with
      | nil =>
        simp at m n
        exact False.elim (diff (m.trans n.symm))
      | cons b zs =>
        cases zs with
        | nil =>
          simp at m n
          rcases m with rfl|rfl <;> rcases n with rfl|rfl <;> simp_all
        | cons => simp at h; omega
  apply p.inv
  rcases eq with e|e
  · simpa [e,p.unit] using s
  · rw [p.comm]
    simpa [e,p.unit] using s

theorem third (l : r.Layout) (p : r.Coeff v tag) (i : Nat) (hi : i ∈ d.hs)
    (x : Nat) (hx : x ∈ d.xs) (f : (d.a i).fresh x = true) :
    d.inside x = false ∧ 3 ≤ d.degree x := by
  simp only [Stage.fresh,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at f
  obtain ⟨⟨⟨⟨hit,no⟩,a⟩,b⟩,ne⟩ := f
  have out : d.inside x = false := by
    cases q : d.inside x with
    | false => rfl
    | true => have := p.old i hi x hx hit q; simp [no] at this
  have left := p.left i hi x hx hit no
  have right := p.right i hi x hx hit no
  have mem (k : Bool) : r.slot x i k ∈ r.active x := by
    have t := l.through x hx i hi hit k
    apply List.mem_filter.mpr
    refine ⟨t,?_⟩
    cases e : r.used x (r.slot x i k) with
    | true => rfl
    | false =>
      have h := p.absent x hx _ t e
      cases k with
      | false => simp [left,h,p.colourZero] at a
      | true => simp [right,h,p.negZero,p.colourZero] at b
  refine ⟨out,?_⟩
  rw [activeCount l hx]
  apply Nat.le_of_not_gt
  intro lt
  have mismatch := pairCancel p hx out (mem false) (mem true) (l.two x hx i hi hit) lt
  exact ne (by rw [left,right,mismatch])

theorem noSupport (plan : d.Plan) (l : r.Layout) (p : r.Coeff v tag)
    (geo : ∀ i ∈ d.hs, (d.a i).Geometry d.xs)
    (minimal : ∀ i ∈ d.hs, ∃ o, (d.a i).Minimal d.xs o)
    {da dy pa : Nat}
    (oldDef : 2*da + amount d.xs r.oldCount = 2*anchors (d:=d) + 2*pa)
    (newDef : 2*dy + amount d.xs r.count =
      2*points (d:=d) + 2*(pa + amount d.hs d.t)) (strong : da < dy) : False := by
  have stages : ∀ i ∈ d.hs, (d.a i).Legal d.xs := by
    intro i hi
    obtain ⟨o,m⟩ := minimal i hi
    exact ⟨geo i hi,Stage.minComparison m⟩
  exact impossible (r := r) ⟨plan,stages,third l p⟩ ⟨l,twice l p⟩ oldDef newDef strong

end Ledger.Rows
end Logic.Incidence
