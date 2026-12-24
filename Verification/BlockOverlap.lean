import BlockSums

/-! A point can be missed just once when its incident blocks enter in order.
The lower bound on overlap remains true for unequal thresholds. -/
namespace Logic.Incidence

abbrev Mask := Nat → Nat → Bool

def earlier (hs : List Nat) (hit : Mask) (i x : Nat) : Bool :=
  hs.any (fun j => decide (j < i) && hit j x)

def old (hs : List Nat) (hit : Mask) (base : Nat → Bool) (i x : Nat) : Bool :=
  base x || earlier hs hit i x

def seen (hs : List Nat) (hit : Mask) (base : Nat → Bool) (i x : Nat) : Bool :=
  hit i x && old hs hit base i x

def meet (hs : List Nat) (hit : Mask) (base : Nat → Bool) (i x : Nat) : Bool :=
  hit i x && (base x || hs.any (fun j => decide (j ≠ i) && hit j x))

variable {hs xs : List Nat} {hit : Mask} {base : Nat → Bool}

theorem before {i j x : Nat} (mem : i ∈ hs) (lt : i < j) (atI : hit i x = true) :
    old hs hit base j x = true := by
  rw [old, Bool.or_eq_true]
  right
  exact List.any_eq_true.mpr ⟨i,mem,by simp [lt,atI]⟩

theorem point_contact (nd : hs.Nodup) (hit : Mask) (base : Nat → Bool) (x : Nat) :
    amount hs (fun i => bit (meet hs hit base i x)) ≤
      2 * amount hs (fun i => bit (seen hs hit base i x)) := by
  let unseen := fun i => hit i x && !old hs hit base i x
  have unique : amount hs (fun i => bit (unseen i)) ≤ 1 := by
    apply isolated nd
    intro i hi j hj u v
    simp only [unseen, Bool.and_eq_true, Bool.not_eq_true'] at u v
    rcases Nat.lt_trichotomy i j with a|a|a
    · have p := before (base := base) hi a u.1
      simp [v.2] at p
    · exact a
    · have p := before (base := base) hj a v.1
      simp [u.2] at p
  have one : amount hs (fun i => bit (meet hs hit base i x)) ≤
      amount hs (fun i => bit (seen hs hit base i x)) +
      amount hs (fun i => bit (unseen i)) := by
    rw [← add]
    apply cmp
    intro i _
    unfold meet seen
    unfold unseen
    cases hit i x <;> cases old hs hit base i x <;> simp <;>
      try (unfold bit; split <;> omega)
  by_cases touch : ∃ i ∈ hs, meet hs hit base i x = true
  · have plus : 0 < amount hs (fun i => bit (seen hs hit base i x)) := by
      obtain ⟨i,hi,a⟩ := touch
      simp only [meet, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
        decide_eq_true_eq] at a
      rcases a with ⟨p,q|⟨j,hj,r,t⟩⟩
      · apply atLeast hi
        simp [seen,old,p,q]
      · rcases Nat.lt_or_gt_of_ne r with g|g
        · apply atLeast hi
          rw [seen,p,before hj g t]; rfl
        · apply atLeast hj
          rw [seen,t,before hi g p]; rfl
    omega
  · have zero : amount hs (fun i => bit (meet hs hit base i x)) =
        amount hs (fun _ => 0) := by
      apply same
      intro i hi
      cases e : meet hs hit base i x
      · rfl
      · exact False.elim (touch ⟨i,hi,e⟩)
    rw [zero,zeros]
    exact Nat.zero_le _

theorem contact_sum (nd : hs.Nodup) (b : Nat → Nat)
    (stuck : ∀ i ∈ hs, b i ≤ amount xs (fun x => bit (meet hs hit base i x))) :
    amount hs b ≤ 2 * amount hs (fun i => amount xs (fun x => bit (seen hs hit base i x))) := by
  apply Nat.le_trans (cmp stuck)
  rw [transpose hs xs,transpose hs xs,← scale]
  exact cmp fun x _ => point_contact nd hit base x

end Logic.Incidence
