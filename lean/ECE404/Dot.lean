import ECE404.Sums

/-!
An integer form of the Cauchy–Schwarz bound for a sign matrix with
orthogonal rows. Everything is expressed using finite sums. In particular
the result needs no assumptions about singular value decompositions.
-/

namespace ECE404.Dot

variable {α β : Type}

private theorem next (x : α) (xs : List α) (f : α → Int) :
    isum (x :: xs) f = f x + isum xs f := by simp [isum]

theorem isum_add (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    simp only [next, ih]
    ac_rfl

theorem isum_mul_left (xs : List α) (c : Int) (f : α → Int) :
    isum xs (fun x => c * f x) = c * isum xs f := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [next, ih, Int.mul_add]

theorem isum_mul_right (xs : List α) (f : α → Int) (c : Int) :
    isum xs (fun x => f x * c) = isum xs f * c := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih => simp only [next, ih, Int.add_mul]

theorem isum_zero (xs : List α) : isum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [next, ih, Int.zero_add]

theorem isum_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    isum xs (fun x => isum ys (f x)) =
    isum ys (fun y => isum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    change 0 = isum ys (fun _ => 0)
    exact (isum_zero ys).symm
  | cons x xs ih => simp only [next, ih, isum_add]

theorem isum_le (xs : List α) (f g : α → Int) (h : ∀ x, f x ≤ g x) :
    isum xs f ≤ isum xs g := by
  induction xs with
  | nil => simp [isum]
  | cons x xs ih =>
    rw [next, next]
    exact Int.add_le_add (h x) ih

theorem isum_congr (xs : List α) (f g : α → Int) (h : ∀ x ∈ xs, f x = g x) :
    isum xs f = isum xs g := by
  unfold isum
  rw [List.map_congr_left h]

private theorem sq (x : Int) : x ^ 2 = x * x := by simp [Int.pow_succ]

/-- Rearrange the inequality (ad - bc)² ≥ 0. -/
private theorem pair (a b c d : Int) :
    (a*b)*(c*d) + (a*b)*(c*d) ≤ (a^2)*(d^2) + (b^2)*(c^2) := by
  have nonneg : 0 ≤ (a*d - b*c) * (a*d - b*c) := by
    rw [← Int.natAbs_mul_self]
    exact Int.ofNat_nonneg _
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at nonneg
  rw [show a*d*(a*d) = a^2*d^2 by simp only [sq]; ac_rfl,
      show b*c*(b*c) = b^2*c^2 by simp only [sq]; ac_rfl,
      show b*c*(a*d) = a*b*(c*d) by ac_rfl,
      show a*d*(b*c) = a*b*(c*d) by ac_rfl] at nonneg
  omega

/-- Sum the pairwise inequality over every ordered pair of positions. -/
theorem cauchy (ys : List β) (f g : β → Int) :
    isum ys (fun y => f y * g y) ^ 2 ≤
      isum ys (fun y => f y ^ 2) * isum ys (fun y => g y ^ 2) := by
  have aux : isum ys (fun y => isum ys (fun z =>
      f y * g y * (f z * g z) + f y * g y * (f z * g z))) ≤
      isum ys (fun y => isum ys (fun z =>
      f y ^ 2 * g z ^ 2 + g y ^ 2 * f z ^ 2)) :=
    isum_le _ _ _ fun y => isum_le _ _ _ fun z => pair (f y) (g y) (f z) (g z)
  simp only [isum_add, isum_mul_left, isum_mul_right] at aux
  rw [Int.mul_comm (isum ys (fun y => g y ^ 2))] at aux
  rw [sq]
  omega

private theorem select [DecidableEq α] (xs : List α) (x : α) (f : α → Int)
    (hd : xs.Nodup) :
    isum xs (fun z => if x = z then f z else 0) = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp [isum]
  | cons z xs ih =>
    obtain ⟨hz,ht⟩ := List.nodup_cons.mp hd
    rw [next, ih ht]
    by_cases h : x = z
    · subst z
      simp [hz]
    · simp [h]

/-- The dot product with a single row selects its coefficient times m. -/
private theorem project [DecidableEq α] (xs : List α) (ys : List β)
    (S : α → β → Int) (a : α → Int) (hd : xs.Nodup) (m : Int)
    (orth : ∀ x z, isum ys (fun y => S x y * S z y) = if x = z then m else 0)
    (x : α) (hx : x ∈ xs) :
    isum ys (fun y => S x y * isum xs (fun z => a z * S z y)) = a x * m := by
  simp only [← isum_mul_left]
  rw [isum_swap ys xs (fun y z => S x y * (a z * S z y))]
  calc
    _ = isum xs (fun z => if x = z then a z * m else 0) := by
      refine isum_congr _ _ _ fun z _ => ?_
      simp only [Int.mul_left_comm (S x _) (a z), isum_mul_left, orth]
      split <;> simp
    _ = a x * m := by rw [select xs x (fun z => a z * m) hd, if_pos hx]

/-- With orthogonal rows of squared length m, the squared length of a
    weighted sum of those rows is m times the sum of the squared weights. -/
theorem orthogonal_energy [DecidableEq α] (xs : List α) (ys : List β)
    (S : α → β → Int) (a : α → Int) (hd : xs.Nodup) (m : Int)
    (orth : ∀ x z, isum ys (fun y => S x y * S z y) = if x = z then m else 0) :
    isum ys (fun y => isum xs (fun x => a x * S x y) ^ 2) =
      m * isum xs (fun x => a x ^ 2) := by
  let t (y : β) := isum xs (fun x => a x * S x y)
  calc
    _ = isum ys (fun y => isum xs (fun x => a x * S x y * t y)) := by
      simp only [sq, isum_mul_right, t]
    _ = isum xs (fun x => isum ys (fun y => a x * S x y * t y)) :=
      isum_swap ys xs (fun y x => a x * S x y * t y)
    _ = isum xs (fun x => m * a x ^ 2) := by
      refine isum_congr _ _ _ fun x hx => ?_
      simp only [Int.mul_assoc, isum_mul_left]
      rw [project xs ys S a hd m orth x hx, sq]
      ac_rfl
    _ = _ := isum_mul_left _ _ _

/-- Bound the bilinear form by the two squared norms and one row length. -/
theorem form_bound [DecidableEq α] (xs : List α) (ys : List β)
    (S : α → β → Int) (a : α → Int) (b : β → Int) (hd : xs.Nodup) (m : Int)
    (orth : ∀ x z, isum ys (fun y => S x y * S z y) = if x = z then m else 0) :
    form xs ys S a b ^ 2 ≤ m * isum xs (fun x => a x ^ 2) * isum ys (fun y => b y ^ 2) := by
  have h := cauchy ys (fun y => isum xs (fun x => a x * S x y)) b
  rw [orthogonal_energy xs ys S a hd m orth] at h
  exact h

end ECE404.Dot
