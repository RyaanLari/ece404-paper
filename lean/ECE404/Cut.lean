import ECE404.Instance

/-!
The cut after site 17 has 18 rows and 20 columns. Arithmetic is over the
binary field, with XOR for addition and AND for multiplication. A certificate
of full row rank consists of 18 vectors whose dot products with the rows form
the identity. The kernel checks this identity against the edge list itself.
-/

namespace ECE404.Cut

open ECE404.Complement

/-- The adjacency row at i as a bit mask. Each incident edge toggles
the bit at its other endpoint. XOR accounts for edges modulo two. -/
private def neighbors (i : Nat) : List Edge → Nat
  | [] => 0
  | (u,v) :: es =>
    (if i == u then 2 ^ v else if i == v then 2 ^ u else 0) ^^^ neighbors i es

/-- Crossing adjacency. Column j denotes site 18 + j. -/
def crossing (i : Fin 18) (j : Fin 20) : Bool :=
  (neighbors i.val edges38).testBit (18 + j.val)

private theorem neighbors_parity (es : List Edge) (i j : Nat) :
    (neighbors i es).testBit j =
    parity (fun e : Edge => decide ((i = e.1 ∧ e.2 = j) ∨ (i = e.2 ∧ e.1 = j))) es := by
  induction es with
  | nil => simp [neighbors, parity]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    simp only [neighbors, Nat.testBit_xor, parity, ih]
    by_cases hu : i = u <;> by_cases hv : i = v
    · subst u v
      simp [Nat.testBit_two_pow]
    · subst u
      simp [hv, Nat.testBit_two_pow]
    · subst v
      simp [hu, Nat.testBit_two_pow]
    · simp [hu, hv]

/-- The bit-mask computation equals the parity of the undirected edge
count for each pair straddling this cut. -/
theorem crossing_parity (i : Fin 18) (j : Fin 20) :
    crossing i j = parity (fun e : Edge => decide
      ((i.val = e.1 ∧ e.2 = 18 + j.val) ∨ (i.val = e.2 ∧ e.1 = 18 + j.val))) edges38 :=
  neighbors_parity edges38 i.val (18 + j.val)

/-- The j-th entry of the row combination selected by x. -/
def pattern (x : Fin 18 → Bool) (j : Fin 20) : Bool :=
  parity (fun i => x i && crossing i j) (List.finRange 18)

/-- One 20-bit mask for each input coordinate. Bit 0 refers to site 18.
The masks are merely witnesses. Their construction need not be trusted. -/
private def dual (i : Fin 18) (j : Fin 20) : Bool :=
  let masks : List Nat := [
    0x4e3a0, 0xc8a79, 0x0ca88, 0xcacbe, 0x2206a, 0x88340,
    0x40bd1, 0xec618, 0xa08df, 0xca9eb, 0xc81bd, 0x8c156,
    0x4ea77, 0xec40a, 0x8840d, 0x4c87a, 0xe8c6e, 0x48640]
  (masks.get i).testBit j.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem dual_eq : ∀ i k : Fin 18,
    parity (fun j => crossing i j && dual k j) (List.finRange 20) = (k == i) := by
  decide +kernel

private theorem zero_sum {α : Type} (xs : List α) :
    parity (fun _ => false) xs = false := by
  induction xs <;> simp_all [parity]

private theorem xor_sum {α : Type} (f g : α → Bool) (xs : List α) :
    parity (fun a => f a ^^ g a) xs = (parity f xs ^^ parity g xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (g a)]

private theorem factor {α : Type} (c : Bool) (f : α → Bool) (xs : List α) :
    parity (fun a => c && f a) xs = (c && parity f xs) := by
  cases c <;> simp [zero_sum]

/-- Taking a dot product with a fixed dual vector distributes over
the selected rows. The identity certificate then picks out coordinate k. -/
private theorem expand (x : Fin 18 → Bool) (k : Fin 18) (rows : List (Fin 18)) :
    parity (fun j => parity (fun i => x i && crossing i j) rows && dual k j)
        (List.finRange 20) =
    parity (fun i => x i && (k == i)) rows := by
  induction rows with
  | nil => simp only [parity, Bool.false_and, zero_sum]
  | cons i rows ih =>
    simp only [parity, Bool.and_xor_distrib_right, xor_sum, ih, Bool.and_assoc, factor, dual_eq]

private theorem point (x : Fin 18 → Bool) (k : Fin 18) (rows : List (Fin 18))
    (hd : rows.Nodup) :
    parity (fun i => x i && (k == i)) rows = (x k && decide (k ∈ rows)) := by
  induction rows with
  | nil => simp [parity]
  | cons i rows ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hd
    rw [parity, ih ht]
    by_cases h : k = i
    · subst k
      simp [hi]
    · simp [h, beq_eq_false_iff_ne.mpr h]

/-- Read input bit k by taking a binary dot product with the k-th mask. -/
def recover (y : Fin 20 → Bool) (k : Fin 18) : Bool :=
  parity (fun j => y j && dual k j) (List.finRange 20)

/-- Applying the right inverse recovers every input bit for any row combination. -/
theorem recover_pattern (x : Fin 18 → Bool) : recover (pattern x) = x := by
  have hd : (List.finRange 18).Nodup := by decide +kernel
  have hm : ∀ k : Fin 18, k ∈ List.finRange 18 := by decide +kernel
  funext k
  unfold recover pattern
  rw [expand, point x k _ hd]
  simp [hm k]

/-- All 18 rows are independent over the binary field. Two combinations
produce the same 20 bits only if all their coefficients agree. -/
theorem cut18_injective (x y : Fin 18 → Bool) (h : pattern x = pattern y) : x = y := by
  calc
    x = recover (pattern x) := (recover_pattern x).symm
    _ = recover (pattern y) := congrArg recover h
    _ = y := recover_pattern y

end ECE404.Cut
