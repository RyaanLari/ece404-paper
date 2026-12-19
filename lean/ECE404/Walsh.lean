import ECE404.Sums
import ECE404.Complement

/-!
Walsh character orthogonality, using a recursive enumeration of binary words.
Pairing the two possible leading bits cancels unequal leading labels.
When the leading labels agree, both copies contribute the same sum.
-/
namespace ECE404.Walsh
open ECE404.Dot ECE404.Complement
open Classical

/-- Character with label a, evaluated at x. -/
def chi {n : Nat} (a x : Word n) : Int :=
  pm (parity (fun j => a j && x j) (List.finRange n))

private theorem cons_inj {n : Nat} {b : Bool} {x y : Word n}
    (h : consBit b x = consBit b y) : x = y := by
  funext i
  simpa [consBit] using congrFun h i.succ

/-- The two branches have different leading bits and each preserves distinct tails. -/
theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    unfold List.Nodup at *
    rw [words, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨ih.imp (fun h e => h (cons_inj e)), ih.imp (fun h e => h (cons_inj e)), ?_⟩
    intro a ha b hb eq
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simpa [consBit] using congrFun eq 0

private theorem parity_map {α β : Type} (f : β → Bool) (g : α → β) (xs : List α) :
    parity f (xs.map g) = parity (fun x => f (g x)) xs := by
  induction xs <;> simp_all [parity]

private def tail {n : Nat} (a : Word (n+1)) : Word n := fun i => a i.succ

/-- Every binary word occurs in the recursive enumeration. -/
theorem mem_words {n : Nat} (x : Word n) : x ∈ words n := by
  induction n with
  | zero =>
    have e : x = Fin.elim0 := by funext j; exact Fin.elim0 j
    simp [words, e]
  | succ n ih =>
    have e : consBit (x 0) (tail x) = x := by
      funext i
      exact Fin.cases (by simp [consBit]) (fun j => by simp [consBit, tail]) i
    have h := List.mem_map_of_mem (f := consBit (x 0)) (ih (tail x))
    rw [e] at h
    rw [words, List.mem_append]
    cases hb : x 0
    · exact Or.inl (by simpa [hb] using h)
    · exact Or.inr (by simpa [hb] using h)

private theorem chi_cons {n : Nat} (a : Word (n+1)) (x : Word n) (b : Bool) :
    chi a (consBit b x) = pm (a 0 && b) * chi (tail a) x := by
  have pm_xor (c d : Bool) : pm (c ^^ d) = pm c * pm d := by
    cases c <;> cases d <;> rfl
  simp only [chi, List.finRange_succ, parity, parity_map, consBit,
    Fin.cases_zero, Fin.cases_succ, pm_xor, tail]

private theorem paired {n : Nat} (a b : Word (n+1)) (xs : List (Word n)) :
    isum (xs.map (consBit false) ++ xs.map (consBit true)) (fun x => chi a x * chi b x) =
    if a 0 = b 0 then 2 * isum xs (fun x => chi (tail a) x * chi (tail b) x) else 0 := by
  have appendSum (ys zs : List Int) : (ys ++ zs).sum = ys.sum + zs.sum := by
    induction ys <;> simp_all [Int.add_assoc]
  simp only [isum, List.map_append, appendSum, List.map_map, Function.comp_def, chi_cons]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb, pm, Int.neg_mul, Int.mul_neg] at ih ⊢ <;> omega

/-- The sum over all words is zero for two different character labels. -/
theorem orth {n : Nat} (a b : Word n) :
    isum (words n) (fun x => chi a x * chi b x) = if a = b then (2:Int)^n else 0 := by
  induction n with
  | zero =>
    have e : a = b := by funext j; exact Fin.elim0 j
    simp [words, isum, e, chi, parity, pm]
  | succ n ih =>
    have eq : a = b ↔ a 0 = b 0 ∧ tail a = tail b := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h, t⟩
        funext i
        exact Fin.cases h (fun j => congrFun t j) i
    rw [words, paired, ih, Int.pow_succ]
    by_cases h : a 0 = b 0 <;> by_cases t : tail a = tail b <;> simp [eq, h, t, Int.mul_comm]

end ECE404.Walsh
