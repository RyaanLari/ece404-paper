import Std

/-!
Complementing the input of a product of controlled-Z gates.

A graph is an edge list on natural-number labels. An edge contributes a
negative sign if both endpoint bits are true. XOR combines sign exponents.
The results allow repeated edges and count a self-loop twice in the degree.
-/
namespace ECE404
namespace Complement

abbrev Edge := Nat × Nat
abbrev Bits := Nat → Bool

def parity {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ parity f as

def odd (n : Nat) : Bool := decide (n % 2 = 1)

def degree (es : List Edge) (v : Nat) : Nat :=
  es.countP (fun e => e.1 == v) + es.countP (fun e => e.2 == v)

def phase (es : List Edge) (x : Bits) : Bool :=
  parity (fun e : Edge => x e.1 && x e.2) es

def sign (es : List Edge) (x : Bits) : Int :=
  if phase es x then -1 else 1

private theorem odd_add (n m : Nat) : odd (n + m) = (odd n ^^ odd m) := by
  unfold odd
  apply Bool.eq_iff_iff.mpr
  by_cases hn : n % 2 = 1 <;> by_cases hm : m % 2 = 1 <;>
    simp [hn, hm] <;> omega

private theorem parity_count {α : Type} (f : α → Bool) (xs : List α) :
    parity f xs = odd (xs.countP f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity, ih, List.countP_cons, odd_add, Bool.xor_comm]
    cases h : f a <;> rfl

private theorem parity_xor {α : Type} (f g : α → Bool) (xs : List α) :
    parity (fun a => f a ^^ g a) xs = (parity f xs ^^ parity g xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [parity, ih, Bool.xor_assoc]
    rw [Bool.xor_left_comm (g a)]

private theorem parity_congr {α : Type} {f g : α → Bool} {xs : List α}
    (h : ∀ a ∈ xs, f a = g a) : parity f xs = parity g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [parity, parity, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

private theorem parity_false {α : Type} (xs : List α) :
    parity (fun _ => false) xs = false := by
  induction xs <;> simp_all [parity]

private theorem parity_point (vs : List Nat) (x : Bits) (a : Nat)
    (hd : vs.Nodup) (ha : a ∈ vs) :
    parity (fun v => x v && (a == v)) vs = x a := by
  induction vs with
  | nil => simp at ha
  | cons b vs ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ha with h | h
    · subst b
      have hzero : ∀ v ∈ vs, (x v && (a == v)) = (fun _ => false) v := by
        intro v hv
        have hne : a ≠ v := by rintro rfl; exact hb hv
        simp [hne]
      rw [parity, parity_congr hzero, parity_false]
      simp
    · have hne : a ≠ b := by rintro rfl; exact hb h
      have hz : (a == b) = false := by simp [hne]
      simp [parity, hz, ih ht h]

/-- Each selected vertex contributes once per incident endpoint, modulo two. -/
theorem endpoint_parity (vs : List Nat) (es : List Edge) (x : Bits)
    (hd : vs.Nodup) (hc : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    parity (fun e : Edge => x e.1 ^^ x e.2) es =
    parity (fun v => x v && odd (degree es v)) vs := by
  induction es with
  | nil => simp [degree, odd, parity, parity_false]
  | cons e es ih =>
    obtain ⟨h1, h2⟩ := hc e (by simp)
    have step (v : Nat) : odd (degree (e :: es) v) =
        ((e.1 == v) ^^ (e.2 == v) ^^ odd (degree es v)) := by
      simp only [degree, ← parity_count, odd_add, parity, Bool.xor_assoc]
      rw [Bool.xor_left_comm (parity (fun p : Edge => p.1 == v) es)]
    simp only [step, Bool.and_xor_distrib_left, parity_xor, parity,
      ih (fun b hb => hc b (List.mem_cons_of_mem e hb)), parity_point vs x e.1 hd h1,
      parity_point vs x e.2 hd h2]

private theorem flip_and (a b : Bool) :
    ((!a) && (!b)) = (true ^^ ((a ^^ b) ^^ (a && b))) := by
  cases a <;> cases b <;> rfl

/-- Complementing all bits adds the parity of the edge count and of the
selected vertices' degrees to the original exponent. -/
theorem phase_complement (vs : List Nat) (es : List Edge) (x : Bits)
    (hd : vs.Nodup) (hc : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    phase es (fun v => !(x v)) =
    (odd es.length ^^ (parity (fun v => x v && odd (degree es v)) vs ^^ phase es x)) := by
  have edges : parity (fun _ => true) es = odd es.length := by
    rw [parity_count, List.countP_true]
  simp only [phase, flip_and, parity_xor, edges, endpoint_parity vs es x hd hc]

/-- The paper's sign rule for every graph satisfying the two parity
hypotheses. The exponent counts the set bits on the vertex list. -/
theorem sign_complement (vs : List Nat) (es : List Edge) (x : Bits)
    (hd : vs.Nodup) (hc : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs)
    (he : es.length % 2 = 0) (ho : ∀ v ∈ vs, degree es v % 2 = 1) :
    sign es (fun v => !(x v)) =
    (if (vs.countP x) % 2 = 1 then -1 else 1) * sign es x := by
  have eo : odd es.length = false := by simp [odd, he]
  have wt : parity (fun v => x v && odd (degree es v)) vs = parity x vs := by
    apply parity_congr
    intro v hv
    simp [odd, ho v hv]
  unfold sign
  rw [phase_complement vs es x hd hc, eo, Bool.false_xor, wt, parity_count]
  unfold odd
  cases h : phase es x <;> by_cases hw : vs.countP x % 2 = 1 <;> simp [hw]

end Complement
end ECE404
