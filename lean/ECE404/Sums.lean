import Std

/-! Integer sums and binary words used for the cut bound. -/
namespace ECE404.Dot

def isum {α : Type} (xs : List α) (f : α → Int) : Int := (xs.map f).sum

def form {α β : Type} (xs : List α) (ys : List β) (S : α → β → Int)
    (a : α → Int) (b : β → Int) :=
  isum ys (fun y => isum xs (fun x => a x * S x y) * b y)

abbrev Word (n : Nat) := Fin n → Bool

def consBit {n : Nat} (b : Bool) (x : Word n) : Word (n+1) := Fin.cases b x

def words : (n : Nat) → List (Word n)
  | 0 => [Fin.elim0]
  | n+1 => (words n).map (consBit false) ++ (words n).map (consBit true)

def pm (x : Bool) : Int := if x then -1 else 1

end ECE404.Dot
