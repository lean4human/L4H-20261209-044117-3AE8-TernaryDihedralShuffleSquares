import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-- The position read by a rotation or reflection of a half-word. -/
def TernaryDihedralShuffle.dihedralPosition {n : Nat}
    (g : DihedralGroup n) (i : Fin n) : Nat :=
  match g with
  | .r k => (k + (i.val : ZMod n)).val
  | .sr k => (-(k + (i.val : ZMod n))).val

/-- A Boolean assignment partitions all positions into two ordered subwords. -/
def TernaryDihedralShuffle.isDihedralShuffleSquare (word : List (Fin 3)) : Prop :=
  ∃ n : Nat, ∃ side : Fin word.length → Bool,
    let left := ((List.finRange word.length).filter side).map word.get
    let right := ((List.finRange word.length).filter (fun i => !side i)).map word.get
    left.length = n ∧ right.length = n ∧ ∃ g : DihedralGroup n,
      (∀ i : Fin n, left.getD i.val 0 = right.getD (dihedralPosition g i) 0) ∨
      (∀ i : Fin n, right.getD i.val 0 = left.getD (dihedralPosition g i) 0)

/-- Conjecture 2 in Grytczuk, Pawlik and Pleszczyński, arXiv:2308.13882v2. -/
def wishpool_target_prop : Prop :=
  ∀ word : List (Fin 3), (∀ a : Fin 3, Even (word.count a)) →
    TernaryDihedralShuffle.isDihedralShuffleSquare word
