import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Data.Set.Card

noncomputable def gardenBases {α : Type} (M : Matroid α) (S : Set α) : ℕ :=
  {B : Set α | M.IsBase B ∧ S ⊆ B}.ncard

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (M : Matroid (Fin n)) (e f : Fin n),
    e ∈ M.E ∧ f ∈ M.E ∧ e ≠ f ∧
    gardenBases M {e} * gardenBases M {f} < gardenBases M {e, f} * gardenBases M ∅
