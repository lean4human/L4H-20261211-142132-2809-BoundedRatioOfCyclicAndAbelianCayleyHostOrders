import Mathlib

def wishpool_target_prop : Prop :=
  let isHost := fun (n : ℕ) (G : SimpleGraph (Fin n)) (A : Type)
      (addGroup : AddCommGroup A) =>
    letI : AddCommGroup A := addGroup
    ∃ (S : Set A) (f : Fin n → A),
      0 ∉ S ∧
      (∀ x ∈ S, -x ∈ S) ∧
      Function.Injective f ∧
      (∀ u v : Fin n, G.Adj u v ↔ f u - f v ∈ S)
  let abelianOrders := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    {m : ℕ | ∃ (A : Type) (addGroup : AddCommGroup A),
      Finite A ∧ Nat.card A = m ∧ isHost n G A addGroup}
  let cyclicOrders := fun (n : ℕ) (G : SimpleGraph (Fin n)) =>
    {m : ℕ | 0 < m ∧ isHost n G (ZMod m) inferInstance}
  ∃ C : ℕ, 0 < C ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ∃ a b : ℕ,
        IsLeast (abelianOrders n G) a ∧
        IsLeast (cyclicOrders n G) b ∧
        b ≤ C * a
