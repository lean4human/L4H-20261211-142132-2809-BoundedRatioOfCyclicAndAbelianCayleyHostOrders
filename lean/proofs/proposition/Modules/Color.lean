import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace CyclicGap
open scoped Classical
open Finset Fintype Function
variable {V : Type} [Fintype V] [Add V] {k : ℕ}
abbrev Lists (V : Type) (k : ℕ) := (Fin k → V) × (Fin k → V) × (Fin k → V) × (Fin k → V)
def L (p : Lists V k) (ij : Fin k × Fin k) := p.1 ij.1 + p.2.2.1 ij.2
def R (p : Lists V k) (ij : Fin k × Fin k) := p.2.1 ij.1 + p.2.2.2 ij.2
def clash (p : Lists V k) (c : V → Bool) :=
  Injective (R p) ∧ (∀ i j, L p i ≠ R p j) ∧ ∀ i, c (L p i) = c (R p i)

theorem rarity (p : Lists V k) :
    Fintype.card {c : V → Bool // clash p c} ≤ 2^(Fintype.card V - k*k) := by
  classical
  by_cases h : Injective (R p)
  · let B := {v : V // v ∉ Set.range (R p)}
    let f : {c : V → Bool // clash p c} → B → Bool := fun c v => c.val v.val
    have inj : Injective f := by
      intro c d e
      apply Subtype.ext
      funext v
      by_cases t : v ∈ Set.range (R p)
      · obtain ⟨i,rfl⟩ := t
        rw [← c.property.2.2 i,← d.property.2.2 i]
        exact congrFun e ⟨L p i,fun ⟨j,r⟩ => c.property.2.1 i j r.symm⟩
      exact congrFun e ⟨v,t⟩
    have size : Fintype.card B = Fintype.card V - k*k := by
      have a := Fintype.card_congr (Equiv.ofInjective _ h)
      simp only [Fintype.card_prod,Fintype.card_fin] at a
      unfold B
      rw [Fintype.card_subtype_compl]
      exact congrArg (Fintype.card V - ·) a.symm
    simpa only [Fintype.card_fun,Fintype.card_bool,size] using Fintype.card_le_of_injective _ inj
  · have : IsEmpty {c : V → Bool // clash p c} := ⟨fun c => h c.property.1⟩
    simp

theorem coloring {d : ℕ} (size : Fintype.card V = 2^d)
    (k : ℕ) (small : k*k ≤ 2^d) (big : 4*d*k < k*k) :
    ∃ c : V → Bool, ∀ p : Lists V k, ¬ clash p c := by
  let bad := fun p : Lists V k => Finset.univ.filter (clash p)
  have bound (p : Lists V k) (_ : p ∈ Finset.univ) :
      (bad p).card ≤ 2^(Fintype.card V-k*k) := by
    simpa only [Fintype.card_subtype,bad] using rarity p
  apply Classical.byContradiction
  intro g
  have h := not_exists.mp g
  have sub : (Finset.univ : Finset (V → Bool)) ⊆ Finset.univ.biUnion bad := by
    intro c _
    obtain ⟨p,e⟩ := not_forall.mp (h c)
    have e := not_not.mp e
    exact mem_biUnion.mpr ⟨p,mem_univ _,mem_filter.mpr ⟨mem_univ _,e⟩⟩
  have z := (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ bound)
  simp only [Finset.card_univ, Lists, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool,size,← pow_mul,← pow_add] at z
  have t : d*k+(d*k+(d*k+d*k))+(2^d-k*k) < 2^d := by
    rw [show 4*d*k = 4*(d*k) by ring] at big
    omega
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) t).not_ge z
end CyclicGap
