import Fiber
import Size
import Mathlib.Combinatorics.SimpleGraph.Basic
namespace CyclicGap
open Finset Function
open scoped Pointwise Classical
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V]
theorem obstruction {m k C : ℕ} [NeZero m]
    (f : V → ZMod m) (inj : Injective f)
    (two : ∀ u : V, u+u=0) (c : V → Bool) (hk : 0 < k)
    (avoid : ∀ p : Lists V k, ¬clash p c)
    (pres : ∀ u v w z, f u-f v = f w-f z → c (u+v) = c (w+z))
    (lim : m ≤ C*Fintype.card V) (large : 2*(5*k^3*C)^3 < Fintype.card V) : False := by
  have bound := (fiber f inj c hk avoid pres).trans (Nat.mul_le_mul_left _ lim)
  rw [← Nat.mul_assoc,← order f] at bound
  have t := growth (A:=graph f) (by exact ⟨_,mem_image_of_mem _ (mem_univ 0)⟩) bound
  rw [order] at t
  have b := (threefold f inj two).trans (Nat.mul_le_mul_left 2 t)
  rw [← Nat.mul_assoc] at b
  exact (Nat.mul_lt_mul_of_pos_right large (Fintype.card_pos)).not_ge b

abbrev Vec (d : ℕ) := Fin d → ZMod 2
theorem twice {d : ℕ} (u : Vec d) : u+u=0 := by
  funext i
  exact (show ∀ z : ZMod 2, z+z=0 by decide) (u i)
theorem subAdd {d : ℕ} (u v : Vec d) : u-v=u+v := by
  rw [sub_eq_add_neg,show -v=v from (neg_eq_of_add_eq_zero_left (twice v))]
def net {n d : ℕ} (e : Fin n ≃ Vec d) (c : Vec d → Bool) : SimpleGraph (Fin n) where
  Adj u v := c (e u + e v) ≠ c 0
  symm := ⟨by intro u v h; rwa [add_comm]⟩
  loopless := ⟨fun u h => h (congrArg c (twice _))⟩
theorem transfer {n d m : ℕ} (e : Fin n ≃ Vec d) (c : Vec d → Bool)
    (S : Set (ZMod m)) (f : Fin n → ZMod m)
    (h : ∀ u v, (net e c).Adj u v ↔ f u - f v ∈ S) :
    ∀ u v w z, (f ∘ e.symm) u - (f ∘ e.symm) v = (f ∘ e.symm) w - (f ∘ e.symm) z →
      c (u+v) = c (w+z) := by
  intro u v w z a
  have r := h (e.symm u) (e.symm v)
  have t := h (e.symm w) (e.symm z)
  simp only [net,Equiv.apply_symm_apply] at r t
  simp only [comp_apply] at a
  rw [a,← t] at r
  revert r
  cases c (u+v) <;> cases c (w+z) <;> cases c 0 <;> decide
end CyclicGap
