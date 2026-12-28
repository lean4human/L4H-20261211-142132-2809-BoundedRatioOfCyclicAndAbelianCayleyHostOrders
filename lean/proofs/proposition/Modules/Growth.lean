import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
open Finset
open scoped Pointwise NNRat
namespace CyclicGap
theorem growth {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (ne : A.Nonempty) {K : ℕ} (h : Finset.card (A-A) ≤ K * A.card) : Finset.card (3 • A) ≤ K^3 * A.card := by
  have p : (0 : ℚ≥0) < A.card := by exact_mod_cast card_pos.mpr ne
  have a : (Finset.card (A-A) : ℚ≥0) / A.card ≤ K := by
    apply (div_le_iff₀ p).mpr
    exact_mod_cast h
  have b := pluennecke_ruzsa_inequality_nsmul_sub ne A 3
  have c := b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) a 3) p.le)
  exact_mod_cast c

variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {m : ℕ} [NeZero m]
def graph (f : V → ZMod m) := univ.image (fun u => (u,f u))
omit [AddCommGroup V] [NeZero m] in
theorem order (f : V → ZMod m) : Finset.card (graph f) = Fintype.card V := by
  unfold graph
  rw [card_image_of_injective,card_univ]
  exact fun _ _ h => congrArg Prod.fst h

theorem threefold (f : V → ZMod m) (inj : Function.Injective f)
    (two : ∀ u : V, u+u=0) :
    Fintype.card V * Fintype.card V ≤ 2 * Finset.card (3 • graph f) := by
  let P := fun z : V × V => ((z.1, f z.1 + (f z.2 + f z.2)),decide (m ≤ (f z.2).val + (f z.2).val))
  have lands (z : V × V) : P z ∈ (3 • graph f) ×ˢ (univ : Finset Bool) := by
    have e (u : V) : (u,f u) ∈ graph f := mem_image_of_mem _ (mem_univ u)
    apply mem_product.mpr
    refine ⟨?_,mem_univ _⟩
    rw [show (3:ℕ) • graph f = graph f + (graph f + graph f) by simp [add_assoc,show (3:ℕ)=2+1 by rfl,succ_nsmul]]
    have h := add_mem_add (e z.1) (add_mem_add (e z.2) (e z.2))
    simpa [P,Prod.mk_add_mk,two] using h
  have mono : Function.Injective P := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp only [P,Prod.mk.injEq] at e
    obtain ⟨⟨rfl,u⟩,v⟩ := e
    have g := congrArg ZMod.val (add_left_cancel u)
    rw [ZMod.val_add,ZMod.val_add] at g
    have b1 := ZMod.val_lt (f b)
    have d1 := ZMod.val_lt (f d)
    have w : (f b).val = (f d).val := by
      by_cases l : m ≤ (f b).val + (f b).val
      · have r := of_decide_eq_true (v ▸ decide_eq_true l : decide (m ≤ (f d).val + (f d).val) = true)
        rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_sub_mod r,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at g
        omega
      · have r : ¬m ≤ (f d).val + (f d).val := by simpa [l] using v
        rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at g
        omega
    exact Prod.ext rfl (inj (ZMod.val_injective _ w))
  have := card_le_card_of_injOn P (fun z _ => lands z) mono.injOn
    (s:=univ)
  simpa [card_product,Fintype.card_prod,mul_comm] using this
end CyclicGap
