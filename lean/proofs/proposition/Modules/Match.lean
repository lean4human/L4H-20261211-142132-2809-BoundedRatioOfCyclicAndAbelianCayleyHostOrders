import Color
import Select
namespace CyclicGap
open Finset Function
open scoped Classical
variable {V D : Type} [AddCommGroup V] [Fintype D] {k : ℕ}

theorem few (hk : 0 < k) (x y : D → V)
    (hx : Injective x) (hy : Injective y) (hd : Injective (fun i => x i - y i))
    (c : V → Bool) (avoid : ∀ p : Lists V k, ¬clash p c)
    (agree : ∀ a b, c (x a+x b) = c (y a+y b)) :
    Fintype.card D ≤ 5*k^3 := by
  apply Nat.le_of_not_gt
  intro big
  have lim : Fintype.card (Fin k) ≤ Fintype.card D := by
    rw [Fintype.card_fin]
    have t : k ≤ k^3 := Nat.le_self_pow (by decide) _
    omega
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le lim
  let a := x ∘ l
  let b := y ∘ l
  have exist (n : ℕ) (hn : n ≤ k) :
      ∃ S : Finset D, S.card = n ∧ sep a b x y S := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp [sep]⟩
    | succ n ih =>
      obtain ⟨S,hs,h⟩ := ih (by omega)
      obtain ⟨u,hu,t⟩ := extend a b x y hx hy hd big hk S (by omega) h
      exact ⟨_,by rw [card_insert_of_notMem hu,hs],t⟩
  obtain ⟨S,hs,h⟩ := exist k le_rfl
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = k by simpa using hs)).symm
  let r : Fin k → D := fun i => e i
  have m (i : Fin k) : r i ∈ S := (e i).property
  have ir : Injective r := fun _ _ g => e.injective (Subtype.ext g)
  apply avoid (a,b,x ∘ r,y ∘ r)
  refine ⟨?_,fun i j => h.1 _ (m i.2) _ (m j.2) i.1 j.1,fun i => agree _ _⟩
  rintro ⟨i,j⟩ ⟨i',j'⟩ eq
  change b i+y (r j)=b i'+y (r j') at eq
  have g := ir (h.2 _ (m j) _ (m j') i i' eq)
  subst j'
  exact Prod.ext (l.injective (hy (add_right_cancel eq))) rfl
end CyclicGap
