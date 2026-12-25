import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace CyclicGap
open scoped Classical
open Finset Function
variable {V D : Type} [AddCommGroup V] [Fintype D] {k : ℕ}

def sep (a b : Fin k → V) (x y : D → V) (S : Finset D) :=
  (∀ u ∈ S, ∀ v ∈ S, ∀ i j, a i + x u ≠ b j + y v) ∧
  (∀ u ∈ S, ∀ v ∈ S, ∀ i j, b i + y u = b j + y v → u=v)

theorem extend (a b : Fin k → V) (x y : D → V)
    (hx : Injective x) (hy : Injective y) (hd : Injective (fun i => x i - y i))
    (big : 5*k^3 < Fintype.card D) (hk : 0 < k)
    (S : Finset D) (sm : S.card < k) (old : sep a b x y S) :
    ∃ u, u ∉ S ∧ sep a b x y (insert u S) := by
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  let P := (univ : Finset (Fin k)) ×ˢ (univ : Finset (Fin k))
  let T := P ×ˢ S
  let X := fun t : (Fin k × Fin k) × D => invFun x (b t.1.2 + y t.2 - a t.1.1)
  let Y := fun t : (Fin k × Fin k) × D => invFun y (a t.1.1 + x t.2 - b t.1.2)
  let Z := fun t : (Fin k × Fin k) × D => invFun y (b t.1.2 + y t.2 - b t.1.1)
  let W := fun t : Fin k × Fin k => invFun (fun i => x i - y i) (b t.2 - a t.1)
  let bad := ((T.image X ∪ T.image Y) ∪ T.image Z) ∪ P.image W
  have cap : bad.card ≤ 5*k^3 := by
    have h := card_union_le (T.image X) (T.image Y)
    have g := card_union_le (T.image X ∪ T.image Y) (T.image Z)
    have w := card_union_le ((T.image X ∪ T.image Y) ∪ T.image Z) (P.image W)
    have u : P.card = k*k := by simp [P]
    have t : T.card ≤ k^3 := by
      rw [show T = P ×ˢ S from rfl,card_product,u,pow_succ,sq]
      exact Nat.mul_le_mul_left _ sm.le
    have r : k*k ≤ k^3 := by rw [pow_succ,sq]; exact Nat.le_mul_of_pos_right _ hk
    have x1 : (T.image X).card ≤ k^3 := card_image_le.trans t
    have x2 : (T.image Y).card ≤ k^3 := card_image_le.trans t
    have x3 : (T.image Z).card ≤ k^3 := card_image_le.trans t
    have x4 : (P.image W).card ≤ k^3 := card_image_le.trans (u ▸ r)
    unfold bad
    omega
  have ne : ¬(univ : Finset D) ⊆ bad := fun r => (show bad.card < (univ : Finset D).card by rw [card_univ];omega).not_ge (card_le_card r)
  obtain ⟨u,_,hu⟩ := not_subset.mp ne
  simp only [bad,mem_union,not_or] at hu
  have t (i j : Fin k) (v : D) (h : v ∈ S) : ((i,j),v) ∈ T := by simp [T,P,h]
  have z (v : D) (h : v ∈ S) (i j : Fin k) : b i+y u ≠ b j+y v := by
    intro e
    apply hu.1.2
    refine mem_image.mpr ⟨_,t i j v h,?_⟩
    change invFun y (b j+y v-b i) = u
    rw [← e,add_sub_cancel_left,leftInverse_invFun hy u]
  have ns : u ∉ S := fun h => z u h ⟨0,hk⟩ ⟨0,hk⟩ rfl
  refine ⟨u,ns,?_,?_⟩
  · intro v hv w hw i j e
    rcases mem_insert.mp hv with hv|hv <;> rcases mem_insert.mp hw with hw|hw
    · subst v; subst w; apply hu.2
      refine mem_image.mpr ⟨(i,j),by simp [P],?_⟩
      unfold W
      dsimp
      rw [show b j-a i=x u-y u by rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using e.symm]
      exact leftInverse_invFun hd u
    · subst v; apply hu.1.1.1
      refine mem_image.mpr ⟨_,t i j w hw,?_⟩
      unfold X
      dsimp
      rw [← e,add_sub_cancel_left,leftInverse_invFun hx u]
    · subst w; apply hu.1.1.2
      refine mem_image.mpr ⟨_,t i j v hv,?_⟩
      unfold Y
      dsimp
      rw [e,add_sub_cancel_left,leftInverse_invFun hy u]
    · exact old.1 v hv w hw i j e
  · intro v hv w hw i j e
    rcases mem_insert.mp hv with hv|hv <;> rcases mem_insert.mp hw with hw|hw
    · exact hv.trans hw.symm
    · subst v; exact (z _ hw i j e).elim
    · subst w; exact (z _ hv j i e.symm).elim
    · exact old.2 v hv w hw i j e
end CyclicGap
