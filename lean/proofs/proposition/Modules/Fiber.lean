import Mathlib.Tactic.Choose
import Match
import Growth
open scoped Pointwise
open Finset Function
namespace CyclicGap
variable {V : Type} [AddCommGroup V] [Fintype V] [DecidableEq V] {m k : ℕ} [NeZero m]
theorem fiber (f : V → ZMod m) (inj : Injective f)
    (c : V → Bool) (hk : 0 < k)
    (avoid : ∀ p : Lists V k, ¬clash p c)
    (pres : ∀ u v w z, f u-f v = f w-f z → c (u+v) = c (w+z)) :
    Finset.card (graph f-graph f) ≤ 5*k^3*m := by
  refine (card_le_mul_card_image_of_maps_to (f:=Prod.snd)
    (t:=(univ : Finset (ZMod m))) (fun _ _ => mem_univ _) (5*k^3) ?_).trans ?_
  intro t _
  let S := (graph f-graph f).filter (fun a => a.2=t)
  have rep (a : S) : ∃ u v, a.val.1=u-v ∧ f u-f v=t := by
    obtain ⟨h,e⟩ := mem_filter.mp a.property
    obtain ⟨b,hb,d,hd,r⟩ := mem_sub.mp h
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    obtain ⟨v,_,rfl⟩ := mem_image.mp hd
    exact ⟨u,v,congrArg Prod.fst r.symm,(congrArg Prod.snd r).trans e⟩
  choose x y e g using rep
  have hd : Injective (fun i => x i-y i) := by
    intro i j h
    apply Subtype.ext
    exact Prod.ext ((e i).trans (h.trans (e j).symm))
      ((mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm)
  have hx : Injective x := by
    intro i j h
    have r := (g i).trans (g j).symm
    rw [h] at r
    exact hd (congrArg₂ (·-·) h (inj (sub_right_inj.mp r)))
  have hy : Injective y := by
    intro i j h
    have r := (g i).trans (g j).symm
    rw [h] at r
    exact hd (congrArg₂ (·-·) (inj (sub_left_inj.mp r)) h)
  have a := few hk x y hx hy hd c avoid (fun i j => pres _ _ _ _
    (by rw [sub_eq_sub_iff_add_eq_add]; have H := (g i).trans (g j).symm; rw [sub_eq_sub_iff_add_eq_add] at H; simpa [add_comm] using H))
  simpa only [Fintype.card_coe] using a
  simp [ZMod.card]
end CyclicGap
