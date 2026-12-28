import Target
import End
open CyclicGap

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hypothesis
  unfold wishpool_target_prop at hypothesis
  obtain ⟨C,hC,allGraphs⟩ := hypothesis
  obtain ⟨d,k,hk,small,big,large⟩ := parameters C hC
  have size : Fintype.card (Vec d) = 2^d := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  obtain ⟨c,avoid⟩ := coloring size k small big
  let e := (Fintype.equivFinOfCardEq size).symm
  obtain ⟨a,m,ha,hm,lim⟩ := allGraphs (2^d) (net e c)
  have upper : a ≤ 2^d := by
    apply ha.2
    refine ⟨Vec d,inferInstance,inferInstance,?_,{x | c x ≠ c 0},e,?_,?_,e.injective,?_⟩
    · rw [Nat.card_eq_fintype_card,size]
    · exact fun h => h rfl
    · intro x h
      rw [show -x=x from neg_eq_of_add_eq_zero_left (twice x)]
      exact h
    · intro u v
      rw [subAdd]
      rfl
  obtain ⟨pos,S,f,_,_,inj,good⟩ := hm.1
  have : NeZero m := ⟨pos.ne'⟩
  exact obstruction (C:=C) (f ∘ e.symm) (inj.comp e.symm.injective) twice c hk avoid
    (transfer e c S f good) (by rw [size];exact lim.trans (Nat.mul_le_mul_left _ upper))
    (by rwa [size])
