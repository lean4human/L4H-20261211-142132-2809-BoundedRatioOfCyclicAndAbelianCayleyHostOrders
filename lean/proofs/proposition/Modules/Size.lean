import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace CyclicGap
theorem parameters (C : ℕ) (hp : 0<C) :
    ∃ d k : ℕ, 0<k ∧ k*k ≤ 2^d ∧ 4*d*k < k*k ∧ 2*(5*k^3*C)^3 < 2^d := by
  let j := 10+C
  let d := 2^j
  have p : 0 < d := by unfold d; positivity
  have h : C ≤ d := by
    have := Nat.lt_two_pow_self (n:=j)
    unfold d; unfold j at *
    omega
  have r : 31+12*j < d := by
    unfold d j
    clear hp h p
    induction C with
    | zero => decide
    | succ n ih =>
      rw [← Nat.add_assoc 10 n 1,pow_succ]
      omega
  have t : 5*(5*d)^3*C ≤ 2^(10+4*j) := by
    rw [pow_add,mul_comm 4 j,pow_mul]
    change _ ≤ 1024*d^4
    calc
      _ ≤ 5*(5*d)^3*d := Nat.mul_le_mul_left _ h
      _ = 625*d^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  have e : 2*(5*(5*d)^3*C)^3 < 2^d := by
    calc
      _ ≤ 2*(2^(10+4*j))^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t 3)
      _ = 2^(31+12*j) := by rw [← pow_mul,show 31+12*j=(10+4*j)*3+1 by omega,pow_succ];ring
      _ < _ := Nat.pow_lt_pow_right (by decide) r
  refine ⟨d,5*d,by omega,?_,?_,e⟩
  · have a : 5*d ≤ 5*(5*d)^3*C := by
      have b : 5*d ≤ (5*d)^3 := Nat.le_self_pow (by decide) _
      exact b.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<5)).trans (Nat.le_mul_of_pos_right _ hp))
    have b := Nat.pow_le_pow_left a 3
    have f : (5*d)^2 ≤ (5*d)^3 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [← sq]
    omega
  · nlinarith
end CyclicGap
