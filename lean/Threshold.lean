import Budget
namespace Limits

theorem lengths (p D : Nat) (hp : 7 ≤ p) (hr : 3 ≤ p-D) :
    let j := (p-D+1)/2
    let h := 2^j
    let P := 2^(p-D)
    let k := K p D
    h < k ∧ k < 2*h ∧ 2*h ≤ 2^p ∧
    3*total k+1 ≤ 3*P+h ∧ weight (k-1)=h ∧ 4 ≤ h ∧
    6 < h*2^D+2*2^D := by
  let j := (p-D+1)/2
  let h := 2^j
  let P := 2^(p-D)
  have ge : 4 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ j by unfold j; omega)
  have l : 2*h ≤ P := by
    rw [show 2*h=2^(j+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have u : P ≤ h*h := by
    unfold h; rw [←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have m : h*h ≤ 2*P := by
    unfold h P; rw [←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have dvd : h ∣ P := Nat.pow_dvd_pow 2 (by unfold j; omega)
  have eq : P/h*h=P := Nat.div_mul_cancel dvd
  have b : P/h ≤ h := Nat.le_of_mul_le_mul_right (by omega) (by omega : 0 < h)
  have a : h ≤ 2*(P/h) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
    rw [Nat.mul_assoc,eq]; exact m
  have form : K p D=(2*h+1)/3+P/h := by unfold K; rw [if_neg (by omega : ¬p-D<3)]; rfl
  have kl : h < K p D := by omega
  have ku : K p D < 2*h := by omega
  have up : P ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
  have step := block j (K p D) (Nat.le_of_lt kl) (Nat.le_of_lt ku)
  change 3*total (K p D)+2*(h*h)+1=3*(K p D*h) at step
  have mult := Nat.mul_le_mul_right h (show 3*K p D ≤ 2*h+1+3*(P/h) by omega)
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3,Nat.mul_assoc 2,
      Nat.mul_assoc 3 (P/h),eq] at mult
  refine ⟨kl,ku,Nat.le_trans l up,by change 3*total (K p D)+1 ≤ 3*P+h; omega,
    weight_block (j:=j) (by change h ≤ _; omega) (by change _ < 2*h; omega),ge,?_⟩
  change 6 < h*2^D+2*2^D
  by_cases d : D=0
  · have t : 16 ≤ h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ j by unfold j; omega)
    subst D; simp; omega
  · have t : 2 ≤ 2^D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ D by omega)
    have := Nat.mul_le_mul ge t; omega

theorem credits {p D : Nat} (hp : 7 ≤ p) (hr : 3 ≤ p-D) :
    let j := (p-D+1)/2
    let g := 2^(D+j)
    let k := K p D
    k ≤ 2^p ∧
    2*(total (k-1)*2^D)+g < 2*2^p ∧
    2*(total k*2^D+1) < 2*2^p+g ∧
    2*g ≤ 2^p ∧
    k+1 ≤ 2*2^j := by
  obtain ⟨kl,ku,up,step,wt,ge,sl⟩ := lengths p D hp hr
  let j := (p-D+1)/2
  let h := 2^j
  let k := K p D
  dsimp only at *
  have pp : 2^(p-D)*2^D=2^p := by rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have gh : 2^(D+j) = h*2^D := by rw [Nat.pow_add,Nat.mul_comm]
  have gap : 2*h ≤ 2^(p-D) := by
    rw [show 2*h=2^(j+1) by rw [Nat.pow_succ,Nat.mul_comm]]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have sm := Nat.mul_le_mul_right (2^D) gap
  rw [Nat.mul_assoc,pp] at sm
  have tot : total k = total (k-1)+h := by
    have f := congrArg total (Nat.sub_add_cancel (show 1 ≤ k by unfold k; omega))
    rw [total,show weight (k-1)=h from wt] at f
    exact f.symm
  have st := Nat.mul_le_mul_right (2^D) step
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 3 (2^(p-D)),pp] at st
  have tt : total k*2^D=total (k-1)*2^D+h*2^D := by rw [tot,Nat.add_mul]
  have := Nat.pow_pos (n:=D) (by decide : 0 < 2)
  unfold k h j at *
  omega
#print axioms credits
end Limits
