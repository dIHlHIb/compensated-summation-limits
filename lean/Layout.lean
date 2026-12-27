import Path
namespace Limits
open Binary
set_option maxHeartbeats 700000
variable {p D j k : Nat} {N H F : Int}

structure Plan (p D j k : Nat) (N H F : Int) : Prop where
  prec : 7 ≤ p
  size : N=pow p
  blockSize : H=pow j
  unit : F*pow D=pow (p-1)
  half : 2*F ≤ N
  big : 16 ≤ H
  h8 : 8 ∣ H
  f4 : 4*H ∣ F
  fmin : 4*H ≤ F
  n4 : 4*H ∣ N
  lo : H+3 ≤ k
  hi : (k:Int) < 2*H
  odd : k%2=1
  split : 3*(total k:Int)+1=6*F+H ∨
    (3*(total k:Int)+1=6*F-H ∧ 16*H ≤ N)

theorem plan (hp : 7 ≤ p) (r : 7 ≤ p-D) :
    Plan p D ((p-D+1)/2) (K p D) (pow p) (pow ((p-D+1)/2)) (pow (p-D-1)) := by
  let j := (p-D+1)/2
  let H := 2^j
  let P := 2^(p-D)
  let k := K p D
  have ge : 16 ≤ H := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ j by unfold j; omega)
  have step : (2^(p-D-1):Nat)*2=P := by
    unfold P; rw [←Nat.pow_succ,show (p-D-1).succ=p-D by omega]
  have lim : P ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
  have f : 4*H ≤ 2^(p-D-1) := by
    rw [show 4*H=2^(2+j) by rw [Nat.pow_add]]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have dvd : H ∣ P := Nat.pow_dvd_pow 2 (by unfold j; omega)
  have eq := Nat.div_mul_cancel dvd
  have a : H ≤ 2*(P/H) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < H)
    rw [Nat.mul_assoc,eq]
    unfold H P; rw [←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have dh : 2*H ∣ P := by
    rw [show 2*H=2^(1+j) by rw [Nat.pow_add]]
    exact Nat.pow_dvd_pow _ (by unfold j; omega)
  have even : 2 ∣ P/H := by
    obtain ⟨w,hw⟩ := dh
    refine ⟨w,Nat.eq_of_mul_eq_mul_right (by omega : 0 < H) ?_⟩
    rw [eq,hw,Nat.mul_right_comm]
  have mod3 (i) : (2^i:Nat)%3=1 ∨ (2^i:Nat)%3=2 := by
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ]; omega
  have m : H%3=1 ∨ H%3=2 := mod3 j
  have form : k=(2*H+1)/3+P/H := by
    unfold k K; rw [if_neg (by omega : ¬p-D<3)]; rfl
  have l : H+3 ≤ k := by omega
  have u : k < 2*H := (lengths p D hp (by omega)).2.1
  have sum : 3*total k+2*(H*H)+1=3*(k*H) := block j k (by change H ≤ k; omega) (by omega)
  have either : 3*total k+1=3*P+H ∨ (3*total k+1+H=3*P ∧ 16*H ≤ 2^p) := by
    rcases m with m|m
    · have h := congrArg (· * H) (show 3*k=2*H+1+3*(P/H) by omega)
      dsimp only at h
      rw [Nat.mul_assoc,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2,Nat.mul_assoc 3 (P/H),eq] at h
      omega
    · have h := congrArg (· * H) (show 3*k+1=2*H+3*(P/H) by omega)
      dsimp only at h
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 3 (P/H),eq] at h
      right; refine ⟨by omega,?_⟩
      have r8 : 8 ≤ p-D := by
        by_cases a : p-D=7
        · unfold H j at m; rw [a] at m; contradiction
        omega
      rw [show 16*H=2^(4+j) by rw [Nat.pow_add]]
      exact Nat.pow_le_pow_right (by decide) (by unfold j; omega)
  have h4 : 4*pow j=pow (2+j) := by rw [powAdd]; rfl
  change Plan p D j k (pow p) H (pow (p-D-1))
  refine ⟨hp,rfl,rfl,?_,?_,by omega,powDiv (show 3 ≤ j by unfold j; omega),
    ?_,?_,?_,by omega,by omega,by omega,?_⟩
  · rw [←powAdd,show p-D-1+D=p-1 by omega]
  · unfold pow; omega
  · change 4*pow j ∣ _; rw [h4]; exact powDiv (by unfold j; omega)
  · unfold pow; omega
  · change 4*pow j ∣ _; rw [h4]; exact powDiv (by unfold j; omega)
  · unfold pow; omega

end Limits
