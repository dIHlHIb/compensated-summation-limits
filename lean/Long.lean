import LastTick
import ShortSharp
namespace Limits
open Binary
set_option maxHeartbeats 600000
variable {p D j k : Nat} {N H F : Int}

/-- On the last preparatory step reduce the residual by at most one U
so that the total is even. This works also when U is just one tick. -/
theorem ready (c : Plan p D j k N H F) :
    Reach p D k (site k N H F k) ((total k:Int) - (total k:Int)%2) := by
  have a := c.big; have f := c.fmin; have l := c.lo
  have hp : 0 < p := by have := c.prec; omega
  have k1 : k-1+1=k := by omega
  have r := reachBefore c (k-1) (by omega)
  have step := siteStep c (k-1) (by omega) (by omega)
    (V:=H-(total k:Int)%2) (by omega) (by omega)
  have ran := siteRange c (k-1) (by omega) (by omega)
  have kl : 2^j ≤ k-1 := by have := c.blockSize; unfold pow at this; omega
  have ku : k-1 < 2*2^j := by have := c.hi; have := c.blockSize; unfold pow at this; omega
  have wt : (weight (k-1):Int)=H := by rw [weight_block kl ku,c.blockSize]; rfl
  dsimp only at step ran
  rw [k1] at step
  rw [k1,wt] at ran
  have tot : (total k:Int)=(total (k-1):Int)+H := by
    have eq := congrArg total k1
    rw [total] at eq
    rw [←eq,Int.ofNat_add,wt]
  have z := c.split
  have g := atTie hp c.size c.blockSize (siteGrid c k) ran.1 ran.2
    (V:=H-(total k:Int)%2) (by omega) (by omega)
  have t := push hp c.size c.unit r step g (lowEven hp c.unit (by omega) (by omega) (by omega))
  rw [k1,show (total (k-1):Int)+(H-(total k:Int)%2) = (total k:Int)-(total k:Int)%2 by omega] at t
  exact t

theorem failureLong (c : Plan p D j k N H F) :
    ∃ xs : List Int, xs.length=k+1 ∧ fails p D xs := by
  have a := c.big; have f := c.fmin; have l := c.lo; have h := c.half
  have hi := c.hi; have hd := c.h8
  have g := c.f4
  have f2 : 2*H ∣ F := Int.dvd_trans (show 2*H ∣ 4*H from ⟨2,by omega⟩) g
  have d4 : 4 ∣ F := Int.dvd_trans (Int.dvd_mul_right 4 H) g
  have nn : 0 ≤ N := by omega
  have m := Int.mul_le_mul_of_nonneg_right a nn
  rw [Int.mul_comm 16] at m
  have h4 : 4 ∣ H := by omega
  have ready' := ready c
  by_cases up : upperRow k H F
  · let Q := (k:Int)*N-4*H-F
    have eq : site k N H F k=Q+F := by
      simp [site,up,show k≠0 by omega,Q]
    rw [eq] at ready'
    have qg : 2*H ∣ Q := Int.dvd_sub
      (Int.dvd_trans (show 2*H ∣ 4*H from ⟨2,by omega⟩) (by
        have := siteGrid c k
        rw [eq,show Q+F=(k:Int)*N-4*H by unfold Q; omega] at this
        exact this)) f2
    have mg : 2*H ∣ Q-(2*F+H)+H := by
      rw [show Q-(2*F+H)+H=Q-2*F by omega]
      exact Int.dvd_sub qg (Int.dvd_trans f2 (Int.dvd_mul_left ..))
    have kl := Int.mul_le_mul_of_nonneg_right l nn
    have ku := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hi) nn
    rw [Int.add_mul] at kl; rw [Int.mul_assoc] at ku
    unfold upperRow at up
    exact finishPath c ready' qg (by unfold Q; omega) (by unfold Q; omega)
      (C:=2*F+H) (by omega) (by omega) (by omega) (by omega)
      c.blockSize (by omega) mg (by unfold Q; omega) (by unfold Q; omega)
  · have lo : 3*(total k:Int)+1=6*F-H ∧ 16*H ≤ N :=
      c.split.resolve_left up
    have eq : site k N H F k=H*N+4*H+F := by
      simp [site,up,show k≠0 by omega,show ¬(k:Int) ≤ H by omega]
    rw [eq] at ready'
    have j1 : 0 < j := by
      by_cases b : j=0
      · have := c.blockSize; rw [b,show pow 0=1 by rfl] at this; omega
      omega
    let J := pow (j-1)
    have hj : H=2*J := by
      have e := powAdd (j-1) 1
      rw [Nat.sub_add_cancel j1,Int.mul_comm] at e
      exact c.blockSize.trans e
    have j4 : 4 ∣ J := by omega
    have jn : H*N=2*(J*N) := by rw [hj,Int.mul_assoc]
    have qg : 2*H ∣ H*N+4*H := by
      exact Int.dvd_add (by
        have d := Int.dvd_trans (show 2*H ∣ 4*H from ⟨2,by omega⟩) c.n4
        exact Int.dvd_trans d (Int.dvd_mul_left ..)) ⟨2,by omega⟩
    have mg : 2*J ∣ H*N+4*H-(2*F+J)+J := by
      rw [show H*N+4*H-(2*F+J)+J=H*N+4*H-2*F by omega,←hj]
      exact Int.dvd_trans (Int.dvd_mul_left ..)
        (Int.dvd_sub qg (Int.dvd_trans f2 (Int.dvd_mul_left ..)))
    exact finishPath c ready' qg (by omega) (by omega) (C:=2*F+J) (by omega)
      (by omega) (by omega) (by omega) (show J=pow (j-1) by rfl)
      (by omega) mg (by omega) (by omega)

theorem sharp (p D n : Nat) (hp : 7 ≤ p) (o : Order) :
    (safe p D n o ↔ n ≤ K p D) ∧ (safePrefixes p D n o ↔ n ≤ K p D) := by
  by_cases hd : p ≤ D
  · exact sharp_r0 hp hd n o
  by_cases sh : p-D ≤ 6
  · exact sharpShort hp (by omega) sh n o
  exact limitsOfFailure hp (by omega) (failureLong (plan hp (by omega))) n o

example (o : Order) : safe 7 0 19 o ∧ ¬safePrefixes 7 0 20 o :=
  ⟨(sharp 7 0 19 (by decide) o).1.mpr (by decide),
   fun h => (by decide : ¬20 ≤ K 7 0) ((sharp 7 0 20 (by decide) o).2.mp h)⟩
example (o : Order) : ¬safe 9 0 38 o := by
  rw [(sharp 9 0 38 (by decide) o).1]
  decide
#print axioms failureLong
#print axioms sharp
end Limits
