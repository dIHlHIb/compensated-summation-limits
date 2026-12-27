import Layout
namespace Limits
open Binary
set_option maxHeartbeats 700000
variable {p D j k n : Nat} {N H F : Int}

def upperRow (k : Nat) (H F : Int) := 3*(total k:Int)+1=6*F+H
instance (k : Nat) (H F : Int) : Decidable (upperRow k H F) :=
  inferInstanceAs (Decidable (_=_))

-- In the lower case alternate two high sums above the binade boundary.
def site (k : Nat) (N H F : Int) (i : Nat) :=
  if i=0 then 0
  else if (i:Int) ≤ H ∨ upperRow k H F then (i:Int)*N-4*H
  else if i=k then H*N+4*H+F
  else if i%2=1 then H*N+N-4*H else H*N+N+F

theorem siteGrid (c : Plan p D j k N H F) (n : Nat) :
    4*H ∣ site k N H F n := by
  have d (a : Int) : 4*H ∣ a*N := Int.dvd_trans c.n4 (Int.dvd_mul_left ..)
  have r := Int.dvd_refl (4*H)
  unfold site
  split
  · exact Int.dvd_zero _
  split
  · exact Int.dvd_sub (d _) r
  split
  · exact Int.dvd_add (Int.dvd_add (d _) r) c.f4
  split
  · exact Int.dvd_sub (Int.dvd_add (d _) c.n4) r
  · exact Int.dvd_add (Int.dvd_add (d _) c.n4) c.f4

theorem siteStep (c : Plan p D j k N H F)
    (n : Nat) (hn : 1 ≤ n) (hi : n+1 ≤ k)
    {V : Int} (vl : 1 ≤ V) (vu : V ≤ H) :
    let x := site k N H F (n+1)-site k N H F n-V
    (F ≤ x ∧ x < N) ∨ (-N < x ∧ x ≤ -F) := by
  have a := c.big; have f := c.fmin; have h := c.half
  have l := c.lo; have o := c.odd
  have e : ((↑(n+1):Int))*N=(n:Int)*N+N := by rw [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
  have y : (n:Int)=H → (n:Int)*N=H*N := fun h => by rw [h]
  by_cases up : upperRow k H F
  · simp only [site,if_neg (show n ≠ 0 by omega),if_neg (show n+1 ≠ 0 by omega),up,
      or_true,if_true]; omega
  have big : 16*H ≤ N := by have := c.split; unfold upperRow at up; omega
  simp only [site,if_neg (show n ≠ 0 by omega),if_neg (show n+1 ≠ 0 by omega),
    up,or_false,if_neg (show n ≠ k by omega)]
  by_cases b : (n:Int)=H
  · have := y b; have := c.h8; (repeat' split) <;> omega
  (repeat' split) <;> omega

theorem siteRange (c : Plan p D j k N H F)
    (n : Nat) (hn : 1 ≤ n) (hi : n+1 ≤ k) :
    let W := (weight n:Int)
    W*N+W ≤ site k N H F (n+1) ∧ site k N H F (n+1) ≤ 2*(W*N) := by
  let W := (weight n:Int)
  have e : weight n=2^n.log2 := by simp [weight,show n≠0 by omega]
  have uw : n < 2*weight n := by
    have t := Nat.lt_log2_self (n:=n)
    rw [Nat.pow_succ] at t; rw [e]; omega
  have lw : weight n ≤ n := e.symm ▸ Nat.log2_self_le (by omega)
  have d : n.log2 ≤ j := by
    have h := c.hi; rw [c.blockSize] at h
    have := (Nat.log2_lt (by omega : n ≠ 0)).mpr (show n < 2^(j+1) by
      unfold pow at h; rw [Nat.pow_succ]; omega)
    omega
  have wh : W ≤ H := by rw [c.blockSize]; unfold W; rw [e]; exact powMono d
  have a := c.big; have f := c.fmin; have h := c.half
  have g : 0 ≤ N := by omega
  have l := Int.mul_le_mul_of_nonneg_right (show W+1 ≤ (↑(n+1):Int) by unfold W; omega) g
  have u := Int.mul_le_mul_of_nonneg_right (show (↑(n+1):Int) ≤ 2*W by unfold W; omega) g
  rw [Int.add_mul,Int.one_mul] at l
  rw [Int.mul_assoc] at u
  change W*N+W ≤ _ ∧ _ ≤ 2*(W*N)
  unfold site
  rw [if_neg (by omega : n+1 ≠ 0)]
  split
  · omega
  next h' =>
    have b : W = H := by
      rw [c.blockSize]
      have v : 2^j ≤ n := by have := c.blockSize; unfold pow at this; omega
      have m := (Nat.le_log2 (by omega : n ≠ 0)).mpr v
      unfold W; rw [e,show n.log2=j by omega]; rfl
    rw [b]
    have m := Int.mul_le_mul_of_nonneg_right a g
    rw [Int.mul_comm 16] at m
    (repeat' split) <;> omega

theorem reachBefore (c : Plan p D j k N H F) (n : Nat) (hn : n < k) :
    Reach p D n (site k N H F n) (total n) := by
  have a := c.big; have f := c.fmin; have h := c.half; have l := c.lo
  have pos : 0 < p := by have := c.prec; omega
  have wk : (weight (k-1):Int)=H := by
    have kl : 2^j ≤ k-1 := by have := c.blockSize; unfold pow at this; omega
    have ku : k-1 < 2*2^j := by have := c.hi; have := c.blockSize; unfold pow at this; omega
    rw [weight_block kl ku,c.blockSize]; rfl
  have tot : (total k:Int) = total (k-1)+H := by
    have e := congrArg total (show k-1+1=k by omega)
    rw [total] at e
    rw [←e,Int.ofNat_add,wk]
  induction n with
  | zero => exact beginPath p D
  | succ n ih =>
    have tm : (total (n+1):Int) ≤ 2*F := by
      have := total_mono (show n+1 ≤ k-1 by omega)
      have := c.split; omega
    rw [total,Int.ofNat_add]
    apply push pos c.size c.unit (ih (by omega))
    · by_cases zn : n=0
      · subst n
        simp only [site,weight,if_true,if_false,show (↑(0+1):Int) ≤ H by omega,
          or_true,Nat.zero_ne_one,Nat.one_ne_zero,Nat.zero_add,Int.natCast_one,Int.one_mul]
        omega
      have wt : weight n=2^n.log2 := by simp [weight,zn]
      have w := Nat.pow_pos (n:=n.log2) (by decide : 0 < 2)
      have wh : (weight n:Int) ≤ H := by
        have up := c.hi; rw [c.blockSize] at up ⊢
        have := (Nat.log2_lt zn).mpr (show n < 2^(j+1) by
          unfold pow at up; rw [Nat.pow_succ]; omega)
        rw [wt]; exact powMono (by omega)
      exact siteStep c n (by omega) (by omega) (by omega) wh
    · by_cases zn : n=0
      · subst n
        have fs : site k N H F (0+1)=N-4*H := by
          simp [site,show (1:Int) ≤ H by omega]
        rw [fs,show weight 0=0 by rfl,Int.natCast_zero,Int.sub_zero]
        exact rn_small _ (by have := c.size; unfold pow at this; omega)
      have wt : (weight n:Int)=pow n.log2 := by simp [weight,zn,pow]
      have up := c.hi; rw [c.blockSize] at up
      have lg := (Nat.log2_lt zn).mpr (show n < 2^(j+1) by
        unfold pow at up; rw [Nat.pow_succ]; omega)
      have dv : (weight n:Int) ∣ H := by rw [wt,c.blockSize]; exact powDiv (by omega)
      have g := siteRange c n (by omega) (by omega)
      exact atTie pos c.size wt (Int.dvd_trans (show 4*(weight n:Int) ∣ 4*H by obtain ⟨r,rr⟩ := dv; exact ⟨r,by rw [rr,Int.mul_assoc]⟩) (siteGrid c _))
        g.1 g.2 (by omega) (by omega)
    · rw [total,Int.ofNat_add] at tm
      exact lowExact pos c.unit (by omega) tm
end Limits
