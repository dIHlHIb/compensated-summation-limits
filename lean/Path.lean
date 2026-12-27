import Trace
namespace Limits
open Binary
set_option maxHeartbeats 600000
variable {p D j n : Nat} {N F H q Q C V : Int}

def pow (p : Nat) : Int := ↑(2^p:Nat)
theorem powEq (p) : pow p=(2:Int)^p := by unfold pow; rw [Int.natCast_pow]; rfl
theorem powAdd (a b) : pow (a+b)=pow a*pow b := by simp only [pow,Nat.pow_add,Int.ofNat_mul]
theorem powMono {a b : Nat} (l : a ≤ b) : pow a ≤ pow b :=
  Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) l)
theorem powPos (p) : 0 < pow p := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
theorem powDiv {a b : Nat} (l : a ≤ b) : pow a ∣ pow b :=
  Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 l)

theorem atTie (hp : 0 < p) (hN : N=pow p) (hh : H=pow j)
    (d : 4*H ∣ Q) (l : H*N+H ≤ Q) (u : Q ≤ 2*(H*N))
    (vl : 0 ≤ V) (vu : V ≤ H) : rn p (Q-V)=Q := by
  have dv : OnGrid (j+2) Q := by
    change pow (j+2) ∣ Q
    rw [powAdd,←hh,Int.mul_comm]; exact d
  have e : (↑(2^(p+(j+1)):Nat):Int) = 2*(H*N) := by
    change pow (p+(j+1))=_
    rw [powAdd,powAdd,←hh,←hN,Int.mul_comm H,Int.mul_left_comm,Int.mul_comm N]
    rfl
  have e' : (↑(2^(p+(j+1+1)):Nat):Int) = 2*(2*(H*N)) := by
    rw [←Nat.add_assoc,Nat.pow_succ,Int.ofNat_mul,e,Int.mul_comm]; rfl
  have eh : (↑(2^(j+1):Nat):Int) = 2*H := by rw [Nat.pow_succ,hh]; unfold pow; omega
  have a := powPos (p+(j+1)); unfold pow at a
  change (↑(2^(p+(j+2)):Nat):Int) = 2*(2*(H*N)) at e'
  exact evenRound (k:=j+1) hp (fits hp dv (by omega)) dv (by omega) (by omega)

def Reach (p D n : Nat) (q C : Int) : Prop :=
  ∃ xs, xs.length=n ∧ Done p D xs (q*pow D) (-(C*pow D)) 0

theorem beginPath (p D) : Reach p D 0 0 0 := by
  simp only [Reach,Int.zero_mul,Int.neg_zero]
  exact ⟨[],rfl,start p D⟩

theorem push (hp : 0 < p) (hn : N=pow p) (hf : F*pow D=pow (p-1))
    (r : Reach p D n q C)
    (hinput : (F ≤ Q-q-V ∧ Q-q-V < N) ∨ (-N < Q-q-V ∧ Q-q-V ≤ -F))
    (hs : rn p (Q-V)=Q) (hc : rn p (-((C+V)*pow D)) = -((C+V)*pow D)) :
    Reach p D (n+1) Q (C+V) := by
  obtain ⟨xs,l,t⟩ := r
  let b := Q-q-V
  let x := b*pow D
  have fp : 0 < F := by
    have h := powPos (p-1)
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt (powPos D))
    rw [Int.zero_mul,hf]; exact h
  have ba : F ≤ (b.natAbs:Int) ∧ (b.natAbs:Int) < N := by unfold b; omega
  have size : (x.natAbs:Int)=(b.natAbs:Int)*pow D := by
    unfold x; rw [Int.natAbs_mul,Int.ofNat_mul]; rfl
  have wx : rn p x=x := by
    unfold x; rw [powEq D,rn_scale hp,show rn p b=b from rn_small _ (by unfold pow at hn; omega)]
  have hx : input p D x := by
    have lo := Int.mul_le_mul_of_nonneg_right ba.1 (Int.le_of_lt (powPos D))
    have hi := Int.mul_lt_mul_of_pos_right ba.2 (powPos D)
    rw [hf,←size] at lo
    rw [hn,←powAdd,←size] at hi
    exact legalAt wx (Int.ofNat_le.mp lo) (Int.ofNat_lt.mp hi)
  have eq : q*pow D+x=(Q-V)*pow D := by unfold x b; simp only [Int.sub_mul]; omega
  have he : rn p (q*pow D+x)=Q*pow D := by rw [eq,powEq D,rn_scale hp,hs]
  have ll : -(C*pow D)+(q*pow D+x-Q*pow D) = -((C+V)*pow D) := by
    rw [eq,Int.sub_mul,Int.add_mul]; omega
  refine ⟨xs++[x],by simp [l],advance hp t hx he (by rw [ll,hc]) ?_ ?_⟩
  · rw [ll,Int.sub_self,Int.zero_add,rn_zero]
  · omega

theorem lowExact (hp : 0 < p) (hf : F*pow D=pow (p-1))
    (lo : 0 ≤ C) (hi : C ≤ 2*F) :
    rn p (-(C*pow D))= -(C*pow D) := by
  have h := Nat.sub_add_cancel hp
  have e : 2*(F*pow D)=pow p := by
    rw [hf]
    have t := powAdd (p-1) 1
    rw [h,Int.mul_comm] at t
    exact t.symm
  have m := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt (powPos D))
  rw [Int.mul_assoc,e] at m
  have := Int.mul_nonneg lo (Int.le_of_lt (powPos D))
  exact tiny hp rfl (by unfold pow at *; omega)

theorem lowEven (hp : 0 < p) (hf : F*pow D=pow (p-1))
    (lo : 0 ≤ C) (hi : C ≤ 4*F) (d : 2 ∣ C) :
    rn p (-(C*pow D))= -(C*pow D) := by
  have m := Int.mul_le_mul_of_nonneg_right hi (Int.le_of_lt (powPos D))
  have e := powAdd (p-1) 2
  rw [show p-1+2=p+1 by omega,Int.mul_comm] at e
  rw [Int.mul_assoc,hf,←show pow (p+1)=4*pow (p-1) from e] at m
  have := Int.mul_nonneg lo (Int.le_of_lt (powPos D))
  exact fits (k:=1) hp (Int.dvd_neg.mpr (Int.dvd_trans d (Int.dvd_mul_right ..)))
    (by unfold pow at *; omega)

end Limits
