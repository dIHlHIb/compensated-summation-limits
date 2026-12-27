import AllSafe
namespace Limits
open Binary
set_option linter.unusedVariables false
variable {p D : Nat} {s c d x s' c' d' y : Int} {xs : List Int}

structure Done (p D : Nat) (xs : List Int) (s c d : Int) : Prop where
  legal : xs.all (input p D)
  atState : state p xs=⟨s,c,d⟩
  high : Word p s
  sum : xs.sum=s+c+d

theorem start (p D : Nat) : Done p D [] 0 0 0 :=
  ⟨rfl,rfl,rn_zero _,rfl⟩

theorem advance (hp : 0 < p) (t : Done p D xs s c d) (hx : input p D x)
    (hs : rn p (s+x)=s') (hc : rn p (c+(s+x-s'))=c')
    (hd : rn p (d+(c+(s+x-s')-c'))=d')
    (sum : s+c+d+x=s'+c'+d') : Done p D (xs++[x]) s' c' d' := by
  have hw : Word p x := by simp only [input,decide_eq_true_eq] at hx; exact hx.1
  have f := idempotent hp (s+x); rw [hs] at f
  refine ⟨by simp [t.legal,hx],?_,f,by rw [sumLast,t.sum,sum]⟩
  rw [show state p (xs++[x])=step p (state p xs) x by simp [state],t.atState]
  unfold step; dsimp only
  split
  next h => rw [fast_error hp t.high hw h,hs,hc,hd]
  next h => rw [fast_error hp hw t.high (by omega),Int.add_comm x s,hs,hc,hd]

theorem finish (t : Done p D xs s c d) {z : Int} (f : rn p (s+c)=y)
    (l : rn p (c+d)=c) (a : rn p (y+d)=y) (g : rn p (s+c+d)=z)
    (bad : y ≠ z) : fails p D xs := by
  simp only [fails,t.legal,t.atState,first,lowFirst,highFirst,t.sum,l,f,a,g,decide_eq_true_eq,
    Bool.and_eq_true,bad,true_and,and_self]
  exact bad

theorem tiny (hp : 0 < p) (eq : x=y) (h : y.natAbs ≤ 2^p) : rn p x=y := by
  rw [eq]; exact fits (k:=0) hp (by simp [OnGrid]) h

theorem wordAt (hp : 0 < p) (h : OnGrid D y) (u : y.natAbs ≤ 2^(p+D)) (eq : x=y) :
    rn p x=y := by rw [eq]; exact fits hp h u

theorem legalAt (f : rn p x=x) (l : 2^(p-1) ≤ x.natAbs) (u : x.natAbs < 2^(p+D)) :
    input p D x := decide_eq_true ⟨f,.inr ⟨l,u⟩⟩

theorem gridLin {k : Nat} {u v a b : Int} (du : OnGrid k u) (dv : OnGrid k v)
    (eq : x=a*u+b*v) : OnGrid k x := by
  rw [eq]
  exact Int.dvd_add (Int.dvd_trans du (Int.dvd_mul_left ..))
    (Int.dvd_trans dv (Int.dvd_mul_left ..))

theorem scaleData {r : Nat} (hp : 7 ≤ p) (hr : p-D=r) (hl : 1 ≤ r) (hu : r ≤ 6)
    (hd : D < p) :
    let U := (↑(2^D:Nat):Int)
    let Z := (↑(2^(p-2+D):Nat):Int)
    32*U ≤ Z ∧ (2^(7-r):Nat) ≤ U ∧
    (↑(2^(p+D):Nat):Int)=4*Z ∧ (↑(2^p:Nat):Int)=2^r*U ∧
    (↑(2^(p-1):Nat):Int)=2^(r-1)*U ∧
    OnGrid (D+5) Z ∧ OnGrid D U := by
  have g {a b : Nat} (eq : a=b+D) :
      (↑(2^a:Nat):Int)=2^b*(↑(2^D:Nat):Int) := by
    rw [eq,Nat.pow_add,Int.ofNat_mul,Int.natCast_pow]; rfl
  dsimp only
  refine ⟨?_,?_,?_,g (by omega),g (by omega),?_,Int.dvd_refl _⟩
  · apply Int.ofNat_le.mpr
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ p-2 by omega))
  · exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) (by omega))
  · rw [show p+D=2+(p-2+D) by omega,Nat.pow_add,Int.ofNat_mul]; rfl
  · exact Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (by omega : D+5 ≤ p-2+D))

theorem gridDown {k n : Nat} (h : k ≤ n) : OnGrid k (↑(2^n:Nat)) :=
  Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 h)

theorem roundTop {k : Nat} (hp : 0 < p) (g : OnGrid k y)
    (u : y.natAbs ≤ 2^(p+k)) (l : 2^(p+k) ≤ 2*x.natAbs)
    (e : 2*(x-y).natAbs < 2^k) : rn p x=y :=
  roundsAt (fits hp g u) g l e hp

theorem roundTie {k : Nat} (hp : 0 < p) (g : OnGrid (k+1) y)
    (u : y.natAbs ≤ 2^(p+(k+1))) (l : 2^(p+k) ≤ 2*x.natAbs)
    (e : 2*(x-y).natAbs ≤ 2^k) : rn p x=y :=
  evenRound hp (fits hp g u) g l e

theorem uGrid {m : Nat} {u : Int} (h : OnGrid D u) : OnGrid (D+m) ((2:Int)^m*u) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a,?_⟩
  rw [ha,Nat.pow_add,Int.ofNat_mul,Int.natCast_pow,Int.mul_assoc,Int.mul_left_comm]
  rw [Int.natCast_pow]; rfl
theorem liftU {m : Nat} {u : Int} (h : OnGrid D u) (l : m ≤ D) : OnGrid m u :=
  grid_weaken h l
theorem sizesAt {u z : Int} (hu : (↑(2^D:Nat):Int)=u) (hz : (↑(2^(p+D):Nat):Int)=4*z) (m : Nat) :
    (↑(2^(p+(D+m)):Nat):Int) = 4*z*2^m ∧ (↑(2^(D+m):Nat):Int) = u*2^m := by
  rw [←Nat.add_assoc,Nat.pow_add 2 (p+D) m,Nat.pow_add 2 D m,Int.ofNat_mul,Int.ofNat_mul,hu,hz,Int.natCast_pow]; exact ⟨rfl,rfl⟩
end Limits
