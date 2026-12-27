import ZeroSpanIndex

namespace Limits
open Binary
/-- Weight of the next residual, indexed by the number already read. -/
def weight (n : Nat) := if n=0 then 0 else 2^n.log2

def total : Nat → Nat
  | 0 => 0
  | n+1 => total n + weight n

theorem weight_block {j n : Nat} (lo : 2^j ≤ n) (hi : n < 2*2^j) :
    weight n = 2^j := by
  have a := Nat.pow_pos (n:=j) (by decide : 0 < 2)
  have ne : n ≠ 0 := by omega
  have l := (Nat.le_log2 ne).mpr lo
  have u := (Nat.log2_lt ne).mpr (show n < 2^(j+1) by rw [Nat.pow_succ]; omega)
  simp [weight,ne,show n.log2=j by omega]

theorem block (j n : Nat) (lo : 2^j ≤ n) (hi : n ≤ 2*2^j) :
    3*total n + 2*(2^j*2^j)+1 = 3*(n*2^j) := by
  induction j generalizing n with
  | zero =>
    have : n=1 ∨ n=2 := by simp at lo hi; omega
    rcases this with rfl|rfl
    · decide
    · rw [total,weight_block (n:=1) (j:=0) (by decide) (by decide)]; decide
  | succ j ih =>
    have base : 3*total (2^(j+1))+2*(2^(j+1)*2^(j+1))+1 =
        3*(2^(j+1)*2^(j+1)) := by
      have f := ih (2*2^j) (by omega) (by omega)
      rw [Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc 2 _ (2*2^j),
        Nat.mul_left_comm (2^j) 2]
      rw [Nat.mul_assoc 2] at f
      omega
    induction lo with
    | refl => exact base
    | @step n l step =>
      rw [total,weight_block l (by omega),Nat.succ_mul n]
      have := step (by omega); omega

theorem total_mono {m n : Nat} (l : m ≤ n) : total m ≤ total n := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ h => rw [total]; omega

theorem sumLast (xs : List Int) (x : Int) : (xs++[x]).sum=xs.sum+x := by
  induction xs with
  | nil => simp
  | cons y ys ih => simp [ih,Int.add_assoc]

/-- Exact pair invariant. -/
structure Exact (p D : Nat) (xs : List Int) : Prop where
  sw : Word p (state p xs).s
  cw : Word p (state p xs).c
  high : (state p xs).s.natAbs ≤ xs.length * 2^(p+D)
  low : (state p xs).c.natAbs ≤ total xs.length * 2^D
  pair : (state p xs).s+(state p xs).c=xs.sum
  zero : (state p xs).d=0

def residualAt (p : Nat) (s x : Int) := s+x-rn p (s+x)
theorem stepForm {p : Nat} (hp : 0 < p) (s c x : Int)
    (hs : Word p s) (hx : Word p x) :
    let v := c+residualAt p s x
    step p ⟨s,c,0⟩ x = ⟨rn p (s+x),rn p v,rn p (v-rn p v)⟩ := by
  unfold step
  dsimp only [residualAt]
  split
  next h => rw [fast_error hp hs hx h,Int.zero_add]
  next h => rw [fast_error hp hx hs (by omega),Int.add_comm x s,Int.zero_add]

theorem nextState {p D : Nat} {xs : List Int} (hp : 0 < p) (e : Exact p D xs)
    {x : Int} (hx : Word p x) :
    let s := (state p xs).s
    let v := (state p xs).c+residualAt p s x
    state p (xs++[x]) = ⟨rn p (s+x),rn p v,rn p (v-rn p v)⟩ := by
  have a : state p xs = ⟨(state p xs).s,(state p xs).c,0⟩ := by
    have := e.zero; rw [←this]
  rw [show state p (xs++[x])=step p (state p xs) x by simp [state],a]
  exact stepForm hp _ _ _ e.sw hx

theorem oneBound {p D n : Nat} {s x : Int} (hp : 0 < p)
    (hi : n+1 ≤ 2^p) (hs : s.natAbs ≤ n*2^(p+D))
    (hx : input p D x) :
    (rn p (s+x)).natAbs ≤ (n+1)*2^(p+D) ∧
    (residualAt p s x).natAbs ≤ weight n * 2^D := by
  simp only [input,decide_eq_true_eq] at hx
  have px := Nat.pow_pos (n:=p+D) (by decide : 0 < 2)
  have l : (s+x).natAbs ≤ (n+1)*2^(p+D) := by rw [Nat.succ_mul]; omega
  constructor
  · let a := (n+1)*2^(p+D)
    have w : Word p (a:Int) := by
      apply fits (k:=p+D) hp
      · exact Int.natAbs_dvd_natAbs.mp (by simpa [a] using Nat.dvd_mul_left (2^(p+D)) (n+1))
      · rw [Int.natAbs_ofNat,Nat.pow_add 2 p (p+D)]
        exact Nat.mul_le_mul_right _ hi
    simpa using rn_upper w (x:=s+x) (by simpa [a] using l)
  by_cases nz : n=0
  · subst n
    have zs : s=0 := by simp at hs; omega
    simp [residualAt,zs,show rn p x=x from hx.1]
  have upper : n+1 ≤ 2^(n.log2+1) := by have := Nat.lt_log2_self (n:=n); omega
  have b := Nat.le_trans l (Nat.mul_le_mul_right _ upper)
  rw [Nat.mul_comm,←Nat.pow_add,Nat.add_assoc] at b
  have u := (cap even hp b).1
  rw [Nat.pow_add,Nat.pow_succ] at u
  rw [weight,if_neg nz]
  unfold residualAt rn
  rw [←Nat.mul_assoc,Nat.mul_comm (2^D) (2^n.log2)] at u
  omega

theorem exactThrough {p D : Nat} (hp : 0 < p) (xs : List Int)
    (legal : xs.all (input p D)) (hn : xs.length ≤ 2^p)
    (budget : total xs.length * 2^D ≤ 2^p) : Exact p D xs := by
  rw [←List.reverse_reverse xs] at legal hn budget ⊢
  generalize xs.reverse = ys at *
  induction ys with
  | nil =>
    exact ⟨rn_zero _,rn_zero _,by simp [state,init],by simp [state,init],by simp [state,init],rfl⟩
  | cons x ys ih =>
    rw [List.reverse_cons] at legal hn budget ⊢
    generalize ys.reverse = xs at *
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at legal
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,total,Nat.add_mul] at hn budget
    have e := ih legal.1 (by omega) (by omega)
    have wx : Word p x := by have := legal.2; simp only [input,decide_eq_true_eq] at this; exact this.1
    have u := oneBound hp hn e.high legal.2
    let v := (state p xs).c+residualAt p (state p xs).s x
    have l : v.natAbs ≤ total xs.length*2^D+weight xs.length*2^D := by
      have := e.low; unfold v; omega
    have wv : rn p v=v := by
      apply fits (k:=0) hp (by simp [OnGrid])
      rw [Nat.add_zero]; omega
    have eq := nextState hp e wx
    dsimp only at eq
    change state p (xs++[x])=⟨_,rn p v,rn p (v-rn p v)⟩ at eq
    rw [wv,Int.sub_self,rn_zero] at eq
    constructor <;> rw [eq] <;> dsimp only
    · exact idempotent hp _
    · exact wv
    · simpa using u.1
    · simpa [total,Nat.add_mul] using l
    · rw [sumLast]
      have := e.pair; unfold v residualAt; omega

theorem Exact.correct {p D : Nat} {xs : List Int} (hp : 0 < p) (e : Exact p D xs) :
    Correct p xs := by
  simp [Correct,first,lowFirst,highFirst,e.zero, show rn p (state p xs).c=_ from e.cw,
    e.pair,show rn p (rn p xs.sum)=_ from idempotent hp _]
#print axioms exactThrough
end Limits
