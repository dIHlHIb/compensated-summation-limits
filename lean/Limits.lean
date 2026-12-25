import Binary
namespace Limits
open Binary

def H (r : Nat) := 2^((r+1)/2)
def K (p D : Nat) :=
  let r := p-D
  if r < 3 then r+2 else (2*H r+1)/3 + 2^r/H r
def Kpos (p D : Nat) :=
  let r := p-D
  2*H r/3 + 2^r/H r + 1

-- The nonnegative limit never differs by more than one.
theorem compare_limits (p D : Nat) (h : 6 ≤ p-D) :
    Kpos p D = K p D ∨ Kpos p D = K p D+1 := by
  unfold Kpos K
  dsimp only
  rw [if_neg (by omega)]
  omega

structure Acc where
  s : Int
  c : Int
  d : Int
  deriving Repr

def init : Acc := ⟨0,0,0⟩

-- The first two registers implement (1) independently of the third.
-- The second-order version takes the exact TwoSum residual c+e-c'.
def step (p : Nat) (v : Acc) (x : Int) : Acc :=
  let (a,b) := if v.s.natAbs ≥ x.natAbs then (v.s,x) else (x,v.s)
  let s := rn p (a+b)
  let e := rn p (rn p (a-s)+b)
  let c := rn p (v.c+e)
  ⟨s,c,rn p (v.d+(v.c+e-c))⟩

def state (p : Nat) (xs : List Int) := xs.foldl (step p) init
def first (p : Nat) (v : Acc) := rn p (v.s+v.c)
def lowFirst (p : Nat) (v : Acc) := rn p (v.s+rn p (v.c+v.d))
def highFirst (p : Nat) (v : Acc) := rn p (rn p (v.s+v.c)+v.d)

-- Coefficients in units t=2^(1-p-D), E=0 by scaling.
def input (p D : Nat) (x : Int) :=
  decide (Word p x ∧ (x = 0 ∨ (2^(p-1) ≤ x.natAbs ∧ x.natAbs < 2^(p+D))))

def fails (p D : Nat) (xs : List Int) : Bool :=
  let v := state p xs
  let target := rn p xs.sum
  xs.all (input p D) && decide (v.s+v.c+v.d = xs.sum) &&
  decide (first p v ≠ target ∧ lowFirst p v ≠ target ∧ highFirst p v ≠ target)

theorem pad (p D : Nat) (xs : List Int) (n : Nat) (h : xs.length ≤ n)
    (bad : fails p D xs) : ∃ ys : List Int, ys.length = n ∧ fails p D ys := by
  have zz : step p init 0 = init := by simp [step, init, rn_zero]
  have base (k : Nat) : fails p D (List.replicate k 0 ++ xs) := by
    induction k with
    | zero => simpa using bad
    | succ k ih =>
      have z : input p D 0 := by simp [input, Word, rn_zero]
      simp only [List.replicate_succ, List.cons_append, fails, List.all_cons, z, Bool.true_and,
        state, List.foldl_cons, zz, List.sum_cons, Int.zero_add] at ih ⊢
      exact ih
  exact ⟨_, by simp; omega, base (n-xs.length)⟩

-- §5, table of short witnesses.
def short (p r : Nat) : List Int :=
  let u := (2:Int)^(p-r)
  let a := (2:Int)^(p+(p-r))
  let block := [a-32*u,a-u,a-2*u,a-2*u,a-4*u,a-4*u,a-4*u,a-4*u]
  match r with
  | 0 => [u/2+1,3*u/2,a-u]
  | 1 => [u+1,4*u,a-u,a-2*u]
  | 2 => [a/2,a/2+7*u,a-2*u,2*u+1,-14*u]
  | 3 => [a-16*u,a-u,a-2*u,a-2*u,a/2+12*u,5*u-1]
  | 4 => [a-16*u,a-u,a-2*u,a-2*u,a-4*u,a-4*u,a-4*u,-11*u+1]
  | 5 => block ++ [56*u,-23*u-1]
  | _ => block ++ [3*a/4+24*u,a/4+24*u,-a/4-40*u,a/4+24*u,-a+24*u,-39*u-1]

def check (p r : Nat) :=
  (short p r).length == K p (p-r)+1 && fails p (p-r) (short p r)

#eval [0,1,2,3,4,5,6].map fun r => (state 7 (short 7 r), rn 7 (short 7 r).sum)
#eval [0,1,2,3,4,5,6].map (check 7)
#eval [0,10,23,24,40].map fun d => (K 53 d, Kpos 53 d)

theorem beyond {p r : Nat} (hc : check p r) (n : Nat) (hn : K p (p-r) < n) :
    ∃ xs : List Int, xs.length = n ∧ fails p (p-r) xs := by
  unfold check at hc
  rw [Bool.and_eq_true, beq_iff_eq] at hc
  exact pad p (p-r) (short p r) n (by omega) hc.2

theorem short7 (r : Nat) (h : r ≤ 6) (n : Nat) (hn : K 7 (7-r) < n) :
    ∃ xs : List Int, xs.length = n ∧ fails 7 (7-r) xs := by
  apply beyond _ n hn
  have e : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases e with h|h|h|h|h|h|h <;> subst r <;> decide +kernel

#print axioms compare_limits
#print axioms pad
#print axioms short7
end Limits
