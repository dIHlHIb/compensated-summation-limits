import Scale
import Exact
import Wide

namespace Limits
open Binary

def Correct (p : Nat) (xs : List Int) :=
  let v := state p xs
  first p v = rn p xs.sum ∧ lowFirst p v = rn p xs.sum ∧ highFirst p v = rn p xs.sum

theorem oneStep {p : Nat} {a : Int} (h : Word p a) : step p init a = ⟨a,0,0⟩ := by
  unfold step init
  have e : rn p a = a := h
  dsimp only
  split
  · next b => have : a = 0 := by omega
              simp [this,rn_zero]
  · simp [e, rn_zero]

theorem twoStep {p : Nat} (hp : 0 < p) {a b : Int} (ha : Word p a) (hb : Word p b) :
    step p ⟨a,0,0⟩ b = ⟨rn p (a+b),a+b-rn p (a+b),0⟩ := by
  unfold step
  dsimp only
  split
  · next l =>
    simp only [fast_error hp ha hb l, Int.zero_add,
      show rn p (a+b-rn p (a+b)) = _ from residual hp ha hb, Int.sub_self, rn_zero]
  · next l =>
    simp only [fast_error hp hb ha (by omega), Int.zero_add,
      show rn p (b+a-rn p (b+a)) = _ from residual hp hb ha, Int.sub_self, rn_zero]
    rw [Int.add_comm b a]

theorem safe_two {p D : Nat} (hp : 0 < p) (xs : List Int)
    (h : xs.length ≤ 2) (legal : xs.all (input p D)) : Correct p xs := by
  cases xs with
  | nil => simp [Correct,first,lowFirst,highFirst,state,init,rn_zero]
  | cons a ys =>
    simp only [List.all_cons,Bool.and_eq_true,input,decide_eq_true_eq] at legal
    have ha := legal.1.1
    cases ys with
    | nil =>
      simp [Correct,first,lowFirst,highFirst,state,oneStep ha,rn_zero,show rn p a = a from ha]
    | cons b tail =>
      have e : tail = [] := by simpa using h
      subst tail
      have t := legal.2
      simp only [List.all_cons,Bool.and_eq_true,input,decide_eq_true_eq] at t
      have hb := t.1.1
      have he : rn p (a+b-rn p (a+b)) = a+b-rn p (a+b) := residual hp ha hb
      have hi : rn p (rn p (a+b)) = rn p (a+b) := idempotent hp _
      simp [Correct,first,lowFirst,highFirst,state,oneStep ha,twoStep hp ha hb,
        he,hi,show rn p (a+b)+(a+b-rn p (a+b))=a+b by omega]

/-- Exact length for r=0, D=p. For n>2 a single input defeats all
three algorithms at the last output, hence also the guarantee for all prefixes. -/
theorem sharp_wide {p : Nat} (hp : 7 ≤ p) (n : Nat) :
    (∀ xs : List Int, xs.length = n → xs.all (input p p) → Correct p xs) ↔ n ≤ K p p := by
  have k : K p p = 2 := by simp [K]
  rw [k]
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro bad
    obtain ⟨xs,len,fail⟩ := wide hp n bad
    simp only [fails,Bool.and_eq_true,decide_eq_true_eq] at fail
    exact fail.2.1 (h xs len fail.1.1).1
  · intro hn xs len l
    exact safe_two (by omega) xs (by omega) l

#print axioms safe_two
#print axioms sharp_wide
end Limits

namespace Limits
open Binary

inductive Order where
  | neumaier
  | kleinLow
  | kleinHigh

def result (p : Nat) (v : Acc) : Order → Int
  | .neumaier => first p v
  | .kleinLow => lowFirst p v
  | .kleinHigh => highFirst p v

def safe (p D n : Nat) (o : Order) :=
  ∀ xs : List Int, xs.length = n → xs.all (input p D) →
    result p (state p xs) o = rn p xs.sum

def safePrefixes (p D n : Nat) (o : Order) :=
  ∀ xs : List Int, xs.length = n → xs.all (input p D) →
    ∀ ys zs : List Int, xs = ys ++ zs → result p (state p ys) o = rn p ys.sum

theorem sharp_r0 {p D : Nat} (hp : 7 ≤ p) (hd : p ≤ D) (n : Nat) (o : Order) :
    (safe p D n o ↔ n ≤ K p D) ∧ (safePrefixes p D n o ↔ n ≤ K p D) := by
  have k : K p D = 2 := by simp [K, Nat.sub_eq_zero_of_le hd]
  rw [k]
  have failure : safe p D n o → n ≤ 2 := by
    intro h
    apply Nat.le_of_not_lt; intro b
    obtain ⟨xs,le,e⟩ := wide hp n b
    have t := scale_failure (by omega) (D-p) xs e
    rw [show p+(D-p) = D by omega] at t
    simp only [fails,Bool.and_eq_true,decide_eq_true_eq] at t
    have y := h _ (by rw [List.length_map, le]) t.1.1
    cases o with
    | neumaier => exact t.2.1 y
    | kleinLow => exact t.2.2.1 y
    | kleinHigh => exact t.2.2.2 y
  have prefix_safe : n ≤ 2 → safePrefixes p D n o := by
    intro h xs len legal ys zs eq
    subst xs
    rw [List.length_append] at len
    have valid : ys.all (input p D) := by
      rw [List.all_eq_true] at legal ⊢
      exact fun x hx => legal x (List.mem_append_left _ hx)
    have c := safe_two (by omega) ys (by omega) valid
    cases o with
    | neumaier => exact c.1
    | kleinLow => exact c.2.1
    | kleinHigh => exact c.2.2
  have last : safePrefixes p D n o → safe p D n o :=
    fun h xs len legal => h xs len legal xs [] (List.append_nil xs).symm
  exact ⟨⟨failure,fun h => last (prefix_safe h)⟩,⟨fun h => failure (last h),prefix_safe⟩⟩

#print axioms sharp_r0
end Limits
