import Limits
namespace Limits
open Binary
def more (k : Nat) (x : Int) := x*2^k
def larger (k : Nat) (v : Acc) : Acc := ⟨more k v.s,more k v.c,more k v.d⟩

theorem scale_step {p : Nat} (hp : 0 < p) (k : Nat) (v : Acc) (x : Int) :
    step p (larger k v) (more k x) = larger k (step p v x) := by
  have h : (larger k v).s.natAbs ≥ (more k x).natAbs ↔ v.s.natAbs ≥ x.natAbs := by
    simp only [larger, more, Int.natAbs_mul, abs_two, ge_iff_le]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide)), Nat.mul_le_mul_right _⟩
  unfold step
  simp only [h]
  split <;> simp only [larger,more,← Int.add_mul,← Int.sub_mul,rn_scale hp]

theorem scale_run {p : Nat} (hp : 0 < p) (k : Nat) (xs : List Int) :
    state p (xs.map (more k)) = larger k (state p xs) := by
  have gen (v : Acc) :
      (xs.map (more k)).foldl (step p) (larger k v) = larger k (xs.foldl (step p) v) := by
    induction xs generalizing v with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons,List.foldl_cons,scale_step hp,ih]
  have t := gen init
  rw [show larger k init = init by simp [init,larger,more]] at t
  exact t

theorem scale_input {p D : Nat} (hp : 0 < p) (k : Nat) (x : Int) (h : input p D x) :
    input p (D+k) (more k x) := by
  simp only [input,Word,decide_eq_true_eq] at h ⊢
  simp only [more,rn_scale hp,h.1,Int.natAbs_mul,abs_two]
  refine ⟨True.intro,?_⟩
  rcases h.2 with e|⟨l,u⟩
  · left; rw [e,Int.zero_mul]
  right
  rw [← Nat.add_assoc,Nat.pow_add 2 (p+D)]
  exact ⟨Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))),
    Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (by decide))⟩

theorem scale_failure {p D : Nat} (hp : 0 < p) (k : Nat) (xs : List Int) (bad : fails p D xs) :
    fails p (D+k) (xs.map (more k)) := by
  have s : (xs.map (more k)).sum = xs.sum * 2^k := by
    clear bad
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,more,Int.add_mul]
      exact congrArg (x * 2^k + ·) (by simpa [more] using ih)
  have lift {a b : Int} (h : a ≠ b) : a*2^k ≠ b*2^k := by
    have z : 0 < (2:Int)^k := by
      clear s
      induction k with
      | zero => decide
      | succ k ih => rw [Int.pow_succ]; exact Int.mul_pos ih (by decide)
    rcases Int.lt_or_gt_of_ne h with l|l
    · exact Int.ne_of_lt (Int.mul_lt_mul_of_pos_right l z)
    · exact Int.ne_of_gt (Int.mul_lt_mul_of_pos_right l z)
  simp only [fails,Bool.and_eq_true,decide_eq_true_eq, List.all_eq_true] at bad ⊢
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro y h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact scale_input hp k _ (bad.1.1 x hx)
  · rw [s,scale_run hp]; simp only [larger,more,← Int.add_mul,bad.1.2]
  · rw [s,scale_run hp]
    simp only [first,lowFirst,highFirst,larger,more,← Int.add_mul,rn_scale hp]
    exact ⟨lift bad.2.1,lift bad.2.2.1,lift bad.2.2.2⟩

#print axioms scale_failure
end Limits
