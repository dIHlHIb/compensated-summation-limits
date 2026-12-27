import Small
namespace Limits
open Binary
set_option maxHeartbeats 700000
variable {p D : Nat}

/-- At r=2 the last low update may be a tie. The common centre is
    even on the coarser grid even if the final sum is just below 4. -/
theorem lastFour (hp : 7 ≤ p) (r : p-D=2) {u v : Int}
    (prev : (v-(u-rn p u)).natAbs ≤ 3*2^D)
    (small : v.natAbs ≤ 5*2^D) (hi : u.natAbs < 4*2^(p+D)) :
    let s := rn p u
    let c := rn p v
    let d := rn p (v-c)
    rn p (s+c)=rn p (s+v) ∧ rn p (s+rn p (c+d))=rn p (s+v) ∧
      rn p (rn p (s+c)+d)=rn p (s+v) := by
  have pos : 0 < p := by omega
  have f : 2^p = 4*2^D := by rw [show p=D+2 by omega,Nat.pow_add,Nat.mul_comm]
  by_cases low : v.natAbs ≤ 2^p
  · exact lastCorrect pos (fits (k:=0) pos (by simp [OnGrid]) low)
  have ge : 32 ≤ 2^D := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ D by omega)
  have hu : 2*2^(p+D) < u.natAbs := by
    apply Nat.lt_of_not_ge; intro l
    have h := (cap even pos (show u.natAbs ≤ 2^(p+(D+1)) by
      rw [←Nat.add_assoc,Nat.pow_succ]; omega)).1
    rw [Nat.pow_succ] at h
    unfold rn at prev; omega
  let s := rn p u
  let a : Int := if v < 0 then -(↑(2^p:Nat):Int) else ↑(2^p:Nat)
  let z := s+a
  have vg : a.natAbs=2^p ∧ (v-a).natAbs ≤ 2^D := by unfold a; split <;> omega
  have sg : OnGrid (D+2) s := largeGrid (p:=p) (by
    rw [←Nat.add_assoc,Nat.pow_add 2 (p+D) 2]; omega)
  have ag : OnGrid (D+2) a := by
    have dg : OnGrid (D+2) (↑(2^p:Nat)) :=
      Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (by omega : D+2 ≤ p))
    unfold a; split; exact Int.dvd_neg.mpr dg; exact dg
  have dz : OnGrid (D+2) z := Int.dvd_add sg ag
  have prev' : (s+v-u).natAbs ≤ 3*2^D := by unfold s; omega
  have bounds : 2*2^(p+D)-5*2^D ≤ z.natAbs ∧ z.natAbs < 4*2^(p+D)+4*2^D := by
    unfold z; omega
  have upper : z.natAbs ≤ 2^(p+(D+2)) := by
    have dv := Int.natAbs_dvd_natAbs.mpr dz
    rw [Int.natAbs_ofNat] at dv
    have high := Nat.pow_dvd_pow 2 (show D+2 ≤ p+(D+2) by omega)
    apply Nat.le_of_not_lt; intro h
    have l := Nat.le_of_dvd (show 0 < z.natAbs-2^(p+(D+2)) by omega) (Nat.dvd_sub dv high)
    rw [←Nat.add_assoc,Nat.pow_add 2 (p+D) 2,Nat.pow_add 2 D 2] at l
    rw [←Nat.add_assoc,Nat.pow_add 2 (p+D) 2] at h
    omega
  have wz := fits pos dz upper
  have vp := (cap even pos (show v.natAbs ≤ 2^(p+1) by rw [Nat.pow_succ]; omega)).1
  change 2*(v-rn p v).natAbs ≤ 2 at vp
  have we : rn p (v-rn p v)=v-rn p v :=
    fits (k:=0) pos (by simp [OnGrid]) (by rw [Nat.add_zero]; omega)
  have ww : Word p (↑(5*2^D:Nat)) := by
    apply fits (k:=D) pos
    · rw [Int.ofNat_mul]; exact ⟨5,Int.mul_comm ..⟩
    · rw [Int.natAbs_ofNat,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by omega)
  have cv := rn_upper ww (x:=v) (by simpa using small)
  rw [Int.natAbs_ofNat] at cv
  have av : (rn p v-a).natAbs ≤ 2^D := by unfold a; split <;> omega
  have gf : 128*2^D ≤ 2^(p+D) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have near {t : Int} (l : (t-z).natAbs ≤ 2^D) : rn p t=z :=
    evenRound (k:=D+1) pos wz dz (by rw [←Nat.add_assoc,Nat.pow_succ]; omega)
      (by rw [Nat.pow_succ]; omega)
  have vv : rn p (s+v)=z := near (by unfold z; omega)
  have cc : rn p (s+rn p v)=z := near (by unfold z; omega)
  dsimp only
  rw [we,show rn p v+(v-rn p v)=v by omega,vv,cc]
  exact ⟨rfl,rfl,near (by omega)⟩

theorem safeFour (hp : 7 ≤ p) (r : p-D=2)
    {xs : List Int} (legal : xs.all (input p D)) (len : xs.length=4) : Correct p xs := by
  have pos : 0 < p := by omega
  have ge : 128 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  have f : 2^p = 4*2^D := by rw [show p=D+2 by omega,Nat.pow_add,Nat.mul_comm]
  rw [←List.reverse_reverse xs] at legal len ⊢
  generalize xs.reverse=ys at *
  cases ys with
  | nil => simp at len
  | cons x ys =>
    rw [List.reverse_cons] at legal len ⊢
    generalize ys.reverse=zs at *
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at legal
    simp only [List.length_append,List.length_cons,List.length_nil] at len
    have l : zs.length=3 := by omega
    have e := exactThrough pos zs legal.1 (by omega) (by rw [l,totals.2.1]; omega)
    have hx : Word p x := by have := legal.2; simp only [input,decide_eq_true_eq] at this; exact this.1
    let s := (state p zs).s
    let u := s+x
    let v := (state p zs).c+(u-rn p u)
    have el := e.low; have eh := e.high
    rw [l,totals.2.1] at el; rw [l] at eh
    have t := (oneBound pos (show zs.length+1 ≤ 2^p by omega) e.high legal.2).2
    rw [l,totals.2.2.2.2] at t
    change (u-rn p u).natAbs ≤ 2*2^D at t
    have eq : state p (zs++[x])=⟨rn p u,rn p v,rn p (v-rn p v)⟩ := nextState pos e hx
    have pair : (zs++[x]).sum=rn p u+v := by
      rw [sumLast,←e.pair]; unfold v u s; omega
    have ux := maxInput hp legal.2
    have uk : u.natAbs < 4*2^(p+D) := by
      have := Nat.pow_pos (n:=D) (by decide : 0 < 2)
      have := Nat.pow_pos (n:=p+D) (by decide : 0 < 2)
      unfold u s; omega
    unfold Correct
    rw [eq,pair]
    exact lastFour hp r (v:=v) (by unfold v; omega) (by unfold v; omega) uk

theorem safety (hp : 7 ≤ p) (hd : D < p) (xs : List Int) (legal : xs.all (input p D))
    (len : xs.length ≤ K p D) : Correct p xs := by
  by_cases hr : 3 ≤ p-D
  · exact safeLarge hp hr xs legal len
  have f : K p D=p-D+2 := by simp [K,show p-D<3 by omega]
  by_cases l : xs.length ≤ 2
  · exact safe_two (by omega) xs l legal
  by_cases h : p-D=2
  · by_cases len' : xs.length=4
    · exact safeFour hp h legal len'
    have ge : 128 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    exact (exactThrough (by omega : 0 < p) xs legal (by omega) (by
      rw [show xs.length=3 by omega,totals.2.1,show p=D+2 by omega,Nat.pow_add]; omega)).correct (by omega)
  have three : xs.length=3 := by omega
  match xs with
  | [a,b,c] =>
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at legal
    exact safeOne hp (by omega) legal.1 legal.2.1 legal.2.2
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at three

theorem allSafe (hp : 7 ≤ p) (hd : D < p) (n : Nat) (hn : n ≤ K p D) (o : Order) :
    safe p D n o ∧ safePrefixes p D n o := by
  have f : safePrefixes p D n o := by
    intro xs l legal ys zs eq
    subst xs
    rw [List.length_append] at l
    rw [List.all_append,Bool.and_eq_true] at legal
    have h := safety hp hd ys legal.1 (by omega)
    cases o with
    | neumaier => exact h.1
    | kleinLow => exact h.2.1
    | kleinHigh => exact h.2.2
  exact ⟨fun xs l legal => f xs l legal xs [] (List.append_nil xs).symm, f⟩

example : Correct 7 [64,127,-100,98] :=
  safety (p:=7) (D:=0) (by decide) (by decide) _ (by decide +kernel) (by decide)
example (o : Order) : safe 7 5 4 o ∧ safePrefixes 7 5 4 o :=
  allSafe (by decide) (by decide) 4 (by decide) o
#print axioms safety
#print axioms allSafe
end Limits
