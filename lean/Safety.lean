import Threshold
namespace Limits
open Binary
set_option maxHeartbeats 600000
variable {p D k : Nat} {x y : Int}

theorem largeGrid (h : 2^(p+k) ≤ 2*x.natAbs) : OnGrid k (rn p x) := by
  apply grid_weaken (rounded_grid p x)
  by_cases e : k=0
  · omega
  have l : 2^(p+k-1) ≤ x.natAbs := by
    rw [show p+k=p+k-1+1 by omega,Nat.pow_succ] at h; omega
  have a := Nat.pow_pos (n:=p+k-1) (by decide : 0 < 2)
  have := (Nat.le_log2 (by omega : x.natAbs ≠ 0)).mpr l
  unfold shift; rw [lg_eq]; omega

theorem roundsAt (w : Word p y) (gd : OnGrid k y)
    (l : 2^(p+k) ≤ 2*x.natAbs) (dist : 2*(x-y).natAbs < 2^k)
    (hp : 0 < p) : rn p x = y := by
  have r := nearest_word hp w x
  apply Int.eq_of_sub_eq_zero
  apply Classical.byContradiction; intro ne
  have := grid_sep (Int.dvd_sub (largeGrid l) gd) ne
  omega

/-- The last low addition may round. Both arguments of the final
    addition and the correction to the high-first result stay in one cell. -/
theorem extraRound (hp : 7 ≤ p) (hk : 2 ≤ k) (hk' : k+1 ≤ p)
    {u v : Int} (prev : 2*(v-(u-rn p u)).natAbs + 2^k < 2*2^p)
    (big : 2^p < v.natAbs)
    (small : 2*(v.natAbs+1) < 2*2^p+2^k)
    (hi : (rn p u).natAbs + 2^p ≤ 2^(p+(k+1))) :
    let s := rn p u
    let c := rn p v
    let d := rn p (v-c)
    rn p (s+c)=rn p (s+v) ∧ rn p (s+rn p (c+d))=rn p (s+v) ∧
      rn p (rn p (s+c)+d)=rn p (s+v) := by
  have pos : 0 < p := by omega
  have ru : 2^(p+k) < u.natAbs := by
    apply Nat.lt_of_not_ge; intro low
    have er := (cap even pos low).1
    unfold rn at prev; omega
  have hb : Word p (↑(2^(p+k):Nat)) := fits (k:=k) pos
    (Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (by omega : k ≤ p+k))) (by simp)
  have lr := rn_lower pos hb (x:=u) (by simp; omega)
  rw [Int.natAbs_ofNat] at lr
  have sg : OnGrid (k+1) (rn p u) := largeGrid (by
    rw [←Nat.add_assoc,Nat.pow_succ]; omega)
  have pg : OnGrid (k+1) (↑(2^p:Nat)) :=
    Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 hk')
  let a : Int := if v < 0 then -(↑(2^p:Nat):Int) else ↑(2^p:Nat)
  have ag : OnGrid (k+1) a := by unfold a; split; exact Int.dvd_neg.mpr pg; exact pg
  have al : a.natAbs = 2^p ∧ (v-a).natAbs + 2^p = v.natAbs := by
    unfold a; split <;> omega
  let s := rn p u
  let z := s+a
  have dg : OnGrid (k+1) z := Int.dvd_add sg ag
  have wz : Word p z := fits pos dg (by unfold z s; omega)
  have dz := grid_weaken dg (Nat.le_succ k)
  have pk : 2*2^k ≤ 2^p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk'
    rw [Nat.pow_succ] at this; omega
  have lk : 4*2^p ≤ 2^(p+k) := by
    rw [Nat.pow_add,Nat.mul_comm 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have ec := (cap even pos (show v.natAbs ≤ 2^(p+1) by rw [Nat.pow_succ]; omega)).1
  change 2*(v-rn p v).natAbs ≤ 2 at ec
  have we : rn p (v-rn p v)=v-rn p v :=
    fits (k:=0) pos (by simp [OnGrid]) (by rw [Nat.add_zero]; omega)
  have zl : 2^(p+k) ≤ z.natAbs+2^p := by unfold z s; omega
  have round {t : Int} (l : 2*(t-z).natAbs < 2^k) : rn p t=z :=
    roundsAt wz dz (by omega) l pos
  have vv : rn p (s+v)=z := round (by unfold z; omega)
  have cc : rn p (s+rn p v)=z := round (by unfold z; omega)
  dsimp only
  rw [we,show rn p v+(v-rn p v)=v by omega,vv,cc]
  exact ⟨rfl,rfl,round (by omega)⟩

theorem safeLarge {p D : Nat} (hp : 7 ≤ p) (hr : 3 ≤ p-D)
    (xs : List Int) (legal : xs.all (input p D)) (len : xs.length ≤ K p D) :
    Correct p xs := by
  let j := (p-D+1)/2
  let k := D+j
  obtain ⟨up,prev,after,gap,last⟩ := credits hp hr
  have pos : 0 < p := by omega
  have exacts {ys : List Int} (lg : ys.all (input p D)) (l : ys.length ≤ K p D-1) :
      Exact p D ys := exactThrough pos ys lg (by omega) (by
    have := Nat.mul_le_mul_right (2^D) (total_mono l); omega)
  by_cases l : xs.length ≤ K p D-1
  · exact (exacts legal l).correct pos
  rw [←List.reverse_reverse xs] at legal len l ⊢
  cases e : xs.reverse with
  | nil => rw [e] at l; simp at l
  | cons x ys =>
    rw [e,List.reverse_cons] at legal len l; rw [List.reverse_cons]
    generalize ys.reverse = zs at *
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at len l
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at legal
    have ll : zs.length+1=K p D := by omega
    have e' := exacts legal.1 (by omega)
    let s := (state p zs).s
    let u := s+x
    let v := (state p zs).c+(u-rn p u)
    have hx : Word p x := by have := legal.2; simp only [input,decide_eq_true_eq] at this; exact this.1
    have one := oneBound pos (Nat.le_trans len up) e'.high legal.2
    have nv : v.natAbs ≤ total (K p D)*2^D := by
      have f : (u-rn p u).natAbs ≤ weight zs.length * 2^D := one.2
      have := e'.low
      rw [←ll,total,Nat.add_mul]; unfold v; omega
    have eq : state p (zs++[x])=⟨rn p u,rn p v,rn p (v-rn p v)⟩ :=
      nextState pos e' hx
    have pair : (zs++[x]).sum=rn p u+v := by
      rw [sumLast,←e'.pair]; unfold v u s; omega
    unfold Correct
    rw [eq,pair]
    dsimp only [first,lowFirst,highFirst]
    by_cases lv : v.natAbs ≤ 2^p
    · have f : rn p v=v := fits (k:=0) pos (by simp [OnGrid]) lv
      simp [f,rn_zero,show rn p (rn p (u-rn p u+v))=_ from idempotent pos _,
        show rn p (rn p (rn p u+v))=_ from idempotent pos _]
    have hh : (rn p u).natAbs+2^p ≤ 2^(p+(k+1)) := by
      have h := Nat.mul_le_mul_right (2^(p+D)) last
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,←Nat.pow_add,Nat.mul_comm 2,←Nat.pow_succ] at h
      rw [show ((p-D+1)/2+(p+D)).succ=p+(k+1) by unfold k j; omega] at h
      have high : (rn p u).natAbs ≤ (zs.length+1)*2^(p+D) := one.1
      have pl := Nat.pow_le_pow_right (by decide : 0 < 2) (show p ≤ p+D by omega)
      rw [ll] at high; omega
    apply extraRound hp (k:=k) (by unfold k j; omega) (by unfold k j; omega) _ (by omega) _ hh
    · rw [show v-(u-rn p u)=(state p zs).c by unfold v; omega]
      have h := e'.low
      rw [show zs.length=K p D-1 by omega] at h
      unfold k j; omega
    · unfold k j; omega
#print axioms safeLarge
end Limits
