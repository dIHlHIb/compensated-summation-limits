import Safety
namespace Limits
open Binary
set_option maxHeartbeats 650000
variable {p D k : Nat} {x y : Int}

theorem evenGrid {d : Nat} (hd : 0 < d) (dy : (2*(d:Int)) ∣ y)
    (le : 2*(x-y).natAbs ≤ d) : grid even d x = y := by
  have pd : (0:Int) < d := by omega
  obtain ⟨q,hq⟩ := dy
  rw [Int.mul_assoc] at hq
  have h : y=(d:Int)*(2*q) := by rw [Int.mul_left_comm]; exact hq
  by_cases b : y ≤ x
  · have qr := (Int.ediv_emod_unique (a:=x) (b:=d) (q:=2*q) (r:=x-y) pd).2 (by omega)
    unfold grid even; dsimp only
    rw [qr.1,qr.2,if_neg (by simp only [beq_iff_eq]; omega)]
    exact h.symm
  · have qr := (Int.ediv_emod_unique (a:=x) (b:=d) (q:=2*q-1) (r:=x-y+d) pd).2
      (by rw [Int.mul_sub,Int.mul_one]; omega)
    unfold grid even; dsimp only
    rw [qr.1,qr.2,if_pos (by simp only [beq_iff_eq]; omega),Int.sub_add_cancel]
    exact h.symm

theorem evenRound (hp : 0 < p) (w : Word p y) (dy : OnGrid (k+1) y)
    (l : 2^(p+k) ≤ 2*x.natAbs) (le : 2*(x-y).natAbs ≤ 2^k) : rn p x=y := by
  have sh : k ≤ shift p x := by
    by_cases e : k=0
    · omega
    have lo : 2^(p+k-1) ≤ x.natAbs := by
      rw [show p+k=p+k-1+1 by omega,Nat.pow_succ] at l; omega
    have := Nat.pow_pos (n:=p+k-1) (by decide : 0 < 2)
    have := (Nat.le_log2 (by omega : x.natAbs ≠ 0)).mpr lo
    unfold shift; rw [lg_eq]; omega
  rcases Nat.eq_or_lt_of_le sh with h|h
  · unfold rn rnWith; rw [←h]
    apply evenGrid (Nat.pow_pos (by decide)) _ le
    unfold OnGrid at dy
    rw [Nat.pow_succ,Nat.mul_comm,Int.ofNat_mul] at dy; exact dy
  · have t := nearest_word hp w x
    apply Int.eq_of_sub_eq_zero
    apply Classical.byContradiction; intro ne
    have := grid_sep (Int.dvd_sub (grid_weaken (rounded_grid p x) h) dy) ne
    rw [Nat.pow_succ] at this
    have := Nat.pow_pos (n:=k) (by decide : 0 < 2)
    omega

theorem totals : total 2 = 1 ∧ total 3 = 3 ∧ total 4 = 5 ∧ weight 2=2 ∧ weight 3=2 := by
  have w1 := weight_block (j:=0) (n:=1) (by decide) (by decide)
  have w2 := weight_block (j:=1) (n:=2) (by decide) (by decide)
  have w3 := weight_block (j:=1) (n:=3) (by decide) (by decide)
  simp [total,w1,w2,w3,show weight 0=0 by rfl]

theorem lastCorrect {u v : Int} (hp : 0 < p) (ex : rn p v = v) :
    let c := rn p v
    let d := rn p (v-c)
    rn p (u+c)=rn p (u+v) ∧ rn p (u+rn p (c+d))=rn p (u+v) ∧
      rn p (rn p (u+c)+d)=rn p (u+v) := by
  simp [ex,rn_zero,show rn p (rn p (u+v))=_ from idempotent hp _]

theorem powerGrid (k n : Nat) : OnGrid k (↑(2^(n+k):Nat)) :=
  Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (by omega : k ≤ n+k))

theorem maxInput (hp : 7 ≤ p) (l : input p D x) :
    x.natAbs ≤ 2^(p+D)-2^D := by
  have le : x.natAbs < 2^(p+D) := by
    have := Nat.pow_pos (n:=p+D) (by decide : 0 < 2)
    simp only [input,decide_eq_true_eq] at l; omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show D+1 ≤ p+D by omega)
  rw [Nat.pow_succ] at h
  by_cases hi : 2^(p+D) ≤ 2*x.natAbs
  · have d := largeGrid (p:=p) (k:=D) hi
    simp only [input,decide_eq_true_eq] at l
    rw [show rn p x=x from l.1] at d
    have := Nat.le_of_dvd (show 0 < 2^(p+D)-x.natAbs by omega)
      (Nat.dvd_sub (Nat.pow_dvd_pow 2 (by omega : D ≤ p+D)) (by
        have := Int.natAbs_dvd_natAbs.mpr d; simpa using this))
    omega
  omega

theorem safeOne {p D : Nat} (hp : 7 ≤ p) (r : p-D=1)
    {a b c : Int} (ha : input p D a) (hb : input p D b) (hc : input p D c) :
    Correct p [a,b,c] := by
  have pos : 0 < p := by omega
  have ua := maxInput hp ha; have ub := maxInput hp hb; have uc := maxInput hp hc
  have f : 2^p = 2*2^D := by rw [show p=D+1 by omega,Nat.pow_succ,Nat.mul_comm]
  have d : 128*2^D ≤ 2^(p+D) := by
    rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have one := Nat.pow_pos (n:=D) (by decide : 0 < 2)
  simp only [input,decide_eq_true_eq] at ha hb hc
  let s := rn p (a+b)
  let u := s+c
  let v := (a+b-s)+(u-rn p u)
  have e := (cap even pos (show (a+b).natAbs ≤ 2^(p+(D+1)) by
    rw [←Nat.add_assoc,Nat.pow_succ]; omega)).1
  rw [Nat.pow_succ] at e
  change 2*(a+b-s).natAbs ≤ _ at e
  have sw := idempotent pos (a+b)
  have vfix : rn p v=v := by
    by_cases h : u.natAbs ≤ 2^(p+(D+1))
    · have er := (cap even pos h).1
      change 2*(u-rn p u).natAbs ≤ 2^(D+1) at er
      rw [Nat.pow_succ] at er
      apply fits (k:=0) pos (by simp [OnGrid])
      rw [Nat.add_zero]; unfold v; omega
    rw [←Nat.add_assoc,Nat.pow_succ] at h
    have ws : Word p (↑(2^(p+D):Nat)) := fits pos (powerGrid D p) (by simp)
    have ls : 2^(p+D) < s.natAbs := by unfold u at h; omega
    have lab : 2^(p+D) + 2^D ≤ (a+b).natAbs := by
      have m : 2^(p+D) < (a+b).natAbs := by
        apply Nat.lt_of_not_ge; intro l
        have t : s.natAbs ≤ (↑(2^(p+D):Nat):Int).natAbs := rn_upper ws (by simpa using l)
        omega
      have gr : OnGrid (D+1) s := largeGrid (p:=p) (by rw [←Nat.add_assoc,Nat.pow_succ]; omega)
      have dv := Int.natAbs_dvd_natAbs.mpr gr
      rw [Int.natAbs_ofNat,Nat.pow_succ] at dv
      have dd := Nat.pow_dvd_pow 2 (show D+1 ≤ p+D by omega)
      rw [Nat.pow_succ] at dd
      have := Nat.le_of_dvd (show 0 < s.natAbs-2^(p+D) by omega) (Nat.dvd_sub dv dd)
      omega
    have sb : s.natAbs ≤ 2*2^(p+D)-2*2^D := by
      let t := 2*2^(p+D)-2*2^D
      have w : Word p (t:Int) := by
        apply fits (k:=D+1) pos
        · apply Int.natAbs_dvd_natAbs.mp
          rw [Int.natAbs_ofNat,Int.natAbs_ofNat,Nat.pow_succ,Nat.mul_comm (2^D) 2]
          exact Nat.dvd_sub (Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow 2 (by omega)))
            (Nat.dvd_refl _)
        · rw [Int.natAbs_ofNat,←Nat.add_assoc,Nat.pow_succ]; unfold t; omega
      have high : s.natAbs ≤ (t:Int).natAbs := rn_upper w (by rw [Int.natAbs_ofNat]; unfold t; omega)
      simpa [t] using high
    have evenWord {x : Int} (w : Word p x) (l : 2^p ≤ x.natAbs) : OnGrid 1 x := by
      have t := largeGrid (p:=p) (k:=1) (x:=x) (by rw [Nat.pow_succ]; omega)
      rw [show rn p x=x from w] at t; exact t
    have da := evenWord ha.1 (by omega)
    have db := evenWord hb.1 (by omega)
    have dc := evenWord hc.1 (by unfold u at h; omega)
    have ds : OnGrid 1 s := grid_preserved p (Int.dvd_add da db)
    have du : OnGrid 1 u := Int.dvd_add ds dc
    have gr : OnGrid 1 v := Int.dvd_add (Int.dvd_sub (Int.dvd_add da db) ds)
      (Int.dvd_sub du (grid_preserved p du))
    apply fits pos gr
    have er := (cap even pos (show u.natAbs ≤ 2^(p+(D+1+1)) by
      rw [←Nat.add_assoc,←Nat.add_assoc,Nat.pow_succ,Nat.pow_succ]; unfold u; omega)).1
    change 2*(u-rn p u).natAbs ≤ 2^(D+1+1) at er
    rw [Nat.pow_succ,Nat.pow_succ] at er
    rw [Nat.pow_succ]; unfold v; omega
  have st : state p [a,b,c] = ⟨rn p u,rn p v,rn p (v-rn p v)⟩ := by
    simp only [state,List.foldl_cons,List.foldl_nil,oneStep ha.1,twoStep pos ha.1 hb.1]
    exact stepForm pos _ _ _ sw hc.1
  have sm : [a,b,c].sum=rn p u+v := by simp; unfold v u; omega
  unfold Correct; rw [st,sm]
  exact lastCorrect pos vfix
#print axioms safeOne
end Limits
