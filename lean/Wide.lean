import Limits
namespace Limits
open Binary

-- Use u = 2^p as the number of lattice units per U here, not
-- the unit roundoff. The three inputs are U/2+t, 3U/2 and 2-U.
private theorem wideRN {p : Nat} (hp : 7 ≤ p) (u : Int) (hu : u = ↑(2^p:Nat)) :
    rn p (u/2+1) = u/2+1 ∧ rn p (3*u/2) = 3*u/2 ∧ rn p (u*u-u) = u*u-u ∧
    rn p (2*u+1) = 2*u ∧ rn p (u+1) = u ∧ rn p (u*u+u) = u*u ∧
    rn p (u*u+u+1) = u*u+2*u ∧ rn p (u*u+1) = u*u := by
  have big : 128 ≤ u := by rw [hu]; exact Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have d : 4 ∣ u := by rw [hu]; exact Int.natAbs_dvd_natAbs.mp (Nat.pow_dvd_pow 2 (show 2 ≤ p by omega))
  obtain ⟨v,hv⟩ := d
  have s : rn p (u/2+1) = u/2+1 := rn_small _ (by omega)
  have sc : rn p (3*u/2) = 3*u/2 := by
    rw [show 3*u/2=3*v*2 by omega, rn_twice (by omega), show rn p (3*v) = 3*v from rn_small _ (by omega)]
  have he : u = (2:Int)^p := by
    rw [hu]
    clear hp hu big hv s sc v u
    induction p with
    | zero => rfl
    | succ p ih => rw [Nat.pow_succ, Int.ofNat_mul, ih, Int.pow_succ]; rfl
  have z : rn p (u*u-u) = u*u-u := by
    have l := rn_scale (p:=p) (by omega) (u-1) p
    rw [show rn p (u-1)=u-1 from rn_small _ (by omega), ← he, Int.sub_mul, Int.one_mul] at l
    exact l
  have c : rn p (u+1) = u := by
    have sh := shift_binade (p:=p) (k:=0) (x:=u+1) (by rw [Nat.add_zero]; omega)
      (by rw [Nat.add_zero, Nat.pow_succ]; omega)
    unfold rn rnWith
    rw [sh]
    change (if 2*((u+1)%2) > 2 ∨ 2*((u+1)%2) = 2 ∧ ((u+1)/2%2 == 1) = true
      then (2:Int)*((u+1)/2+1) else 2*((u+1)/2)) = u
    rw [if_neg (by simp only [beq_iff_eq]; omega)]; omega
  have b : rn p (2*u+1) = 2*u := by
    have sh := shift_binade (p:=p) (k:=1) (x:=2*u+1) (by rw [Nat.pow_succ]; omega)
      (by rw [Nat.pow_succ, Nat.pow_succ]; omega)
    unfold rn rnWith
    rw [sh]
    change (if 2*((2*u+1)%4) > 4 ∨ 2*((2*u+1)%4) = 4 ∧ ((2*u+1)/4%2 == 1) = true
      then (4:Int)*((2*u+1)/4+1) else 4*((2*u+1)/4)) = 2*u
    rw [if_neg (by omega)]; omega
  have t := rn_scale (p:=p) (by omega) (u+1) p
  rw [c, ← he, Int.add_mul, Int.one_mul] at t
  refine ⟨s,sc,z,b,c,t,?_⟩
  have lo := Int.mul_le_mul_of_nonneg_right big (show 0 ≤ u by omega)
  have sq : (↑(2^(p+p):Nat):Int) = u*u := by rw [Nat.pow_add, Int.ofNat_mul, ← hu]
  have g : (↑(2^(p+1):Nat):Int) * (u/2) = u*u := by
    rw [Nat.pow_succ, Int.ofNat_mul, ← hu, Int.ofNat_two, Int.mul_assoc, show 2*(u/2)=u by omega]
  have stepSize : (↑(2^(p+1):Nat):Int) = 2*u := by rw [Nat.pow_succ]; omega
  have cell (r : Int) (l : 0 ≤ r) (h : r < 2*u) (m : r ≠ u) :
      rn p (u*u+r) = if r > u then u*u+2*u else u*u := by
    have sh := shift_binade (p:=p) (k:=p) (x:=u*u+r) (by omega) (by rw [Nat.pow_succ]; omega)
    have qr := (Int.ediv_emod_unique (a:=u*u+r) (b:=↑(2^(p+1):Nat)) (q:=u/2) (r:=r)
      (by omega)).2 (by omega)
    unfold rn rnWith grid
    dsimp only
    rw [sh,qr.1,qr.2,Int.mul_add,g,Int.mul_one]
    split <;> split <;> omega
  rw [Int.add_assoc,cell (u+1) (by omega) (by omega) (by omega),cell 1 (by omega) (by omega) (by omega)]
  omega

#print axioms wideRN

theorem wide {p : Nat} (hp : 7 ≤ p) (n : Nat) (hn : 3 ≤ n) :
    ∃ xs : List Int, xs.length = n ∧ fails p p xs := by
  let u : Int := ↑(2^p : Nat)
  have hu : u = ↑(2^p:Nat) := rfl
  have big : 128 ≤ u := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have sq : (↑(2^(p+p):Nat):Int) = u*u := by rw [Nat.pow_add, Int.ofNat_mul, ← hu]
  have lo := Int.mul_le_mul_of_nonneg_right big (show 0 ≤ u by omega)
  have half : (2^(p-1):Nat)*2 = 2^p := by rw [← Nat.pow_succ, show (p-1).succ=p by omega]
  obtain ⟨a,b,c,s,e,w,r,f⟩ := wideRN hp u hu
  have pos := rn_edge even (p:=p) (k:=0) (x:=u) (by omega) (by rw [Nat.add_zero]; omega)
  have neg := rn_edge even (p:=p) (k:=0) (x:=-u) (by omega) (by rw [Nat.add_zero]; omega)
  change rn p u = u at pos
  change rn p (-u) = -u at neg
  have h : rn p (-(u/2)) = -(u/2) := rn_small _ (by omega)
  have one : rn p 1 = 1 := rn_small _ (by omega)
  have edge : rn p (u*u) = u*u := rn_edge even (p:=p) (k:=p) (by omega) (by omega)
  have firstStep : step p init (u/2+1) = ⟨u/2+1,0,0⟩ := by
    simp only [step,init,if_neg (show ¬ (0:Int).natAbs ≥ (u/2+1).natAbs by omega)]
    simp [a, rn_zero]
  have next : step p ⟨u/2+1,0,0⟩ (3*u/2) = ⟨2*u,1,0⟩ := by
    simp only [step, if_neg (show ¬ (u/2+1).natAbs ≥ (3*u/2).natAbs by omega),
      show 3*u/2+(u/2+1)=2*u+1 by omega, s,show 3*u/2-2*u = -(u/2) by omega,
      h,show -(u/2)+(u/2+1)=1 by omega,one,Int.zero_add,Int.sub_self,rn_zero]
  have last : step p ⟨2*u,1,0⟩ (u*u-u) = ⟨u*u,u,1⟩ := by
    simp only [step, if_neg (show ¬ (2*u).natAbs ≥ (u*u-u).natAbs by omega),
      show u*u-u+2*u=u*u+u by omega, w,show u*u-u-u*u = -u by omega,neg,
      show -u+2*u=u by omega,pos,show 1+u=u+1 by omega,e,Int.zero_add,
      show u+1-u=1 by omega,one]
  apply pad p p [u/2+1,3*u/2,u*u-u] n (by simpa)
  have med : state p [u/2+1,3*u/2,u*u-u] = ⟨u*u,u,1⟩ := by
    simp [state,firstStep,next,last]
  simp only [fails, med, first,lowFirst,highFirst,List.sum_cons,List.sum_nil, Int.add_zero,
    show u/2+1+(3*u/2+(u*u-u))=u*u+u+1 by omega, r,w,e,f,
    Bool.and_eq_true, List.all_cons, List.all_nil,input,Word,decide_eq_true_eq,a,b,c]
  simp only [true_and, and_true]
  omega

#print axioms wide
end Limits
