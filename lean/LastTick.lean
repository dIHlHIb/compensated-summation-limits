import Route
namespace Limits
open Binary
set_option maxHeartbeats 600000
variable {p D j k i : Nat} {N H F C S Q J M : Int}

theorem onScale (u : Int) {V : Int} (h : V=pow j) (dv : 2*V ∣ u) :
    OnGrid (D+j+1) (u*pow D) := by
  obtain ⟨r,hr⟩ := dv
  change pow (D+j+1) ∣ _
  rw [powAdd,powAdd,←h,hr]
  refine ⟨r,?_⟩
  change 2*V*r*pow D=pow D*V*2*r
  ac_rfl

theorem centre (hp : 0 < p) (hn : N=pow p) (hj : J=pow i)
    (dv : 2*J ∣ M) (l : J*N+J ≤ M) (u : M ≤ 2*(J*N)) {x : Int}
    (dist : (↑(x-M*pow D).natAbs:Int) < J*pow D) : rn p x=M*pow D := by
  have lk := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt (powPos D))
  have uk := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt (powPos D))
  rw [Int.add_mul] at lk; rw [Int.mul_assoc 2] at uk
  have e : (↑(2^(p+(D+i+1)):Nat):Int)=2*(J*N*pow D) := by
    change pow (p+(D+i+1))=_
    rw [powAdd,powAdd,powAdd,←hj,←hn]
    change N*(pow D*J*2)=_
    ac_rfl
  have s : (↑(2^(D+i+1):Nat):Int)=2*(J*pow D) := by
    change pow (D+i+1)=_
    rw [powAdd,powAdd,←hj]; change pow D*J*2=_; ac_rfl
  have := Nat.pow_pos (n:=p+(D+i+1)) (by decide : 0 < 2)
  exact roundTop hp (onScale M hj dv) (by omega) (by omega) (by omega)

/-- Two adjacent cells meet at z. The last stored high sum is independent
of which side is requested, so choose the side opposite the tie decision. -/
theorem tick (hp : 0 < p) (hn : N=pow p) (hj : J=pow i)
    (dv : 2*J ∣ M) (l : J*N+4*J ≤ M) (u : M ≤ 2*(J*N))
    (large : 4 ≤ J) :
    let z := (M-J)*pow D
    ∃ δ : Int, (δ=1 ∨ δ= -1) ∧ rn p (rn p z+δ)=rn p z ∧ rn p z ≠ rn p (z+δ) := by
  let z := (M-J)*pow D
  let a := (M-2*J)*pow D
  let b := M*pow D
  let g := J*pow D
  have eq : a=z-g ∧ b=z+g := by
    unfold a b z g; rw [Int.sub_mul,Int.sub_mul,Int.mul_assoc]; omega
  have gg : 4 ≤ g := by
    have := Int.mul_le_mul_of_nonneg_right large (Int.le_of_lt (powPos D))
    have := powPos D; unfold g; omega
  have da := Int.dvd_sub dv (Int.dvd_refl _)
  have ar {x : Int} (h : (↑(x-a).natAbs:Int) < g) : rn p x=a :=
    centre hp hn hj da (by omega) (by omega) h
  have br {x : Int} (h : (↑(x-b).natAbs:Int) < g) : rn p x=b :=
    centre hp hn hj dv (by omega) u h
  have w : Word p b := br (by omega)
  have er := nearest_word hp w z
  have big : 2^(p+(D+i+1)) ≤ 2*z.natAbs := by
    have e : (↑(2^(p+(D+i+1)):Nat):Int)=2*(J*N*pow D) := by
      change pow (p+(D+i+1))=_
      rw [powAdd,powAdd,powAdd,←hj,←hn]
      change N*(pow D*J*2)=_
      ac_rfl
    have h := Int.mul_le_mul_of_nonneg_right (show J*N ≤ M-J by omega) (Int.le_of_lt (powPos D))
    unfold z; omega
  have d := largeGrid (p:=p) big
  have step : (↑(2^(D+i+1):Nat):Int)=2*g := by
    change pow (D+i+1)=_
    rw [powAdd,powAdd,←hj]; change pow D*J*2=2*(J*pow D); ac_rfl
  have dz : rn p z=a ∨ rn p z=b := by
    by_cases ha : rn p z=a
    · exact .inl ha
    have sep := grid_sep (Int.dvd_sub d (onScale _ hj da)) (fun h => ha (Int.eq_of_sub_eq_zero h))
    change 2^(D+i+1) ≤ (rn p z-a).natAbs at sep
    omega
  change ∃ δ : Int, (δ=1 ∨ δ= -1) ∧ rn p (rn p z+δ)=rn p z ∧ rn p z ≠ rn p (z+δ)
  rcases dz with h|h
  · refine ⟨1,.inl rfl,?_,?_⟩
    · rw [h]; exact ar (by omega)
    · rw [h,br (x:=z+1) (by omega)]; omega
  · refine ⟨-1,.inr rfl,?_,?_⟩
    · rw [h]; exact br (by omega)
    · rw [h,ar (x:=z+ -1) (by omega)]; omega

theorem finishPath (c : Plan p D j k N H F)
    (path : Reach p D k (Q+F) S)
    (qg : 2*H ∣ Q) (ql : H*N+H ≤ Q) (qu : Q ≤ 2*(H*N))
    (rg : S+2 ≤ C ∧ C+2 ≤ S+H)
    (cl : 2*F+2 ≤ C) (cu : C ≤ 4*F) (cd : 4 ∣ C)
    (hj : J=pow i) (jl : 4 ≤ J)
    (dv : 2*J ∣ Q-C+J) (l : J*N+4*J ≤ Q-C+J) (u : Q-C+J ≤ 2*(J*N)) :
    ∃ xs : List Int, xs.length=k+1 ∧ fails p D xs := by
  have hp : 0 < p := by have := c.prec; omega
  have hf := c.unit
  have pD := powPos D
  have ht : 2*(F*pow D)=pow p := by
    have e := powAdd (p-1) 1
    rw [Nat.sub_add_cancel hp,Int.mul_comm] at e
    rw [hf]; exact e.symm
  have fn := c.fmin; have b := c.big
  have fp := powPos p
  obtain ⟨δ,sign,last,bad⟩ := tick (D:=D) hp c.size hj dv l u jl
  rw [show Q-C+J-J=Q-C by omega,Int.sub_mul] at last bad
  obtain ⟨xs,len,t⟩ := path
  let x := -(F*pow D)-(C-S)*pow D+δ
  have r₁ := Int.mul_le_mul_of_nonneg_right (show 2 ≤ C-S by omega) (Int.le_of_lt pD)
  have r₂ := Int.mul_le_mul_of_nonneg_right (show C-S ≤ H-2 by omega) (Int.le_of_lt pD)
  rw [Int.sub_mul H 2] at r₂
  have r₃ := Int.mul_le_mul_of_nonneg_right fn (Int.le_of_lt pD)
  rw [Int.mul_assoc] at r₃
  have high : (↑x.natAbs:Int) < pow p := by unfold x; omega
  have hx : input p D x := by
    apply legalAt (rn_small _ (Int.ofNat_lt.mp high))
    · apply Int.ofNat_le.mp; change pow (p-1) ≤ (x.natAbs:Int)
      unfold x; omega
    · exact Int.ofNat_lt.mp (Int.lt_of_lt_of_le high (powMono (by omega)))
  have hs : rn p ((Q+F)*pow D+x)=Q*pow D := by
    apply centre hp c.size c.blockSize qg ql qu
    rw [Int.add_mul]; unfold x; omega
  have c₁ := Int.mul_le_mul_of_nonneg_right cl (Int.le_of_lt pD)
  have c₂ := Int.mul_le_mul_of_nonneg_right cu (Int.le_of_lt pD)
  rw [Int.add_mul,Int.mul_assoc,ht] at c₁
  rw [Int.mul_assoc] at c₂
  have low : rn p (-(C*pow D)+δ)= -(C*pow D) := by
    have dn : OnGrid 2 (-(C*pow D)) := Int.dvd_neg.mpr (Int.dvd_trans cd (Int.dvd_mul_right ..))
    apply roundTie (k:=1) hp dn
    · rw [Nat.pow_add 2 p]; unfold pow at *; omega
    · rw [Nat.pow_succ]; unfold pow at *; omega
    · omega
  have eq : -(S*pow D)+((Q+F)*pow D+x-Q*pow D) = -(C*pow D)+δ := by
    unfold x; rw [Int.add_mul,Int.sub_mul]; omega
  have tinyδ : rn p δ=δ := rn_small _ (by
    have := powMono (show 1 ≤ p by omega); unfold pow at this; omega)
  have a := advance (d':=δ) hp t hx hs (by rw [eq,low] : rn p _ = -(C*pow D))
    (by rw [eq,show (0:Int)+(-(C*pow D)+δ - -(C*pow D))=δ by omega,tinyδ]) (by omega)
  rw [Int.sub_eq_add_neg] at last bad
  exact ⟨_,by simp [len],finish a rfl low last rfl bad⟩
end Limits
