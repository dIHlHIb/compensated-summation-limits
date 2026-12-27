import Trace
namespace Limits
open Binary
set_option maxHeartbeats 1100000

theorem row6 {p D : Nat} (hp : 7 ≤ p) (hr : p-D=6) :
    ∃ xs : List Int, xs.length=14 ∧ fails p D xs := by
  have hp0 : 0 < p := by omega
  let U := (↑(2^D:Nat):Int)
  let Z := (↑(2^(p-2+D):Nat):Int)
  obtain ⟨big,lo,base,prec,half,gz,gu⟩ := scaleData hp hr (by decide) (by decide) (by omega)
  change 32*U ≤ Z at big
  change 2 ≤ U at lo
  change (↑(2^(p+D):Nat):Int)=4*Z at base
  change (↑(2^p:Nat):Int)=64*U at prec
  change (↑(2^(p-1):Nat):Int)=32*U at half
  change OnGrid (D+5) Z at gz
  change OnGrid D U at gu
  have low : (↑(2^(p+1):Nat):Int)=128*U := by rw [Nat.pow_succ]; omega
  have below : (↑(2^(p+2):Nat):Int)=256*U := by rw [Nat.pow_add]; omega
  have ue : (↑(2^D:Nat):Int)=U := rfl
  have ⟨b1,u1⟩ := sizesAt ue base 1
  change (↑(2^(p+(D+1)):Nat):Int)=4*Z*2 at b1
  change (↑(2^(D+1):Nat):Int)=U*2 at u1
  have ⟨b2,u2⟩ := sizesAt ue base 2
  change (↑(2^(p+(D+2)):Nat):Int)=4*Z*4 at b2
  change (↑(2^(D+2):Nat):Int)=U*4 at u2
  have ⟨b3,u3⟩ := sizesAt ue base 3
  change (↑(2^(p+(D+3)):Nat):Int)=4*Z*8 at b3
  change (↑(2^(D+3):Nat):Int)=U*8 at u3
  have ⟨b4,u4⟩ := sizesAt ue base 4
  change (↑(2^(p+(D+4)):Nat):Int)=4*Z*16 at b4
  change (↑(2^(D+4):Nat):Int)=U*16 at u4
  have ⟨b5,u5⟩ := sizesAt ue base 5
  change (↑(2^(p+(D+5)):Nat):Int)=4*Z*32 at b5
  change (↑(2^(D+5):Nat):Int)=U*32 at u5
  have t0 := start p D
  have t1 := advance (x:=4*Z-32*U) (s':=4*Z-32*U) (c':=0) (d':=0) hp0 t0
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-32) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (wordAt hp0 (gridLin (a:=4) (b:=-32) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t2 := advance (x:=4*Z-1*U) (s':=8*Z-32*U) (c':=-1*U) (d':=0) hp0 t1
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-1) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=8) (b:=-8) (grid_weaken gz (by omega : D+2 ≤ D+5)) (uGrid (m:=2) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t3 := advance (x:=4*Z-2*U) (s':=12*Z-32*U) (c':=-3*U) (d':=0) hp0 t2
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-2) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=12) (b:=-4) (grid_weaken gz (by omega : D+3 ≤ D+5)) (uGrid (m:=3) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t4 := advance (x:=4*Z-2*U) (s':=16*Z-32*U) (c':=-5*U) (d':=0) hp0 t3
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-2) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=16) (b:=-4) (grid_weaken gz (by omega : D+3 ≤ D+5)) (uGrid (m:=3) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t5 := advance (x:=4*Z-4*U) (s':=20*Z-32*U) (c':=-9*U) (d':=0) hp0 t4
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-4) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=20) (b:=-2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t6 := advance (x:=4*Z-4*U) (s':=24*Z-32*U) (c':=-13*U) (d':=0) hp0 t5
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-4) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=24) (b:=-2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t7 := advance (x:=4*Z-4*U) (s':=28*Z-32*U) (c':=-17*U) (d':=0) hp0 t6
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-4) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=28) (b:=-2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t8 := advance (x:=4*Z-4*U) (s':=32*Z-32*U) (c':=-21*U) (d':=0) hp0 t7
    (legalAt (wordAt hp0 (gridLin (a:=4) (b:=-4) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=32) (b:=-2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t9 := advance (x:=3*Z+24*U) (s':=35*Z) (c':=-29*U) (d':=0) hp0 t8
    (legalAt (wordAt hp0 (gridLin (a:=3) (b:=24) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=35) (b:=0) (grid_weaken gz (by omega : D+5 ≤ D+5)) (uGrid (m:=5) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t10 := advance (x:=1*Z+24*U) (s':=36*Z+32*U) (c':=-37*U) (d':=0) hp0 t9
    (legalAt (wordAt hp0 (gridLin (a:=1) (b:=24) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=36) (b:=1) (grid_weaken gz (by omega : D+5 ≤ D+5)) (uGrid (m:=5) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t11 := advance (x:=-1*Z-40*U) (s':=35*Z) (c':=-45*U) (d':=0) hp0 t10
    (legalAt (wordAt hp0 (gridLin (a:=-1) (b:=-40) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=35) (b:=0) (grid_weaken gz (by omega : D+5 ≤ D+5)) (uGrid (m:=5) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t12 := advance (x:=1*Z+24*U) (s':=36*Z+32*U) (c':=-53*U) (d':=0) hp0 t11
    (legalAt (wordAt hp0 (gridLin (a:=1) (b:=24) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=36) (b:=1) (grid_weaken gz (by omega : D+5 ≤ D+5)) (uGrid (m:=5) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t13 := advance (x:=-4*Z+24*U) (s':=32*Z+64*U) (c':=-61*U) (d':=0) hp0 t12
    (legalAt (wordAt hp0 (gridLin (a:=-4) (b:=24) (grid_weaken gz (by omega : D+0 ≤ D+5)) (uGrid (m:=0) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTie hp0 (gridLin (a:=32) (b:=2) (grid_weaken gz (by omega : D+5 ≤ D+5)) (uGrid (m:=5) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  have t14 := advance (x:=-39*U-1) (s':=32*Z+32*U) (c':=-68*U) (d':=-1) hp0 t13
    (legalAt (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega))
    (roundTop hp0 (gridLin (a:=32) (b:=2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (roundTie hp0 (gridLin (a:=0) (b:=-34) (grid_weaken gz (by omega : 2 ≤ D+5)) (grid_weaken (uGrid (m:=1) gu) (by omega : 2 ≤ D+1)) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (tiny hp0 (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)
  exact ⟨_,rfl,finish (y:=32*Z-32*U) (z:=32*Z-40*U) t14
    (roundTie hp0 (gridLin (a:=32) (b:=-2) (grid_weaken gz (by omega : D+4 ≤ D+5)) (uGrid (m:=4) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (roundTie hp0 (gridLin (a:=0) (b:=-34) (grid_weaken gz (by omega : 2 ≤ D+5)) (grid_weaken (uGrid (m:=1) gu) (by omega : 2 ≤ D+1)) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (roundTie hp0 (gridLin (a:=32) (b:=-4) (grid_weaken gz (by omega : D+3 ≤ D+5)) (uGrid (m:=3) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega))
    (roundTop hp0 (gridLin (a:=32) (b:=-5) (grid_weaken gz (by omega : D+3 ≤ D+5)) (uGrid (m:=3) gu) (by (try simp only [Int.reducePow]); omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega) (by omega) (by omega)) (by (try simp only [Nat.add_zero,Nat.add_assoc D,Nat.reduceAdd]); omega)⟩
#print axioms row6
end Limits
