import Row1
import Row2
import Row3
import Row4
import Row5
import Row6
namespace Limits
open Binary
theorem shortRows {p D : Nat} (hp : 7 ≤ p) (hd : D < p) (hr : p-D ≤ 6) :
    ∃ xs : List Int, xs.length=K p D+1 ∧ fails p D xs := by
  unfold K
  have h : p-D=1 ∨ p-D=2 ∨ p-D=3 ∨ p-D=4 ∨ p-D=5 ∨ p-D=6 := by omega
  rcases h with h|h|h|h|h|h <;> rw [h]
  · exact row1 hp h
  · exact row2 hp h
  · exact row3 hp h
  · exact row4 hp h
  · exact row5 hp h
  · exact row6 hp h

theorem limitsOfFailure {p D : Nat} (hp : 7 ≤ p) (hd : D < p)
    (bad : ∃ xs : List Int, xs.length=K p D+1 ∧ fails p D xs) (n : Nat) (o : Order) :
    (safe p D n o ↔ n ≤ K p D) ∧ (safePrefixes p D n o ↔ n ≤ K p D) := by
  have failure : safe p D n o → n ≤ K p D := by
    intro h
    apply Nat.le_of_not_lt; intro b
    obtain ⟨xs,xl,xf⟩ := bad
    obtain ⟨ys,len,e⟩ := pad p D xs n (by omega) xf
    simp only [fails,Bool.and_eq_true,decide_eq_true_eq] at e
    have y := h _ len e.1.1
    cases o with
    | neumaier => exact e.2.1 y
    | kleinLow => exact e.2.2.1 y
    | kleinHigh => exact e.2.2.2 y
  exact ⟨⟨failure,fun h => (allSafe hp hd n h o).1⟩,⟨fun h => failure
    (fun xs l legal => h xs l legal xs [] (List.append_nil xs).symm),
    fun h => (allSafe hp hd n h o).2⟩⟩

theorem sharpShort {p D : Nat} (hp : 7 ≤ p) (hd : D < p) (hr : p-D ≤ 6)
    (n : Nat) (o : Order) :
    (safe p D n o ↔ n ≤ K p D) ∧ (safePrefixes p D n o ↔ n ≤ K p D) :=
  limitsOfFailure hp hd (shortRows hp hd hr) n o

example : ¬safe 24 18 14 .neumaier := by
  rw [(sharpShort (p:=24) (D:=18) (by decide) (by decide) (by decide) 14 .neumaier).1]
  decide
#print axioms sharpShort
end Limits
