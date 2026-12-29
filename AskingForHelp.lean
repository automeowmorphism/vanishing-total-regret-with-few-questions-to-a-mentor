module

public import AskingForHelp.VCTwoLine
public import AskingForHelp.VCTwoPlane
public import AskingForHelp.ConvexNeg
public import AskingForHelp.ConvexPos
public import AskingForHelp.HalfSpaces

/-!
# Asking for help: when can an agent avoid every loss with few questions?

The solution to `AskingForHelpChallenge`.
-/

@[expose] public section

namespace AskingForHelp

/-- The class of all convex regions is possible in at most two dimensions, and it is not possible in
three or more. -/
theorem convexRegions_possible_iff (n : ℕ) (L : ℝ) (hL : 0 < L) (R : Regret) :
    Possible (convexRegions n) L R ↔ n ≤ 2 :=
  ⟨fun h ↦ not_lt.1 fun hn ↦ convexRegions_not_possible n hn L hL R h,
    fun hn ↦ convexRegions_possible n hn L hL R⟩

end AskingForHelp
