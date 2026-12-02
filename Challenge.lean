module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.ResiduallyFinite

@[expose] public section

namespace Mathoverflow513767

universe u

/-- A virtually nilpotent group has a nilpotent subgroup of finite index. -/
def VirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- A group is just non-virtually-nilpotent if it is not virtually nilpotent and every proper
quotient (by a nontrivial normal subgroup) is virtually nilpotent. -/
def JustNonVirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ¬ VirtuallyNilpotent G ∧
    ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → VirtuallyNilpotent (G ⧸ N)

/-- **Disproof of MathOverflow 513767.** Not every finitely generated, residually finite,
non-virtually-nilpotent group admits a residually finite just non-virtually-nilpotent quotient
(uniformly in every universe `Type u`). -/
theorem mathoverflow_513767 :
    ¬ (∀ (G : Type u) [Group G], Group.FG G → Group.ResiduallyFinite G →
      ¬ VirtuallyNilpotent G → ∃ (N : Subgroup G) (_ : N.Normal),
        Group.ResiduallyFinite (G ⧸ N) ∧ JustNonVirtuallyNilpotent (G ⧸ N)) := by
  sorry

end Mathoverflow513767

end
