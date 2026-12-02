module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.ResiduallyFinite

import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disproof of MathOverflow 513767: Just Non-Virtually-Nilpotent Quotients

We refute MathOverflow #513767 in every universe `Type u`: there exists a 2-generated, residually
finite group `G` that is not virtually nilpotent yet admits **no** residually finite just
non-virtually-nilpotent (JNVN) quotient.

Specifically, let `G = ⟨t, s⟩ ≤ ∀ k : ℕ, alternatingGroup (Fin (2 * k + 5))` (a B. H. Neumann
group), where `t k = finRotate (2 * k + 5)` is the `(2k + 5)`-cycle `x ↦ x + 1` and `s k` is the
3-cycle `(0, 1, 2)`. Then:
1. `G` is 2-generated and residually finite (via coordinate projections).
2. `G` contains the restricted direct sum `K` of all `alternatingGroup (Fin (2 * k + 5))` (using
   the commutators `[s, t^{2k+3} s t^{-(2k+3)}]` and simplicity of `A_{2k+5}` for `2k + 5 ≥ 5`).
3. `G ⧸ K` is isomorphic to the lamp-shuffler-type permutation group `H = ⟨tZ, sZ⟩ ≤ Perm ℤ`
   (`tZ(z) = z + 1`, `sZ = (0, 1, 2)`), which equals `AZ ⋊ ⟨tZ⟩` where `AZ` is the infinite simple
   group of finitely supported even permutations of `ℤ`.
4. `H` is neither virtually nilpotent nor residually finite, and classifying every normal subgroup
   `N ◁ G` via the dichotomy `N̄ ⊓ AZ = ⊥` vs. `AZ ≤ N̄` shows that `G ⧸ K ≃* H` is the unique JNVN
   quotient of `G`; hence no JNVN quotient of `G` is residually finite.
-/

@[expose] public section

namespace Mathoverflow513767

universe u

/-- A virtually nilpotent group has a nilpotent subgroup of finite index. -/
def VirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- Proper quotient maps are the quotients by nontrivial normal subgroups. -/
def JustNonVirtuallyNilpotent (G : Type u) [Group G] : Prop :=
  ¬ VirtuallyNilpotent G ∧
    ∀ (N : Subgroup G) (_ : N.Normal), N ≠ ⊥ → VirtuallyNilpotent (G ⧸ N)

section Construction

open Equiv Equiv.Perm Subgroup

/-! ### Part 1: Invariance of virtual nilpotence, residual finiteness, and JNVN -/

private lemma finiteIndex_map_of_surjective {A : Type*} {B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (L : Subgroup A) [L.FiniteIndex] :
    (L.map f).FiniteIndex := by
  have : ((L.map f).comap f).FiniteIndex := finiteIndex_of_le (le_comap_map f L)
  exact ⟨fun h0 => FiniteIndex.index_ne_zero (H := (L.map f).comap f)
    (by rwa [index_comap_of_surjective _ hf])⟩

private lemma normal_map_of_surjective {A : Type*} {B : Type*} [Group A] [Group B]
    {f : A →* B} (hf : Function.Surjective f) (L : Subgroup A) [hL : L.Normal] :
    (L.map f).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ y
  obtain ⟨g, rfl⟩ := hf y
  exact ⟨g * x * g⁻¹, hL.conj_mem x hx g, by simp⟩

private lemma virtuallyNilpotent_of_surjective {A : Type*} {B : Type*} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) (hA : VirtuallyNilpotent A) :
    VirtuallyNilpotent B := by
  rcases hA with ⟨L, hLfi, hLnil⟩
  refine ⟨L.map f, finiteIndex_map_of_surjective f hf L, ?_⟩
  let fL : L →* L.map f :=
    { toFun := fun x => ⟨f x.1, x.1, x.2, rfl⟩
      map_one' := Subtype.ext f.map_one
      map_mul' := fun x y => Subtype.ext (f.map_mul x.1 y.1) }
  have hsurj : Function.Surjective fL := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  exact Group.nilpotent_of_surjective fL hsurj

private lemma virtuallyNilpotent_congr {A : Type*} {B : Type*} [Group A] [Group B]
    (e : A ≃* B) : VirtuallyNilpotent A ↔ VirtuallyNilpotent B :=
  ⟨virtuallyNilpotent_of_surjective e.toMonoidHom e.surjective,
    virtuallyNilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective⟩

private lemma residuallyFinite_of_mulEquiv {A : Type*} {B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : Group.ResiduallyFinite A) : Group.ResiduallyFinite B := by
  rw [Group.residuallyFinite_iff_exists_finiteIndex] at hA ⊢
  intro b hb
  have hne : e.symm b ≠ 1 := fun h => hb (by simpa using congrArg e h)
  obtain ⟨L, hLfi, hnot⟩ := hA (e.symm b) hne
  refine ⟨L.map e.toMonoidHom, finiteIndex_map_of_surjective e.toMonoidHom e.surjective L, ?_⟩
  rintro ⟨x, hx, hxb⟩
  have hx' : x = e.symm b := by simpa using congrArg e.symm hxb
  exact hnot (hx' ▸ hx)

private lemma justNonVirtuallyNilpotent_of_mulEquiv {A : Type*} {B : Type*} [Group A] [Group B]
    (e : A ≃* B) (hA : JustNonVirtuallyNilpotent A) : JustNonVirtuallyNilpotent B := by
  refine ⟨fun hB => hA.1 ((virtuallyNilpotent_congr e).mpr hB), fun M hM hMne => ?_⟩
  have hcomap_ne : M.comap e.toMonoidHom ≠ ⊥ := by
    intro hbot
    apply hMne
    rw [eq_bot_iff]
    intro b hb
    have hm : e.symm b ∈ M.comap e.toMonoidHom := by simp [hb]
    rw [hbot, mem_bot] at hm
    simpa using congrArg e hm
  have hvn := hA.2 (M.comap e.toMonoidHom) inferInstance hcomap_ne
  let q : A ⧸ M.comap e.toMonoidHom →* B ⧸ M :=
    QuotientGroup.lift (M.comap e.toMonoidHom) ((QuotientGroup.mk' M).comp e.toMonoidHom)
      (fun _ hx => (QuotientGroup.eq_one_iff _).mpr hx)
  have hq : Function.Surjective q := fun y => by
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M y
    refine ⟨QuotientGroup.mk' _ (e.symm b), ?_⟩
    change QuotientGroup.mk' M (e (e.symm b)) = QuotientGroup.mk' M b
    simp
  exact virtuallyNilpotent_of_surjective q hq hvn

/-- If `alternatingGroup (Fin (2 * k + 5))` embeds into `Q` for arbitrarily large `k`, then `Q` is
not virtually nilpotent. -/
private lemma not_virtuallyNilpotent_of_injective_alt {Q : Type*} [Group Q]
    (h_embed : ∀ d : ℕ, d ≠ 0 → ∃ k : ℕ, d < 2 * k + 5 ∧
      ∃ ψ : alternatingGroup (Fin (2 * k + 5)) →* Q, Function.Injective ψ) :
    ¬ VirtuallyNilpotent Q := by
  rintro ⟨L, hLfi, hLnil⟩
  let N₀ := L.normalCore
  have : N₀.FiniteIndex := inferInstance
  have hd : N₀.index ≠ 0 := FiniteIndex.index_ne_zero
  obtain ⟨k, hdk, ψ, hψ⟩ := h_embed N₀.index hd
  let A := alternatingGroup (Fin (2 * k + 5))
  have hcardA : 2 * k + 5 ≤ Nat.card A := by
    have h2 : 2 * Nat.card A = (2 * k + 5).factorial := by
      simpa [A, Nat.card_perm, Fintype.card_perm, Fintype.card_fin] using
        two_mul_nat_card_alternatingGroup (α := Fin (2 * k + 5))
    have hfac : 2 * (2 * k + 5) ≤ (2 * k + 5).factorial := by
      have h1 : 2 * k + 5 = (2 * k + 4) + 1 := by omega
      rw [h1, Nat.factorial_succ, mul_comm ((2 * k + 4) + 1)]
      refine Nat.mul_le_mul_right _ ?_
      exact le_trans (by omega : 2 ≤ 2 * k + 4) (Nat.self_le_factorial _)
    omega
  let P : Subgroup A := N₀.comap ψ
  have hPnorm : P.Normal := inferInstance
  have hPidx : P.index ≤ N₀.index := by
    let ιq : A ⧸ P → Q ⧸ N₀ := QuotientGroup.lift P ((QuotientGroup.mk' N₀).comp ψ)
      (fun _ hx => (QuotientGroup.eq_one_iff _).mpr hx)
    have hιq : Function.Injective ιq := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective P x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective P y
      change QuotientGroup.mk' N₀ (ψ a) = QuotientGroup.mk' N₀ (ψ b) at hxy
      simp only [QuotientGroup.mk'_apply, QuotientGroup.eq] at hxy ⊢
      change ψ (a⁻¹ * b) ∈ N₀
      rwa [map_mul, map_inv]
    have : Finite (Q ⧸ N₀) := Nat.finite_of_card_ne_zero hd
    exact Nat.card_le_card_of_injective ιq hιq
  have hPne : P ≠ ⊥ := by
    intro hbot
    rw [hbot, index_bot] at hPidx
    omega
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by simp)
  have hPtop : P = ⊤ := hPnorm.eq_bot_or_eq_top.resolve_left hPne
  have hsub : ∀ a : A, ψ a ∈ L := fun a =>
    L.normalCore_le (show a ∈ P by simp [hPtop])
  let ψL : A →* L := ψ.codRestrict L hsub
  have hψL_inj : Function.Injective ψL := fun x y h => hψ (congrArg Subtype.val h)
  have : Group.IsNilpotent A := by
    let e : A ≃* ψL.range := MulEquiv.ofBijective ψL.rangeRestrict
      ⟨fun x y h => hψL_inj (congrArg Subtype.val h), ψL.rangeRestrict_surjective⟩
    exact Group.nilpotent_of_surjective e.symm.toMonoidHom e.symm.surjective
  have : Nontrivial A := alternatingGroup.nontrivial_of_three_le_card (by simp)
  exact Group.IsNilpotent.center_ne_bot (G := A) (alternatingGroup.center_eq_bot (by simp))

/-! ### Part 2: Three-cycles and generation of `alternatingGroup (Fin n)` -/

/-- The 3-cycle `(a, b, c) = swap a b * swap b c`, sending `a ↦ b ↦ c ↦ a`. -/
private def threeCycle {α : Type*} [DecidableEq α] (a b c : α) : Perm α :=
  swap a b * swap b c

private lemma threeCycle_apply_first {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) : threeCycle a b c a = b := by
  rw [threeCycle, Perm.mul_apply, swap_apply_of_ne_of_ne hab hac, swap_apply_left]

private lemma threeCycle_apply_second {α : Type*} [DecidableEq α] {a b c : α}
    (hbc : b ≠ c) (hac : a ≠ c) : threeCycle a b c b = c := by
  rw [threeCycle, Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hac.symm hbc.symm]

private lemma threeCycle_apply_third {α : Type*} [DecidableEq α] {a b c : α} :
    threeCycle a b c c = a := by
  simp [threeCycle]

private lemma threeCycle_apply_of_ne {α : Type*} [DecidableEq α] {a b c x : α}
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) : threeCycle a b c x = x := by
  rw [threeCycle, Perm.mul_apply, swap_apply_of_ne_of_ne hxb hxc, swap_apply_of_ne_of_ne hxa hxb]

private lemma conj_threeCycle {α : Type*} [DecidableEq α] (g : Perm α) (a b c : α) :
    g * threeCycle a b c * g⁻¹ = threeCycle (g a) (g b) (g c) := by
  have hsw : ∀ u v : α, g * swap u v * g⁻¹ = swap (g u) (g v) := by
    intro u v
    have h1 := mul_swap_eq_swap_mul g u v
    calc g * swap u v * g⁻¹ = (g * swap u v) * g⁻¹ := rfl
      _ = (swap (g u) (g v) * g) * g⁻¹ := by rw [h1]
      _ = swap (g u) (g v) := by simp [mul_assoc]
  calc g * (swap a b * swap b c) * g⁻¹
      = (g * swap a b * g⁻¹) * (g * swap b c * g⁻¹) := by group
    _ = swap (g a) (g b) * swap (g b) (g c) := by rw [hsw, hsw]

private lemma threeCycle_inv {α : Type*} [DecidableEq α] (a b c : α) :
    (threeCycle a b c)⁻¹ = threeCycle c b a := by
  simp [threeCycle, swap_comm]

private lemma threeCycle_rotate {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c = threeCycle b c a := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    rw [threeCycle_apply_first hab hac, threeCycle_apply_third]
  · by_cases hxb : x = b
    · subst hxb
      rw [threeCycle_apply_second hbc hac, threeCycle_apply_first hbc hab.symm]
    · by_cases hxc : x = c
      · subst hxc
        rw [threeCycle_apply_third, threeCycle_apply_second hac.symm hab.symm]
      · rw [threeCycle_apply_of_ne hxa hxb hxc, threeCycle_apply_of_ne hxb hxc hxa]

private lemma threeCycle_mem_alternating {α : Type*} [DecidableEq α] [Fintype α]
    {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) :
    threeCycle a b c ∈ alternatingGroup α := by
  rw [threeCycle, mem_alternatingGroup, map_mul, sign_swap hab, sign_swap hbc]
  simp

/-- For `n ≥ 5`, any subgroup of `Perm (Fin n)` containing all consecutive 3-cycles `(i, i+1, i+2)`
contains `alternatingGroup (Fin n)`. -/
private lemma alternating_le_of_consec_fin {n : ℕ} (hn : 5 ≤ n) {S : Subgroup (Perm (Fin n))}
    (hconsec : ∀ (i : ℕ) (hi : i + 2 < n),
      threeCycle (α := Fin n) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩ ∈ S) :
    alternatingGroup (Fin n) ≤ S := by
  have hfin_ne : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b →
      (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun ha hb h heq => h (congrArg Fin.val heq)
  have h01r : ∀ (r : ℕ) (hr : r < n), 2 ≤ r →
      threeCycle (α := Fin n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, hr⟩ ∈ S := by
    intro r hr hr2
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr1 : r = 1
      · subst hr1
        exact hconsec 0 hr
      · have hprev : threeCycle (α := Fin n) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩ ∈ S :=
          ih (by omega) (by omega)
        by_cases hlt : r + 2 < n
        · let g := threeCycle (α := Fin n) ⟨r, by omega⟩ ⟨r + 1, hr⟩ ⟨r + 2, hlt⟩
          have hg : g ∈ S := hconsec r hlt
          have hconj : g * threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩ * g⁻¹ =
              threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r + 1, hr⟩ := by
            rw [conj_threeCycle]
            have hg0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              threeCycle_apply_of_ne (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
                (hfin_ne _ _ (by omega))
            have hg1 : g ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
              threeCycle_apply_of_ne (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
                (hfin_ne _ _ (by omega))
            have hgr : g ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
              threeCycle_apply_first (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
            rw [hg0, hg1, hgr]
          rw [← hconj]
          exact S.mul_mem (S.mul_mem hg hprev) (S.inv_mem hg)
        · have hr3 : 3 ≤ r := by omega
          let g := threeCycle (α := Fin n) ⟨r - 1, by omega⟩ ⟨r, by omega⟩ ⟨r + 1, hr⟩
          have hg : g ∈ S := by
            have hlt' : (r - 1) + 2 < n := by omega
            convert hconsec (r - 1) hlt' using 2 <;> apply Fin.ext <;> dsimp <;> omega
          have hconj : g * threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r, by omega⟩ * g⁻¹ =
              threeCycle ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨r + 1, hr⟩ := by
            rw [conj_threeCycle]
            have hg0 : g ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              threeCycle_apply_of_ne (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
                (hfin_ne _ _ (by omega))
            have hg1 : g ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
              threeCycle_apply_of_ne (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
                (hfin_ne _ _ (by omega))
            have hgr : g ⟨r, by omega⟩ = ⟨r + 1, hr⟩ :=
              threeCycle_apply_second (hfin_ne _ _ (by omega)) (hfin_ne _ _ (by omega))
            rw [hg0, hg1, hgr]
          rw [← hconj]
          exact S.mul_mem (S.mul_mem hg hprev) (S.inv_mem hg)
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, by omega⟩
  have hz01 : z0 ≠ z1 := hfin_ne _ _ (by omega)
  have hpair0 : ∀ x : Fin n, x ≠ z0 → swap z0 z1 * swap z0 x ∈ S := by
    intro x hx0
    by_cases hx1 : x = z1
    · subst hx1
      simp [S.one_mem]
    · have hmem : threeCycle z0 z1 x ∈ S := by
        rcases x with ⟨r, hr⟩
        have hr0 : r ≠ 0 := fun h => hx0 (Fin.ext h)
        have hr1 : r ≠ 1 := fun h => hx1 (Fin.ext h)
        exact h01r r hr (by omega)
      have heq : swap z0 z1 * swap z0 x = (threeCycle z0 z1 x)⁻¹ := by
        have hrot1 : threeCycle z0 z1 x = threeCycle z1 x z0 :=
          threeCycle_rotate hz01 (Ne.symm hx1) (Ne.symm hx0)
        have hrot2 : threeCycle z1 x z0 = threeCycle x z0 z1 :=
          threeCycle_rotate (Ne.symm hx1) hx0 hz01.symm
        rw [hrot1, hrot2, threeCycle_inv, threeCycle, swap_comm z0 z1]
      rw [heq]
      exact S.inv_mem hmem
  have hpair : ∀ a b : Fin n, a ≠ b → swap z0 z1 * swap a b ∈ S := by
    intro a b hab
    by_cases ha0 : a = z0
    · subst ha0
      exact hpair0 b (Ne.symm hab)
    · by_cases hb0 : b = z0
      · subst hb0
        rw [swap_comm a z0]
        exact hpair0 a ha0
      · have hconj_swap : swap a b = swap z0 a * swap z0 b * swap z0 a := by
          have h1 := mul_swap_eq_swap_mul (swap z0 a) z0 b
          rw [swap_apply_left, swap_apply_of_ne_of_ne hb0 (Ne.symm hab)] at h1
          calc swap a b = swap a b * (swap z0 a * swap z0 a) := by simp
            _ = (swap a b * swap z0 a) * swap z0 a := by rw [mul_assoc]
            _ = swap z0 a * swap z0 b * swap z0 a := by rw [← h1]
        have hprod : swap z0 z1 * swap a b =
            (swap z0 z1 * swap z0 a) * (swap z0 z1 * swap z0 b)⁻¹ *
              (swap z0 z1 * swap z0 a) := by
          rw [hconj_swap]
          simp [mul_inv_rev, mul_assoc]
        rw [hprod]
        exact S.mul_mem (S.mul_mem (hpair0 a ha0) (S.inv_mem (hpair0 b hb0))) (hpair0 a ha0)
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, closure_le]
  intro σ hσ
  obtain ⟨x, hx⟩ := hσ.isCycle.nonempty_support
  have hsw := hσ.eq_swap_mul_swap_iff_mem_support.mpr hx
  have hne1 : x ≠ σ x := (mem_support.mp hx).symm
  have hne2 : σ x ≠ σ (σ x) := fun h => hne1 (σ.injective h)
  have hdec : σ = (swap z0 z1 * swap x (σ x))⁻¹ * (swap z0 z1 * swap (σ x) (σ (σ x))) := by
    calc σ = swap x (σ x) * swap (σ x) (σ (σ x)) := hsw
      _ = (swap z0 z1 * swap x (σ x))⁻¹ * (swap z0 z1 * swap (σ x) (σ (σ x))) := by
        simp [mul_inv_rev, mul_assoc]
  rw [hdec]
  exact S.mul_mem (S.inv_mem (hpair x (σ x) hne1)) (hpair (σ x) (σ (σ x)) hne2)

/-! ### Part 3: The B. H. Neumann subgroup `G ≤ ∀ k : ℕ, alternatingGroup (Fin (2 * k + 5))` -/

private abbrev deg (k : ℕ) : ℕ := 2 * k + 5

private abbrev Alt (k : ℕ) : Type := alternatingGroup (Fin (deg k))

private abbrev Amb : Type := ∀ k : ℕ, Alt k

private lemma sign_finRotate_odd (k : ℕ) : Perm.sign (finRotate (deg k)) = 1 := by
  change Perm.sign (finRotate ((2 * k + 4) + 1)) = 1
  rw [sign_finRotate]
  have hpow : (-1 : ℤˣ) ^ (2 * k + 4) = ((-1 : ℤˣ) ^ 2) ^ k * ((-1 : ℤˣ) ^ 2) ^ 2 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
  simpa using hpow

private def tCoord (k : ℕ) : Alt k :=
  ⟨finRotate (deg k), mem_alternatingGroup.mpr (sign_finRotate_odd k)⟩

private def sCoord (k : ℕ) : Alt k :=
  ⟨threeCycle 0 1 2, threeCycle_mem_alternating
    (by intro h; have := congrArg Fin.val h; simp [deg] at this)
    (by
      intro h
      have hv := congrArg Fin.val h
      have h1 : (1 : Fin (deg k)).val = 1 := Nat.mod_eq_of_lt (by simp [deg])
      have h2 : (2 : Fin (deg k)).val = 2 := Nat.mod_eq_of_lt (by simp [deg])
      omega)⟩

private def tAmb : Amb := fun k => tCoord k

private def sAmb : Amb := fun k => sCoord k

/-- The 2-generated B. H. Neumann subgroup `G = ⟨t, s⟩ ≤ ∏_k A_{2k+5}`. -/
private def G0 : Subgroup Amb := Subgroup.closure {tAmb, sAmb}

private lemma t_mem_G0 : tAmb ∈ G0 := subset_closure (by simp)

private lemma s_mem_G0 : sAmb ∈ G0 := subset_closure (by simp)

private lemma fg_G0 : Group.FG G0 := by
  rw [Group.fg_iff]
  refine ⟨{⟨tAmb, t_mem_G0⟩, ⟨sAmb, s_mem_G0⟩}, ?_, by simp⟩
  apply le_antisymm le_top
  intro ⟨g, hg⟩ _
  have hmap : g ∈ (Subgroup.closure ({⟨tAmb, t_mem_G0⟩, ⟨sAmb, s_mem_G0⟩} : Set G0)).map
      G0.subtype := by
    rw [MonoidHom.map_closure]
    have himg : G0.subtype '' ({⟨tAmb, t_mem_G0⟩, ⟨sAmb, s_mem_G0⟩} : Set G0) = {tAmb, sAmb} := by
      ext x; simp [eq_comm]
    rwa [himg]
  rcases hmap with ⟨y, hy, hyx⟩
  have : y = ⟨g, hg⟩ := Subtype.ext hyx
  rwa [← this]

private def projG0 (k : ℕ) : G0 →* Alt k where
  toFun g := g.1 k
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma residuallyFinite_G0 : Group.ResiduallyFinite G0 := by
  refine Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0} ?_
  intro g hg
  have hne : ∃ k : ℕ, g.1 k ≠ 1 := by
    by_contra! hall
    exact hg (Subtype.ext (funext hall))
  rcases hne with ⟨k, hk⟩
  exact ⟨Alt k, inferInstance, inferInstance, projG0 k, hk⟩

private lemma finRotate_pow_apply (k m : ℕ) (x : Fin (deg k)) :
    ((finRotate (deg k)) ^ m) x = ⟨(x.val + m) % deg k, Nat.mod_lt _ (by simp [deg])⟩ := by
  have hdpos : 0 < deg k := by simp [deg]
  induction m with
  | zero =>
    apply Fin.ext
    dsimp
    exact (Nat.mod_eq_of_lt x.2).symm
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    set y : Fin (deg k) := ⟨(x.val + m) % deg k, Nat.mod_lt _ hdpos⟩
    have hrot : (finRotate (deg k) y).val = (y.val + 1) % deg k := by
      change (finRotate ((2 * k + 4) + 1) y).val = (y.val + 1) % ((2 * k + 4) + 1)
      by_cases hlast : y = Fin.last (2 * k + 4)
      · rw [hlast, finRotate_last, Fin.val_last]
        simp
      · rw [coe_finRotate_of_ne_last hlast]
        have hylt : y.val < 2 * k + 4 := by
          have hy2 : y.val < (2 * k + 4) + 1 := y.2
          have hne : y.val ≠ 2 * k + 4 := fun h => hlast (Fin.ext h)
          omega
        exact (Nat.mod_eq_of_lt (by omega)).symm
    apply Fin.ext
    dsimp
    rw [hrot]
    simp [y, Nat.add_assoc]

private lemma projG0_surjective (k : ℕ) : Function.Surjective (projG0 k) := by
  have hle : alternatingGroup (Fin (deg k)) ≤
      ((projG0 k).range.map (alternatingGroup (Fin (deg k))).subtype) := by
    refine alternating_le_of_consec_fin (by dsimp [deg]; omega) ?_
    intro i hi
    have hi' : i + 2 < 2 * k + 5 := hi
    let g : G0 := ⟨tAmb, t_mem_G0⟩ ^ i * ⟨sAmb, s_mem_G0⟩ * (⟨tAmb, t_mem_G0⟩ ^ i)⁻¹
    refine ⟨projG0 k g, ⟨g, rfl⟩, ?_⟩
    change (finRotate (deg k)) ^ i * threeCycle 0 1 2 * ((finRotate (deg k)) ^ i)⁻¹ = _
    rw [conj_threeCycle, finRotate_pow_apply, finRotate_pow_apply, finRotate_pow_apply]
    congr 1
    · apply Fin.ext; dsimp [deg]; rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
    · apply Fin.ext; dsimp [deg]
      rw [Nat.mod_eq_of_lt (by omega : 1 < 2 * k + 5), Nat.add_comm]
      exact Nat.mod_eq_of_lt (by omega)
    · apply Fin.ext; dsimp [deg]
      rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * k + 5), Nat.add_comm]
      exact Nat.mod_eq_of_lt (by omega)
  intro a
  rcases hle a.2 with ⟨b, ⟨g, rfl⟩, hba⟩
  exact ⟨g, Subtype.ext hba⟩

/-- Coordinate inclusion `Alt k →* Amb`. -/
private def inclAmb (k : ℕ) : Alt k →* Amb where
  toFun a j := if h : j = k then h ▸ a else 1
  map_one' := by
    funext j
    dsimp
    split_ifs with h
    · subst h; rfl
    · rfl
  map_mul' x y := by
    funext j
    change (if h : j = k then h ▸ (x * y) else 1) =
      (if h : j = k then h ▸ x else 1) * (if h : j = k then h ▸ y else 1)
    split_ifs with h
    · subst h; rfl
    · simp

private lemma inclAmb_apply_self (k : ℕ) (a : Alt k) : inclAmb k a k = a := dif_pos rfl

private lemma inclAmb_apply_ne {k j : ℕ} (h : j ≠ k) (a : Alt k) : inclAmb k a j = 1 := dif_neg h

private lemma conj_inclAmb (g : Amb) (k : ℕ) (a : Alt k) :
    g * inclAmb k a * g⁻¹ = inclAmb k (g k * a * (g k)⁻¹) := by
  funext j
  change (g j * inclAmb k a j * (g j)⁻¹ : Alt j) = inclAmb k (g k * a * (g k)⁻¹) j
  by_cases h : j = k
  · subst h; simp [inclAmb_apply_self]
  · simp [inclAmb_apply_ne h]

/-- Every coordinate subgroup `inclAmb k (Alt k)` lies inside `G0`. -/
private lemma inclAmb_mem_G0 (k : ℕ) : ∀ a : Alt k, inclAmb k a ∈ G0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    let m : ℕ := 2 * k + 3
    let u : Amb := tAmb ^ m * sAmb * (tAmb ^ m)⁻¹
    let c : Amb := sAmb * u * sAmb⁻¹ * u⁻¹
    have hu : u ∈ G0 := G0.mul_mem (G0.mul_mem (G0.pow_mem t_mem_G0 m) s_mem_G0)
      (G0.inv_mem (G0.pow_mem t_mem_G0 m))
    have hc : c ∈ G0 :=
      G0.mul_mem (G0.mul_mem (G0.mul_mem s_mem_G0 hu) (G0.inv_mem s_mem_G0)) (G0.inv_mem hu)
    have h0val : ∀ j : ℕ, (0 : Fin (deg j)).val = 0 := fun _ => rfl
    have h1val : ∀ j : ℕ, (1 : Fin (deg j)).val = 1 := fun j => Nat.mod_eq_of_lt (by simp [deg])
    have h2val : ∀ j : ℕ, (2 : Fin (deg j)).val = 2 := fun j => Nat.mod_eq_of_lt (by simp [deg])
    have hu_coord : ∀ j : ℕ, (u j : Perm (Fin (deg j))) =
        threeCycle ⟨m % deg j, Nat.mod_lt _ (by simp [deg])⟩
          ⟨(1 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩
          ⟨(2 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩ := by
      intro j
      change (finRotate (deg j)) ^ m * threeCycle 0 1 2 * ((finRotate (deg j)) ^ m)⁻¹ = _
      rw [conj_threeCycle, finRotate_pow_apply, finRotate_pow_apply, finRotate_pow_apply]
      have h0m : (⟨((0 : Fin (deg j)).val + m) % deg j,
          Nat.mod_lt _ (by simp [deg])⟩ : Fin (deg j)) =
          ⟨m % deg j, Nat.mod_lt _ (by simp [deg])⟩ := by apply Fin.ext; dsimp; rw [zero_add]
      have h1m : (⟨((1 : Fin (deg j)).val + m) % deg j,
          Nat.mod_lt _ (by simp [deg])⟩ : Fin (deg j)) =
          ⟨(1 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩ := by
        apply Fin.ext; change ((1 : Fin (deg j)).val + m) % deg j = _; rw [h1val j]
      have h2m : (⟨((2 : Fin (deg j)).val + m) % deg j,
          Nat.mod_lt _ (by simp [deg])⟩ : Fin (deg j)) =
          ⟨(2 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩ := by
        apply Fin.ext; change ((2 : Fin (deg j)).val + m) % deg j = _; rw [h2val j]
      rw [h0m, h1m, h2m]
    have hc_gt : ∀ j : ℕ, k < j → c j = 1 := by
      intro j hj
      apply Subtype.ext
      change (sCoord j : Perm (Fin (deg j))) * (u j : Perm (Fin (deg j))) *
        (sCoord j : Perm (Fin (deg j)))⁻¹ * (u j : Perm (Fin (deg j)))⁻¹ = 1
      have hcomm : (sCoord j : Perm (Fin (deg j))) * (u j : Perm (Fin (deg j))) =
          (u j : Perm (Fin (deg j))) * (sCoord j : Perm (Fin (deg j))) := by
        rw [hu_coord j]
        change threeCycle 0 1 2 * _ = _ * threeCycle 0 1 2
        have hd : deg j ≥ 2 * k + 7 := by dsimp [deg]; omega
        have hm0 : m % deg j = m := Nat.mod_eq_of_lt (by omega)
        have hm1 : (1 + m) % deg j = m + 1 := by
          rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (2 + m) % deg j = m + 2 := by
          rw [Nat.add_comm]; exact Nat.mod_eq_of_lt (by omega)
        have hdisj : Perm.Disjoint (threeCycle (α := Fin (deg j)) 0 1 2)
            (threeCycle ⟨m % deg j, Nat.mod_lt _ (by simp [deg])⟩
              ⟨(1 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩
              ⟨(2 + m) % deg j, Nat.mod_lt _ (by simp [deg])⟩) := by
          intro x
          by_cases hx : x.val ≤ 2
          · right
            refine threeCycle_apply_of_ne ?_ ?_ ?_ <;>
              (intro h; have := congrArg Fin.val h; dsimp at this; omega)
          · left
            refine threeCycle_apply_of_ne ?_ ?_ ?_
            · intro h; have hv := congrArg Fin.val h; rw [h0val j] at hv; omega
            · intro h; have hv := congrArg Fin.val h; rw [h1val j] at hv; omega
            · intro h; have hv := congrArg Fin.val h; rw [h2val j] at hv; omega
        exact hdisj.commute
      rw [hcomm]
      group
    have hc_eq : c k ≠ 1 := by
      intro h1
      have happ : ((c k : Perm (Fin (deg k))) 1).val = (1 : Fin (deg k)).val := by
        rw [h1]; rfl
      change (((sCoord k : Perm (Fin (deg k))) * (u k : Perm (Fin (deg k))) *
        (sCoord k : Perm (Fin (deg k)))⁻¹ * (u k : Perm (Fin (deg k)))⁻¹) 1).val = _ at happ
      have hdk : deg k = 2 * k + 5 := rfl
      have huk : (u k : Perm (Fin (deg k))) =
          threeCycle ⟨2 * k + 3, by omega⟩ ⟨2 * k + 4, by omega⟩ 0 := by
        rw [hu_coord k]
        congr 1
        · apply Fin.ext; dsimp [m, deg]; exact Nat.mod_eq_of_lt (by omega)
        · apply Fin.ext; dsimp [m, deg]
          rw [show 1 + (2 * k + 3) = 2 * k + 4 by omega]; exact Nat.mod_eq_of_lt (by omega)
        · apply Fin.ext; dsimp [m, deg]
          rw [show 2 + (2 * k + 3) = 2 * k + 5 by omega]; exact Nat.mod_self _
      simp only [Perm.mul_apply, sCoord, huk] at happ
      have hne_f : ∀ {a b : Fin (deg k)}, a.val ≠ b.val → a ≠ b := fun h he => h (congrArg _ he)
      have hstep1 : (threeCycle (α := Fin (deg k)) ⟨2 * k + 3, by omega⟩
          ⟨2 * k + 4, by omega⟩ 0)⁻¹ 1 = 1 := by
        rw [threeCycle_inv]
        exact threeCycle_apply_of_ne (hne_f (by rw [h1val, h0val]; omega))
          (hne_f (by rw [h1val]; dsimp; omega)) (hne_f (by rw [h1val]; dsimp; omega))
      have hstep2 : (threeCycle (α := Fin (deg k)) 0 1 2)⁻¹ 1 = 0 := by
        rw [threeCycle_inv]
        exact threeCycle_apply_second (hne_f (by rw [h1val, h0val]; omega))
          (hne_f (by rw [h2val, h0val]; omega))
      have hstep3 : threeCycle (α := Fin (deg k)) ⟨2 * k + 3, by omega⟩
          ⟨2 * k + 4, by omega⟩ 0 0 = ⟨2 * k + 3, by omega⟩ :=
        threeCycle_apply_third
      have hstep4 : threeCycle (α := Fin (deg k)) 0 1 2 ⟨2 * k + 3, by omega⟩ =
          ⟨2 * k + 3, by omega⟩ :=
        threeCycle_apply_of_ne (hne_f (by rw [h0val]; dsimp; omega))
          (hne_f (by rw [h1val]; dsimp; omega))
          (hne_f (by rw [h2val]; dsimp; omega))
      rw [hstep1, hstep2, hstep3, hstep4, h1val] at happ
      dsimp at happ
      omega
    -- Cancel coordinates `j < k` using the induction hypothesis.
    let low : Amb := (Finset.range k).noncommProd (fun j => inclAmb j (c j)) (by
      intro x _ y _ hxy
      change Commute (inclAmb x (c x)) (inclAmb y (c y))
      rw [commute_iff_eq]
      funext j
      change inclAmb x (c x) j * inclAmb y (c y) j = inclAmb y (c y) j * inclAmb x (c x) j
      by_cases hjx : j = x
      · subst hjx; simp [inclAmb_apply_ne hxy]
      · simp [inclAmb_apply_ne hjx])
    have hlow_mem : low ∈ G0 := by
      refine G0.noncommProd_mem _ ?_
      intro j hj
      exact ih j (Finset.mem_range.mp hj) (c j)
    have hlow_coord : ∀ j : ℕ, low j = if j < k then c j else 1 := by
      intro j
      let evj : Amb →* Alt j := Pi.evalMonoidHom Alt j
      have hhom : ∀ (S : Finset ℕ) (hc : Set.Pairwise (S : Set ℕ) fun x y =>
          Commute (inclAmb x (c x)) (inclAmb y (c y))),
          evj (S.noncommProd (fun x => inclAmb x (c x)) hc) =
            if j ∈ S then c j else 1 := by
        intro S
        classical
        refine Finset.induction_on S (fun _ => by simp) fun a S ha ih hc => ?_
        rw [Finset.noncommProd_insert_of_notMem S a (fun x => inclAmb x (c x)) hc ha, map_mul, ih]
        by_cases hja : j = a
        · subst hja
          have h1 : evj (inclAmb j (c j)) = c j := inclAmb_apply_self j (c j)
          rw [h1, if_neg ha, mul_one, if_pos (Finset.mem_insert_self j S)]
        · have h1 : evj (inclAmb a (c a)) = 1 := inclAmb_apply_ne hja (c a)
          rw [h1, one_mul]
          simp [Finset.mem_insert, hja]
      have hres : evj low = if j ∈ Finset.range k then c j else 1 := hhom (Finset.range k) _
      simpa only [evj, Pi.evalMonoidHom_apply, Finset.mem_range] using hres
    have hpure : low⁻¹ * c = inclAmb k (c k) := by
      funext j
      change (low j)⁻¹ * c j = inclAmb k (c k) j
      rw [hlow_coord j]
      by_cases hlt : j < k
      · rw [if_pos hlt, inv_mul_cancel, inclAmb_apply_ne (by omega)]
      · rw [if_neg hlt, inv_one, one_mul]
        by_cases heq : j = k
        · subst heq; rw [inclAmb_apply_self]
        · rw [hc_gt j (by omega), inclAmb_apply_ne heq]
    have hck_mem : inclAmb k (c k) ∈ G0 := hpure ▸ G0.mul_mem (G0.inv_mem hlow_mem) hc
    let L : Subgroup (Alt k) := G0.comap (inclAmb k)
    have hLnorm : L.Normal := by
      constructor
      intro a ha b
      obtain ⟨g, rfl⟩ := projG0_surjective k b
      change inclAmb k (g.1 k * a * (g.1 k)⁻¹) ∈ G0
      rw [← conj_inclAmb g.1 k a]
      exact G0.mul_mem (G0.mul_mem g.2 ha) (G0.inv_mem g.2)
    have : IsSimpleGroup (Alt k) := alternatingGroup.isSimpleGroup (by simp [deg])
    have hLne : L ≠ ⊥ := fun hb => hc_eq (by
      have : c k ∈ L := hck_mem
      rwa [hb, mem_bot] at this)
    have hLtop : L = ⊤ := hLnorm.eq_bot_or_eq_top.resolve_left hLne
    intro a
    have : a ∈ L := by simp [hLtop]
    exact this

/-- Coordinate inclusion into `G0`. -/
private def inclG0 (k : ℕ) : Alt k →* G0 :=
  (inclAmb k).codRestrict G0 (inclAmb_mem_G0 k)

private lemma inclG0_injective (k : ℕ) : Function.Injective (inclG0 k) := by
  intro x y h
  have := congrFun (congrArg Subtype.val h) k
  simpa [inclG0, inclAmb_apply_self] using this

private lemma conj_inclG0 (g : G0) (k : ℕ) (a : Alt k) :
    g * inclG0 k a * g⁻¹ = inclG0 k (g.1 k * a * (g.1 k)⁻¹) :=
  Subtype.ext (conj_inclAmb g.1 k a)

private lemma inclG0_range_normal (k : ℕ) : (inclG0 k).range.Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ g
  exact ⟨g.1 k * a * (g.1 k)⁻¹, (conj_inclG0 g k a).symm⟩

private lemma not_virtuallyNilpotent_G0 : ¬ VirtuallyNilpotent G0 :=
  not_virtuallyNilpotent_of_injective_alt fun d _ =>
    ⟨d, by omega, inclG0 d, inclG0_injective d⟩

/-- The restricted direct sum `K0 = {g ∈ G0 | {k | g k ≠ 1}.Finite} ◁ G0`. -/
private def K0 : Subgroup G0 where
  carrier := {g : G0 | {k : ℕ | g.1 k ≠ 1}.Finite}
  one_mem' := by simp
  mul_mem' {x y} hx hy := (hx.union hy).subset fun k hk => by
    by_contra! h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Classical.not_not] at h
    exact hk (by change x.1 k * y.1 k ≠ 1 at hk; simp [h.1, h.2])
  inv_mem' {x} hx := hx.subset fun k hk => by simpa using hk

private instance K0_normal : K0.Normal := by
  constructor
  intro x hx g
  refine hx.subset fun k hk => ?_
  intro hxk
  apply hk
  change g.1 k * x.1 k * (g.1 k)⁻¹ = 1
  simp [hxk]

private lemma inclG0_mem_K0 (k : ℕ) (a : Alt k) : inclG0 k a ∈ K0 :=
  (Set.finite_singleton k).subset fun j hj => by
    by_contra hjk
    exact hj (inclAmb_apply_ne hjk a)

/-- Product of coordinate elements over a finite set `F : Finset ℕ`. -/
private noncomputable def finProdG0 (F : Finset ℕ) (f : ∀ k : ℕ, Alt k) : G0 :=
  F.noncommProd (fun k => inclG0 k (f k)) (by
    intro x _ y _ hxy
    change Commute (inclG0 x (f x)) (inclG0 y (f y))
    rw [commute_iff_eq]
    apply Subtype.ext
    funext j
    change inclAmb x (f x) j * inclAmb y (f y) j = inclAmb y (f y) j * inclAmb x (f x) j
    by_cases hjx : j = x
    · subst hjx; simp [inclAmb_apply_ne hxy]
    · simp [inclAmb_apply_ne hjx])

private lemma finProdG0_coord (F : Finset ℕ) (f : ∀ k : ℕ, Alt k) (j : ℕ) :
    (finProdG0 F f).1 j = if j ∈ F then f j else 1 := by
  have hhom : ∀ (S : Finset ℕ) (hc : Set.Pairwise (S : Set ℕ) fun x y =>
      Commute (inclG0 x (f x)) (inclG0 y (f y))),
      projG0 j (S.noncommProd (fun k => inclG0 k (f k)) hc) =
        if j ∈ S then f j else 1 := by
    intro S
    classical
    refine Finset.induction_on S (fun _ => by simp) fun a S ha ih hc => ?_
    rw [Finset.noncommProd_insert_of_notMem S a (fun k => inclG0 k (f k)) hc ha, map_mul, ih]
    by_cases hja : j = a
    · subst hja
      have h1 : projG0 j (inclG0 j (f j)) = f j := inclAmb_apply_self j (f j)
      rw [h1, if_neg ha, mul_one, if_pos (Finset.mem_insert_self j S)]
    · have h1 : projG0 j (inclG0 a (f a)) = 1 := inclAmb_apply_ne hja (f a)
      rw [h1, one_mul]
      simp [Finset.mem_insert, hja]
  exact hhom F _

private lemma finProdG0_mem {S : Subgroup G0} (F : Finset ℕ) (f : ∀ k : ℕ, Alt k)
    (h : ∀ k ∈ F, inclG0 k (f k) ∈ S) : finProdG0 F f ∈ S :=
  S.noncommProd_mem _ h

/-- Complete characterization of any `G0`-normal subgroup `M ≤ K0`: `M` is the restricted direct
sum over `I = {k | (inclG0 k).range ≤ M}`. -/
private lemma mem_normal_le_K0_iff {M : Subgroup G0} [M.Normal] (hMK : M ≤ K0) (g : G0) :
    g ∈ M ↔ g ∈ K0 ∧ ∀ k : ℕ, g.1 k ≠ 1 → (inclG0 k).range ≤ M := by
  refine ⟨fun hg => ⟨hMK hg, fun k hgk => ?_⟩, fun ⟨hgK, hall⟩ => ?_⟩
  · -- Since `Alt k` has trivial center (`deg k ≥ 5`), pick `b` not commuting with `g.1 k`.
    have hnotcent : g.1 k ∉ Subgroup.center (Alt k) := by
      rw [alternatingGroup.center_eq_bot (by simp [deg]), mem_bot]
      exact hgk
    rw [Subgroup.mem_center_iff] at hnotcent
    push Not at hnotcent
    obtain ⟨b, hb⟩ := hnotcent
    have hcomm_ne : g.1 k * b * (g.1 k)⁻¹ * b⁻¹ ≠ 1 := by
      intro h1
      apply hb
      have h2 : g.1 k * b * (g.1 k)⁻¹ = b := eq_of_mul_inv_eq_one h1
      have h3 := congrArg (· * g.1 k) h2
      simpa [mul_assoc] using h3.symm
    have hcomm_eq : inclG0 k (g.1 k * b * (g.1 k)⁻¹ * b⁻¹) =
        g * (inclG0 k b * g⁻¹ * (inclG0 k b)⁻¹) := by
      apply Subtype.ext
      funext j
      change inclAmb k _ j = g.1 j * (inclAmb k b j * (g.1 j)⁻¹ * (inclAmb k b j)⁻¹)
      by_cases hjk : j = k
      · subst hjk; simp [inclAmb_apply_self, mul_assoc]
      · simp [inclAmb_apply_ne hjk]
    have hcomm_mem : inclG0 k (g.1 k * b * (g.1 k)⁻¹ * b⁻¹) ∈ M := by
      rw [hcomm_eq]
      exact M.mul_mem hg (Subgroup.Normal.conj_mem ‹_› g⁻¹ (M.inv_mem hg) (inclG0 k b))
    let L : Subgroup (Alt k) := M.comap (inclG0 k)
    have hLnorm : L.Normal := by
      constructor
      intro a ha c
      change inclG0 k (c * a * c⁻¹) ∈ M
      obtain ⟨u, rfl⟩ := projG0_surjective k c
      change inclG0 k (u.1 k * a * (u.1 k)⁻¹) ∈ M
      rw [← conj_inclG0 u k a]
      exact Subgroup.Normal.conj_mem inferInstance (inclG0 k a) ha u
    have : IsSimpleGroup (Alt k) := alternatingGroup.isSimpleGroup (by simp [deg])
    have hLne : L ≠ ⊥ := fun hbot => hcomm_ne (by
      have hm : g.1 k * b * (g.1 k)⁻¹ * b⁻¹ ∈ L := hcomm_mem
      rwa [hbot, mem_bot] at hm)
    have hLtop : L = ⊤ := hLnorm.eq_bot_or_eq_top.resolve_left hLne
    rintro _ ⟨a, rfl⟩
    exact show a ∈ L by simp [hLtop]
  · let F : Finset ℕ := hgK.toFinset
    have hgeq : g = finProdG0 F g.1 := by
      apply Subtype.ext
      funext j
      rw [finProdG0_coord]
      by_cases hj : j ∈ F
      · rw [if_pos hj]
      · rw [if_neg hj]
        by_contra hne
        exact hj (hgK.mem_toFinset.mpr hne)
    rw [hgeq]
    refine finProdG0_mem F g.1 fun k hk => ?_
    have hne : g.1 k ≠ 1 := hgK.mem_toFinset.mp hk
    exact hall k hne ⟨g.1 k, rfl⟩

/-! ### Part 4: The limit group `H = ⟨tZ, sZ⟩ ≤ Perm ℤ` and isomorphism `G0 ⧸ K0 ≃* H` -/

private def tZ : Perm ℤ := Equiv.addRight (1 : ℤ)

private def sZ : Perm ℤ := threeCycle (0 : ℤ) 1 2

private lemma tZ_apply (z : ℤ) : tZ z = z + 1 := rfl

private lemma tZ_inv_apply (z : ℤ) : tZ⁻¹ z = z - 1 := rfl

private lemma tZ_zpow_apply (d z : ℤ) : (tZ ^ d) z = z + d := by
  cases d with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_succ', Perm.mul_apply] at ih ⊢
      rw [ih, tZ_apply]
      omega
  | negSucc n =>
    induction n with
    | zero => simp [tZ_inv_apply]; omega
    | succ n ih =>
      have hstep : tZ ^ Int.negSucc (n + 1) = tZ⁻¹ * tZ ^ Int.negSucc n := by
        have : Int.negSucc (n + 1) = -1 + Int.negSucc n := by omega
        rw [this, zpow_add, zpow_neg_one]
      rw [hstep, Perm.mul_apply, ih, tZ_inv_apply]
      omega

private def HZ : Subgroup (Perm ℤ) := Subgroup.closure {tZ, sZ}

private lemma tZ_mem_HZ : tZ ∈ HZ := subset_closure (by simp)

private lemma sZ_mem_HZ : sZ ∈ HZ := subset_closure (by simp)

/-- The subgroup of finitely supported even permutations of `ℤ`, generated by all 3-cycles. -/
private def AZ : Subgroup (Perm ℤ) :=
  Subgroup.closure {g : Perm ℤ | ∃ a b c : ℤ, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ g = threeCycle a b c}

private lemma threeCycle_mem_AZ {a b c : ℤ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    threeCycle a b c ∈ AZ :=
  subset_closure ⟨a, b, c, hab, hbc, hac, rfl⟩

private lemma sZ_mem_AZ : sZ ∈ AZ :=
  threeCycle_mem_AZ (by omega) (by omega) (by omega)

private def boxZ (M : ℕ) : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)

private lemma card_boxZ (M : ℕ) : (boxZ M).card = 2 * M + 1 := by
  rw [boxZ, Int.card_Icc]
  omega

private def embBox (M : ℕ) : alternatingGroup (boxZ M) →* Perm ℤ :=
  Perm.ofSubtype.comp (alternatingGroup (boxZ M)).subtype

private lemma embBox_injective (M : ℕ) : Function.Injective (embBox M) :=
  Perm.ofSubtype_injective.comp Subtype.val_injective

private lemma ofSubtype_threeCycle {M : ℕ} (a b c : boxZ M) :
    Perm.ofSubtype (threeCycle a b c) = threeCycle a.1 b.1 c.1 := by
  simp [threeCycle, map_mul, ofSubtype_swap_eq]

private lemma embBox_range_le_AZ (M : ℕ) : (embBox M).range ≤ AZ := by
  rintro _ ⟨g, rfl⟩
  have hmem : g ∈ Subgroup.closure
      {x : alternatingGroup (boxZ M) | IsThreeCycle (x : Perm (boxZ M))} := by
    rw [alternatingGroup.closure_isThreeCycles_eq_top]; trivial
  refine Subgroup.closure_induction (p := fun y _ => embBox M y ∈ AZ) (fun x hx => ?_)
    (by rw [map_one]; exact AZ.one_mem)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact AZ.mul_mem h1 h2)
    (fun _ _ h1 => by rw [map_inv]; exact AZ.inv_mem h1) hmem
  change IsThreeCycle (x : Perm (boxZ M)) at hx
  obtain ⟨a, ha⟩ := hx.isCycle.nonempty_support
  have hsw := hx.eq_swap_mul_swap_iff_mem_support.mpr ha
  have hab : a ≠ (x : Perm (boxZ M)) a := (mem_support.mp ha).symm
  have hbc : (x : Perm (boxZ M)) a ≠ (x : Perm (boxZ M)) ((x : Perm (boxZ M)) a) :=
    fun h => hab ((x : Perm (boxZ M)).injective h)
  have hac : a ≠ (x : Perm (boxZ M)) ((x : Perm (boxZ M)) a) := by
    intro h
    have h3 : (x : Perm (boxZ M)) ((x : Perm (boxZ M)) ((x : Perm (boxZ M)) a)) = a := by
      have hord := hx.orderOf
      have : ((x : Perm (boxZ M)) ^ 3) a = a := by rw [← hord, pow_orderOf_eq_one]; rfl
      simpa [pow_succ, Perm.mul_apply] using this
    rw [← h] at h3
    exact hab h3.symm
  let b := (x : Perm (boxZ M)) a
  let c := (x : Perm (boxZ M)) b
  have heq : embBox M x = threeCycle a.1 b.1 c.1 := by
    change Perm.ofSubtype (x : Perm (boxZ M)) = _
    have hxc : (x : Perm (boxZ M)) = threeCycle a b c := hsw
    rw [hxc, ofSubtype_threeCycle]
  rw [heq]
  exact threeCycle_mem_AZ (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
    (fun h => hac (Subtype.ext h))

private lemma embBox_range_mono {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    (embBox M₁).range ≤ (embBox M₂).range := by
  have hsub : ∀ z : ℤ, z ∈ boxZ M₁ → z ∈ boxZ M₂ := by
    intro z hz
    simp only [boxZ, Finset.mem_Icc] at hz ⊢
    omega
  rintro _ ⟨g, rfl⟩
  have hmem : g ∈ Subgroup.closure
      {x : alternatingGroup (boxZ M₁) | IsThreeCycle (x : Perm (boxZ M₁))} := by
    rw [alternatingGroup.closure_isThreeCycles_eq_top]; trivial
  refine Subgroup.closure_induction (p := fun y _ => embBox M₁ y ∈ (embBox M₂).range)
    (fun x hx => ?_)
    (by rw [map_one]; exact (embBox M₂).range.one_mem)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (embBox M₂).range.mul_mem h1 h2)
    (fun _ _ h1 => by rw [map_inv]; exact (embBox M₂).range.inv_mem h1) hmem
  change IsThreeCycle (x : Perm (boxZ M₁)) at hx
  obtain ⟨a, ha⟩ := hx.isCycle.nonempty_support
  have hsw := hx.eq_swap_mul_swap_iff_mem_support.mpr ha
  let b := (x : Perm (boxZ M₁)) a
  let c := (x : Perm (boxZ M₁)) b
  have hab : a ≠ b := (mem_support.mp ha).symm
  have hbc : b ≠ c := fun hh => hab ((x : Perm (boxZ M₁)).injective hh)
  let a' : boxZ M₂ := ⟨a.1, hsub a.1 a.2⟩
  let b' : boxZ M₂ := ⟨b.1, hsub b.1 b.2⟩
  let c' : boxZ M₂ := ⟨c.1, hsub c.1 c.2⟩
  have hab' : a' ≠ b' := fun hh => hab (Subtype.ext (congrArg (fun u : boxZ M₂ => u.1) hh))
  have hbc' : b' ≠ c' := fun hh => hbc (Subtype.ext (congrArg (fun u : boxZ M₂ => u.1) hh))
  refine ⟨⟨threeCycle a' b' c', threeCycle_mem_alternating hab' hbc'⟩, ?_⟩
  change Perm.ofSubtype (threeCycle a' b' c') = Perm.ofSubtype (x : Perm (boxZ M₁))
  rw [hsw, ← threeCycle, ofSubtype_threeCycle, ofSubtype_threeCycle]

private lemma exists_embBox_of_mem_AZ (g : Perm ℤ) (hg : g ∈ AZ) :
    ∃ M : ℕ, 2 ≤ M ∧ g ∈ (embBox M).range := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨a, b, c, hab, hbc, hac, rfl⟩
    let M : ℕ := max 2 (max a.natAbs (max b.natAbs c.natAbs))
    have hM2 : 2 ≤ M := le_max_left _ _
    have ha : a ∈ boxZ M := by simp [boxZ]; omega
    have hb : b ∈ boxZ M := by simp [boxZ]; omega
    have hc : c ∈ boxZ M := by simp [boxZ]; omega
    refine ⟨M, hM2, ⟨threeCycle ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩,
      threeCycle_mem_alternating (fun h => hab (congrArg Subtype.val h))
        (fun h => hbc (congrArg Subtype.val h))⟩, ?_⟩
    exact ofSubtype_threeCycle ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  · exact ⟨2, le_rfl, 1, map_one _⟩
  · rintro x y _ _ ⟨M₁, h1, hx⟩ ⟨M₂, _, hy⟩
    refine ⟨max M₁ M₂, le_trans h1 (le_max_left _ _),
      (embBox (max M₁ M₂)).range.mul_mem
        (embBox_range_mono (le_max_left _ _) hx)
        (embBox_range_mono (le_max_right _ _) hy)⟩
  · rintro x _ ⟨M, hM, hx⟩
    exact ⟨M, hM, (embBox M).range.inv_mem hx⟩

private lemma isSimpleGroup_AZ : IsSimpleGroup AZ := by
  have hne_sZ : (⟨sZ, sZ_mem_AZ⟩ : AZ) ≠ 1 := by
    intro h
    have := congrArg (fun p : AZ => (p : Perm ℤ) 0) h
    have hs0 : sZ 0 = 1 := threeCycle_apply_first (by omega) (by omega)
    change sZ 0 = 0 at this
    omega
  have : Nontrivial AZ := ⟨⟨sZ, sZ_mem_AZ⟩, 1, hne_sZ⟩
  refine ⟨fun L hL => ?_⟩
  by_cases hbot : L = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    obtain ⟨x, hxL, hxne⟩ : ∃ x : AZ, x ∈ L ∧ x ≠ 1 := by
      by_contra! hall
      exact hbot (eq_bot_iff.mpr hall)
    obtain ⟨M₁, hM₁, a₁, ha₁⟩ := exists_embBox_of_mem_AZ x.1 x.2
    intro y _
    obtain ⟨M₂, _, a₂, ha₂⟩ := exists_embBox_of_mem_AZ y.1 y.2
    let M : ℕ := max M₁ M₂
    have hM2 : 2 ≤ M := le_trans hM₁ (le_max_left _ _)
    obtain ⟨b₁, hb₁⟩ : x.1 ∈ (embBox M).range :=
      embBox_range_mono (le_max_left M₁ M₂) ⟨a₁, ha₁⟩
    obtain ⟨b₂, hb₂⟩ : y.1 ∈ (embBox M).range :=
      embBox_range_mono (le_max_right M₁ M₂) ⟨a₂, ha₂⟩
    let ι : alternatingGroup (boxZ M) →* AZ :=
      (embBox M).codRestrict AZ (fun z => embBox_range_le_AZ M ⟨z, rfl⟩)
    have hcomap_norm : (L.comap ι).Normal := inferInstance
    have : IsSimpleGroup (alternatingGroup (boxZ M)) := by
      refine alternatingGroup.isSimpleGroup ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_boxZ M]
      omega
    have hne : L.comap ι ≠ ⊥ := by
      intro hb
      have hb₁_mem : b₁ ∈ L.comap ι := by
        change ι b₁ ∈ L
        have : ι b₁ = x := Subtype.ext hb₁
        rwa [this]
      rw [hb, mem_bot] at hb₁_mem
      apply hxne
      apply Subtype.ext
      rw [← hb₁, hb₁_mem, map_one]; rfl
    have htop : L.comap ι = ⊤ := hcomap_norm.eq_bot_or_eq_top.resolve_left hne
    have hb₂_mem : b₂ ∈ L.comap ι := by simp [htop]
    have : ι b₂ = y := Subtype.ext hb₂
    exact this ▸ hb₂_mem

private lemma infinite_AZ : Infinite AZ := by
  refine Infinite.of_injective
    (fun n : ℕ => (⟨threeCycle (3 * (n : ℤ)) (3 * (n : ℤ) + 1) (3 * (n : ℤ) + 2),
      threeCycle_mem_AZ (by omega) (by omega) (by omega)⟩ : AZ)) ?_
  intro n m h
  by_contra hnm
  have happ := congrArg (fun p : AZ => (p : Perm ℤ) (3 * (n : ℤ))) h
  dsimp at happ
  rw [threeCycle_apply_first (by omega) (by omega),
    threeCycle_apply_of_ne (by omega) (by omega) (by omega)] at happ
  omega

private lemma AZ_le_HZ : AZ ≤ HZ := by
  have hconsecZ : ∀ z : ℤ, threeCycle z (z + 1) (z + 2) ∈ HZ := by
    intro z
    have hmem : tZ ^ z * sZ * (tZ ^ z)⁻¹ ∈ HZ :=
      HZ.mul_mem (HZ.mul_mem (HZ.zpow_mem tZ_mem_HZ z) sZ_mem_HZ)
        (HZ.inv_mem (HZ.zpow_mem tZ_mem_HZ z))
    have heq : tZ ^ z * sZ * (tZ ^ z)⁻¹ = threeCycle z (z + 1) (z + 2) := by
      rw [sZ, conj_threeCycle, tZ_zpow_apply, tZ_zpow_apply, tZ_zpow_apply]
      simp [add_comm]
    rwa [heq] at hmem
  intro g hg
  obtain ⟨M, hM2, a, rfl⟩ := exists_embBox_of_mem_AZ g hg
  -- Transport `alternating_le_of_consec_fin` along `e : Fin (2 * M + 1) ≃ boxZ M`.
  let e : Fin (2 * M + 1) ≃ boxZ M :=
    { toFun := fun i => ⟨(i.val : ℤ) - (M : ℤ), by simp [boxZ]; omega⟩
      invFun := fun z => ⟨(z.1 + (M : ℤ)).toNat, by
        have hz := Finset.mem_Icc.mp z.2; omega⟩
      left_inv := fun i => by apply Fin.ext; dsimp; omega
      right_inv := fun z => by
        apply Subtype.ext; dsimp
        have hz := Finset.mem_Icc.mp z.2; omega }
  let φ : Perm (Fin (2 * M + 1)) →* Perm ℤ :=
    { toFun := fun p => Perm.ofSubtype (e.permCongr p)
      map_one' := by
        have h1 : e.permCongr (1 : Perm (Fin (2 * M + 1))) = 1 := by
          ext x; simp [Equiv.permCongr_apply]
        rw [h1, map_one]
      map_mul' := fun p₁ p₂ => by
        have hm : e.permCongr (p₁ * p₂) = e.permCongr p₁ * e.permCongr p₂ := by
          ext x; simp [Equiv.permCongr_apply]
        rw [hm, map_mul] }
  have hle : alternatingGroup (Fin (2 * M + 1)) ≤ HZ.comap φ := by
    refine alternating_le_of_consec_fin (by omega) ?_
    intro i hi
    change Perm.ofSubtype (e.permCongr (threeCycle ⟨i, _⟩ ⟨i + 1, _⟩ ⟨i + 2, hi⟩)) ∈ HZ
    have hpc : e.permCongr (threeCycle ⟨i, by omega⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi⟩) =
        threeCycle (e ⟨i, by omega⟩) (e ⟨i + 1, by omega⟩) (e ⟨i + 2, hi⟩) := by
      have hsw : ∀ u v : Fin (2 * M + 1),
          e.permCongr (Equiv.swap u v) = Equiv.swap (e u) (e v) := by
        intro u v; apply Perm.ext; intro x
        simp only [Equiv.permCongr_apply, Equiv.swap_apply_def, Equiv.symm_apply_eq]
        split_ifs <;> simp
      change e.permCongr (Equiv.swap _ _ * Equiv.swap _ _) = Equiv.swap _ _ * Equiv.swap _ _
      rw [Equiv.permCongr_mul, hsw, hsw]
    rw [hpc, ofSubtype_threeCycle]
    have h1 : (e ⟨i + 1, by omega⟩).1 = (e ⟨i, by omega⟩).1 + 1 := by simp [e]; omega
    have h2 : (e ⟨i + 2, hi⟩).1 = (e ⟨i, by omega⟩).1 + 2 := by simp [e]; omega
    rw [h1, h2]
    exact hconsecZ _
  let p : Perm (Fin (2 * M + 1)) := e.symm.permCongr (a : Perm (boxZ M))
  have hp : p ∈ alternatingGroup (Fin (2 * M + 1)) := by
    rw [mem_alternatingGroup]
    simpa [p] using mem_alternatingGroup.mp a.2
  have hφp : φ p = embBox M a := by
    change Perm.ofSubtype (e.permCongr (e.symm.permCongr (a : Perm (boxZ M)))) =
      Perm.ofSubtype (a : Perm (boxZ M))
    congr 1
    ext x
    simp [Equiv.permCongr_apply]
  exact hφp ▸ hle hp

private lemma conj_tZ_zpow_mem_AZ (d : ℤ) {a : Perm ℤ} (ha : a ∈ AZ) :
    tZ ^ d * a * (tZ ^ d)⁻¹ ∈ AZ := by
  let aut : Perm ℤ →* Perm ℤ := (MulAut.conj (tZ ^ d)).toMonoidHom
  have hle : AZ ≤ AZ.comap aut := by
    rw [AZ, closure_le]
    rintro _ ⟨x, y, z, hxy, hyz, hxz, rfl⟩
    change tZ ^ d * threeCycle x y z * (tZ ^ d)⁻¹ ∈ AZ
    rw [conj_threeCycle, tZ_zpow_apply, tZ_zpow_apply, tZ_zpow_apply]
    exact threeCycle_mem_AZ (by omega) (by omega) (by omega)
  exact hle ha

private lemma HZ_decomp (h : Perm ℤ) (hh : h ∈ HZ) :
    ∃ a ∈ AZ, ∃ d : ℤ, h = a * tZ ^ d := by
  let S : Subgroup (Perm ℤ) :=
    { carrier := {g | ∃ a ∈ AZ, ∃ d : ℤ, g = a * tZ ^ d}
      one_mem' := ⟨1, AZ.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a₁, ha₁, d₁, rfl⟩ ⟨a₂, ha₂, d₂, rfl⟩
        refine ⟨a₁ * (tZ ^ d₁ * a₂ * (tZ ^ d₁)⁻¹),
          AZ.mul_mem ha₁ (conj_tZ_zpow_mem_AZ d₁ ha₂), d₁ + d₂, ?_⟩
        rw [zpow_add]
        group
      inv_mem' := by
        rintro _ ⟨a, ha, d, rfl⟩
        refine ⟨tZ ^ (-d) * a⁻¹ * (tZ ^ (-d))⁻¹,
          conj_tZ_zpow_mem_AZ (-d) (AZ.inv_mem ha), -d, ?_⟩
        simp [mul_assoc] }
  have hle : HZ ≤ S := by
    rw [HZ, closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg'
    · exact ⟨1, AZ.one_mem, 1, by simp⟩
    · rw [Set.mem_singleton_iff.mp hg']
      exact ⟨sZ, sZ_mem_AZ, 0, by simp⟩
  exact hle hh

private def A_in_HZ : Subgroup HZ := AZ.subgroupOf HZ

private instance A_in_HZ_normal : A_in_HZ.Normal := by
  constructor
  intro a ha g
  obtain ⟨b, hb, d, hgd⟩ := HZ_decomp g.1 g.2
  change g.1 * a.1 * g.1⁻¹ ∈ AZ
  rw [hgd]
  have heq : b * tZ ^ d * a.1 * (b * tZ ^ d)⁻¹ =
      b * (tZ ^ d * a.1 * (tZ ^ d)⁻¹) * b⁻¹ := by group
  rw [heq]
  exact AZ.mul_mem (AZ.mul_mem hb (conj_tZ_zpow_mem_AZ d ha)) (AZ.inv_mem hb)

private def AZ_equiv_A_in_HZ : AZ ≃* A_in_HZ where
  toFun a := ⟨⟨a.1, AZ_le_HZ a.2⟩, a.2⟩
  invFun a := ⟨a.1.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private lemma not_residuallyFinite_HZ : ¬ Group.ResiduallyFinite HZ := by
  intro hRF
  let s0 : HZ := ⟨sZ, sZ_mem_HZ⟩
  have hs0_ne : s0 ≠ 1 := by
    intro h
    have := congrArg (fun p : HZ => (p : Perm ℤ) 0) h
    have hs : sZ 0 = 1 := threeCycle_apply_first (by omega) (by omega)
    change sZ 0 = 0 at this
    omega
  refine hs0_ne (Group.residuallyFinite_iff_forall_finiteIndex.mp hRF s0 ?_)
  intro L hLfi
  let N₀ := L.normalCore.comap (A_in_HZ.subtype.comp AZ_equiv_A_in_HZ.toMonoidHom)
  have : L.normalCore.FiniteIndex := inferInstance
  have hN₀norm : N₀.Normal := inferInstance
  have hN₀fi : N₀.FiniteIndex := by
    have hinj : Function.Injective (A_in_HZ.subtype.comp AZ_equiv_A_in_HZ.toMonoidHom) :=
      Subtype.val_injective.comp AZ_equiv_A_in_HZ.injective
    let ιq : AZ ⧸ N₀ → HZ ⧸ L.normalCore :=
      QuotientGroup.lift N₀
        ((QuotientGroup.mk' L.normalCore).comp
          (A_in_HZ.subtype.comp AZ_equiv_A_in_HZ.toMonoidHom))
        (fun _ hx => (QuotientGroup.eq_one_iff _).mpr hx)
    have hιq : Function.Injective ιq := by
      intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N₀ x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N₀ y
      change QuotientGroup.mk' L.normalCore _ = QuotientGroup.mk' L.normalCore _ at hxy
      simp only [QuotientGroup.mk'_apply, QuotientGroup.eq] at hxy ⊢
      change (A_in_HZ.subtype.comp AZ_equiv_A_in_HZ.toMonoidHom) (a⁻¹ * b) ∈ L.normalCore
      rwa [map_mul, map_inv]
    have : Finite (HZ ⧸ L.normalCore) := Nat.finite_of_card_ne_zero FiniteIndex.index_ne_zero
    have : Finite (AZ ⧸ N₀) := Finite.of_injective ιq hιq
    exact Subgroup.finiteIndex_of_finite_quotient
  have : IsSimpleGroup AZ := isSimpleGroup_AZ
  have : Infinite AZ := infinite_AZ
  have hne : N₀ ≠ ⊥ := by
    intro hb
    have hfinQ : Finite (AZ ⧸ N₀) := Nat.finite_of_card_ne_zero hN₀fi.index_ne_zero
    have hmk_inj : Function.Injective (QuotientGroup.mk' N₀) := by
      rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hb]
    have : Finite AZ := Finite.of_injective (QuotientGroup.mk' N₀) hmk_inj
    exact not_finite AZ
  have htop : N₀ = ⊤ := hN₀norm.eq_bot_or_eq_top.resolve_left hne
  have hmem : (⟨sZ, sZ_mem_AZ⟩ : AZ) ∈ N₀ := by simp [htop]
  exact L.normalCore_le hmem

private lemma not_virtuallyNilpotent_HZ : ¬ VirtuallyNilpotent HZ := by
  refine not_virtuallyNilpotent_of_injective_alt fun d _ => ⟨d, by omega, ?_⟩
  let M : ℕ := d + 2
  let e : Fin (2 * d + 5) ≃ boxZ M :=
    { toFun := fun i => ⟨(i.val : ℤ) - (M : ℤ), by simp [boxZ]; omega⟩
      invFun := fun z => ⟨(z.1 + (M : ℤ)).toNat, by
        have hz := Finset.mem_Icc.mp z.2; omega⟩
      left_inv := fun i => by apply Fin.ext; dsimp; omega
      right_inv := fun z => by
        apply Subtype.ext; dsimp
        have hz := Finset.mem_Icc.mp z.2; omega }
  let eAlt : alternatingGroup (Fin (2 * d + 5)) →* alternatingGroup (boxZ M) :=
    { toFun := fun a => ⟨e.permCongr a.1, by
        rw [mem_alternatingGroup]
        simpa using mem_alternatingGroup.mp a.2⟩
      map_one' := by apply Subtype.ext; ext x; simp [Equiv.permCongr_apply]
      map_mul' := fun x y => by apply Subtype.ext; ext z; simp [Equiv.permCongr_apply] }
  have heAlt_inj : Function.Injective eAlt := fun x y h =>
    Subtype.ext (e.permCongr.injective (congrArg Subtype.val h))
  let ψ0 : alternatingGroup (Fin (2 * d + 5)) →* Perm ℤ := (embBox M).comp eAlt
  refine ⟨ψ0.codRestrict HZ (fun a => AZ_le_HZ (embBox_range_le_AZ M ⟨eAlt a, rfl⟩)), ?_⟩
  intro x y h
  exact heAlt_inj (embBox_injective M (congrArg Subtype.val h))

/-- Every normal subgroup `N̄ ◁ HZ` satisfies either `N̄ = ⊥` or `A_in_HZ ≤ N̄`. -/
private lemma normal_HZ_dichotomy (Nbar : Subgroup HZ) [Nbar.Normal] :
    Nbar = ⊥ ∨ A_in_HZ ≤ Nbar := by
  let L : Subgroup AZ := Nbar.comap (A_in_HZ.subtype.comp AZ_equiv_A_in_HZ.toMonoidHom)
  have hLnorm : L.Normal := inferInstance
  have : IsSimpleGroup AZ := isSimpleGroup_AZ
  rcases hLnorm.eq_bot_or_eq_top with hbot | htop
  · left
    rw [eq_bot_iff]
    intro g hg
    -- `g` commutes with all elements of `A_in_HZ`.
    have hcomm : ∀ a : Perm ℤ, a ∈ AZ → g.1 * a * g.1⁻¹ = a := by
      intro a ha
      let aH : HZ := ⟨a, AZ_le_HZ ha⟩
      have hc1 : g * aH * g⁻¹ * aH⁻¹ ∈ Nbar := by
        have hconj : aH * g⁻¹ * aH⁻¹ ∈ Nbar :=
          Subgroup.Normal.conj_mem ‹_› g⁻¹ (Nbar.inv_mem hg) aH
        simpa [mul_assoc] using Nbar.mul_mem hg hconj
      have hc2 : g * aH * g⁻¹ * aH⁻¹ ∈ A_in_HZ := by
        have ha' : aH ∈ A_in_HZ := ha
        exact A_in_HZ.mul_mem (Subgroup.Normal.conj_mem inferInstance aH ha' g)
          (A_in_HZ.inv_mem ha')
      have hmemL : (⟨(g * aH * g⁻¹ * aH⁻¹).1, hc2⟩ : AZ) ∈ L := hc1
      rw [hbot, mem_bot] at hmemL
      have h1 : g.1 * a * g.1⁻¹ * a⁻¹ = 1 := congrArg Subtype.val hmemL
      exact eq_of_mul_inv_eq_one h1
    obtain ⟨a, ha, d, hgd⟩ := HZ_decomp g.1 g.2
    have hd0 : d = 0 := by
      by_contra hne
      obtain ⟨M, _, b, hab⟩ := exists_embBox_of_mem_AZ a ha
      have ha_fix : ∀ z : ℤ, (M : ℤ) < z → a z = z := by
        intro z hz
        rw [← hab]
        exact Perm.ofSubtype_apply_of_not_mem (b : Perm (boxZ M)) (by simp [boxZ]; omega)
      have ha_inv_fix : ∀ z : ℤ, (M : ℤ) < z → a⁻¹ z = z := by
        intro z hz
        have h1 : a z = z := ha_fix z hz
        exact (congrArg (fun w => a⁻¹ w) h1).symm.trans (by simp)
      let x : ℤ := (M : ℤ) + d.natAbs + 5
      let c : Perm ℤ := threeCycle x (x + 1) (x + 2)
      have hcAZ : c ∈ AZ := threeCycle_mem_AZ (by omega) (by omega) (by omega)
      have heq := congrArg (fun p : Perm ℤ => p (x + 2)) (hcomm c hcAZ)
      have hrhs : c (x + 2) = x := threeCycle_apply_third
      have hginv : g.1⁻¹ (x + 2) = x + 2 - d := by
        have hinv : g.1⁻¹ = tZ ^ (-d) * a⁻¹ := by rw [hgd, mul_inv_rev, zpow_neg]
        rw [hinv, Perm.mul_apply, ha_inv_fix (x + 2) (by omega), tZ_zpow_apply]
        omega
      have hlhs : (g.1 * c * g.1⁻¹) (x + 2) = a (c (x + 2 - d) + d) := by
        rw [Perm.mul_apply, Perm.mul_apply, hginv, hgd, Perm.mul_apply, tZ_zpow_apply]
      rw [hlhs, hrhs] at heq
      by_cases hd1 : d = 1
      · subst hd1
        have hc1 : c (x + 2 - 1) = x + 2 := by
          have : x + 2 - 1 = x + 1 := by omega
          rw [this]; exact threeCycle_apply_second (by omega) (by omega)
        rw [hc1, ha_fix _ (by omega)] at heq
        omega
      · by_cases hd2 : d = 2
        · subst hd2
          have hc2 : c (x + 2 - 2) = x + 1 := by
            have : x + 2 - 2 = x := by omega
            rw [this]; exact threeCycle_apply_first (by omega) (by omega)
          rw [hc2, ha_fix _ (by omega)] at heq
          omega
        · have hc3 : c (x + 2 - d) = x + 2 - d :=
            threeCycle_apply_of_ne (by omega) (by omega) (by omega)
          rw [hc3, show x + 2 - d + d = x + 2 by omega, ha_fix _ (by omega)] at heq
          omega
    subst hd0
    have hga : g.1 = a := by simpa using hgd
    have hmemL : (⟨g.1, hga ▸ ha⟩ : AZ) ∈ L := hg
    rw [hbot, mem_bot] at hmemL
    have hg1 : g.1 = 1 := congrArg (fun p : AZ => (p : Perm ℤ)) hmemL
    exact Subtype.ext hg1
  · right
    intro a ha
    have hmemL : (⟨a.1, ha⟩ : AZ) ∈ L := by simp [htop]
    exact hmemL

/-! ### Part 5: Exact word comparison establishing `G0 ⧸ K0 ≃* HZ` -/

private def evalAmb : FreeGroup (Fin 2) →* Amb :=
  FreeGroup.lift ![tAmb, sAmb]

private def evalHZ : FreeGroup (Fin 2) →* Perm ℤ :=
  FreeGroup.lift ![tZ, sZ]

private def wordShift : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 0]

private def modFin (k : ℕ) (z : ℤ) : Fin (deg k) :=
  ⟨(z % (deg k : ℤ)).toNat, by
    have hpos : (0 : ℤ) < (deg k : ℤ) := by positivity
    have hlt := Int.emod_lt_of_pos z hpos
    have hnn := Int.emod_nonneg z hpos.ne'
    omega⟩

private lemma modFin_val (k : ℕ) (z : ℤ) :
    ((modFin k z).val : ℤ) = z % (deg k : ℤ) := by
  dsimp [modFin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))

private lemma modFin_eq_iff (k : ℕ) (z₁ z₂ : ℤ) :
    modFin k z₁ = modFin k z₂ ↔ (deg k : ℤ) ∣ (z₁ - z₂) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv : ((modFin k z₁).val : ℤ) = ((modFin k z₂).val : ℤ) := by rw [h]
    rw [modFin_val, modFin_val] at hv
    exact Int.ModEq.dvd (Int.ModEq.symm hv)
  · apply Fin.ext
    have h1 : z₁ % (deg k : ℤ) = z₂ % (deg k : ℤ) :=
      Int.modEq_iff_dvd.mpr (by
        obtain ⟨q, hq⟩ := h; exact ⟨-q, by rw [mul_neg, ← hq]; ring⟩)
    change (z₁ % (deg k : ℤ)).toNat = (z₂ % (deg k : ℤ)).toNat
    rw [h1]

private lemma tCoord_modFin (k : ℕ) (z : ℤ) :
    (tCoord k : Perm (Fin (deg k))) (modFin k z) = modFin k (z + 1) := by
  have h1 := finRotate_pow_apply k 1 (modFin k z)
  rw [pow_one] at h1
  change finRotate (deg k) (modFin k z) = modFin k (z + 1)
  rw [h1]
  apply Fin.ext
  change ((modFin k z).val + 1) % deg k = (modFin k (z + 1)).val
  have hv : (((((modFin k z).val + 1) % deg k : ℕ) : ℤ)) = (z + 1) % (deg k : ℤ) := by
    rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, modFin_val, Int.emod_add_emod]
  have hv2 := modFin_val k (z + 1)
  omega

private lemma tCoord_inv_modFin (k : ℕ) (z : ℤ) :
    (tCoord k : Perm (Fin (deg k)))⁻¹ (modFin k z) = modFin k (z - 1) := by
  apply (tCoord k : Perm (Fin (deg k))).injective
  have happ : (tCoord k : Perm (Fin (deg k)))
      ((tCoord k : Perm (Fin (deg k)))⁻¹ (modFin k z)) = modFin k z := by simp
  rw [happ, tCoord_modFin]
  congr 1
  omega

private lemma sCoord_modFin_near {k : ℕ} {z : ℤ} (h : |z| ≤ (k : ℤ) + 1) :
    (sCoord k : Perm (Fin (deg k))) (modFin k z) = modFin k (sZ z) := by
  have h1lt : 1 < deg k := by simp [deg]
  have h2lt : 2 < deg k := by simp [deg]
  have h0eq : modFin k 0 = (0 : Fin (deg k)) := by
    apply Fin.ext
    have h2 : ((modFin k 0).val : ℤ) = 0 := by rw [modFin_val]; simp
    have h0v : ((0 : Fin (deg k)).val : ℤ) = 0 := rfl
    omega
  have h1eq : modFin k 1 = (1 : Fin (deg k)) := by
    apply Fin.ext
    have h1 : ((1 : Fin (deg k)).val : ℤ) = 1 := by exact_mod_cast Nat.mod_eq_of_lt h1lt
    have h2 := modFin_val k 1
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h1lt)] at h2
    omega
  have h2eq : modFin k 2 = (2 : Fin (deg k)) := by
    apply Fin.ext
    have h1 : ((2 : Fin (deg k)).val : ℤ) = 2 := by exact_mod_cast Nat.mod_eq_of_lt h2lt
    have h2 := modFin_val k 2
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast h2lt)] at h2
    omega
  have hne01 : (0 : Fin (deg k)) ≠ 1 := fun he => by
    have := congrArg Fin.val he; simp [Nat.mod_eq_of_lt h1lt] at this
  have hne12 : (1 : Fin (deg k)) ≠ 2 := fun he => by
    have := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at this
  have hne02 : (0 : Fin (deg k)) ≠ 2 := fun he => by
    have := congrArg Fin.val he; simp [Nat.mod_eq_of_lt h2lt] at this
  change threeCycle 0 1 2 (modFin k z) = modFin k (threeCycle 0 1 2 z)
  by_cases hz0 : z = 0
  · subst hz0
    rw [h0eq, threeCycle_apply_first (by omega) (by omega), ← h1eq]
    exact threeCycle_apply_first hne01 hne02
  · by_cases hz1 : z = 1
    · subst hz1
      rw [h1eq, threeCycle_apply_second (by omega) (by omega), ← h2eq]
      exact threeCycle_apply_second hne12 hne02
    · by_cases hz2 : z = 2
      · subst hz2
        rw [h2eq, threeCycle_apply_third (α := ℤ), ← h0eq]
        exact threeCycle_apply_third
      · rw [threeCycle_apply_of_ne hz0 hz1 hz2]
        have hnot : ∀ a ∈ ({0, 1, 2} : Set ℤ), modFin k z ≠ modFin k a := by
          intro a ha heq
          rw [modFin_eq_iff] at heq
          obtain ⟨q, hq⟩ := heq
          have ha' : 0 ≤ a ∧ a ≤ 2 := by rcases ha with rfl | rfl | rfl <;> omega
          have habs := abs_le.mp h
          have hdk : (deg k : ℤ) = 2 * (k : ℤ) + 5 := by simp [deg]
          have hdiff : |z - a| < 2 * (k : ℤ) + 5 := by rw [abs_lt]; omega
          have hq0 : q = 0 := by nlinarith [abs_lt.mp hdiff]
          rw [hq0, mul_zero] at hq
          omega
        refine threeCycle_apply_of_ne ?_ ?_ ?_
        · simpa [h0eq] using hnot 0 (by simp)
        · simpa [h1eq] using hnot 1 (by simp)
        · simpa [h2eq] using hnot 2 (by simp)

private lemma sCoord_inv_modFin_near {k : ℕ} {z : ℤ} (h : |z| ≤ (k : ℤ) + 1) :
    (sCoord k : Perm (Fin (deg k)))⁻¹ (modFin k z) = modFin k (sZ⁻¹ z) := by
  by_cases hzk0 : z = 0 ∧ k = 0
  · rcases hzk0 with ⟨rfl, rfl⟩
    have hsZ0 : sZ⁻¹ 0 = 2 := by
      rw [sZ, threeCycle_inv]; exact threeCycle_apply_third
    rw [hsZ0]
    apply (sCoord 0 : Perm (Fin 5)).injective
    have h0 : (sCoord 0 : Perm (Fin 5)) ((sCoord 0 : Perm (Fin 5))⁻¹ (modFin 0 0)) =
        modFin 0 0 := by simp
    rw [h0]
    have hm2 : modFin 0 2 = (2 : Fin 5) := by apply Fin.ext; simp [modFin, deg]
    have hm0 : modFin 0 0 = (0 : Fin 5) := by apply Fin.ext; simp [modFin, deg]
    rw [hm2, hm0]
    exact (threeCycle_apply_third (α := Fin 5) (a := 0) (b := 1) (c := 2)).symm
  · have hsz : |sZ⁻¹ z| ≤ (k : ℤ) + 1 := by
      by_cases h0 : z = 0
      · subst h0
        have hkpos : 1 ≤ k := by omega
        have : sZ⁻¹ 0 = 2 := by
          rw [sZ, threeCycle_inv]; exact threeCycle_apply_third
        rw [this, abs_le]; omega
      · by_cases h1 : z = 1
        · subst h1
          have : sZ⁻¹ 1 = 0 := by
            rw [sZ, threeCycle_inv]; exact threeCycle_apply_second (by omega) (by omega)
          rw [this]; simp; omega
        · by_cases h2 : z = 2
          · subst h2
            have : sZ⁻¹ 2 = 1 := by
              rw [sZ, threeCycle_inv]; exact threeCycle_apply_first (by omega) (by omega)
            rw [this, abs_le]; omega
          · have : sZ⁻¹ z = z := by
              rw [sZ, threeCycle_inv]
              exact threeCycle_apply_of_ne (by omega) (by omega) (by omega)
            rwa [this]
    apply (sCoord k : Perm (Fin (deg k))).injective
    have h1 : (sCoord k : Perm (Fin (deg k)))
        ((sCoord k : Perm (Fin (deg k)))⁻¹ (modFin k z)) = modFin k z := by simp
    have h2 : sZ (sZ⁻¹ z) = z := by simp
    rw [h1, sCoord_modFin_near hsz, h2]

private lemma sCoord_modFin_mid {k : ℕ} {z : ℤ} (hlo : 2 < z) (hhi : z < (deg k : ℤ))
    (b : Bool) :
    (cond b (sCoord k : Perm (Fin (deg k))) (sCoord k : Perm (Fin (deg k)))⁻¹) (modFin k z) =
      modFin k z := by
  have hval : ((modFin k z).val : ℤ) = z := by
    rw [modFin_val, Int.emod_eq_of_lt (by omega) hhi]
  have hne0 : modFin k z ≠ 0 := fun h => by
    have : ((modFin k z).val : ℤ) = 0 := by rw [h]; rfl
    omega
  have hne1 : modFin k z ≠ 1 := fun h => by
    have : ((modFin k z).val : ℤ) = 1 := by
      rw [h]; exact_mod_cast Nat.mod_eq_of_lt (by simp [deg] : 1 < deg k)
    omega
  have hne2 : modFin k z ≠ 2 := fun h => by
    have : ((modFin k z).val : ℤ) = 2 := by
      rw [h]; exact_mod_cast Nat.mod_eq_of_lt (by simp [deg] : 2 < deg k)
    omega
  cases b
  · change (threeCycle (α := Fin (deg k)) 0 1 2)⁻¹ (modFin k z) = modFin k z
    rw [threeCycle_inv]
    exact threeCycle_apply_of_ne hne2 hne1 hne0
  · change threeCycle (α := Fin (deg k)) 0 1 2 (modFin k z) = modFin k z
    exact threeCycle_apply_of_ne hne0 hne1 hne2

/-- Simultaneous single-letter step properties for `FreeGroup (Fin 2)`. -/
private lemma letter_props (p : Fin 2 × Bool) :
    let gH := cond p.2 (![tZ, sZ] p.1) (![tZ, sZ] p.1)⁻¹
    let gA := fun k => cond p.2 ((![tAmb, sAmb] p.1 k : Perm (Fin (deg k))))
      ((![tAmb, sAmb] p.1 k : Perm (Fin (deg k))))⁻¹
    let d : ℤ := (cond p.2 (![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd 0] p.1)
      (![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd 0] p.1)⁻¹).toAdd
    |d| ≤ 1 ∧
    (∀ z : ℤ, |gH z - z| ≤ 2) ∧
    (∀ z : ℤ, 2 < |z| → gH z = z + d) ∧
    (∀ (k : ℕ) (z : ℤ), |z| ≤ (k : ℤ) + 1 → gA k (modFin k z) = modFin k (gH z)) ∧
    (∀ (k : ℕ) (z : ℤ), 2 < z → z < (deg k : ℤ) → gA k (modFin k z) = modFin k (z + d)) := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b
  · -- `t⁻¹`
    refine ⟨by simp, fun z => by simp [tZ_inv_apply],
      fun z _ => by simp [tZ_inv_apply]; omega,
      fun k z _ => by simpa [tAmb, tZ_inv_apply] using tCoord_inv_modFin k z,
      fun k z _ _ => by simpa [tAmb, sub_eq_add_neg] using tCoord_inv_modFin k z⟩
  · -- `t`
    refine ⟨by simp, fun z => by simp [tZ_apply],
      fun z _ => by simp [tZ_apply],
      fun k z _ => by simpa [tAmb, tZ_apply] using tCoord_modFin k z,
      fun k z _ _ => by simpa [tAmb] using tCoord_modFin k z⟩
  · -- `s⁻¹`
    refine ⟨by simp, ?_, ?_, fun k z hz => by simpa [sAmb] using sCoord_inv_modFin_near hz,
      fun k z h1 h2 => by simpa [sAmb] using sCoord_modFin_mid h1 h2 false⟩
    · intro z
      change |sZ⁻¹ z - z| ≤ 2
      rw [sZ, threeCycle_inv]
      by_cases h2 : z = 2
      · subst h2; rw [threeCycle_apply_first (by omega) (by omega)]; norm_num
      · by_cases h1 : z = 1
        · subst h1; rw [threeCycle_apply_second (by omega) (by omega)]; norm_num
        · by_cases h0 : z = 0
          · subst h0; rw [threeCycle_apply_third]; norm_num
          · rw [threeCycle_apply_of_ne h2 h1 h0]; simp
    · intro z hz
      change sZ⁻¹ z = z + 0
      rw [add_zero, sZ, threeCycle_inv]
      have : z ≠ 2 ∧ z ≠ 1 ∧ z ≠ 0 := by
        rcases lt_or_gt_of_ne (show z ≠ 0 by intro h; subst h; simp at hz) with h | h <;>
          simp [abs_of_neg, abs_of_pos, *] at hz <;> omega
      exact threeCycle_apply_of_ne this.1 this.2.1 this.2.2
  · -- `s`
    refine ⟨by simp, ?_, ?_, fun k z hz => by simpa [sAmb] using sCoord_modFin_near hz,
      fun k z h1 h2 => by simpa [sAmb] using sCoord_modFin_mid h1 h2 true⟩
    · intro z
      change |(threeCycle 0 1 2) z - z| ≤ 2
      by_cases h0 : z = 0
      · subst h0; rw [threeCycle_apply_first (by omega) (by omega)]; norm_num
      · by_cases h1 : z = 1
        · subst h1; rw [threeCycle_apply_second (by omega) (by omega)]; norm_num
        · by_cases h2 : z = 2
          · subst h2; rw [threeCycle_apply_third]; norm_num
          · rw [threeCycle_apply_of_ne h0 h1 h2]; simp
    · intro z hz
      change (threeCycle 0 1 2) z = z + 0
      rw [add_zero]
      have : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 2 := by
        rcases lt_or_gt_of_ne (show z ≠ 0 by intro h; subst h; simp at hz) with h | h <;>
          simp [abs_of_neg, abs_of_pos, *] at hz <;> omega
      exact threeCycle_apply_of_ne this.1 this.2.1 this.2.2

private lemma list_word_props (l : List (Fin 2 × Bool)) :
    let w := FreeGroup.mk l
    let L : ℤ := l.length
    let d : ℤ := (wordShift w).toAdd
    |d| ≤ L ∧
    (∀ z : ℤ, |evalHZ w z - z| ≤ 2 * L) ∧
    (∀ z : ℤ, L + 2 < |z| → evalHZ w z = z + d) ∧
    (∀ (k : ℕ) (z : ℤ), |z| + 2 * L ≤ (k : ℤ) + 1 →
      (evalAmb w k : Perm (Fin (deg k))) (modFin k z) = modFin k (evalHZ w z)) ∧
    (∀ (k : ℕ) (z : ℤ), L + 2 < z → z + L < (deg k : ℤ) →
      (evalAmb w k : Perm (Fin (deg k))) (modFin k z) = modFin k (z + d)) := by
  induction l with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
    simp [h1]
  | cons p l ih =>
    rcases ih with ⟨ihd, ihb, ihfar, ihnear, ihmid⟩
    rcases letter_props p with ⟨hpd, hpb, hpfar, hpnear, hpmid⟩
    have hmk : FreeGroup.mk (p :: l) =
        FreeGroup.mk [p] * FreeGroup.mk l :=
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := l)).symm
    let w₁ := FreeGroup.mk [p]
    let w₂ := FreeGroup.mk l
    let L : ℤ := l.length
    have hlen : ((p :: l).length : ℤ) = L + 1 := by simp [L]
    have hmk1 : w₁ = cond p.2 (FreeGroup.of p.1) (FreeGroup.of p.1)⁻¹ := by
      rcases p with ⟨i, b⟩
      cases b <;> rfl
    have hw₁H : evalHZ w₁ = cond p.2 (![tZ, sZ] p.1) (![tZ, sZ] p.1)⁻¹ := by
      rcases p with ⟨i, b⟩
      cases b <;> simp [hmk1, evalHZ]
    have hw₁A : ∀ k : ℕ, (evalAmb w₁ k : Perm (Fin (deg k))) =
        cond p.2 ((![tAmb, sAmb] p.1 k : Perm (Fin (deg k))))
          ((![tAmb, sAmb] p.1 k : Perm (Fin (deg k))))⁻¹ := by
      intro k
      rcases p with ⟨i, b⟩
      cases b <;> simp [hmk1, evalAmb]
    have hw₁d : (wordShift w₁).toAdd =
        (cond p.2 (![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd 0] p.1)
          (![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd 0] p.1)⁻¹).toAdd := by
      rcases p with ⟨i, b⟩
      cases b <;> simp [hmk1, wordShift]
    have hd_sum : (wordShift (FreeGroup.mk (p :: l))).toAdd =
        (wordShift w₁).toAdd + (wordShift w₂).toAdd := by
      rw [hmk, map_mul, toAdd_mul]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hw₁_abs : |(wordShift w₁).toAdd| ≤ 1 := by rw [hw₁d]; exact hpd
      have htri := abs_add_le (wordShift w₁).toAdd (wordShift w₂).toAdd
      rw [hlen, hd_sum]
      linarith
    · intro z
      rw [hlen, hmk, map_mul, Perm.mul_apply, hw₁H]
      have h1 := hpb (evalHZ w₂ z)
      have h2 := ihb z
      have htri := abs_add_le
        (cond p.2 (![tZ, sZ] p.1) (![tZ, sZ] p.1)⁻¹ (evalHZ w₂ z) - evalHZ w₂ z)
        (evalHZ w₂ z - z)
      simp only [sub_add_sub_cancel] at htri
      linarith
    · intro z hz
      rw [hlen] at hz
      rw [hd_sum, hmk, map_mul, Perm.mul_apply, ihfar z (by linarith), hw₁H, hw₁d]
      have hgt : 2 < |z + (wordShift w₂).toAdd| := by
        have hd2 := abs_le.mp ihd
        change -(L : ℤ) ≤ (wordShift w₂).toAdd ∧ (wordShift w₂).toAdd ≤ L at hd2
        rcases lt_or_ge z 0 with hzn | hzp
        · rw [abs_of_neg hzn] at hz
          rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg hzp] at hz
          rw [abs_of_pos (by linarith)]; linarith
      rw [hpfar _ hgt]
      ring
    · intro k z hz
      rw [hlen] at hz
      rw [hmk, map_mul]
      change ((evalAmb w₁ k : Perm (Fin (deg k))) * (evalAmb w₂ k : Perm (Fin (deg k))))
        (modFin k z) = modFin k ((evalHZ w₁ * evalHZ w₂) z)
      have hLnn : 0 ≤ L := Nat.cast_nonneg l.length
      rw [Perm.mul_apply, Perm.mul_apply, ihnear k z (by linarith), hw₁A k, hw₁H]
      refine hpnear k (evalHZ w₂ z) ?_
      have h2 := abs_le.mp (ihb z)
      change -(2 * L) ≤ evalHZ w₂ z - z ∧ evalHZ w₂ z - z ≤ 2 * L at h2
      have hz' := abs_le.mp (show |z| ≤ (k : ℤ) + 1 - 2 * (L + 1) by linarith)
      rw [abs_le]; constructor <;> linarith
    · intro k z hlo hhi
      rw [hlen] at hlo hhi
      rw [hd_sum, hmk]
      change ((evalAmb w₁ k : Perm (Fin (deg k))) * (evalAmb w₂ k : Perm (Fin (deg k))))
        (modFin k z) = _
      rw [Perm.mul_apply, ihmid k z (by linarith) (by linarith), hw₁A k, hw₁d]
      have hd2 := abs_le.mp ihd
      change -(L : ℤ) ≤ (wordShift w₂).toAdd ∧ (wordShift w₂).toAdd ≤ L at hd2
      rw [hpmid k (z + (wordShift w₂).toAdd) (by linarith) (by linarith)]
      congr 1
      ring

private lemma evalAmb_range : evalAmb.range = G0 := by
  rw [evalAmb, FreeGroup.range_lift_eq_closure]
  congr 1
  ext x
  simp [or_comm]

private lemma evalAmb_mem_G0 (w : FreeGroup (Fin 2)) : evalAmb w ∈ G0 :=
  evalAmb_range ▸ ⟨w, rfl⟩

private def evalG0 : FreeGroup (Fin 2) →* G0 :=
  evalAmb.codRestrict G0 evalAmb_mem_G0

private lemma evalG0_surjective : Function.Surjective evalG0 := by
  intro ⟨g, hg⟩
  rw [← evalAmb_range] at hg
  rcases hg with ⟨w, rfl⟩
  exact ⟨w, rfl⟩

private lemma evalHZ_range : evalHZ.range = HZ := by
  rw [evalHZ, FreeGroup.range_lift_eq_closure]
  congr 1
  ext x
  simp [or_comm]

private lemma evalHZ_mem_HZ (w : FreeGroup (Fin 2)) : evalHZ w ∈ HZ :=
  evalHZ_range ▸ ⟨w, rfl⟩

private def evalH : FreeGroup (Fin 2) →* HZ :=
  evalHZ.codRestrict HZ evalHZ_mem_HZ

private lemma evalH_surjective : Function.Surjective evalH := by
  intro ⟨h, hh⟩
  rw [← evalHZ_range] at hh
  rcases hh with ⟨w, rfl⟩
  exact ⟨w, rfl⟩

/-- Key bridge lemma: a word lies in the restricted direct sum `K0` iff it evaluates to `1` in
`HZ`. -/
private lemma evalG0_mem_K0_iff (w : FreeGroup (Fin 2)) :
    evalG0 w ∈ K0 ↔ evalH w = 1 := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep w
  change evalG0 (FreeGroup.mk l) ∈ K0 ↔ evalH (FreeGroup.mk l) = 1
  rcases list_word_props l with ⟨_, hb, hfar, hnear, hmid⟩
  set w := FreeGroup.mk l
  set L : ℕ := l.length
  refine ⟨fun hK => ?_, fun h1 => ?_⟩
  · -- Finite support in `Amb` implies identity on `ℤ`.
    have h1Z : evalHZ w = 1 := by
      ext z
      obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ k : ℕ, B < k → evalAmb w k = 1 := by
        let F := hK.toFinset
        refine ⟨F.sup id, fun k hk => ?_⟩
        by_contra hne
        have hmem : k ∈ F := hK.mem_toFinset.mpr hne
        exact lt_irrefl k (lt_of_le_of_lt (Finset.le_sup (f := id) hmem) hk)
      let k : ℕ := B + z.natAbs + 2 * L + 2
      have hk1 : evalAmb w k = 1 := hB k (by omega)
      have hmod := hnear k z (by
        have : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
        omega)
      rw [hk1] at hmod
      change modFin k z = modFin k (evalHZ w z) at hmod
      rw [modFin_eq_iff] at hmod
      obtain ⟨q, hq⟩ := hmod
      have hdiff := abs_le.mp (hb z)
      have hdk : (deg k : ℤ) > 2 * (L : ℤ) := by simp [deg]; omega
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      change evalHZ w z = z
      omega
    exact Subtype.ext h1Z
  · -- Identity in `HZ` implies triviality in coordinate `k` for all `k ≥ 3 * L + 4`.
    have h1Z : evalHZ w = 1 := congrArg Subtype.val h1
    have hd0 : (wordShift w).toAdd = 0 := by
      have hf := hfar ((L : ℤ) + 3) (by rw [abs_of_pos (by omega)]; omega)
      rw [h1Z, Perm.one_apply] at hf
      omega
    refine (Finset.range (3 * L + 4)).finite_toSet.subset fun k hk => ?_
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hge
    apply hk
    apply Subtype.ext
    apply Perm.ext
    intro y
    change (evalAmb w k : Perm (Fin (deg k))) y = y
    have hy_mod : ∀ z : ℤ, z % (deg k : ℤ) = (y.val : ℤ) → modFin k z = y := by
      intro z hz
      apply Fin.ext
      have := modFin_val k z
      omega
    have hdk_eq : (deg k : ℤ) = 2 * (k : ℤ) + 5 := by simp [deg]
    have hy2 : (y.val : ℤ) < (deg k : ℤ) := Int.ofNat_lt.mpr y.2
    by_cases hlow : y.val ≤ L + 3
    · let z : ℤ := y.val
      have hmy : modFin k z = y := hy_mod z (Int.emod_eq_of_lt (by omega) hy2)
      rw [← hmy, hnear k z (by rw [abs_of_nonneg (by omega)]; omega), h1Z, Perm.one_apply]
    · by_cases hhigh : (y.val : ℤ) + (L : ℤ) < (deg k : ℤ)
      · let z : ℤ := y.val
        have hmy : modFin k z = y := hy_mod z (Int.emod_eq_of_lt (by omega) hy2)
        rw [← hmy, hmid k z (by omega) hhigh, hd0, add_zero]
      · let z : ℤ := (y.val : ℤ) - (deg k : ℤ)
        have hmy : modFin k z = y := by
          refine hy_mod z ?_
          rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) hy2]
        have hzabs : |z| ≤ (L : ℤ) := by
          rw [abs_of_neg (by omega)]; omega
        rw [← hmy, hnear k z (by omega), h1Z, Perm.one_apply]

/-- The canonical surjective homomorphism `πH : G0 →* HZ` with kernel `K0`. -/
private noncomputable def toHZ : G0 →* HZ where
  toFun g := evalH (evalG0_surjective g).choose
  map_one' := by
    have hw := (evalG0_surjective 1).choose_spec
    refine (evalG0_mem_K0_iff _).mp ?_
    rw [hw]; exact K0.one_mem
  map_mul' x y := by
    set wx := (evalG0_surjective x).choose
    set wy := (evalG0_surjective y).choose
    set wxy := (evalG0_surjective (x * y)).choose
    have h1 : evalG0 (wxy * (wx * wy)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, (evalG0_surjective x).choose_spec,
        (evalG0_surjective y).choose_spec, (evalG0_surjective (x * y)).choose_spec]
      group
    have h2 : evalH (wxy * (wx * wy)⁻¹) = 1 :=
      (evalG0_mem_K0_iff _).mp (h1 ▸ K0.one_mem)
    rw [map_mul, map_inv] at h2
    simpa [map_mul] using eq_of_mul_inv_eq_one h2

private lemma toHZ_evalG0 (w : FreeGroup (Fin 2)) : toHZ (evalG0 w) = evalH w := by
  set w' := (evalG0_surjective (evalG0 w)).choose
  have h1 : evalG0 (w' * w⁻¹) = 1 := by
    rw [map_mul, map_inv, (evalG0_surjective (evalG0 w)).choose_spec, mul_inv_cancel]
  have h2 : evalH (w' * w⁻¹) = 1 := (evalG0_mem_K0_iff _).mp (h1 ▸ K0.one_mem)
  rw [map_mul, map_inv] at h2
  exact eq_of_mul_inv_eq_one h2

private lemma toHZ_surjective : Function.Surjective toHZ := fun h => by
  obtain ⟨w, rfl⟩ := evalH_surjective h
  exact ⟨evalG0 w, toHZ_evalG0 w⟩

private lemma toHZ_ker : toHZ.ker = K0 := by
  ext g
  obtain ⟨w, rfl⟩ := evalG0_surjective g
  rw [MonoidHom.mem_ker, toHZ_evalG0, evalG0_mem_K0_iff]

private lemma toHZ_t : toHZ ⟨tAmb, t_mem_G0⟩ = ⟨tZ, tZ_mem_HZ⟩ := by
  simpa [evalG0, evalAmb, evalH, evalHZ] using toHZ_evalG0 (FreeGroup.of 0)

/-! ### Part 6: Finite-by-cyclic groups are virtually abelian (hence virtually nilpotent) -/

private lemma addSubgroup_int_cyclic (D : AddSubgroup ℤ) :
    ∃ d₀ ∈ D, ∀ d ∈ D, ∃ n : ℤ, d = n * d₀ := by
  classical
  by_cases hex : ∃ m : ℕ, 0 < m ∧ (m : ℤ) ∈ D
  · let m₀ : ℕ := Nat.find hex
    obtain ⟨hm₀_pos, hm₀_mem⟩ := Nat.find_spec hex
    refine ⟨(m₀ : ℤ), hm₀_mem, fun d hd => ⟨d / (m₀ : ℤ), ?_⟩⟩
    have hrem_mem : d % (m₀ : ℤ) ∈ D := by
      have heq : d % (m₀ : ℤ) = d - (d / (m₀ : ℤ)) • (m₀ : ℤ) := by
        rw [zsmul_eq_mul, Int.cast_id]
        have hdiv := Int.mul_ediv_add_emod d (m₀ : ℤ)
        have hmc : (m₀ : ℤ) * (d / (m₀ : ℤ)) = (d / (m₀ : ℤ)) * (m₀ : ℤ) := mul_comm _ _
        omega
      rw [heq]
      exact D.sub_mem hd (D.zsmul_mem hm₀_mem _)
    have hnn : 0 ≤ d % (m₀ : ℤ) := Int.emod_nonneg d (by omega)
    have hlt : d % (m₀ : ℤ) < (m₀ : ℤ) := Int.emod_lt_of_pos d (by omega)
    have hr0 : d % (m₀ : ℤ) = 0 := by
      by_contra hne
      let r : ℕ := (d % (m₀ : ℤ)).toNat
      have hr_eq : (r : ℤ) = d % (m₀ : ℤ) := Int.toNat_of_nonneg hnn
      have hmin := Nat.find_min hex (show r < m₀ by omega)
      exact hmin ⟨by omega, hr_eq ▸ hrem_mem⟩
    linarith [Int.mul_ediv_add_emod d (m₀ : ℤ)]
  · refine ⟨0, D.zero_mem, fun d hd => ⟨0, ?_⟩⟩
    push Not at hex
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      exact absurd (this ▸ D.neg_mem hd) (hex (-d).toNat (by omega))
    · have : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by omega)
      exact absurd (this ▸ hd) (hex d.toNat (by omega))

private lemma virtuallyNilpotent_of_finite_by_cyclic {Q : Type*} [Group Q]
    (M : Subgroup Q) [M.Normal] (hMfin : Finite M) (z : Q)
    (hgen : ∀ q : Q, ∃ d : ℤ, ∃ m ∈ M, q = z ^ d * m) :
    VirtuallyNilpotent Q := by
  -- Conjugation action of `Q` on the finite normal subgroup `M`.
  let conjHom : Q →* MulAut M :=
    { toFun := fun q =>
        { toFun := fun m => ⟨q * m.1 * q⁻¹, Subgroup.Normal.conj_mem ‹_› m.1 m.2 q⟩
          invFun := fun m => ⟨q⁻¹ * m.1 * q, by
            simpa using Subgroup.Normal.conj_mem ‹_› m.1 m.2 q⁻¹⟩
          left_inv := fun m => by apply Subtype.ext; group
          right_inv := fun m => by apply Subtype.ext; group
          map_mul' := fun m₁ m₂ => by apply Subtype.ext; dsimp; group }
      map_one' := by ext m; simp
      map_mul' := fun q₁ q₂ => by ext m; dsimp; group }
  let C : Subgroup Q := conjHom.ker
  have : Finite (MulAut M) := Finite.of_injective (fun e : MulAut M => (e : M → M))
    (fun _ _ h => MulEquiv.ext (congrFun h))
  have : C.FiniteIndex := Subgroup.finiteIndex_ker conjHom
  have hC_comm : ∀ c ∈ C, ∀ m ∈ M, c * m = m * c := by
    intro c hc m hm
    have h1 : conjHom c ⟨m, hm⟩ = ⟨m, hm⟩ := by
      rw [show conjHom c = 1 from hc]; rfl
    have h2 : c * m * c⁻¹ = m := congrArg Subtype.val h1
    simpa [mul_assoc] using congrArg (· * c) h2
  have hzpow_mul : ∀ (d₁ d₂ : ℤ) (m₁ m₂ : Q), m₁ ∈ M → m₂ ∈ M →
      ∃ m₃ ∈ M, (z ^ d₁ * m₁) * (z ^ d₂ * m₂) = z ^ (d₁ + d₂) * m₃ := by
    intro d₁ d₂ m₁ m₂ hm₁ hm₂
    refine ⟨(z ^ d₂)⁻¹ * m₁ * z ^ d₂ * m₂,
      M.mul_mem (by simpa using Subgroup.Normal.conj_mem ‹_› m₁ hm₁ (z ^ d₂)⁻¹) hm₂, ?_⟩
    rw [zpow_add]
    group
  let D : AddSubgroup ℤ :=
    { carrier := {d : ℤ | ∃ m ∈ M, z ^ d * m ∈ C}
      zero_mem' := ⟨1, M.one_mem, by simp⟩
      add_mem' := by
        rintro d₁ d₂ ⟨m₁, hm₁, hc₁⟩ ⟨m₂, hm₂, hc₂⟩
        obtain ⟨m₃, hm₃, heq⟩ := hzpow_mul d₁ d₂ m₁ m₂ hm₁ hm₂
        exact ⟨m₃, hm₃, heq ▸ C.mul_mem hc₁ hc₂⟩
      neg_mem' := by
        rintro d ⟨m, hm, hc⟩
        refine ⟨z ^ d * m⁻¹ * (z ^ d)⁻¹, Subgroup.Normal.conj_mem ‹_› m⁻¹ (M.inv_mem hm) (z ^ d),
          ?_⟩
        have heq : z ^ (-d) * (z ^ d * m⁻¹ * (z ^ d)⁻¹) = (z ^ d * m)⁻¹ := by group
        exact heq ▸ C.inv_mem hc }
  obtain ⟨d₀, hd₀_mem, hd₀⟩ := addSubgroup_int_cyclic D
  rcases hd₀_mem with ⟨m₀, hm₀, hc₀⟩
  let c₀ : Q := z ^ d₀ * m₀
  have hc₀_zpow : ∀ n : ℤ, ∃ m ∈ M, c₀ ^ n = z ^ (n * d₀) * m := by
    intro n
    cases n with
    | ofNat r =>
      induction r with
      | zero => exact ⟨1, M.one_mem, by simp⟩
      | succ r ih =>
        rcases ih with ⟨mr, hmr, hr⟩
        simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_succ] at hr ⊢
        rw [hr]
        obtain ⟨m₃, hm₃, h3⟩ := hzpow_mul ((r : ℤ) * d₀) d₀ mr m₀ hmr hm₀
        exact ⟨m₃, hm₃, by convert h3 using 2; push_cast; ring⟩
    | negSucc r =>
      induction r with
      | zero =>
        refine ⟨z ^ d₀ * m₀⁻¹ * (z ^ d₀)⁻¹,
          Subgroup.Normal.conj_mem ‹_› m₀⁻¹ (M.inv_mem hm₀) (z ^ d₀), ?_⟩
        simp only [Int.negSucc_eq, Nat.cast_zero, zero_add, neg_mul, one_mul, c₀]
        group
      | succ r ih =>
        rcases ih with ⟨mr, hmr, hr⟩
        have hstep : c₀ ^ Int.negSucc (r + 1) = c₀ ^ Int.negSucc r * c₀⁻¹ := by
          have : Int.negSucc (r + 1) = Int.negSucc r + (-1) := by omega
          rw [this, zpow_add, zpow_neg_one]
        rw [hstep, hr]
        have hcinv : c₀⁻¹ = z ^ (-d₀) * (z ^ d₀ * m₀⁻¹ * (z ^ d₀)⁻¹) := by simp [c₀]; group
        rw [hcinv]
        obtain ⟨m₃, hm₃, h3⟩ := hzpow_mul (Int.negSucc r * d₀) (-d₀) mr
          (z ^ d₀ * m₀⁻¹ * (z ^ d₀)⁻¹) hmr
          (Subgroup.Normal.conj_mem ‹_› m₀⁻¹ (M.inv_mem hm₀) (z ^ d₀))
        refine ⟨m₃, hm₃, ?_⟩
        rw [h3]
        congr 2
        rw [Int.negSucc_eq, Int.negSucc_eq]
        push_cast
        ring
  have hC_decomp : ∀ c ∈ C, ∃ n : ℤ, ∃ m ∈ M, c = c₀ ^ n * m := by
    intro c hc
    obtain ⟨d, m, hm, rfl⟩ := hgen c
    obtain ⟨n, rfl⟩ := hd₀ d ⟨m, hm, hc⟩
    obtain ⟨mn, hmn, hcn⟩ := hc₀_zpow n
    refine ⟨n, mn⁻¹ * m, M.mul_mem (M.inv_mem hmn) hm, ?_⟩
    rw [hcn]
    group
  have : IsMulCommutative C := ⟨⟨by
    rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
    apply Subtype.ext
    dsimp
    obtain ⟨n₁, m₁, hm₁, rfl⟩ := hC_decomp c₁ hc₁
    obtain ⟨n₂, m₂, hm₂, rfl⟩ := hC_decomp c₂ hc₂
    have hm₁C : m₁ ∈ C := by
      have : m₁ = (c₀ ^ n₁)⁻¹ * (c₀ ^ n₁ * m₁) := by group
      exact this ▸ C.mul_mem (C.inv_mem (C.zpow_mem hc₀ n₁)) hc₁
    have hc₀n₁ : c₀ ^ n₁ * m₂ = m₂ * c₀ ^ n₁ := hC_comm _ (C.zpow_mem hc₀ n₁) m₂ hm₂
    have hc₀n₂ : c₀ ^ n₂ * m₁ = m₁ * c₀ ^ n₂ := hC_comm _ (C.zpow_mem hc₀ n₂) m₁ hm₁
    have hm₁₂ : m₁ * m₂ = m₂ * m₁ := hC_comm m₁ hm₁C m₂ hm₂
    calc c₀ ^ n₁ * m₁ * (c₀ ^ n₂ * m₂)
        = c₀ ^ n₁ * (m₁ * c₀ ^ n₂) * m₂ := by group
      _ = c₀ ^ n₁ * (c₀ ^ n₂ * m₁) * m₂ := by rw [← hc₀n₂]
      _ = (c₀ ^ n₁ * c₀ ^ n₂) * (m₁ * m₂) := by group
      _ = (c₀ ^ n₂ * c₀ ^ n₁) * (m₂ * m₁) := by rw [← zpow_add, add_comm, zpow_add, hm₁₂]
      _ = c₀ ^ n₂ * (c₀ ^ n₁ * m₂) * m₁ := by group
      _ = c₀ ^ n₂ * (m₂ * c₀ ^ n₁) * m₁ := by rw [hc₀n₁]
      _ = c₀ ^ n₂ * m₂ * (c₀ ^ n₁ * m₁) := by group⟩⟩
  refine ⟨C, inferInstance, ⟨⟨1, eq_top_iff.mpr fun x _ => ?_⟩⟩⟩
  rw [Subgroup.upperCentralSeries_one, Subgroup.mem_center_iff]
  exact fun y => mul_comm' y x

/-! ### Part 7: Classification of normal subgroups of `G0` — no RF JNVN quotient -/

private lemma no_rf_jnvn_quotient_G0 (N : Subgroup G0) [N.Normal]
    (hJNVN : JustNonVirtuallyNilpotent (G0 ⧸ N)) :
    ¬ Group.ResiduallyFinite (G0 ⧸ N) := by
  let Nbar : Subgroup HZ := N.map toHZ
  have : Nbar.Normal := normal_map_of_surjective toHZ_surjective N
  let I : Set ℕ := {k : ℕ | (inclG0 k).range ≤ N}
  have hNI : ∀ g : G0, g ∈ N ⊓ K0 ↔ g ∈ K0 ∧ ∀ k : ℕ, g.1 k ≠ 1 → k ∈ I := by
    intro g
    exact (mem_normal_le_K0_iff (M := N ⊓ K0) inf_le_right g).trans
      (and_congr_right fun _ => forall_congr' fun k => imp_congr_right fun _ =>
        ⟨fun h => le_trans h inf_le_left,
          fun h => le_inf h (by rintro _ ⟨a, rfl⟩; exact inclG0_mem_K0 k a)⟩)
  -- Helper for building the proper quotient `(G0 ⧸ N) ⧸ M ≃* G0 ⧸ (N ⊔ (inclG0 k₀).range)`.
  have hquot_vn : ∀ (k₀ : ℕ) [hN' : (N ⊔ (inclG0 k₀).range).Normal], k₀ ∉ I →
      VirtuallyNilpotent (G0 ⧸ (N ⊔ (inclG0 k₀).range)) := by
    intro k₀ hN' hk₀
    let N' : Subgroup G0 := N ⊔ (inclG0 k₀).range
    let M : Subgroup (G0 ⧸ N) := N'.map (QuotientGroup.mk' N)
    have : M.Normal := normal_map_of_surjective (QuotientGroup.mk'_surjective N) N'
    have hMne : M ≠ ⊥ := by
      intro hbot
      apply hk₀
      intro x hx
      have hx' : x ∈ N' := (le_sup_right : (inclG0 k₀).range ≤ N') hx
      have hmem : QuotientGroup.mk' N x ∈ M := ⟨x, hx', rfl⟩
      rw [hbot, mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
      exact hmem
    have hvn := hJNVN.2 M inferInstance hMne
    let q : (G0 ⧸ N) ⧸ M →* G0 ⧸ N' :=
      QuotientGroup.lift M
        (QuotientGroup.lift N (QuotientGroup.mk' N')
          (fun _ hx => (QuotientGroup.eq_one_iff _).mpr ((le_sup_left : N ≤ N') hx)))
        (by
          rintro _ ⟨x, hx, rfl⟩
          exact (QuotientGroup.eq_one_iff _).mpr hx)
    have hq : Function.Surjective q := fun y => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N' y
      exact ⟨QuotientGroup.mk' M (QuotientGroup.mk' N g), rfl⟩
    exact virtuallyNilpotent_of_surjective q hq hvn
  rcases normal_HZ_dichotomy Nbar with hNbar_bot | hA_le
  · -- Subcase A: `N.map toHZ = ⊥`, hence `N ≤ toHZ.ker = K0`.
    have hNK : N ≤ K0 := by
      rw [← toHZ_ker]
      intro g hg
      have hm : toHZ g ∈ Nbar := ⟨g, hg, rfl⟩
      rwa [hNbar_bot, mem_bot] at hm
    by_cases hall : ∀ k : ℕ, k ∈ I
    · -- Then `N = K0`, so `G0 ⧸ N ≃* HZ`, which is not residually finite.
      have hNeq : N = K0 := le_antisymm hNK fun g hg => by
        have : g ∈ N ⊓ K0 := (hNI g).mpr ⟨hg, fun k _ => hall k⟩
        exact this.1
      intro hRF
      have : toHZ.ker.Normal := inferInstance
      let e : G0 ⧸ N ≃* HZ :=
        (QuotientGroup.quotientMulEquivOfEq (hNeq.trans toHZ_ker.symm)).trans
          (QuotientGroup.quotientKerEquivOfSurjective toHZ toHZ_surjective)
      exact not_residuallyFinite_HZ (residuallyFinite_of_mulEquiv e hRF)
    · -- Some `k₀ ∉ I`; `N ⊔ (inclG0 k₀).range ≤ K0`, so `G0 ⧸ N'` still surjects onto `HZ`.
      push Not at hall
      rcases hall with ⟨k₀, hk₀⟩
      have : (inclG0 k₀).range.Normal := inclG0_range_normal k₀
      have hvn := hquot_vn k₀ hk₀
      have hN'K : N ⊔ (inclG0 k₀).range ≤ toHZ.ker := by
        rw [toHZ_ker]
        exact sup_le hNK (by rintro _ ⟨a, rfl⟩; exact inclG0_mem_K0 k₀ a)
      let p : G0 ⧸ (N ⊔ (inclG0 k₀).range) →* HZ :=
        QuotientGroup.lift _ toHZ (fun _ hx => hN'K hx)
      have hp : Function.Surjective p := fun h => by
        obtain ⟨g, rfl⟩ := toHZ_surjective h
        exact ⟨QuotientGroup.mk' _ g, rfl⟩
      exact (not_virtuallyNilpotent_HZ (virtuallyNilpotent_of_surjective p hp hvn)).elim
  · -- Subcase B: `A_in_HZ ≤ N.map toHZ`. Let `J = Iᶜ`.
    let J : Set ℕ := Iᶜ
    by_cases hJfin : J.Finite
    · -- `G0 ⧸ N` is finite-by-cyclic, hence virtually nilpotent — contradiction.
      exfalso
      apply hJNVN.1
      let mkN := QuotientGroup.mk' N
      let M : Subgroup (G0 ⧸ N) := K0.map mkN
      have : M.Normal := normal_map_of_surjective (QuotientGroup.mk'_surjective N) K0
      let F : Finset ℕ := hJfin.toFinset
      have hMfin : Finite M := by
        let Dom := ∀ k : F, Alt k.1
        let surjFn : Dom → M := fun f =>
          ⟨mkN (finProdG0 F (fun k => if hk : k ∈ F then f ⟨k, hk⟩ else 1)),
            finProdG0 F _,
            finProdG0_mem F _ (fun k _ => inclG0_mem_K0 k _), rfl⟩
        refine Finite.of_surjective surjFn ?_
        rintro ⟨_, g, hgK, rfl⟩
        refine ⟨fun k => g.1 k.1, Subtype.ext ?_⟩
        change ((finProdG0 F (fun k => if hk : k ∈ F then g.1 k else 1) : G0) : G0 ⧸ N) =
          (g : G0 ⧸ N)
        rw [QuotientGroup.eq]
        have hdiffK : (finProdG0 F (fun k => if hk : k ∈ F then g.1 k else 1))⁻¹ * g ∈ K0 :=
          K0.mul_mem (K0.inv_mem (finProdG0_mem F _ (fun k _ => inclG0_mem_K0 k _))) hgK
        have hmem : (finProdG0 F (fun k => if hk : k ∈ F then g.1 k else 1))⁻¹ * g ∈ N ⊓ K0 := by
          rw [hNI]
          refine ⟨hdiffK, fun k hne => ?_⟩
          by_contra hkI
          have hkF : k ∈ F := hJfin.mem_toFinset.mpr hkI
          apply hne
          change ((finProdG0 F _).1 k)⁻¹ * g.1 k = 1
          rw [finProdG0_coord, if_pos hkF, dif_pos hkF, inv_mul_cancel]
        exact hmem.1
      refine virtuallyNilpotent_of_finite_by_cyclic M hMfin (mkN ⟨tAmb, t_mem_G0⟩) ?_
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
      obtain ⟨a, ha, d, hgd⟩ := HZ_decomp (toHZ g).1 (toHZ g).2
      have ha' : (tZ ^ d)⁻¹ * a * tZ ^ d ∈ AZ := by
        simpa using conj_tZ_zpow_mem_AZ (-d) ha
      have haH : (⟨(tZ ^ d)⁻¹ * a * tZ ^ d, AZ_le_HZ ha'⟩ : HZ) ∈ Nbar := hA_le ha'
      rcases haH with ⟨n, hnN, hnto⟩
      let t0 : G0 := ⟨tAmb, t_mem_G0⟩
      have hker : (t0 ^ d * n)⁻¹ * g ∈ toHZ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, toHZ_t, hnto]
        apply Subtype.ext
        change ((tZ ^ d * ((tZ ^ d)⁻¹ * a * tZ ^ d))⁻¹ * (toHZ g).1 : Perm ℤ) = 1
        rw [hgd]
        group
      rw [toHZ_ker] at hker
      let kElem : G0 := n * ((t0 ^ d * n)⁻¹ * g) * n⁻¹
      have hkK : kElem ∈ K0 := Subgroup.Normal.conj_mem inferInstance _ hker n
      refine ⟨d, mkN kElem, ⟨kElem, hkK, rfl⟩, ?_⟩
      change mkN g = mkN t0 ^ d * mkN kElem
      rw [← map_zpow, ← map_mul]
      change (g : G0 ⧸ N) = ((t0 ^ d * kElem : G0) : G0 ⧸ N)
      rw [QuotientGroup.eq]
      have hid : g⁻¹ * (t0 ^ d * kElem) = n⁻¹ := by simp [kElem]; group
      rw [hid]
      exact N.inv_mem hnN
    · -- `J = Iᶜ` is infinite: pick `k₀ ∈ J`; `G0 ⧸ (N ⊔ (inclG0 k₀).range)` still contains
      -- `Alt k` for infinitely many `k ∈ J \ {k₀}`, hence is not virtually nilpotent.
      have hJinf : J.Infinite := hJfin
      obtain ⟨k₀, hk₀⟩ := hJinf.nonempty
      have : (inclG0 k₀).range.Normal := inclG0_range_normal k₀
      have hvn := hquot_vn k₀ hk₀
      have hRnorm : (inclG0 k₀).range.Normal := inclG0_range_normal k₀
      let N' : Subgroup G0 := N ⊔ (inclG0 k₀).range
      have hsup_decomp : ∀ g ∈ N', ∃ u ∈ N, ∃ b : Alt k₀, u * inclG0 k₀ b = g := by
        let P : Subgroup G0 :=
          { carrier := {g : G0 | ∃ u ∈ N, ∃ b : Alt k₀, u * inclG0 k₀ b = g}
            one_mem' := ⟨1, N.one_mem, 1, by simp⟩
            mul_mem' := by
              rintro _ _ ⟨u₁, hu₁, b₁, rfl⟩ ⟨u₂, hu₂, b₂, rfl⟩
              refine ⟨u₁ * (inclG0 k₀ b₁ * u₂ * (inclG0 k₀ b₁)⁻¹),
                N.mul_mem hu₁ (Subgroup.Normal.conj_mem ‹_› u₂ hu₂ _), b₁ * b₂, ?_⟩
              rw [map_mul]; group
            inv_mem' := by
              rintro _ ⟨u, hu, b, rfl⟩
              refine ⟨(inclG0 k₀ b)⁻¹ * u⁻¹ * inclG0 k₀ b,
                by simpa using Subgroup.Normal.conj_mem ‹_› u⁻¹ (N.inv_mem hu) (inclG0 k₀ b)⁻¹,
                b⁻¹, ?_⟩
              rw [map_inv]; group }
        have hle : N' ≤ P := sup_le
          (fun u hu => ⟨u, hu, 1, by simp⟩)
          (by rintro _ ⟨b, rfl⟩; exact ⟨1, N.one_mem, b, by simp⟩)
        exact fun g hg => hle hg
      have hnot : ¬ VirtuallyNilpotent (G0 ⧸ N') := by
        refine not_virtuallyNilpotent_of_injective_alt fun d _ => ?_
        have hinf' : (J \ Finset.range (max d k₀ + 1)).Infinite :=
          hJinf.sdiff (Finset.finite_toSet _)
        obtain ⟨k, hkJ, hk_not⟩ := hinf'.nonempty
        simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hk_not
        have hkk₀ : k ≠ k₀ := by omega
        refine ⟨k, by omega, (QuotientGroup.mk' N').comp (inclG0 k), ?_⟩
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro a ha
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at ha
        obtain ⟨u, huN, b, hub⟩ := hsup_decomp _ ha
        have hu_eq : u = inclG0 k a * (inclG0 k₀ b)⁻¹ := eq_mul_inv_of_mul_eq hub
        have huK : u ∈ K0 := hu_eq ▸
          K0.mul_mem (inclG0_mem_K0 k a) (K0.inv_mem (inclG0_mem_K0 k₀ b))
        have huNK : u ∈ N ⊓ K0 := ⟨huN, huK⟩
        by_contra hane
        have huk : u.1 k ≠ 1 := by
          rw [hu_eq]
          change inclAmb k a k * (inclAmb k₀ b k)⁻¹ ≠ 1
          rw [inclAmb_apply_self, inclAmb_apply_ne hkk₀, inv_one, mul_one]
          exact hane
        exact hkJ ((hNI u).mp huNK |>.2 k huk)
      exact (hnot hvn).elim

end Construction

/-- Disproof of MathOverflow 513767: not every finitely generated, residually finite,
non-virtually-nilpotent group admits a residually finite just non-virtually-nilpotent quotient. -/
theorem mathoverflow_513767 :
    ¬ (∀ (G : Type u) [Group G], Group.FG G → Group.ResiduallyFinite G →
      ¬ VirtuallyNilpotent G → ∃ (N : Subgroup G) (_ : N.Normal),
        Group.ResiduallyFinite (G ⧸ N) ∧ JustNonVirtuallyNilpotent (G ⧸ N)) := by
  intro H
  let GU : Type u := ULift.{u} G0
  let e : GU ≃* G0 := MulEquiv.ulift
  have hFG : Group.FG GU := by
    have : Group.FG G0 := fg_G0
    exact Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hRF : Group.ResiduallyFinite GU := residuallyFinite_of_mulEquiv e.symm residuallyFinite_G0
  have hnotVN : ¬ VirtuallyNilpotent GU :=
    fun h => not_virtuallyNilpotent_G0 ((virtuallyNilpotent_congr e).mp h)
  obtain ⟨N, hN, hQRF, hQJNVN⟩ := H GU hFG hRF hnotVN
  let N0 : Subgroup G0 := N.map e.toMonoidHom
  have : N0.Normal := normal_map_of_surjective e.surjective N
  let qEquiv : GU ⧸ N ≃* G0 ⧸ N0 :=
    MulEquiv.ofBijective
      (QuotientGroup.lift N ((QuotientGroup.mk' N0).comp e.toMonoidHom)
        (fun x hx => (QuotientGroup.eq_one_iff _).mpr ⟨x, hx, rfl⟩))
      ⟨by
        intro x y hxy
        obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N y
        change ((e a : G0) : G0 ⧸ N0) = ((e b : G0) : G0 ⧸ N0) at hxy
        change (a : GU ⧸ N) = (b : GU ⧸ N)
        rw [QuotientGroup.eq] at hxy ⊢
        rcases hxy with ⟨c, hc, hce⟩
        have : c = a⁻¹ * b := e.injective (by rw [map_mul, map_inv]; exact hce)
        exact this ▸ hc,
       by
        intro y
        obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N0 y
        exact ⟨QuotientGroup.mk' N (e.symm g), by simp⟩⟩
  exact no_rf_jnvn_quotient_G0 N0
    (justNonVirtuallyNilpotent_of_mulEquiv qEquiv hQJNVN)
    (residuallyFinite_of_mulEquiv qEquiv hQRF)

set_option linter.hashCommand false in
/--
info: 'Mathoverflow513767.mathoverflow_513767' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mathoverflow_513767

end Mathoverflow513767

end

