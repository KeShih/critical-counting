import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P1

/-!
# CA-1 v2, P10. Physical exclusions and numerical schedules

The key of D9 forgets the internal grades, the directional slot and the
absolute clock. On a live path the vertex recovers the clock, and the
length of the mark list separates its displacements from the core data.
This recovers all three tests of `ForbidsKey` (packets.md:108–121).

The schedule bounds come directly from D7's numerical filter
(readout.md:11,29–34). The P5 inputs `h_paid` and `h_graded` are kept
at the assembly boundary only.
-/

namespace CritFPTAS.CA1V2J
open Finset AH CA2 ReadoutAsm SC.Phi

variable {d m : ℕ}

namespace P10

private theorem signed_injective : Function.Injective D7.signed := by
  have e : D7.signed = ⇑Equiv.intEquivNat := by
    funext z
    cases z <;> rfl
  rw [e]
  exact Equiv.intEquivNat.injective

/-- Decode just the fields inspected by D9.forbidden (CA1V2JB.lean:2023–2031). -/
private theorem geometry {g : ℕ} {a b : D7.Numerical d}
    (ht : a.key.st + a.key.off = b.key.st + b.key.off)
    (he : D7.spelling g a = D7.spelling g b) :
    a.key.padPos = b.key.padPos ∧ a.key.markSet = b.key.markSet ∧ a.key.site = b.key.site := by
  simp only [D7.spelling, List.cons_append, List.nil_append, List.cons.injEq] at he
  obtain ⟨_, hlen, _, _, _, hstart, hsite, hn, htail⟩ := he
  have hm := List.map_injective_iff.mpr signed_injective
    (List.append_inj_left htail (by rw [List.length_map, List.length_map, hn]))
  rw [← CA1B.recover () (a.key.st + a.key.off) a.key,
      ← CA1B.recover () (b.key.st + b.key.off) b.key]
  simp only [NameKey.padPos, NameKey.markSet, CA1B.absolute, hlen,
    signed_injective hstart, signed_injective hsite, hm]
  simp only [ht, and_self]

/-- All reasons for exclusion agree, for any list of records (SCPhi2Read.lean:55). -/
theorem ban_congr (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (hw : x.P.live w) (c : List (Part d x.t)) (i j : Name L p x)
    (he : key L p x w i = key L p x w j) : ban L p x w c i ↔ ban L p x w c j := by
  rw [D9.key_eq, D9.key_eq] at he
  obtain ⟨hv, hr⟩ := Prod.mk.inj he
  have hrun := (SC.KID.bare_path_simple x.P w).1 hw
  have hinj := (SCB25.bare_path_props x.P w hrun).2.2.1
  have ht := hinj _ _ (Nat.le_of_lt_succ (Fin.isLt _)) (Nat.le_of_lt_succ (Fin.isLt _)) hv
  rw [D9.proc_eq, D9.proc_eq] at ht
  obtain ⟨hp, hm, hs⟩ := geometry (g := L.block.g) (a := i.val) (b := j.val) ht hr
  simp only [ban, D9.forbidden, ForbidsKey, hp, hm, hs]

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

/-- A continuation may fail after the processing vertex (readout.md:72). -/
theorem key_of_prefix (ho : OK (L₀).K ε p x) (w w' : Word d x.t)
    (hw : (x.P.bareRun w).isSome) (i : Name L₀ p x)
    (he : ∀ k < (procTime (iv L₀ p x i)).val, slotChron w' k = slotChron w k) :
    key L₀ p x w' i = (SCB25.bareVtx x.P w (procTime (iv L₀ p x i)), relative L₀ p x i) := by
  let j := procTime (iv L₀ p x i)
  have hj : j.val ≤ x.t := Nat.le_of_lt_succ j.isLt
  have ht := (pref_proof hd Q ε h p x ho w' w j hj he).trans
    (arrival_proof hd Q ε h p x ho w hw j hj)
  have hv : SCB25.bareVtx x.P w' j = (trace x w' j).getD x.P.root := by
    simp only [SCB25.bareVtx, trace, dif_pos hj]
    cases x.P.bareRun (SCB25.wordPref w' j hj) <;> rfl
  rw [D9.key_eq, hv, ht]
  rfl

end P10

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "M₀" => Engine.model (kit Q L₀ p x)

/-- The image counts a key once across all its names and exclusion reasons
(CA1V2JSelected.lean:97–102). Only recorded occurrences retain multiplicity. -/
theorem P10.keys : OK (L₀).K ε p x → Keys (make hd Q ε h p x) (aux hd Q ε h p x) := by
  intro hx w hw
  have hrun := (SC.KID.bare_path_simple x.P w).1 hw
  refine ⟨fun i => P10.key_of_prefix hd Q ε h p x hx w w hrun i (fun _ _ => rfl), ?_⟩
  intro c hc
  exact ⟨fun _ hI => D9.recorded_part L₀ p x w hc hI, P10.ban_congr L₀ p x w hw c,
    D9.corrections_eq L₀ p x w c⟩

/-- Every name has a pad. S processes its last site and D processes
its issuing pivot strictly before the terminal arrival (readout.md:11). -/
theorem names_proof : OK (L₀).K ε p x → RD4L.FieldNames M₀ := by
  intro _ n
  change Name L₀ p x at n
  refine ⟨?_, fun hnone => nomatch hnone⟩
  intro a ha
  change some (iv L₀ p x n) = some a at ha
  cases Option.some.inj ha
  refine ⟨rfl, ?_⟩
  obtain ⟨_, hl, ho, hc⟩ := D9.iv_data L₀ p x n
  have ht := (D7.name_legal L₀ p x n).2.2.2.2
  change ((iv L₀ p x n).cls = false → (iv L₀ p x n).off + 1 = (iv L₀ p x n).len) ∧
    ((iv L₀ p x n).cls = true ↔ ∃ s, kind L₀ p x n = NKind.D s) ∧
    ((iv L₀ p x n).cls = true → (procTime (iv L₀ p x n)).val < x.t)
  rw [D9.proc_eq, hc, hl, ho, kind]
  cases hk : n.val.key.kind <;> simp [hk, RD4L.toNKind] at ht ⊢
  · exact ht
  · exact ht
  · exact ht.1.trans_lt ht.2.1

/-- The stretch fits before a directional pivot, and all remaining
length is paid by continuations and degree (readout.md:29–34). -/
theorem length_proof : OK (L₀).K ε p x → FieldLength M₀ (L₀).K.Clen := by
  intro _ n a ha
  change some (iv L₀ p x n) = some a at ha
  cases Option.some.inj ha
  obtain ⟨_, hl, ho, _⟩ := D9.iv_data L₀ p x n
  obtain ⟨_, hk, hg, hb, ht⟩ := D7.name_legal L₀ p x n
  rw [hl, ho]
  refine ⟨hk, hg, hb, ?_⟩
  intro s hs
  have he : n.val.key.kind = NK.D s := RD4L.toNKind_eq_D hs
  rw [he] at ht
  exact ht.2.2

section
-- The assembly interface retains both named inputs from P5 even though the
-- three proofs above already suffice for every schedule selected by D7.
set_option linter.unusedVariables false
local notation "D₀" => make hd Q ε h p x

/-- The recorded-list field of Each (CA1V2JSelected.lean:192). -/
theorem keys_proof (hx : OK (L₀).K ε p x) (h_paid : Paid D₀) (h_graded : Graded D₀) :
    Keys D₀ (aux hd Q ε h p x) := by
  exact P10.keys hd Q ε h p x hx

/-- The numerical schedule of the selected model (CA1V2JSelected.lean:156). -/
theorem out.names_proof (hx : OK (L₀).K ε p x) (h_paid : Paid D₀) (h_graded : Graded D₀) :
    RD4L.FieldNames M₀ := by
  exact CA1V2J.names_proof hd Q ε h p x hx

/-- The length bound at the selected block constant (CA1V2JSelected.lean:160). -/
theorem out.length_proof (hx : OK (L₀).K ε p x) (h_paid : Paid D₀) (h_graded : Graded D₀) :
    FieldLength M₀ (L₀).K.Clen := by
  exact CA1V2J.length_proof hd Q ε h p x hx

end
end CritFPTAS.CA1V2J
