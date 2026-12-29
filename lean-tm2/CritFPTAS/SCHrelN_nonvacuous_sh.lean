import CritFPTAS.SCHrelN_nonvacuous
import CritFPTAS.SCHrelN_hrel_sh_core

/-!
# schrel node `hrel_nonvacuous_sh` (an explicit record with a genuine stretch hit)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.hrel_nonvacuous_sh`
(frozen v2, sha256 `7d1c1830…aaab`).  Proved here as `CritFPTAS.SC.Hrel.N.hrel_nonvacuous_sh` with
the verbatim type; `may_assume`: none.  It uses the proved node `N.hrel_str_core` and the helpers
`N.nvv`, `N.nvp`, `N.nvp_cases`, `N.nvv_val` of `SCHrelN_nonvacuous`.

LOCAL_WORKFLOW §2 (non-vacuity of the shifted branch; statement review v1 P4).  The record `nvsX` on
`Fin 11` is the reviewer's probe record `rX` (`scratch/schrelrev/RevProbe.lean`, rc 0): the backbone
`0 − 1 − ⋯ − 9` (positions `0..9`, obstacles `{0, 9}`) and one off-path vertex `10` adjacent to `3`,
`5` and `6`; two free O words with one-point spans `[3,3]` and `[6,6]`, each issuing one row with the
single main leg `[v_3, 10]`, resp. `[v_6, 10]`; the second word has the preceding stretch of bases
`[4, 6]` (`i₁ 1 = 4`).  All of `FFacts 1 2 3` hold.  The first leg is a genuine stretch hit of the
other interval at the base `5` (`IsStrHit`, side route `[v_5, 10]`); by `N.hrel_str_core` it passes
(G3) test 2, so the one-label relaxed shifted pair mass is `1/3 > 0`, while H-ext holds at `d = 3`,
`C_ext = 1` and H-piv at `C_piv = 1`.

Names are prefixed `nvs` to avoid clashes with the other node modules (all in namespace `N`).
-/

namespace CritFPTAS.SC.Hrel.N

open Finset
open CritFPTAS.SC.Phi (OKind)
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

/-- The adjacency of the witness graph (probe `rAdj`). -/
def nvsAdj (a b : Fin 11) : Prop :=
  (a.val + 1 = b.val ∧ b.val ≤ 9) ∨ (b.val + 1 = a.val ∧ a.val ≤ 9) ∨
    (a.val = 10 ∧ (b.val = 3 ∨ b.val = 6 ∨ b.val = 5)) ∨
    (b.val = 10 ∧ (a.val = 3 ∨ a.val = 6 ∨ a.val = 5))

instance : DecidableRel nvsAdj := fun a b => by unfold nvsAdj; infer_instance

/-- The witness graph: the path `0 − ⋯ − 9` and the vertex `10` adjacent to `3`, `5` and `6`. -/
def nvsG : SimpleGraph (Fin 11) where
  Adj := nvsAdj
  symm := ⟨fun a b h => by unfold nvsAdj at *; omega⟩
  loopless := ⟨fun a h => by unfold nvsAdj at h; omega⟩

instance : DecidableRel nvsG.Adj := fun a b => (inferInstance : Decidable (nvsAdj a b))

/-- The first issuer of the preceding stretch: `4` for the second word (stretch of bases `[4, 6]`),
`pos + 1` (no stretch) for the first. -/
def nvsi₁ (W : Fin 2) : ℕ := if W = 1 then 4 else nvp W + 1

theorem nvsi₁_run : ∀ Ω W : Fin 2, nvsi₁ Ω ≤ nvp Ω → W ≠ Ω → nvp W < nvsi₁ Ω ∨ nvp Ω < nvp W := by
  decide

/-- The witness filter record (probe `rX`). -/
def nvsX : FGeom (Fin 11) where
  G := nvsG
  N := 9
  v := nvv
  Own := Fin 2
  kind := fun _ => OKind.O
  α := nvp
  ω := nvp
  μ := nvp
  Obs := {0, 9}
  Row := Fin 2
  owner := id
  pos := nvp
  isD := fun _ => False
  stop := fun _ => 0
  legs := fun r => {[nvv (nvp r), 10]}
  main := fun r => {[nvv (nvp r), 10]}
  succSlot := fun _ => ∅
  isFore := fun _ => False
  strMem := fun _ => ∅
  i₁ := nvsi₁

instance : DecidableRel nvsX.G.Adj := fun a b => (inferInstance : Decidable (nvsAdj a b))

theorem nvsX_ffacts : nvsX.FFacts 1 2 3 := by
  refine
    { path_adj := ?_, path_inj := ?_, obs_le := ?_, obs_end := ?_, span_le := ?_,
      leg_head := ?_, main_sub := ?_, succ_sub := ?_, succ_D := ?_, i1a := ?_, i1b := ?_,
      i1c := ?_, i2 := ?_, i3 := ?_, d1 := ?_, d1_wall := ?_, d2 := ?_, d2_obs := ?_, d3 := ?_,
      d3_free := ?_, d3_D := ?_, d3_str := ?_, d4_issue := ?_, d4_star := ?_, d4_str := ?_,
      d4_obs := ?_, d5_mark := ?_, d5_issue := ?_, d5_run := ?_, c_Dc := ?_, c_G0 := ?_,
      c_β := ?_ }
  · intro k hk
    show nvsAdj (nvv k) (nvv (k + 1))
    unfold nvsAdj
    simp only [nvv_val]
    change k < 9 at hk
    omega
  · intro k k' hk hk' h
    change k ≤ 9 at hk
    change k' ≤ 9 at hk'
    have := congrArg Fin.val h
    change min k 10 = min k' 10 at this
    omega
  · intro k hk
    change k ∈ ({0, 9} : Set ℕ) at hk
    change k ≤ 9
    rcases hk with rfl | rfl <;> norm_num
  · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · intro W
    change nvp W ≤ 9
    rcases nvp_cases W with h | h <;> omega
  · intro r A hA
    change A ∈ ({[nvv (nvp r), 10]} : Set (List (Fin 11))) at hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    rfl
  · intro r; exact le_rfl
  · intro r A hA; exact absurd hA (Set.notMem_empty A)
  · intro r A hA; exact absurd hA (Set.notMem_empty A)
  · intro r A hA _
    change A ∈ ({[nvv (nvp r), 10]} : Set (List (Fin 11))) at hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
    intro h
    have := congrArg Fin.val h
    change (10 : ℕ) = min (nvp r - 1) 10 at this
    rcases nvp_cases r with h' | h' <;> rw [h'] at this <;> norm_num at this
  · intro r A hA
    change A ∈ ({[nvv (nvp r), 10]} : Set (List (Fin 11))) at hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, ne_eq, Option.some.injEq]
    intro h
    have := congrArg Fin.val h
    change (10 : ℕ) = min (nvp r) 10 at this
    rcases nvp_cases r with h' | h' <;> rw [h'] at this <;> norm_num at this
  · intro r A hA
    change A ∈ ({[nvv (nvp r), 10]} : Set (List (Fin 11))) at hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    refine ⟨?_, List.cons_ne_nil _ _, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨?_, List.nodup_singleton _⟩
      rw [List.mem_singleton]
      intro h
      have := congrArg Fin.val h
      change min (nvp r) 10 = 10 at this
      rcases nvp_cases r with h' | h' <;> rw [h'] at this <;> norm_num at this
    · rw [List.isChain_cons_cons]
      refine ⟨?_, List.isChain_singleton _⟩
      show nvsAdj (nvv (nvp r)) 10
      unfold nvsAdj
      simp only [nvv_val]
      rcases nvp_cases r with h' | h' <;> rw [h'] <;> decide
  · intro r A hA; exact absurd hA (Set.notMem_empty A)
  · intro r A hA _
    change A ∈ ({[nvv (nvp r), 10]} : Set (List (Fin 11))) at hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, ne_eq, Option.some.injEq]
    intro h
    have := congrArg Fin.val h
    change (10 : ℕ) = min (nvp r + 1) 10 at this
    rcases nvp_cases r with h' | h' <;> rw [h'] at this <;> norm_num at this
  · intro W W' hne
    change nvp W < nvp W' ∨ nvp W' < nvp W
    have : nvp W ≠ nvp W' := by
      intro h; apply hne; unfold nvp at h; exact Fin.ext (by omega)
    omega
  · intro W k h; exact absurd h (by simp [nvsX])
  · intro W W' hne _
    change nvp W + 2 + 1 ≤ nvp W' ∨ nvp W' + 2 + 1 ≤ nvp W
    have : nvp W ≠ nvp W' := by
      intro h; apply hne; unfold nvp at h; exact Fin.ext (by omega)
    rcases nvp_cases W with h | h <;> rcases nvp_cases W' with h' | h' <;> omega
  · intro W k _ hk
    change k ∈ ({0, 9} : Set ℕ) at hk
    change nvp W + 2 + 1 ≤ k ∨ k + 2 + 1 ≤ nvp W
    rcases hk with rfl | rfl <;> rcases nvp_cases W with h | h <;> omega
  · intro r; exact ⟨le_rfl, le_rfl⟩
  · intro r; simp [FGeom.isFree, nvsX]
  · intro r h; exact absurd h id
  · intro Ω W r h; exact absurd h (Set.notMem_empty W)
  · intro r r' h; exact absurd h id
  · intro r Ω h; exact absurd h id
  · intro r Ω h; exact absurd h id
  · intro r k h; exact absurd h id
  · intro W; exact ⟨by change nvp W ≤ nvp W + 1; omega, le_rfl⟩
  · intro r; exact le_rfl
  · intro Ω W h hne _
    exact nvsi₁_run Ω W h hne
  · norm_num
  · norm_num
  · norm_num

/-- A genuine stretch hit (other interval, base `5`) with its side route `[v_5, 10]`. -/
theorem nvs_strHit : IsStrHit nvsX 1 (0 : Fin 2) [nvv 3, 10] 5 (1 : Fin 2) := by
  refine ⟨⟨Set.mem_singleton _, by decide, by decide, 10, rfl, Or.inr (by decide)⟩,
    [nvv 5, 10], 10, ⟨rfl, by decide, ?_, by decide, ?_, ?_⟩, rfl, by simp⟩
  · rw [List.isChain_cons_cons]
    exact ⟨by show nvsAdj (nvv 5) 10; decide, List.isChain_singleton _⟩
  · intro _; decide
  · intro _; decide

/-- The one-label named-prefix family of the arriving leg `[v_3, 10]`. -/
def nvsN : NamedPrefix nvsX Unit where
  row := fun _ => (0 : Fin 2)
  t := 1
  pref := fun _ => [nvv 3, 10]
  onLeg := fun _ => Or.inr ⟨[nvv 3, 10], Set.mem_singleton _, List.prefix_refl _,
    List.cons_ne_nil _ _⟩
  len := fun _ => rfl

/-- The one-label shifted receiver: the row of the second word at the shifted position `5`. -/
def nvsR : ShiftRecv nvsX Unit where
  row := fun _ => (1 : Fin 2)
  kpos := fun _ => 5
  np3 := fun _ _ _ => rfl

/-- Positive relaxed shifted pair mass, via the proved node `N.hrel_str_core`. -/
theorem nvs_pairMassSh_pos :
    0 < pairMassSh nvsX 1 nvsN (fun _ => ((3 : ℝ))⁻¹) nvsR (fun _ => 1) := by
  have h := hrel_str_core nvsX nvsX_ffacts (0 : Fin 2) [nvv 3, 10] 5 (1 : Fin 2) nvs_strHit
  have h1 : relShInd nvsX 1 (nvsN.ipos ()) (nvsN.pref ()) (nvsR.kpos ()) = 1 := by
    unfold relShInd; exact if_pos h
  unfold pairMassSh
  simp only [Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : Unit) = () from rfl, h1]
  norm_num

/-- H-ext of the one-label family at `d = 3`, `C_ext = 1` (the proof of `N.nv_hext`). -/
theorem nvs_hext : HExt 3 1 nvsN.pref (fun _ => ((3 : ℝ))⁻¹) := by
  classical
  intro Q p hQ
  rw [Finset.sum_filter]
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
  split_ifs with h
  · have hle := h.length_le
    change Q.length ≤ 2 at hle
    have hp : p ≤ 1 := by omega
    interval_cases p
    · norm_num
    · norm_num
  · positivity

/-- H-piv of the one-label receiver family at `C_piv = 1`. -/
theorem nvs_hpiv : HPiv 1 (fun y => nvsX.pos (nvsR.row y)) (fun _ => (1 : ℝ)) := by
  classical
  intro k
  rw [Finset.sum_filter]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  split_ifs <;> norm_num

/-- **Node `hrel_nonvacuous_sh`** (proof of the frozen v2 statement). -/
theorem hrel_nonvacuous_sh :
    ∃ X : FGeom (Fin 11), X.FFacts 1 2 3 ∧
      ∃ (N₁ : NamedPrefix X Unit) (R : ShiftRecv X Unit) (Ω : X.Own),
        IsStrHit X 1 (N₁.row ()) (N₁.pref ()) (R.kpos ()) Ω ∧
          HExt 3 1 N₁.pref (fun _ => ((3 : ℝ))⁻¹) ∧
          HPiv 1 (fun y => X.pos (R.row y)) (fun _ => (1 : ℝ)) ∧
          0 < pairMassSh X 1 N₁ (fun _ => ((3 : ℝ))⁻¹) R (fun _ => (1 : ℝ)) :=
  ⟨nvsX, nvsX_ffacts, nvsN, nvsR, (1 : Fin 2), nvs_strHit, nvs_hext, nvs_hpiv,
    nvs_pairMassSh_pos⟩

/-- The same statement under the prover-protocol name (alias of `N.hrel_nonvacuous_sh`). -/
theorem hrel_nonvacuous_sh_proof :
    ∃ X : FGeom (Fin 11), X.FFacts 1 2 3 ∧
      ∃ (N₁ : NamedPrefix X Unit) (R : ShiftRecv X Unit) (Ω : X.Own),
        IsStrHit X 1 (N₁.row ()) (N₁.pref ()) (R.kpos ()) Ω ∧
          HExt 3 1 N₁.pref (fun _ => ((3 : ℝ))⁻¹) ∧
          HPiv 1 (fun y => X.pos (R.row y)) (fun _ => (1 : ℝ)) ∧
          0 < pairMassSh X 1 N₁ (fun _ => ((3 : ℝ))⁻¹) R (fun _ => (1 : ℝ)) :=
  hrel_nonvacuous_sh

end CritFPTAS.SC.Hrel.N
