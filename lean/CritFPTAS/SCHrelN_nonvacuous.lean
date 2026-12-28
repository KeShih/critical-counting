import CritFPTAS.SCHrelN_hrel_un_core

/-!
# schrel node `hrel_nonvacuous` (an explicit record satisfying all the hypotheses)

Frozen statement: `lean/CritFPTAS/SCHrelNodes.lean`, theorem `CritFPTAS.SC.Hrel.hrel_nonvacuous`
(frozen v1, sha256 `00f6ae21…cb8c`).  Proved here as `CritFPTAS.SC.Hrel.N.hrel_nonvacuous` with the
verbatim type; it uses the proved node `N.hrel_un_core`.

LOCAL_WORKFLOW §2 (non-vacuity): the record `nvX` on `Fin 11` has the backbone `0 − 1 − ⋯ − 9`
(positions `0..9`, obstacles `{0, 9}`) and one off-path vertex `10` adjacent to `3` and `6`; two
free O words with one-point spans `[3,3]` and `[6,6]`, each issuing one row with the single main
leg `[v_3, 10]`, resp. `[v_6, 10]`.  All of `FFacts 1 2 3` hold.  The two legs form a genuine
unshifted witness (connector `[10]`); the relaxed test holds (by `N.hrel_un_core`: the route
`[3, 10, 6]` is simple and not `[3, 4, 5, 6]`), so the one-label pair mass is `1/9 > 0` while H-ext
holds at `d = 3`, `C_ext = 1`; and the first leg is a genuine star witness into the second word
(base `6`, the chord to `10` is a one-edge offshoot).
-/

namespace CritFPTAS.SC.Hrel.N

open Finset
open CritFPTAS.SC.Phi (OKind)
open CritFPTAS.SC.Phi.Filter (FGeom IsWalk splice natRun)

/-- The adjacency of the witness graph. -/
def nvAdj (a b : Fin 11) : Prop :=
  (a.val + 1 = b.val ∧ b.val ≤ 9) ∨ (b.val + 1 = a.val ∧ a.val ≤ 9) ∨
    (a.val = 10 ∧ (b.val = 3 ∨ b.val = 6)) ∨ (b.val = 10 ∧ (a.val = 3 ∨ a.val = 6))

instance : DecidableRel nvAdj := fun a b => by unfold nvAdj; infer_instance

/-- The witness graph: the path `0 − ⋯ − 9` and the vertex `10` adjacent to `3` and `6`. -/
def nvG : SimpleGraph (Fin 11) where
  Adj := nvAdj
  symm := ⟨fun a b h => by unfold nvAdj at *; omega⟩
  loopless := ⟨fun a h => by unfold nvAdj at h; omega⟩

instance : DecidableRel nvG.Adj := fun a b => (inferInstance : Decidable (nvAdj a b))

/-- The backbone positions. -/
def nvv (k : ℕ) : Fin 11 := ⟨min k 10, by omega⟩

/-- The issuing position of row/word `W` (`3` or `6`). -/
def nvp (W : Fin 2) : ℕ := 3 + 3 * W.val

/-- The witness filter record. -/
def nvX : FGeom (Fin 11) where
  G := nvG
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
  i₁ := fun W => nvp W + 1

theorem nvp_cases (W : Fin 2) : nvp W = 3 ∨ nvp W = 6 := by
  unfold nvp; omega

theorem nvv_val (k : ℕ) : (nvv k).val = min k 10 := rfl

theorem nvX_ffacts : nvX.FFacts 1 2 3 := by
  refine
    { path_adj := ?_, path_inj := ?_, obs_le := ?_, obs_end := ?_, span_le := ?_,
      leg_head := ?_, main_sub := ?_, succ_sub := ?_, succ_D := ?_, i1a := ?_, i1b := ?_,
      i1c := ?_, i2 := ?_, i3 := ?_, d1 := ?_, d1_wall := ?_, d2 := ?_, d2_obs := ?_, d3 := ?_,
      d3_free := ?_, d3_D := ?_, d3_str := ?_, d4_issue := ?_, d4_star := ?_, d4_str := ?_,
      d4_obs := ?_, d5_mark := ?_, d5_issue := ?_, d5_run := ?_, c_Dc := ?_, c_G0 := ?_,
      c_β := ?_ }
  · intro k hk
    show nvAdj (nvv k) (nvv (k + 1))
    unfold nvAdj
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
      show nvAdj (nvv (nvp r)) 10
      unfold nvAdj
      simp only [nvv_val]
      change _ ∨ _ ∨ _ ∨ ((10 : ℕ) = 10 ∧ (min (nvp r) 10 = 3 ∨ min (nvp r) 10 = 6))
      rcases nvp_cases r with h' | h' <;> rw [h'] <;> norm_num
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
  · intro W k h; exact absurd h (by simp [nvX])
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
  · intro r; simp [FGeom.isFree, nvX]
  · intro r h; exact absurd h id
  · intro Ω W r h; exact absurd h (Set.notMem_empty W)
  · intro r r' h; exact absurd h id
  · intro r Ω h; exact absurd h id
  · intro r Ω h; exact absurd h id
  · intro r k h; exact absurd h id
  · intro W; exact ⟨by change nvp W ≤ nvp W + 1; omega, le_rfl⟩
  · intro r; exact le_rfl
  · intro Ω W h; change nvp Ω + 1 ≤ nvp Ω at h; omega
  · norm_num
  · norm_num
  · norm_num

/-- The two one-label named-prefix families of the witness. -/
def nvN (W : Fin 2) : NamedPrefix nvX Unit where
  row := fun _ => W
  t := 1
  pref := fun _ => [nvv (nvp W), 10]
  onLeg := fun _ => Or.inr ⟨[nvv (nvp W), 10], Set.mem_singleton _, List.prefix_refl _,
    List.cons_ne_nil _ _⟩
  len := fun _ => rfl

theorem nv_isUnW : nvX.IsUnW 1 ((nvN 0).row ()) ((nvN 1).row ()) ((nvN 0).pref ())
    ((nvN 1).pref ()) := by
  refine ⟨by show (0 : Fin 2) ≠ (1 : Fin 2); decide, by simp [FGeom.isFree, nvX],
    by simp [FGeom.isFree, nvX], by show nvp 0 ≠ nvp 1; decide,
    (nvN 0).onLeg (), (nvN 1).onLeg (), [10], ⟨List.cons_ne_nil _ _, List.isChain_singleton _⟩,
    rfl, rfl, by norm_num⟩

theorem nv_hext (W : Fin 2) : HExt 3 1 (nvN W).pref (fun _ => ((3 : ℝ))⁻¹) := by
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

/-- **Node `hrel_nonvacuous`** (proof of the frozen statement). -/
theorem hrel_nonvacuous :
    ∃ X : FGeom (Fin 11), X.FFacts 1 2 3 ∧
      (∃ (N₁ N₂ : NamedPrefix X Unit),
        X.IsUnW 1 (N₁.row ()) (N₂.row ()) (N₁.pref ()) (N₂.pref ()) ∧
          HExt 3 1 N₁.pref (fun _ => ((3 : ℝ))⁻¹) ∧ HExt 3 1 N₂.pref (fun _ => ((3 : ℝ))⁻¹) ∧
          0 < pairMassUn X 1 N₁ (fun _ => ((3 : ℝ))⁻¹) N₂ (fun _ => ((3 : ℝ))⁻¹)) ∧
      (∃ (r : X.Row) (A : List (Fin 11)) (k : ℕ) (Ω : X.Own), X.IsStarW r A k Ω ∧ k ≤ X.N) := by
  refine ⟨nvX, nvX_ffacts, ⟨nvN 0, nvN 1, nv_isUnW, nv_hext 0, nv_hext 1, ?_⟩, ?_⟩
  · have hG := hrel_un_core nvX nvX_ffacts ((nvN 0).row ()) ((nvN 1).row ()) ((nvN 0).pref ())
      ((nvN 1).pref ()) nv_isUnW (by show nvp 0 < nvp 1; decide)
    have h1 : relUnInd nvX 1 ((nvN 0).ipos ()) ((nvN 0).pref ()) ((nvN 1).ipos ())
        ((nvN 1).pref ()) = 1 := by
      unfold relUnInd; exact if_pos (Or.inl hG)
    unfold pairMassUn
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [show (default : Unit) = () from rfl, h1]
    norm_num
  · refine ⟨(0 : Fin 2), [nvv 3, 10], 6, (1 : Fin 2), ⟨Set.mem_singleton _,
      by show (1 : Fin 2) ≠ (0 : Fin 2); decide, by simp [nvX], 6, 10, le_rfl, le_rfl, rfl,
      Or.inr ?_, Or.inr (Or.inr ⟨by decide, Or.inr (by decide), rfl⟩)⟩,
      by show 6 ≤ 9; norm_num⟩
    show nvAdj (nvv 6) 10
    decide

end CritFPTAS.SC.Hrel.N
