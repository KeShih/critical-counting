import CritFPTAS.SCShortDefs
import CritFPTAS.SCProjN_k3_local
import CritFPTAS.SCProjFinal

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, tree locality). The (Z4) coefficients read the spins only at
the pins and on the route neighbourhood

The complex (Z4) coefficient `SCShort.z4C` (shortening.md:43, 66) is the route expansion of
`SC.Proj.k3C` with the (Z4) predictions `z4f` as block inputs. The predictions read the spins
only at the pins of the actual tree `actT` and of the promoted original tree `promAt T⁰ st`
(`z4fAux_local`); the blocks and last pieces read them on `SC.Proj.k3Nb` (`z4C_local`), exactly
as in the root node K3-LOCAL (`SC.Proj.k3_local`, projection.md:50: "Apart from the pins of the
tree, its spin arguments are inside a fixed block neighborhood of that route including the
incoming parent"). The same holds for the transfer product `z4Q` along a block chain
(`z4expQ_local`). Reused: the root congruences `tf_eq`, `fullV_eq`, `blkA_eq`, `lC_eq` and the
membership lemmas of `SC.Proj.expNb` (SCProjN_k3_local.lean).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj
open private tf_eq fullV_eq blkA_eq lC_eq mem_blockPos_of_length_le dropLast_mem_expNb
  block_mem_expNb rec_mem_expNb last_mem_expNb from CritFPTAS.SCProjN_k3_local

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {n : ℕ}

/-! ## Block coefficients over `ℂ` -/

theorem blkC_eqC (h : ℕ) (t : Pos n → ℂ) {σ σ' : Pos n → Bool}
    (hσ : ∀ γ, γ.length ≤ h → σ γ = σ' γ) (z : Pos n) :
    blkC (𝕜 := ℂ) h t σ z = blkC (𝕜 := ℂ) h t σ' z := by
  classical
  have hl : ∀ γ ∈ leaves (full h : PTree n), σ γ = σ' γ := by
    intro γ hγ
    exact hσ γ (le_of_eq ((mem_leaves_full h γ).1 hγ))
  have hn : ∀ γ ∈ nodes (full h : PTree n), σ γ = σ' γ := by
    intro γ hγ
    exact hσ γ (Nat.le_of_lt ((mem_nodes_full h γ).1 hγ))
  have hfree : blkFree h σ = blkFree h σ' := by
    ext γ
    simp only [blkFree, Finset.mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    by_cases hi : γ ++ [i] ∈ leaves (full h : PTree n)
    · rw [hl _ hi]
    · simp [hi]
  have hocc : blkOcc h σ = blkOcc h σ' := by
    ext γ
    by_cases hi : γ ∈ nodes (full h : PTree n)
    · simp [blkOcc, hi, hn γ hi]
    · simp [blkOcc, hi]
  have hspin (I : Finset (Pos n)) : blkSpin h σ I = blkSpin h σ' I := by
    funext γ
    unfold blkSpin
    by_cases hi : γ ∈ leaves (full h : PTree n)
    · simp [hi, hl γ hi]
    · simp [hi]
  unfold blkC
  rw [hfree]
  have hW : (fun I : hcΩ (tG n) (blkFree h σ') => blkW (𝕜 := ℂ) h t σ I.1) =
      (fun I => blkW (𝕜 := ℂ) h t σ' I.1) := by
    funext I
    unfold blkW
    rw [hspin]
    apply congrArg (fun y : ℂ => fullV h t - bK (blkSpin h σ' I.1 []) - y)
    apply Finset.sum_congr rfl
    intro s hs
    rw [blkA_eq h t (fun γ hγ => hl γ ((mem_leaves_full h γ).2 hγ)) s, hl s hs]
  rw [hW, hocc]

/-! ## The (Z4) predictions -/

section Z4
variable (L b : ℕ) (T0 : PTree n) (sp st : Pos n → Bool)

/-- The (Z4) predictions read only the pins of the actual and of the promoted original tree. -/
theorem z4fAux_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (w : ℂ) :
    ∀ fuel v, SCShort.z4fAux L b T0 sp st ov σ w fuel v =
      SCShort.z4fAux L b T0 sp st ov σ' w fuel v := by
  intro fuel
  induction fuel with
  | zero => intro v; simp only [SCShort.z4fAux, tf_eq h1]
  | succ fuel ih =>
    intro v
    have hrec : (fun s => SCShort.z4fAux L b T0 sp st ov σ w fuel (v ++ s)) =
        fun s => SCShort.z4fAux L b T0 sp st ov σ' w fuel (v ++ s) := funext fun s => ih _
    cases ov with
    | none => simp only [SCShort.z4fAux, tf_eq h1, tf_eq h2, hrec]
    | some ap =>
      obtain ⟨a, pa⟩ := ap
      simp only [SCShort.z4fAux, tf_eq h1, tf_eq h2, hrec]

theorem z4f_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (w : ℂ) :
    SCShort.z4f L b T0 sp st ov σ w = SCShort.z4f L b T0 sp st ov σ' w := by
  funext v
  exact z4fAux_local L b T0 sp st h1 h2 ov w _ v

theorem z4bA_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (σu : Bool) (w : ℂ)
    {r : Pos n} (hp : parS σu σ r = parS σu σ' r)
    (hσ : ∀ γ, γ.length = L → σ (r ++ γ) = σ' (r ++ γ)) (s : Pos n) :
    SCShort.z4bA L b T0 sp st ov σu σ w r s = SCShort.z4bA L b T0 sp st ov σu σ' w r s := by
  unfold SCShort.z4bA
  rw [hp, z4f_local L b T0 sp st h1 h2 ov w]
  split_ifs
  · rfl
  · exact blkA_eq L _ (fun γ hγ => hσ γ hγ) s

theorem z4bC_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (σu : Bool) (w : ℂ)
    {r : Pos n} (hp : parS σu σ r = parS σu σ' r)
    (hσ : ∀ γ, γ.length ≤ L → σ (r ++ γ) = σ' (r ++ γ)) (z : Pos n) :
    SCShort.z4bC L b T0 sp st ov σu σ w r z = SCShort.z4bC L b T0 sp st ov σu σ' w r z := by
  unfold SCShort.z4bC
  rw [hp, z4f_local L b T0 sp st h1 h2 ov w]
  split_ifs
  · rfl
  · exact blkC_eqC L _ (fun γ hγ => hσ γ hγ) z

/-- The (Z4) route expansion reads the pins and the route neighbourhood `expNb`. -/
theorem z4expC_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (σu : Bool) (w : ℂ) :
    ∀ (f : ℕ) (r z : Pos n),
      (∀ γ ∈ expNb L (actT b T0 sp st) (isRegOf L b T0 sp) f r z, σ γ = σ' γ) →
      SCShort.z4expC L b T0 sp st ov σu σ w f r z = SCShort.z4expC L b T0 sp st ov σu σ' w f r z := by
  intro f
  induction f with
  | zero => intro r z _; rfl
  | succ f ih =>
    intro r z hnb
    by_cases hr : r <+: z
    · have hp : parS σu σ r = parS σu σ' r := by
        unfold parS
        split_ifs
        · rfl
        · exact hnb _ (dropLast_mem_expNb L _ _ f hr)
      by_cases hreg : isRegOf L b T0 sp r = true
      · by_cases hz : z.length < r.length + L
        · simp only [SCShort.z4expC, if_pos hr, if_pos hreg, if_pos hz]
          apply z4bC_local L b T0 sp st h1 h2 ov σu w hp
          intro γ hγ
          exact hnb _ (block_mem_expNb L _ _ f hr hreg (mem_blockPos_of_length_le hγ))
        · by_cases hov : ov.map Prod.fst = some (z.take (r.length + L))
          · simp [SCShort.z4expC, hr, hreg, hz, hov]
          · simp only [SCShort.z4expC, if_pos hr, if_pos hreg, if_neg hz, if_neg hov]
            apply congrArg₂ (· * ·)
            · apply z4bA_local L b T0 sp st h1 h2 ov σu w hp
              intro γ hγ
              exact hnb _ (block_mem_expNb L _ _ f hr hreg (mem_blockPos_of_length_le (le_of_eq hγ)))
            · apply ih
              intro γ hγ
              exact hnb _ (rec_mem_expNb L _ _ f hr hreg hz hγ)
      · cases hs : (actT b T0 sp st).sub r with
        | none => simp [SCShort.z4expC, hr, hreg, lC, hp, hs]
        | some s =>
          simp only [SCShort.z4expC, if_pos hr, if_neg hreg]
          rw [lC_eq _ σu hp hs (fun γ hγ => hnb _ (last_mem_expNb L _ _ f hr hreg hs hγ))]
    · simp [SCShort.z4expC, hr]

/-- **(Z4) coefficient locality** (`SCShort.z4C`, shortening.md:43). -/
theorem z4C_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (σu : Bool) (w : ℂ)
    (z : Pos n) (hnb : ∀ γ ∈ k3Nb L (actT b T0 sp st) (isRegOf L b T0 sp) z, σ γ = σ' γ) :
    SCShort.z4C L b T0 sp st ov σu σ w z = SCShort.z4C L b T0 sp st ov σu σ' w z := by
  unfold SCShort.z4C
  split_ifs
  · exact z4expC_local L b T0 sp st h1 h2 ov σu w _ _ _ hnb
  · rfl

/-- **(Z4) short coefficient locality** (`SCShort.z4K`, shortening.md:66). -/
theorem z4K_local (Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (J : ℕ → Fin (n + 1)) {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (σu : Bool) (w : ℂ)
    (z : Pos n) (hnb : ∀ γ ∈ k3Nb L (actT b T0 sp st) (isRegOf L b T0 sp) z, σ γ = σ' γ) :
    SCShort.z4K L b Bbuf ω g T0 J sp st σu σ w z = SCShort.z4K L b Bbuf ω g T0 J sp st σu σ' w z := by
  unfold SCShort.z4K
  cases g with
  | none => exact z4C_local L b T0 sp st h1 h2 none σu w z hnb
  | some g0 =>
    simp only
    split
    · rfl
    · exact z4C_local L b T0 sp st h1 h2 none σu w z hnb
    · exact z4C_local L b T0 sp st h1 h2 none σu w z hnb
    · exact z4C_local L b T0 sp st h1 h2 _ σu w z hnb

/-- The transfer product along regular blocks (`SCShort.z4expQ`) reads the pins, the incoming
parents of the block roots and the blocks. -/
theorem z4expQ_local {σ σ' : Pos n → Bool}
    (h1 : ∀ γ ∈ leaves (actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ leaves (promAt T0 st), σ γ = σ' γ) (ov : Option (Pos n × ℝ)) (σu : Bool) (w : ℂ)
    (a : Pos n) :
    ∀ (f : ℕ) (r : Pos n),
      (∀ r', r <+: r' → r' <+: a → isRegOf L b T0 sp r' = true → r'.length + L ≤ a.length →
        parS σu σ r' = parS σu σ' r' ∧ ∀ γ, γ.length = L → σ (r' ++ γ) = σ' (r' ++ γ)) →
      SCShort.z4expQ L b T0 sp st ov σu σ w f r a = SCShort.z4expQ L b T0 sp st ov σu σ' w f r a := by
  intro f
  induction f with
  | zero => intro r _; rfl
  | succ f ih =>
    intro r hr
    unfold SCShort.z4expQ
    split_ifs with heq hcond
    · rfl
    · obtain ⟨hpre, hreg, hlen⟩ := hcond
      obtain ⟨hp, hσ⟩ := hr r (List.prefix_refl r) hpre hreg hlen
      apply congrArg₂ (· * ·)
      · exact z4bA_local L b T0 sp st h1 h2 ov σu w hp hσ _
      · apply ih
        intro r' hr' hr'a hreg' hlen'
        refine hr r' ?_ hr'a hreg' hlen'
        exact (List.prefix_take_iff.mpr ⟨hpre, by omega⟩).trans hr'
    · rfl

end Z4

end CritFPTAS.CA1V2J.P7K.S4c
end
