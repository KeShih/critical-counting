import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Change
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Loc

/-!
# CA-1 v2, P25 (`altAgy`). `Masks.Inspects` for `D8.change` with `ρ`-independent slope

Applies the `TaylorRep` algebra of `RowsZ4Loc` and the complex disk holomorphy of
`RowsZ4Disk`/`RowsZ4Change` to prove:
  `Masks.Inspects L₀ p x η a b (inspectBase L₀ x a + inspectSlope d (D0.layout hd ε).Lblk * b)`
for all 5 channels, every live path `a.path`, and every order `b : ℕ`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Inspects

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree SCAn.Poisson
open CritFPTAS.CA1V2J.P25.altAgy.RowsBase
open CritFPTAS.CA1V2J.P25.altAgy.RowsBefore
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Disk
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Change
open CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Loc

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

/-! ## 1. Congruence of `(Z4)` functions in `st` via `promAt` and `actT` -/

section StCongr

private lemma z4fAux_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (w : ℂ) :
    ∀ (fuel : ℕ) (v : Pos n),
      SCShort.z4fAux L b T0 sp st₁ ov σ w fuel v = SCShort.z4fAux L b T0 sp st₂ ov σ w fuel v
  | 0, v => by simp [SCShort.z4fAux, hact]
  | fuel + 1, v => by
      cases ov with
      | none =>
        simp only [SCShort.z4fAux, hprom, hact]
        split_ifs
        · congr 2; congr 1; congr 1; funext s
          exact z4fAux_congr_st L b T0 sp st₁ st₂ hprom hact none σ w fuel (v ++ s)
        · rfl
      | some ap =>
        simp only [SCShort.z4fAux, hprom, hact]
        split_ifs
        · rfl
        · congr 2; congr 1; congr 1; funext s
          exact z4fAux_congr_st L b T0 sp st₁ st₂ hprom hact (some ap) σ w fuel (v ++ s)
        · rfl

private lemma z4f_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σ : Pos n → Bool) (w : ℂ) (v : Pos n) :
    SCShort.z4f L b T0 sp st₁ ov σ w v = SCShort.z4f L b T0 sp st₂ ov σ w v :=
  z4fAux_congr_st L b T0 sp st₁ st₂ hprom hact ov σ w (T0.mx + 1) v

private lemma z4bA_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (r s : Pos n) :
    SCShort.z4bA L b T0 sp st₁ ov σu σ w r s = SCShort.z4bA L b T0 sp st₂ ov σu σ w r s := by
  unfold SCShort.z4bA
  simp_rw [z4f_congr_st L b T0 sp st₁ st₂ hprom hact ov σ w]

private lemma z4bC_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (r γ : Pos n) :
    SCShort.z4bC L b T0 sp st₁ ov σu σ w r γ = SCShort.z4bC L b T0 sp st₂ ov σu σ w r γ := by
  unfold SCShort.z4bC
  simp_rw [z4f_congr_st L b T0 sp st₁ st₂ hprom hact ov σ w]

private lemma z4expQ_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (a : Pos n) :
    ∀ (f : ℕ) (r : Pos n),
      SCShort.z4expQ L b T0 sp st₁ ov σu σ w f r a = SCShort.z4expQ L b T0 sp st₂ ov σu σ w f r a
  | 0, _ => rfl
  | f + 1, r => by
      simp only [SCShort.z4expQ]
      split_ifs
      · rfl
      · rw [z4bA_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w,
          z4expQ_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w a f]
      · rfl

private lemma z4expC_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) :
    ∀ (f : ℕ) (r : Pos n),
      SCShort.z4expC L b T0 sp st₁ ov σu σ w f r z = SCShort.z4expC L b T0 sp st₂ ov σu σ w f r z
  | 0, _ => rfl
  | f + 1, r => by
      simp only [SCShort.z4expC, hact]
      split_ifs
      · exact z4bC_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w r _
      · rfl
      · rw [z4bA_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w,
          z4expC_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w z f]
      · rfl
      · rfl

lemma z4K_congr_st {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (T0 : PTree n)
    (J : ℕ → Fin (n + 1)) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) (z : Pos n) :
    SCShort.z4K L b Bbuf ω g T0 J sp st₁ σu σ w z =
      SCShort.z4K L b Bbuf ω g T0 J sp st₂ σu σ w z := by
  have hzC : ∀ ov, SCShort.z4C L b T0 sp st₁ ov σu σ w z = SCShort.z4C L b T0 sp st₂ ov σu σ w z :=
    fun ov => by
      unfold SCShort.z4C; rw [hact]
      split_ifs
      · exact z4expC_congr_st L b T0 sp st₁ st₂ hprom hact ov σu σ w z _ []
      · rfl
  unfold SCShort.z4K
  cases g with
  | none => exact hzC none
  | some g0 =>
    dsimp only
    cases SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => sp p = true) <;>
      first | rfl | exact hzC _

lemma z4U_congr_st {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g : ℕ) (T0 : PTree n)
    (J : ℕ → Fin (n + 1)) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (σu : Bool) (σ : Pos n → Bool) (w : ℂ) :
    SCShort.z4U L b Bbuf ω g T0 J sp st₁ σu σ w =
      SCShort.z4U L b Bbuf ω g T0 J sp st₂ σu σ w := by
  unfold SCShort.z4U
  cases SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => sp p = true) with
  | a => dsimp only; rw [z4f_congr_st L b T0 sp st₁ st₂ hprom hact]
  | b => rfl
  | d => rfl
  | c =>
    dsimp only
    rw [z4f_congr_st L b T0 sp st₁ st₂ hprom hact, z4f_congr_st L b T0 sp st₁ st₂ hprom hact]
    unfold SCShort.z4Q
    rw [z4expQ_congr_st L b T0 sp st₁ st₂ hprom hact]

lemma z4DO_f_congr_st {n : ℕ} (L b : ℕ) (T0 : PTree n) (sp st₁ st₂ : Pos n → Bool)
    (hprom : promAt T0 st₁ = promAt T0 st₂) (hact : actT b T0 sp st₁ = actT b T0 sp st₂)
    (σ : Pos n → Bool) (w : ℂ) :
    SCShort.z4DO_f L b T0 sp st₁ σ w = SCShort.z4DO_f L b T0 sp st₂ σ w := by
  unfold SCShort.z4DO_f
  rw [z4f_congr_st L b T0 sp st₁ st₂ hprom hact, hprom]

end StCongr

/-! ## 2. `TaylorRep` for `fullV`, `z4fAux`, `blkA`, `z4bA`, `z4bC`, `z4expQ`, `z4expC`, `z4K`, `z4U` -/

section Z4TaylorRep

private lemma fullV_real_congr' {n : ℕ} : ∀ (k : ℕ) (f g : Pos n → ℝ),
    (∀ γ, γ.length = k → f γ = g γ) → fullV (𝕜 := ℝ) k f = fullV (𝕜 := ℝ) k g
  | 0, f, g, hfg => by simp [fullV, hfg [] rfl]
  | k + 1, f, g, hfg => by
      simp only [fullV]; congr 1; funext j
      exact fullV_real_congr' k _ _ fun γ hγ => hfg (j :: γ) (by simp [hγ])

private lemma fullV_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {U S : Finset (Pos n)} {M : ℕ}
    (hS : activePrefixes S ⊆ S) :
    ∀ (k : ℕ) (F : Pos n → Finset (Pos n) → ℂ → ℂ) (x : Pos n → Finset (Pos n) → ℝ) (δ : ℝ),
      0 ≤ δ → (16 * ((n + 1 : ℕ) : ℝ)) ^ k * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) →
      (∀ γ, γ.length = k →
        (∀ B ∈ U.powerset, AnalyticAt ℂ (F γ B) 0 ∧ 0 ≤ x γ B ∧ x γ B ≤ 1 ∧
          ‖F γ B 0 - (x γ B : ℂ)‖ ≤ δ) ∧
        TaylorRep U S M (F γ)) →
      (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => fullV (𝕜 := ℂ) k (fun γ => F γ B w)) 0) ∧
      TaylorRep U S M (fun B w => fullV (𝕜 := ℂ) k (fun γ => F γ B w))
  | 0, F, _, _, _, _, hF => ⟨fun B hB => (hF [] rfl).1 B hB |>.1, (hF [] rfl).2⟩
  | k + 1, F, x, δ, hδ0, hδ, hF => by
      have hd1 : (1 : ℝ) ≤ 16 * ((n + 1 : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
        linarith
      have hδ_prev : (16 * ((n + 1 : ℕ) : ℝ)) ^ k * δ ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
        have hpow : (16 * ((n + 1 : ℕ) : ℝ)) ^ k ≤ (16 * ((n + 1 : ℕ) : ℝ)) ^ (k + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hd1
        exact (mul_le_mul_of_nonneg_right hpow hδ0).trans hδ
      have hch := fun i : Fin (n + 1) =>
        fullV_taylorRep hd hS k (fun γ => F (i :: γ)) (fun γ => x (i :: γ)) δ hδ0 hδ_prev
          (fun γ hγ => hF (i :: γ) (by simp [hγ]))
      have hprod_an : ∀ B ∈ U.powerset,
          AnalyticAt ℂ (fun w => ∏ i : Fin (n + 1),
            (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) 0 := fun B hB =>
        Finset.analyticAt_fun_prod univ fun i _ => analyticAt_const.sub ((hch i).1 B hB)
      have hprod_rep : TaylorRep U S M (fun B w => ∏ i : Fin (n + 1),
          (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) :=
        TaylorRep.finset_prod univ (fun i B w => 1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))
          (fun i _ B hB => analyticAt_const.sub ((hch i).1 B hB))
          (fun i _ => (TaylorRep.const_indep 1).sub (fun _ _ => analyticAt_const) (hch i).1 (hch i).2)
      have hnum_an : ∀ B ∈ U.powerset,
          AnalyticAt ℂ (fun w => ((lamc (n + 1) : ℝ) : ℂ) *
            ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) 0 :=
        fun B hB => analyticAt_const.mul (hprod_an B hB)
      have hnum_rep : TaylorRep U S M (fun B w => ((lamc (n + 1) : ℝ) : ℂ) *
          ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) :=
        hprod_rep.const_mul _
      have hden_an : ∀ B ∈ U.powerset,
          AnalyticAt ℂ (fun w => (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
            ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) 0 :=
        fun B hB => analyticAt_const.add (hnum_an B hB)
      have hden_rep : TaylorRep U S M (fun B w => (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
          ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B w))) :=
        (TaylorRep.const_indep 1).add (fun _ _ => analyticAt_const) hnum_an hnum_rep
      have hden_ne : ∀ B ∈ U.powerset,
          (1 : ℂ) + ((lamc (n + 1) : ℝ) : ℂ) *
            ∏ i : Fin (n + 1), (1 - fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B 0)) ≠ 0 := by
        intro B hB
        have hδ' : 16 * ((n + 1 : ℕ) : ℝ) * ((16 * ((n + 1 : ℕ) : ℝ)) ^ k * δ) ≤ 1 := by
          rw [← mul_assoc, ← pow_succ']
          exact hδ.trans ((div_le_one (by positivity)).mpr hd1)
        have hch_mem : ∀ i : Fin (n + 1),
            0 ≤ fullV (𝕜 := ℝ) k (fun γ => x (i :: γ) B) ∧
            fullV (𝕜 := ℝ) k (fun γ => x (i :: γ) B) ≤ 1 ∧
            ‖fullV (𝕜 := ℂ) k (fun γ => F (i :: γ) B 0) -
              (fullV (𝕜 := ℝ) k (fun γ => x (i :: γ) B) : ℂ)‖ ≤
              (16 * ((n + 1 : ℕ) : ℝ)) ^ k * δ := fun i => by
          have h01 := fullV_real_mem01 hd k (fun γ => if γ.length = k then x (i :: γ) B else 0)
            (fun γ => by
              split_ifs with hlen
              · exact ⟨((hF (i :: γ) (by simp [hlen])).1 B hB).2.1,
                  ((hF (i :: γ) (by simp [hlen])).1 B hB).2.2.1⟩
              · norm_num)
          rw [fullV_real_congr' k _ (fun γ => x (i :: γ) B) (fun γ hγ => by simp [hγ])] at h01
          exact ⟨h01.1, h01.2, fullV_complex_perturb hd k _ _ δ hδ0 hδ_prev
            (fun γ hγ => ⟨((hF (i :: γ) (by simp [hγ])).1 B hB).2.1,
              ((hF (i :: γ) (by simp [hγ])).1 B hB).2.2.1,
              ((hF (i :: γ) (by simp [hγ])).1 B hB).2.2.2⟩)⟩
        have hlb := (psiK_complex_perturb hd (by positivity) hδ'
          (fun i => ⟨(hch_mem i).1, (hch_mem i).2.1⟩) (fun i => (hch_mem i).2.2)).1
        intro h0; rw [h0, norm_zero] at hlb; linarith
      simp only [fullV, psiK]
      exact ⟨fun B hB => (hnum_an B hB).div (hden_an B hB) (hden_ne B hB),
        hnum_rep.div hS hnum_an hden_an hden_ne hden_rep⟩

private lemma sub_eq_none_of_mx_lt {n : ℕ} : ∀ (T : PTree n) (v : Pos n),
    T.mx < v.length → T.sub v = none
  | .leaf, [], h => by simp at h
  | .leaf, _ :: _, _ => rfl
  | .node _, [], h => by simp at h
  | .node c, j :: v', h => by
      simp only [PTree.sub]
      refine sub_eq_none_of_mx_lt (c j) v' ?_
      rw [mx_node] at h
      have hj : (c j).mx ≤ univ.sup fun i => (c i).mx := Finset.le_sup (f := fun i => (c i).mx) (mem_univ j)
      simp at h; omega

private lemma actT_mx_le {n : ℕ} (b : ℕ) (T0 : PTree n) (sp st : Pos n → Bool) :
    (actT b T0 sp st).mx ≤ T0.mx := by
  have hprom : ∀ (t : PTree n) (st' : Pos n → Bool), (promAt t st').mx ≤ t.mx := by
    intro t; induction t with
    | leaf => intro _; simp [promAt]
    | node c ih =>
      intro st'; unfold promAt; split_ifs
      · simp
      · rw [mx_node, mx_node]
        exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
          (ih i _).trans (Finset.le_sup (f := fun j => (c j).mx) (mem_univ i))) 1
  have hshort : ∀ (t : PTree n) (sp' : Pos n → Bool), (shortAt b t sp').mx ≤ t.mx := by
    intro t; induction t with
    | leaf => intro _; simp [shortAt]
    | node c ih =>
      intro sp'; unfold shortAt; split_ifs
      · have hcap : ∀ (r : ℕ) (t0 : PTree n), (cap r t0).mx ≤ t0.mx := by
          intro r; induction r with
          | zero => intro t0; rw [cap_zero]; simp
          | succ r ihr =>
            intro t0; cases t0 with
            | leaf => rw [cap_leaf]
            | node c0 =>
              rw [cap_node, mx_node, mx_node]
              exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
                (ihr (c0 i)).trans (Finset.le_sup (f := fun j => (c0 j).mx) (mem_univ i))) 1
        exact hcap (b + 1) (.node c)
      · rw [mx_node, mx_node]
        exact Nat.add_le_add_left (Finset.sup_le fun i _ =>
          (ih i _).trans (Finset.le_sup (f := fun j => (c j).mx) (mem_univ i))) 1
  exact (hprom _ st).trans (hshort T0 sp)

/-- Core `TaylorRep` theorem for `z4fAux` with fixed `st` (independent of `B`). -/
lemma z4fAux_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1) (σ : Pos n → Bool) :
    ∀ (fuel : ℕ) (v : Pos n), L ∣ v.length → T0.mx + 1 ≤ fuel + v.length →
      TaylorRep (SCShort.regRootsT0 L b T0) (anc v) (2 * (n + 1) ^ L)
        (fun B w => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel v)
  | 0, v, _, hmx => by
      have hzero : ∀ B, SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ =
          fun w fuel' u => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel' u := fun _ => rfl
      have hconst : ∀ B w, SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w 0 v = 0 := by
        intro B w
        unfold SCShort.z4fAux tf
        have hlt : (actT b T0 (maskSp L b T0 B) st).mx < v.length :=
          lt_of_le_of_lt (actT_mx_le b T0 _ st) (by omega)
        have hsub : (actT b T0 (maskSp L b T0 B) st).sub v = none :=
          sub_eq_none_of_mx_lt _ v hlt
        cases ov with
        | none => simp [tv, Bridge.occ, hsub]
        | some ap =>
          have hcut : (cutAt (actT b T0 (maskSp L b T0 B) st) ap.1).sub v = none := by
            rw [cutAt_sub_congr v ap.1 _ .leaf (by
              rw [hsub]; cases v with
              | nil => simp at hmx
              | cons _ _ => rfl)]
            cases v with
            | nil => simp at hmx
            | cons _ _ => cases ap.1 <;> rfl
          simp [tvO, Bridge.occ, hcut]
      simp_rw [hconst]
      exact TaylorRep.const_indep 0
  | fuel + 1, v, hdvd, hmx => by
      set U := SCShort.regRootsT0 L b T0
      have hrad : 0 < 2 * diskRad (n + 1) L := by linarith [diskRad_pos hd L]
      -- Main `isRegOf = true` branch: `f0v + w * (fullV L ... - f0v)`.
      have hreg_branch :
          TaylorRep U (anc v) (2 * (n + 1) ^ L) (fun B w =>
            let f0v : ℂ := (tf (promAt T0 st) σ ov v : ℂ)
            f0v + w * (fullV (𝕜 := ℂ) L
              (fun s => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel (v ++ s)) - f0v)) := by
        have hS_closed : activePrefixes (anc v ∪ blockShell n L v) ⊆ anc v ∪ blockShell n L v :=
          activePrefixes_anc_union_blockShell v
        have hfull := fullV_taylorRep hd (U := U) (M := 2 * (n + 1) ^ L) hS_closed L
          (fun s B w => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel (v ++ s))
          (fun s B => z4f0 L b T0 (maskSp L b T0 B) st ov σ fuel (v ++ s))
          (diskDelta (n + 1) L) (diskDelta_pos hd L).le (diskDelta_full_le hd L)
          (fun s hs => by
            have hdvd' : L ∣ (v ++ s).length := by
              rw [List.length_append, hs]; exact dvd_add hdvd dvd_rfl
            have hmx' : T0.mx + 1 ≤ fuel + (v ++ s).length := by
              rw [List.length_append, hs]; omega
            have hih := z4fAux_taylorRep hd (b := b) hL T0 st ov hov σ fuel (v ++ s) hdvd' hmx'
            refine ⟨fun B _ => ?_, hih.mono (anc_append_subset_blockShell v s hs.le) le_rfl⟩
            have hp := z4fAux_disk_props hd L b T0 (maskSp L b T0 B) st ov hov σ fuel (v ++ s)
            have h01 := z4f0_mem01 hd L b T0 (maskSp L b T0 B) st ov hov σ fuel (v ++ s)
            exact ⟨analyticAt_of_differentiableOn_ball hrad hp.1, h01.1, h01.2,
              hp.2 0 (Metric.mem_ball_self hrad)⟩)
        have hsub_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
            fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel (v ++ s)) -
            (tf (promAt T0 st) σ ov v : ℂ)) 0 :=
          fun B hB => (hfull.1 B hB).sub analyticAt_const
        have hsub_rep : TaylorRep U (anc v ∪ blockShell n L v) (2 * (n + 1) ^ L) (fun B w =>
            fullV (𝕜 := ℂ) L (fun s => SCShort.z4fAux L b T0 (maskSp L b T0 B) st ov σ w fuel (v ++ s)) -
            (tf (promAt T0 st) σ ov v : ℂ)) :=
          hfull.2.sub hfull.1 (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)
        have hshift := hsub_rep.shift_mul_w (card_extraPrefixes_blockShell_le hd L v) hsub_an
        exact (TaylorRep.const_indep _).add (fun _ _ => analyticAt_const)
          (fun B hB => analyticAt_id.mul (hsub_an B hB)) hshift
      -- Non-regular branch (gated by `isRegOf = false` so it depends only on `B ∩ anc v` for all `B`).
      have hnr_branch :
          TaylorRep U (anc v) (2 * (n + 1) ^ L) (fun B _ =>
            if isRegOf L b T0 (maskSp L b T0 B) v = false then
              (tf (actT b T0 (maskSp L b T0 B) st) σ ov v : ℂ)
            else 0) := by
        refine TaylorRep.const _ fun B₁ hB₁ B₂ hB₂ heq => ?_
        have hB₁' := mem_powerset.mp hB₁
        have hB₂' := mem_powerset.mp hB₂
        have hr_eq := isRegOf_maskSp_congr hB₁' hB₂' heq
        rw [hr_eq]
        split_ifs with hnr
        · have hnr1 : isRegOf L b T0 (maskSp L b T0 B₁) v = false := hr_eq.trans hnr
          rw [tf_congr_of_sub_eq σ ov (actT_sub_eq_of_isRegOf_false hL hB₁' hB₂' st hdvd heq hnr1)]
        · rfl
      have hP_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ anc v = B₂ ∩ anc v →
          (isRegOf L b T0 (maskSp L b T0 B₁) v = true ↔
            isRegOf L b T0 (maskSp L b T0 B₂) v = true) :=
        fun B₁ hB₁ B₂ hB₂ heq => by
          rw [isRegOf_maskSp_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) heq]
      have hcomb := TaylorRep.if_const (fun B => isRegOf L b T0 (maskSp L b T0 B) v = true)
        hP_congr hreg_branch hnr_branch
      cases ov with
      | none =>
        have heq : (fun B w => SCShort.z4fAux L b T0 (maskSp L b T0 B) st none σ w (fuel + 1) v) =
            fun B w => if isRegOf L b T0 (maskSp L b T0 B) v = true then
              let f0v : ℂ := (tf (promAt T0 st) σ none v : ℂ)
              f0v + w * (fullV (𝕜 := ℂ) L
                (fun s => SCShort.z4fAux L b T0 (maskSp L b T0 B) st none σ w fuel (v ++ s)) - f0v)
            else if isRegOf L b T0 (maskSp L b T0 B) v = false then
              (tf (actT b T0 (maskSp L b T0 B) st) σ none v : ℂ)
            else 0 := by
          funext B w; simp only [SCShort.z4fAux]; split_ifs <;> simp_all
        rw [heq]; exact hcomb
      | some ap =>
        by_cases hva : v = ap.1
        · have heq : (fun B w => SCShort.z4fAux L b T0 (maskSp L b T0 B) st (some ap) σ w (fuel + 1) v) =
              fun _ _ => (ap.2 : ℂ) := by
            funext B w; simp [SCShort.z4fAux, hva]
          rw [heq]; exact TaylorRep.const_indep _
        · have heq : (fun B w => SCShort.z4fAux L b T0 (maskSp L b T0 B) st (some ap) σ w (fuel + 1) v) =
              fun B w => if isRegOf L b T0 (maskSp L b T0 B) v = true then
                let f0v : ℂ := (tf (promAt T0 st) σ (some ap) v : ℂ)
                f0v + w * (fullV (𝕜 := ℂ) L
                  (fun s => SCShort.z4fAux L b T0 (maskSp L b T0 B) st (some ap) σ w fuel (v ++ s)) - f0v)
              else if isRegOf L b T0 (maskSp L b T0 B) v = false then
                (tf (actT b T0 (maskSp L b T0 B) st) σ (some ap) v : ℂ)
              else 0 := by
            funext B w; simp only [SCShort.z4fAux, hva, ↓reduceIte]; split_ifs <;> simp_all
          rw [heq]; exact hcomb

private lemma k2F_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} (h : ℕ) (hhL : h + 1 ≤ L)
    {U S : Finset (Pos n)} {M : ℕ} (hS : activePrefixes S ⊆ S)
    (F : Pos n → Finset (Pos n) → ℂ → ℂ) (x : Pos n → Finset (Pos n) → ℝ)
    (hF : ∀ γ, γ.length = h + 1 →
      (∀ B ∈ U.powerset, AnalyticAt ℂ (F γ B) 0 ∧ 0 ≤ x γ B ∧ x γ B ≤ 4 / 5 ∧
        ‖F γ B 0 - (x γ B : ℂ)‖ ≤ diskDelta (n + 1) L) ∧
      TaylorRep U S M (F γ))
    (τ : Pos n → Bool) (j : Fin (n + 1)) (s : Pos n) :
    (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => k2F (𝕜 := ℂ) h (fun γ => F γ B w) τ j s) 0) ∧
    TaylorRep U S M (fun B w => k2F (𝕜 := ℂ) h (fun γ => F γ B w) τ j s) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hδ0 : 0 ≤ diskDelta (n + 1) L := (diskDelta_pos hd L).le
  set η : ℝ := 1 / (2000 * ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1))
  have hη_pos : 0 < η := by positivity
  have hη_eq : (16 * ((n + 1 : ℕ) : ℝ)) ^ L * diskDelta (n + 1) L = η := by
    unfold diskDelta η
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hpow_le : ∀ k ≤ L, (16 * ((n + 1 : ℕ) : ℝ)) ^ k * diskDelta (n + 1) L ≤ η := fun k hk => by
    rw [← hη_eq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hk) hδ0
  have hη_small : η ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ)) := by
    unfold η; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (36 : ℝ) ≤ (6 : ℝ) ^ (n + 1) :=
      (by norm_num : (36 : ℝ) = 6 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) hd)
    nlinarith
  have hη_2000 : η ≤ 1 / 2000 := by
    unfold η; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : (1 : ℝ) ≤ (6 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) := by nlinarith
    nlinarith
  have hfull := fullV_taylorRep hd hS (h + 1) F x (diskDelta (n + 1) L) hδ0
    ((hpow_le (h + 1) hhL).trans hη_small)
    (fun γ hγ => ⟨fun B hB => ⟨((hF γ hγ).1 B hB).1, ((hF γ hγ).1 B hB).2.1,
      ((hF γ hγ).1 B hB).2.2.1.trans (by norm_num), ((hF γ hγ).1 B hB).2.2.2⟩, (hF γ hγ).2⟩)
  have hchild := fun k : Fin (n + 1) =>
    fullV_taylorRep hd hS h (fun γ => F (k :: γ)) (fun γ => x (k :: γ)) (diskDelta (n + 1) L) hδ0
      ((hpow_le h (by omega)).trans hη_small)
      (fun γ hγ => ⟨fun B hB => ⟨((hF (k :: γ) (by simp [hγ])).1 B hB).1,
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.1,
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.1.trans (by norm_num),
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.2⟩, (hF (k :: γ) (by simp [hγ])).2⟩)
  have hden_ch : ∀ (k : Fin (n + 1)) (B : Finset (Pos n)), B ∈ U.powerset →
      (1 / 10 : ℝ) ≤ ‖(1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0)‖ := fun k B hB => by
    have hreal_ch := fullV_real_le_four_fifths hd h (fun γ => x (k :: γ) B)
      (fun γ hγ => ⟨((hF (k :: γ) (by simp [hγ])).1 B hB).2.1,
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.1⟩)
    have hpert := (fullV_complex_perturb hd h _ _ _ hδ0 ((hpow_le h (by omega)).trans hη_small)
      (fun γ hγ => ⟨((hF (k :: γ) (by simp [hγ])).1 B hB).2.1,
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.1.trans (by norm_num),
        ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.2⟩)).trans (hpow_le h (by omega))
    have h1 : ‖(1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ)‖ =
        1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [hreal_ch.2])]
    have htri : ((1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ)) -
        ((1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0)) =
        fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ) := by ring
    have hsub := norm_sub_norm_le ((1 : ℂ) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ))
      ((1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0))
    rw [h1, htri] at hsub; linarith [hreal_ch.2, hpert, hη_2000]
  have hhK_rep : ∀ (τ' : Pos n → Bool) (k : Fin (n + 1)),
      (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => hK (𝕜 := ℂ) h (fun γ => F γ B w) τ' k) 0) ∧
      TaylorRep U S M (fun B w => hK (𝕜 := ℂ) h (fun γ => F γ B w) τ' k) := fun τ' k => by
    have hd_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => (1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B w)) 0 :=
      fun B hB => analyticAt_const.sub ((hchild k).1 B hB)
    have hd_ne : ∀ B ∈ U.powerset, (1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0) ≠ 0 :=
      fun B hB h0 => by have := hden_ch k B hB; rw [h0, norm_zero] at this; linarith
    have hd_rep := (TaylorRep.const_indep 1).sub (fun _ _ => analyticAt_const) (hchild k).1 (hchild k).2
    unfold hK
    exact ⟨fun B hB => analyticAt_const.div (hd_an B hB) (hd_ne B hB),
      (TaylorRep.const_indep _).div hS (fun _ _ => analyticAt_const) hd_an hd_ne hd_rep⟩
  -- Denominator 2 nonzero at `w = 0` (same perturbation as `hK_k2F_disk`, at the single point `w = 0`).
  have hden2_ne : ∀ B ∈ U.powerset,
      (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B 0)) +
        fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B 0) *
          ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k ≠ 0 := by
    intro B hB
    -- Apply `hK_k2F_disk` on the singleton set `{0}`? Even simpler: use a constant function `fun _ => F γ B 0`!
    -- Actually `hK_k2F_disk` directly gives `DifferentiableOn` + bound, or we just repeat the 15-line lower bound!
    have hreal_fv := fullV_real_le_four_fifths hd (h + 1) (fun γ => x γ B)
      (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩)
    have hfull_pert := (fullV_complex_perturb hd (h + 1) _ (fun γ => x γ B) _ hδ0
      ((hpow_le (h + 1) hhL).trans hη_small)
      (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1.trans (by norm_num),
        ((hF γ hγ).1 B hB).2.2.2⟩)).trans (hpow_le (h + 1) hhL)
    have hhK_diff : ∀ k : Fin (n + 1),
        ‖hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k -
          (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ)‖ ≤ 50 * η := fun k => by
      have hreal_ch := fullV_real_le_four_fifths hd h (fun γ => x (k :: γ) B)
        (fun γ hγ => ⟨((hF (k :: γ) (by simp [hγ])).1 B hB).2.1,
          ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.1⟩)
      have hchild_pert := (fullV_complex_perturb hd h _ _ _ hδ0 ((hpow_le h (by omega)).trans hη_small)
        (fun γ hγ => ⟨((hF (k :: γ) (by simp [hγ])).1 B hB).2.1,
          ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.1.trans (by norm_num),
          ((hF (k :: γ) (by simp [hγ])).1 B hB).2.2.2⟩)).trans (hpow_le h (by omega))
      have hnum_eq : fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (Function.update τ s true (k :: δ))) =
          (fullV (𝕜 := ℝ) h (fun δ => bK (𝕜 := ℝ) (Function.update τ s true (k :: δ))) : ℂ) := by
        have hb : (fun δ => bK (𝕜 := ℂ) (Function.update τ s true (k :: δ))) =
            fun δ => ((bK (𝕜 := ℝ) (Function.update τ s true (k :: δ)) : ℝ) : ℂ) := by
          funext δ; cases Function.update τ s true (k :: δ) <;> simp [bK]
        rw [hb]; exact (k1_ofReal h _).1
      have hnum01 := fullV_real_mem01 hd h (fun δ => bK (𝕜 := ℝ) (Function.update τ s true (k :: δ)))
        (fun _ => bK_real_mem01 _)
      have hnum_le1 : ‖(1 : ℂ) - fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (Function.update τ s true (k :: δ)))‖ ≤ 1 := by
        rw [hnum_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [hnum01.2])]; linarith [hnum01.1]
      set a : ℂ := 1 - fullV (𝕜 := ℂ) h (fun δ => bK (𝕜 := ℂ) (Function.update τ s true (k :: δ)))
      set d1 : ℂ := 1 - fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0)
      set d0 : ℂ := ((1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℝ) : ℂ)
      have hd1_lb : (1 / 10 : ℝ) ≤ ‖d1‖ := hden_ch k B hB
      have hd1_ne : d1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hd1_lb; linarith
      have hd0_ne : d0 ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hreal_ch.2])
      have hdiff_eq : hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k -
          (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ) =
          a * (fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ)) /
            (d1 * d0) := by
        have hr0 : (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ) = a / d0 := by
          simp only [hK, a, d0, hnum_eq]; push_cast; rfl
        rw [hr0]; unfold hK; change a / d1 - a / d0 = _
        have hsub : d0 - d1 = fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0) -
            (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ) := by simp only [d0, d1]; push_cast; ring
        rw [← hsub]; field_simp [hd1_ne, hd0_ne]
      rw [hdiff_eq, norm_div, norm_mul, norm_mul]
      have hd0_norm : (1 / 5 : ℝ) ≤ ‖d0‖ := by
        have hpos : 0 < 1 - fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) := by linarith [hreal_ch.2]
        dsimp only [d0]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]; linarith [hreal_ch.2]
      have hden_prod : (1 / 50 : ℝ) ≤ ‖d1‖ * ‖d0‖ := by nlinarith
      rw [div_le_iff₀ (by linarith)]
      have hnum_b := (mul_le_of_le_one_left (norm_nonneg _) hnum_le1).trans hchild_pert
      calc ‖a‖ * ‖fullV (𝕜 := ℂ) h (fun γ => F (k :: γ) B 0) - (fullV (𝕜 := ℝ) h (fun γ => x (k :: γ) B) : ℂ)‖
          ≤ 50 * η * (1 / 50) := by linarith
        _ ≤ 50 * η * (‖d1‖ * ‖d0‖) := mul_le_mul_of_nonneg_left hden_prod (by positivity)
    set tv := fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B 0)
    set xv := fullV (𝕜 := ℝ) (h + 1) (fun γ => x γ B)
    set Pc := ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k
    set Pr : ℝ := ∏ k : Fin (n + 1), hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k
    have hPr_nn : 0 ≤ Pr := prod_nonneg fun k _ =>
      (abs_hK_real_le hd h (fun γ => x γ B) (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩) _ k).1
    have hPr_le : Pr ≤ (5 : ℝ) ^ (n + 1) := by
      calc Pr ≤ ∏ _k : Fin (n + 1), (5 : ℝ) :=
            prod_le_prod₀ (fun k _ => (abs_hK_real_le hd h _ (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩) _ k).1)
              (fun k _ => (abs_hK_real_le hd h _ (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩) _ k).2)
        _ = (5 : ℝ) ^ (n + 1) := by simp
    have hPdiff : ‖Pc - (Pr : ℂ)‖ ≤ 1 / 40 := by
      rw [show (Pr : ℂ) = ∏ k : Fin (n + 1), (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ) by
        simp only [Pr, Complex.ofReal_prod]]
      have hprod := norm_prod_sub_prod_le (univ : Finset (Fin (n + 1)))
        (fun k => hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k)
        (fun k => (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ))
        (M := 6) (δ := 50 * η) (by norm_num) (by positivity)
        (fun k _ => by
          have hk0 := abs_hK_real_le hd h (fun γ => x γ B)
            (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩) (Function.update τ s true) k
          have htri : hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k =
              (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ) +
              (hK (𝕜 := ℂ) h (fun γ => F γ B 0) (Function.update τ s true) k -
                (hK (𝕜 := ℝ) h (fun γ => x γ B) (Function.update τ s true) k : ℂ)) := by ring
          rw [htri]; refine (norm_add_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0.1]; linarith [hk0.2, hhK_diff k, hη_2000])
        (fun k _ => by
          have hk0 := abs_hK_real_le hd h (fun γ => x γ B)
            (fun γ hγ => ⟨((hF γ hγ).1 B hB).2.1, ((hF γ hγ).1 B hB).2.2.1⟩) (Function.update τ s true) k
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0.1]; linarith [hk0.2])
        (fun k _ => hhK_diff k)
      simp only [card_univ, Fintype.card_fin] at hprod
      have hsimp : ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) * (50 * η) = 1 / 40 := by
        unfold η
        have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : (6 : ℝ) ^ (n + 1) ≠ 0 := by positivity
        field_simp [hne1, hne2]
        norm_num
      linarith
    have hD0 : (1 / 5 : ℝ) ≤ (1 - xv) + xv * Pr := by
      have : 0 ≤ xv * Pr := mul_nonneg hreal_fv.1 hPr_nn; linarith [hreal_fv.2]
    have htv_le : ‖tv‖ ≤ 1 := by
      rw [show tv = (xv : ℂ) + (tv - (xv : ℂ)) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hreal_fv.1]; linarith [hreal_fv.2, hfull_pert, hη_2000]
    have hDdiff : ‖((1 - tv) + tv * Pc) - (((1 - xv) + xv * Pr : ℝ) : ℂ)‖ ≤ 1 / 20 := by
      rw [show ((1 - tv) + tv * Pc) - (((1 - xv) + xv * Pr : ℝ) : ℂ) =
          -(tv - (xv : ℂ)) + (tv - (xv : ℂ)) * (Pr : ℂ) + tv * (Pc - (Pr : ℂ)) by push_cast; ring]
      have h1 : ‖-(tv - (xv : ℂ))‖ ≤ η := by rw [norm_neg]; exact hfull_pert
      have h2 : ‖(tv - (xv : ℂ)) * (Pr : ℂ)‖ ≤ 1 / 2000 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hPr_nn]
        have h56 : (5 : ℝ) ^ (n + 1) ≤ (6 : ℝ) ^ (n + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hη5 : η * (5 : ℝ) ^ (n + 1) ≤ 1 / 2000 := by
          unfold η; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) * (5 : ℝ) ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * (6 : ℝ) ^ (n + 1) :=
            mul_le_mul (by linarith) h56 (by positivity) (by positivity)
          linarith
        exact (mul_le_mul hfull_pert hPr_le hPr_nn hη_pos.le).trans hη5
      have h3 : ‖tv * (Pc - (Pr : ℂ))‖ ≤ 1 / 40 := by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) htv_le).trans hPdiff
      exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) h3).trans (by linarith [h1, h2, hη_2000]))
    have hD0_norm : ‖(((1 - xv) + xv * Pr : ℝ) : ℂ)‖ = (1 - xv) + xv * Pr := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hsub := norm_sub_norm_le (((1 - xv) + xv * Pr : ℝ) : ℂ) ((1 - tv) + tv * Pc)
    rw [hD0_norm, norm_sub_rev] at hsub
    intro h0; change (1 - tv) + tv * Pc = 0 at h0; rw [h0] at hDdiff; rw [h0, norm_zero] at hsub; linarith
  -- Assemble numerator and denominator `TaylorRep`s for `k2F`.
  have h1full_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => 1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w)) 0 :=
    fun B hB => analyticAt_const.sub (hfull.1 B hB)
  have h1full_rep := (TaylorRep.const_indep 1).sub (fun _ _ => analyticAt_const) hfull.1 hfull.2
  have h1ch_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => 1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) B w)) 0 :=
    fun B hB => analyticAt_const.sub ((hchild j).1 B hB)
  have h1ch_rep := (TaylorRep.const_indep 1).sub (fun _ _ => analyticAt_const) (hchild j).1 (hchild j).2
  have h1ch_ne : ∀ B ∈ U.powerset, (1 : ℂ) - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) B 0) ≠ 0 :=
    fun B hB h0 => by have := hden_ch j B hB; rw [h0, norm_zero] at this; linarith
  have hfrac_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
      -(fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w) * (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w)) /
        (1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) B w)))) 0 :=
    fun B hB => (((hfull.1 B hB).mul (h1full_an B hB)).div (h1ch_an B hB) (h1ch_ne B hB)).neg
  have hfrac_rep := (((hfull.2.mul hfull.1 h1full_an h1full_rep).div hS
    (fun B hB => (hfull.1 B hB).mul (h1full_an B hB)) h1ch_an h1ch_ne h1ch_rep)).neg
  have hprod1_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
      ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (fun γ => F γ B w) τ k) 0 := fun B hB =>
    Finset.analyticAt_fun_prod _ fun k _ => (hhK_rep τ k).1 B hB
  have hprod1_rep := TaylorRep.finset_prod (univ.filter (· < j))
    (fun k B w => hK (𝕜 := ℂ) h (fun γ => F γ B w) τ k)
    (fun k _ => (hhK_rep τ k).1) (fun k _ => (hhK_rep τ k).2)
  have hprod2_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
      ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ B w) (Function.update τ s true) k) 0 := fun B hB =>
    Finset.analyticAt_fun_prod _ fun k _ => (hhK_rep (Function.update τ s true) k).1 B hB
  have hprod2_rep := TaylorRep.finset_prod univ
    (fun k B w => hK (𝕜 := ℂ) h (fun γ => F γ B w) (Function.update τ s true) k)
    (fun k _ => (hhK_rep (Function.update τ s true) k).1) (fun k _ => (hhK_rep (Function.update τ s true) k).2)
  have hnum_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
      -(fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w) * (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w)) /
        (1 - fullV (𝕜 := ℂ) h (fun γ => F (j :: γ) B w))) *
        ∏ k ∈ univ.filter (· < j), hK (𝕜 := ℂ) h (fun γ => F γ B w) τ k) 0 :=
    fun B hB => (hfrac_an B hB).mul (hprod1_an B hB)
  have hnum_rep := hfrac_rep.mul hfrac_an hprod1_an hprod1_rep
  have hden_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
      (1 - fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w)) +
        fullV (𝕜 := ℂ) (h + 1) (fun γ => F γ B w) *
          ∏ k : Fin (n + 1), hK (𝕜 := ℂ) h (fun γ => F γ B w) (Function.update τ s true) k) 0 :=
    fun B hB => (h1full_an B hB).add ((hfull.1 B hB).mul (hprod2_an B hB))
  have hden_rep := h1full_rep.add h1full_an (fun B hB => (hfull.1 B hB).mul (hprod2_an B hB))
    (hfull.2.mul hfull.1 hprod2_an hprod2_rep)
  unfold k2F
  exact ⟨fun B hB => (hnum_an B hB).div (hden_an B hB) (hden2_ne B hB),
    hnum_rep.div hS hnum_an hden_an hden2_ne hden_rep⟩

private lemma blkA_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L : ℕ} {U S : Finset (Pos n)} {M : ℕ}
    (hS : activePrefixes S ⊆ S) :
    ∀ (k : ℕ), k ≤ L → ∀ (F : Pos n → Finset (Pos n) → ℂ → ℂ) (x : Pos n → Finset (Pos n) → ℝ),
      (∀ γ, γ.length = k →
        (∀ B ∈ U.powerset, AnalyticAt ℂ (F γ B) 0 ∧ 0 ≤ x γ B ∧ x γ B ≤ 4 / 5 ∧
          ‖F γ B 0 - (x γ B : ℂ)‖ ≤ diskDelta (n + 1) L) ∧
        TaylorRep U S M (F γ)) →
      ∀ (τ : Pos n → Bool) (s : Pos n),
        (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => blkA (𝕜 := ℂ) k (fun γ => F γ B w) τ s) 0) ∧
        TaylorRep U S M (fun B w => blkA (𝕜 := ℂ) k (fun γ => F γ B w) τ s)
  | 0, _, _, _, _, _, s => by
      cases s <;> exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep _⟩
  | k + 1, hkL, _, _, _, _, [] =>
      ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  | k + 1, hkL, F, x, hF, τ, j :: s' => by
      have h1 := k2F_taylorRep hd k hkL hS F x hF τ j (j :: s')
      have h2 := blkA_taylorRep hd hS k (by omega) (fun γ => F (j :: γ)) (fun γ => x (j :: γ))
        (fun γ hγ => hF (j :: γ) (by simp [hγ])) (fun γ => τ (j :: γ)) s'
      exact ⟨fun B hB => (h1.1 B hB).mul (h2.1 B hB), h1.2.mul h1.1 h2.1 h2.2⟩

private lemma z4bA_gated_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) {r : Pos n} (hdvd : L ∣ r.length) (s : Pos n) :
    (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
      AnalyticAt ℂ (fun w => if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r s else 0) 0) ∧
    TaylorRep (SCShort.regRootsT0 L b T0) (anc r ∪ blockShell n L r) (2 * (n + 1) ^ L)
      (fun B w => if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r s else 0) := by
  set U := SCShort.regRootsT0 L b T0
  set S := anc r ∪ blockShell n L r
  have hS : activePrefixes S ⊆ S := activePrefixes_anc_union_blockShell r
  have hrad : 0 < 2 * diskRad (n + 1) L := by linarith [diskRad_pos hd L]
  have hov01 : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1 :=
    fun a pa h => ⟨(hov a pa h).1, (hov a pa h).2.trans (by norm_num)⟩
  let fShell : Pos n → Finset (Pos n) → ℂ → ℂ := fun γ B w =>
    if isRegOf L b T0 (maskSp L b T0 B) r = true then
      SCShort.z4f L b T0 (maskSp L b T0 B) st ov σ w (r ++ γ)
    else 0
  let xShell : Pos n → Finset (Pos n) → ℝ := fun γ B =>
    if isRegOf L b T0 (maskSp L b T0 B) r = true then
      z4f0 L b T0 (maskSp L b T0 B) st ov σ (T0.mx + 1) (r ++ γ)
    else 0
  have hP_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
      (isRegOf L b T0 (maskSp L b T0 B₁) r = true ↔
        isRegOf L b T0 (maskSp L b T0 B₂) r = true) := fun B₁ hB₁ B₂ hB₂ heq => by
    have hanc : B₁ ∩ anc r = B₂ ∩ anc r := by
      ext u; have := Finset.ext_iff.mp heq u
      simp only [S, mem_inter, mem_union] at this ⊢; tauto
    rw [isRegOf_maskSp_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc]
  have hfShell : ∀ γ, γ.length = L →
      (∀ B ∈ U.powerset, AnalyticAt ℂ (fShell γ B) 0 ∧ 0 ≤ xShell γ B ∧ xShell γ B ≤ 4 / 5 ∧
        ‖fShell γ B 0 - (xShell γ B : ℂ)‖ ≤ diskDelta (n + 1) L) ∧
      TaylorRep U S (2 * (n + 1) ^ L) (fShell γ) := by
    intro γ hγ
    have hdvd' : L ∣ (r ++ γ).length := by rw [List.length_append, hγ]; exact dvd_add hdvd dvd_rfl
    have hzrep := (z4fAux_taylorRep hd (b := b) hL T0 st ov hov01 σ (T0.mx + 1) (r ++ γ) hdvd' (by omega)).mono
      (anc_append_subset_blockShell r γ hγ.le) le_rfl
    refine ⟨fun B _ => ?_, TaylorRep.if_const _ hP_congr hzrep (TaylorRep.const_indep 0)⟩
    dsimp only [fShell, xShell]
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr]
      have hp := z4fAux_disk_props hd L b T0 (maskSp L b T0 B) st ov hov01 σ (T0.mx + 1) (r ++ γ)
      have hok := stoppedFn_piecesOK hL hb T0 (fun z => if z ∈ B then 1 else 0) (fun _ => 1) st
      have h45 := z4f0_shell_le_four_fifths hd T0 (maskSp L b T0 B) st hok ov hov σ (T0.mx + 1) hr γ hγ
      exact ⟨analyticAt_of_differentiableOn_ball hrad hp.1, h45.1, h45.2,
        hp.2 0 (Metric.mem_ball_self hrad)⟩
    · simp only [if_neg hr]
      exact ⟨analyticAt_const, le_rfl, by norm_num, by simp [(diskDelta_pos hd L).le]⟩
  have hblk := blkA_taylorRep hd hS L le_rfl fShell xShell hfShell (fun γ => σ (r ++ γ)) s
  have heq : ∀ B w, (if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r s else 0) =
      if isRegOf L b T0 (maskSp L b T0 B) r = true then
        (if parS σu σ r then 0 else blkA (𝕜 := ℂ) L (fun γ => fShell γ B w) (fun γ => σ (r ++ γ)) s)
      else 0 := by
    intro B w
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr, SCShort.z4bA, fShell]
    · simp only [if_neg hr]
  simp_rw [heq]
  by_cases hp : parS σu σ r = true
  · simp only [hp, ↓reduceIte, ite_self]
    exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun B hB => ?_, TaylorRep.if_const _ hP_congr hblk.2 (TaylorRep.const_indep 0)⟩
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr]; exact hblk.1 B hB
    · simp only [if_neg hr]; exact analyticAt_const

private lemma poisC_taylorRep {n : ℕ} {S_free : Finset (Pos n)} {U S : Finset (Pos n)} {M : ℕ}
    (W : hcΩ (tG n) S_free → Finset (Pos n) → ℂ → ℂ)
    (hWan : ∀ J, ∀ B ∈ U.powerset, AnalyticAt ℂ (W J B) 0)
    (hWrep : ∀ J, TaylorRep U S M (W J)) (I : Finset (Pos n)) (γ : Pos n) :
    (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => poisC (𝕜 := ℂ) (fun J => W J B w) I γ) 0) ∧
    TaylorRep U S M (fun B w => poisC (𝕜 := ℂ) (fun J => W J B w) I γ) := by
  let solver := poissonSolve (𝕜 := ℂ) (hcWt (tG n) S_free (fun _ => lamc (n + 1)))
    (hcAgree (tG n) S_free) S_free
  let eval (K : Finset (Pos n)) : (hcΩ (tG n) S_free → ℂ) →ₗ[ℂ] ℂ :=
    if hK : K ∈ indepSets (tG n) S_free then LinearMap.proj (R := ℂ) ⟨K, hK⟩ else 0
  let Lmap : (hcΩ (tG n) S_free → ℂ) →ₗ[ℂ] ℂ :=
    (eval (insert γ (I.erase γ)) - eval (I.erase γ)).comp solver
  have hL_eq : ∀ f : hcΩ (tG n) S_free → ℂ, poisC (𝕜 := ℂ) f I γ = ∑ J, Lmap (Pi.single J 1) * f J := by
    intro f
    have h1 : poisC (𝕜 := ℂ) f I γ = Lmap f := by
      simp only [Lmap, solver, eval, LinearMap.comp_apply, LinearMap.sub_apply, poisC, gExt]
      congr 1 <;> (split_ifs <;> rfl)
    have h2 : f = ∑ J : hcΩ (tG n) S_free, f J • Pi.single J (1 : ℂ) := by
      funext K; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1]
    conv_lhs => rw [h2]
    rw [map_sum]
    refine sum_congr rfl fun J _ => by rw [map_smul, smul_eq_mul, mul_comm]
  simp_rw [hL_eq]
  exact ⟨fun B hB => Finset.analyticAt_fun_sum univ fun J _ => analyticAt_const.mul (hWan J B hB),
    TaylorRep.finset_sum univ (fun J B w => Lmap (Pi.single J 1) * W J B w)
      (fun J _ B hB => analyticAt_const.mul (hWan J B hB))
      (fun J _ => (hWrep J).const_mul _)⟩

private lemma z4bC_gated_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) {r : Pos n} (hdvd : L ∣ r.length) (γ : Pos n) :
    (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
      AnalyticAt ℂ (fun w => if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bC L b T0 (maskSp L b T0 B) st ov σu σ w r γ else 0) 0) ∧
    TaylorRep (SCShort.regRootsT0 L b T0) (anc r ∪ blockShell n L r) (2 * (n + 1) ^ L)
      (fun B w => if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bC L b T0 (maskSp L b T0 B) st ov σu σ w r γ else 0) := by
  set U := SCShort.regRootsT0 L b T0
  set S := anc r ∪ blockShell n L r
  have hS : activePrefixes S ⊆ S := activePrefixes_anc_union_blockShell r
  have hrad : 0 < 2 * diskRad (n + 1) L := by linarith [diskRad_pos hd L]
  have hov01 : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 1 :=
    fun a pa h => ⟨(hov a pa h).1, (hov a pa h).2.trans (by norm_num)⟩
  let fShell : Pos n → Finset (Pos n) → ℂ → ℂ := fun u B w =>
    if isRegOf L b T0 (maskSp L b T0 B) r = true then
      SCShort.z4f L b T0 (maskSp L b T0 B) st ov σ w (r ++ u)
    else 0
  let xShell : Pos n → Finset (Pos n) → ℝ := fun u B =>
    if isRegOf L b T0 (maskSp L b T0 B) r = true then
      z4f0 L b T0 (maskSp L b T0 B) st ov σ (T0.mx + 1) (r ++ u)
    else 0
  have hP_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
      (isRegOf L b T0 (maskSp L b T0 B₁) r = true ↔
        isRegOf L b T0 (maskSp L b T0 B₂) r = true) := fun B₁ hB₁ B₂ hB₂ heq => by
    have hanc : B₁ ∩ anc r = B₂ ∩ anc r := by
      ext u; have := Finset.ext_iff.mp heq u
      simp only [S, mem_inter, mem_union] at this ⊢; tauto
    rw [isRegOf_maskSp_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc]
  have hfShell : ∀ u, u.length = L →
      (∀ B ∈ U.powerset, AnalyticAt ℂ (fShell u B) 0 ∧ 0 ≤ xShell u B ∧ xShell u B ≤ 4 / 5 ∧
        ‖fShell u B 0 - (xShell u B : ℂ)‖ ≤ diskDelta (n + 1) L) ∧
      TaylorRep U S (2 * (n + 1) ^ L) (fShell u) := by
    intro u hu
    have hdvd' : L ∣ (r ++ u).length := by rw [List.length_append, hu]; exact dvd_add hdvd dvd_rfl
    have hzrep := (z4fAux_taylorRep hd (b := b) hL T0 st ov hov01 σ (T0.mx + 1) (r ++ u) hdvd' (by omega)).mono
      (anc_append_subset_blockShell r u hu.le) le_rfl
    refine ⟨fun B _ => ?_, TaylorRep.if_const _ hP_congr hzrep (TaylorRep.const_indep 0)⟩
    dsimp only [fShell, xShell]
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr]
      have hp := z4fAux_disk_props hd L b T0 (maskSp L b T0 B) st ov hov01 σ (T0.mx + 1) (r ++ u)
      have hok := stoppedFn_piecesOK hL hb T0 (fun z => if z ∈ B then 1 else 0) (fun _ => 1) st
      have h45 := z4f0_shell_le_four_fifths hd T0 (maskSp L b T0 B) st hok ov hov σ (T0.mx + 1) hr u hu
      exact ⟨analyticAt_of_differentiableOn_ball hrad hp.1, h45.1, h45.2,
        hp.2 0 (Metric.mem_ball_self hrad)⟩
    · simp only [if_neg hr]
      exact ⟨analyticAt_const, le_rfl, by norm_num, by simp [(diskDelta_pos hd L).le]⟩
  have hfull := fullV_taylorRep hd hS L fShell xShell (diskDelta (n + 1) L)
    (diskDelta_pos hd L).le (diskDelta_full_le hd L)
    (fun u hu => ⟨fun B hB => ⟨((hfShell u hu).1 B hB).1, ((hfShell u hu).1 B hB).2.1,
      ((hfShell u hu).1 B hB).2.2.1.trans (by norm_num), ((hfShell u hu).1 B hB).2.2.2⟩,
      (hfShell u hu).2⟩)
  have hA := fun s => blkA_taylorRep hd hS L le_rfl fShell xShell hfShell (fun u => σ (r ++ u)) s
  have hW : ∀ J : hcΩ (tG n) (blkFree L (fun u => σ (r ++ u))),
      (∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => blkW (𝕜 := ℂ) L (fun u => fShell u B w)
        (fun u => σ (r ++ u)) J.1) 0) ∧
      TaylorRep U S (2 * (n + 1) ^ L) (fun B w => blkW (𝕜 := ℂ) L (fun u => fShell u B w)
        (fun u => σ (r ++ u)) J.1) := by
    intro J
    have hterm_an : ∀ s ∈ SC.Proj.leaves (PTree.full L : PTree n), ∀ B ∈ U.powerset,
        AnalyticAt ℂ (fun w => blkA (𝕜 := ℂ) L (fun u => fShell u B w) (fun u => σ (r ++ u)) s *
          (fShell s B w * (1 - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)) -
            bK (𝕜 := ℂ) (σ (r ++ s)))) 0 := fun s hs B hB =>
      ((hA s).1 B hB).mul (((((hfShell s ((mem_leaves_full_iff L s).mp hs)).1 B hB).1.mul
        analyticAt_const).sub analyticAt_const))
    have hterm_rep : ∀ s ∈ SC.Proj.leaves (PTree.full L : PTree n),
        TaylorRep U S (2 * (n + 1) ^ L) (fun B w =>
          blkA (𝕜 := ℂ) L (fun u => fShell u B w) (fun u => σ (r ++ u)) s *
          (fShell s B w * (1 - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)) -
            bK (𝕜 := ℂ) (σ (r ++ s)))) := fun s hs =>
      (hA s).2.mul (hA s).1
        (fun B hB => ((((hfShell s ((mem_leaves_full_iff L s).mp hs)).1 B hB).1.mul
          analyticAt_const).sub analyticAt_const))
        ((((hfShell s ((mem_leaves_full_iff L s).mp hs)).2.mul
          (fun B hB => ((hfShell s ((mem_leaves_full_iff L s).mp hs)).1 B hB).1)
          (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)).sub
          (fun B hB => ((hfShell s ((mem_leaves_full_iff L s).mp hs)).1 B hB).1.mul analyticAt_const)
          (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)))
    have hsum_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => ∑ s ∈ SC.Proj.leaves (PTree.full L : PTree n),
        blkA (𝕜 := ℂ) L (fun u => fShell u B w) (fun u => σ (r ++ u)) s *
          (fShell s B w * (1 - bK (𝕜 := ℂ) (parS false (blkSpin L (fun u => σ (r ++ u)) J.1) s)) -
            bK (𝕜 := ℂ) (σ (r ++ s)))) 0 := fun B hB =>
      Finset.analyticAt_fun_sum _ fun s hs => hterm_an s hs B hB
    have hsum_rep := TaylorRep.finset_sum _ _ hterm_an hterm_rep
    unfold blkW
    exact ⟨fun B hB => ((hfull.1 B hB).sub analyticAt_const).sub (hsum_an B hB),
      (hfull.2.sub hfull.1 (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)).sub
        (fun B hB => (hfull.1 B hB).sub analyticAt_const) hsum_an hsum_rep⟩
  have hpois := poisC_taylorRep (fun J B w => blkW (𝕜 := ℂ) L (fun u => fShell u B w)
    (fun u => σ (r ++ u)) J.1) (fun J => (hW J).1) (fun J => (hW J).2)
    (blkOcc L (fun u => σ (r ++ u))) γ
  have heq : ∀ B w, (if isRegOf L b T0 (maskSp L b T0 B) r = true then
        SCShort.z4bC L b T0 (maskSp L b T0 B) st ov σu σ w r γ else 0) =
      if isRegOf L b T0 (maskSp L b T0 B) r = true then
        (if parS σu σ r then 0 else poisC (𝕜 := ℂ) (S := blkFree L (fun u => σ (r ++ u)))
          (fun J => blkW (𝕜 := ℂ) L (fun u => fShell u B w)
          (fun u => σ (r ++ u)) J.1) (blkOcc L (fun u => σ (r ++ u))) γ)
      else 0 := by
    intro B w
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr, SCShort.z4bC, blkC, fShell]
    · simp only [if_neg hr]
  simp_rw [heq]
  by_cases hp : parS σu σ r = true
  · simp only [hp, ↓reduceIte, ite_self]
    exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun B hB => ?_, TaylorRep.if_const _ hP_congr hpois.2 (TaylorRep.const_indep 0)⟩
    by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
    · simp only [if_pos hr]; exact hpois.1 B hB
    · simp only [if_neg hr]; exact analyticAt_const

private lemma z4expQ_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) (a : Pos n) :
    ∀ (f : ℕ) (r : Pos n), r <+: a → L ∣ r.length →
      (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
        AnalyticAt ℂ (fun w => SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w f r a) 0) ∧
      TaylorRep (SCShort.regRootsT0 L b T0) (chainShell n L a) (2 * (n + 1) ^ L)
        (fun B w => SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w f r a)
  | 0, _, _, _ => ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  | f + 1, r, hpre, hdvd => by
      set U := SCShort.regRootsT0 L b T0
      set S := chainShell n L a
      by_cases heq : r = a
      · have hfn : ∀ B w, SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r a = 1 :=
          fun B w => by unfold SCShort.z4expQ; simp [heq]
        simp_rw [hfn]; exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 1⟩
      · by_cases hlen : r.length + L ≤ a.length
        · have hr_take : r = a.take r.length := by
            obtain ⟨t, ht⟩ := hpre; rw [← ht, List.take_left' rfl]
          have hS_sub : anc r ∪ blockShell n L r ⊆ S := by
            refine union_subset ((anc_subset_of_prefix hpre).trans (anc_subset_chainShell a)) ?_
            rw [hr_take]; exact blockShell_take_subset_chainShell a hpre.length_le
          have hA := z4bA_gated_taylorRep hd hL hb T0 st ov hov σu σ hdvd
            ((a.take (r.length + L)).drop r.length)
          have hA_rep := hA.2.mono hS_sub le_rfl
          have hdvd' : L ∣ (a.take (r.length + L)).length := by
            rw [List.length_take, min_eq_left hlen]; exact dvd_add hdvd dvd_rfl
          have hih := z4expQ_taylorRep hd hL hb T0 st ov hov σu σ a f (a.take (r.length + L))
            (List.take_prefix _ a) hdvd'
          have hfn : ∀ B w, SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r a =
              (if isRegOf L b T0 (maskSp L b T0 B) r = true then
                  SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r
                    ((a.take (r.length + L)).drop r.length) else 0) *
                SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w f (a.take (r.length + L)) a := by
            intro B w; conv_lhs => unfold SCShort.z4expQ
            simp only [heq, ↓reduceIte, hpre, hlen, true_and, and_true]
            split_ifs <;> ring
          simp_rw [hfn]
          exact ⟨fun B hB => (hA.1 B hB).mul (hih.1 B hB), hA_rep.mul hA.1 hih.1 hih.2⟩
        · have hfn : ∀ B w, SCShort.z4expQ L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r a = 0 :=
            fun B w => by unfold SCShort.z4expQ; simp [heq, hlen]
          simp_rw [hfn]; exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩

private lemma z4expC_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    ∀ (f : ℕ) (r : Pos n), r <+: z → L ∣ r.length →
      (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
        AnalyticAt ℂ (fun w => SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w f r z) 0) ∧
      TaylorRep (SCShort.regRootsT0 L b T0) (chainShell n L z) (2 * (n + 1) ^ L)
        (fun B w => SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w f r z)
  | 0, _, _, _ => ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  | f + 1, r, hpre, hdvd => by
      set U := SCShort.regRootsT0 L b T0
      set S := chainShell n L z
      have hr_take : r = z.take r.length := by
        obtain ⟨t, ht⟩ := hpre; rw [← ht, List.take_left' rfl]
      have hanc_sub : anc r ⊆ S := (anc_subset_of_prefix hpre).trans (anc_subset_chainShell z)
      have hS_sub : anc r ∪ blockShell n L r ⊆ S :=
        union_subset hanc_sub (hr_take ▸ blockShell_take_subset_chainShell z hpre.length_le)
      have hP_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
          (isRegOf L b T0 (maskSp L b T0 B₁) r = true ↔
            isRegOf L b T0 (maskSp L b T0 B₂) r = true) := fun B₁ hB₁ B₂ hB₂ heq => by
        have hanc : B₁ ∩ anc r = B₂ ∩ anc r := by
          ext u; have := Finset.ext_iff.mp heq u
          simp only [mem_inter] at this ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, hanc_sub h2⟩).1, h2⟩,
            fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, hanc_sub h2⟩).1, h2⟩⟩
        rw [isRegOf_maskSp_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc]
      -- Non-regular branch (gated by `isRegOf = false`).
      have hnr_rep : TaylorRep U S (2 * (n + 1) ^ L) (fun B _ =>
          if isRegOf L b T0 (maskSp L b T0 B) r = false then
            (lC (actT b T0 (maskSp L b T0 B) st) σu σ r (z.drop r.length) : ℂ)
          else 0) := by
        refine TaylorRep.const _ fun B₁ hB₁ B₂ hB₂ heq => ?_
        have hanc : B₁ ∩ anc r = B₂ ∩ anc r := by
          ext u; have := Finset.ext_iff.mp heq u
          simp only [mem_inter] at this ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, hanc_sub h2⟩).1, h2⟩,
            fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, hanc_sub h2⟩).1, h2⟩⟩
        have hr_eq := isRegOf_maskSp_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc
        rw [hr_eq]
        split_ifs with hnr
        · have hnr1 : isRegOf L b T0 (maskSp L b T0 B₁) r = false := hr_eq.trans hnr
          have hsub := actT_sub_eq_of_isRegOf_false hL (mem_powerset.mp hB₁) (mem_powerset.mp hB₂)
            st hdvd hanc hnr1
          unfold lC; rw [hsub]
        · rfl
      -- Regular branch.
      by_cases hlt : z.length < r.length + L
      · have hC := z4bC_gated_taylorRep hd hL hb T0 st ov hov σu σ hdvd (z.drop r.length)
        have hfn : ∀ B w, SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r z =
            if isRegOf L b T0 (maskSp L b T0 B) r = true then
              (if isRegOf L b T0 (maskSp L b T0 B) r = true then
                SCShort.z4bC L b T0 (maskSp L b T0 B) st ov σu σ w r (z.drop r.length) else 0)
            else if isRegOf L b T0 (maskSp L b T0 B) r = false then
              (lC (actT b T0 (maskSp L b T0 B) st) σu σ r (z.drop r.length) : ℂ) else 0 := by
          intro B w; conv_lhs => unfold SCShort.z4expC
          rw [if_pos hpre]
          cases hreg : isRegOf L b T0 (maskSp L b T0 B) r <;> simp [hlt]
        simp_rw [hfn]
        refine ⟨fun B hB => ?_, TaylorRep.if_const _ hP_congr (hC.2.mono hS_sub le_rfl) hnr_rep⟩
        by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
        · have h1 := hC.1 B hB; simpa only [if_pos hr] using h1
        · simp only [if_neg hr]; exact analyticAt_const
      · by_cases hov_hit : ov.map Prod.fst = some (z.take (r.length + L))
        · have hfn : ∀ B w, SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r z =
              if isRegOf L b T0 (maskSp L b T0 B) r = true then 0
              else if isRegOf L b T0 (maskSp L b T0 B) r = false then
                (lC (actT b T0 (maskSp L b T0 B) st) σu σ r (z.drop r.length) : ℂ) else 0 := by
            intro B w; conv_lhs => unfold SCShort.z4expC
            rw [if_pos hpre]
            cases hreg : isRegOf L b T0 (maskSp L b T0 B) r <;> simp [hlt, hov_hit]
          simp_rw [hfn]
          exact ⟨fun _ _ => analyticAt_const,
            TaylorRep.if_const _ hP_congr (TaylorRep.const_indep 0) hnr_rep⟩
        · have hA := z4bA_gated_taylorRep hd hL hb T0 st ov hov σu σ hdvd
            ((z.take (r.length + L)).drop r.length)
          have hdvd' : L ∣ (z.take (r.length + L)).length := by
            rw [List.length_take, min_eq_left (by omega)]; exact dvd_add hdvd dvd_rfl
          have hih := z4expC_taylorRep hd hL hb T0 st ov hov σu σ z f (z.take (r.length + L))
            (List.take_prefix _ z) hdvd'
          have hprod_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w =>
              (if isRegOf L b T0 (maskSp L b T0 B) r = true then
                SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r
                  ((z.take (r.length + L)).drop r.length) else 0) *
              SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w f (z.take (r.length + L)) z) 0 :=
            fun B hB => (hA.1 B hB).mul (hih.1 B hB)
          have hprod_rep := (hA.2.mono hS_sub le_rfl).mul hA.1 hih.1 hih.2
          have hfn : ∀ B w, SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w (f + 1) r z =
              if isRegOf L b T0 (maskSp L b T0 B) r = true then
                (if isRegOf L b T0 (maskSp L b T0 B) r = true then
                  SCShort.z4bA L b T0 (maskSp L b T0 B) st ov σu σ w r
                    ((z.take (r.length + L)).drop r.length) else 0) *
                SCShort.z4expC L b T0 (maskSp L b T0 B) st ov σu σ w f (z.take (r.length + L)) z
              else if isRegOf L b T0 (maskSp L b T0 B) r = false then
                (lC (actT b T0 (maskSp L b T0 B) st) σu σ r (z.drop r.length) : ℂ) else 0 := by
            intro B w; conv_lhs => unfold SCShort.z4expC
            rw [if_pos hpre]
            cases hreg : isRegOf L b T0 (maskSp L b T0 B) r <;> simp [hlt, hov_hit]
          simp_rw [hfn]
          refine ⟨fun B hB => ?_, TaylorRep.if_const _ hP_congr hprod_rep hnr_rep⟩
          by_cases hr : isRegOf L b T0 (maskSp L b T0 B) r = true
          · have h1 := hprod_an B hB; simpa only [if_pos hr] using h1
          · simp only [if_neg hr]; exact analyticAt_const

lemma z4C_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (st : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → 0 ≤ pa ∧ pa ≤ 4 / 5)
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
      AnalyticAt ℂ (fun w => SCShort.z4C L b T0 (maskSp L b T0 B) st ov σu σ w z) 0) ∧
    TaylorRep (SCShort.regRootsT0 L b T0) (chainShell n L z) (2 * (n + 1) ^ L)
      (fun B w => SCShort.z4C L b T0 (maskSp L b T0 B) st ov σu σ w z) := by
  set U := SCShort.regRootsT0 L b T0
  set S := chainShell n L z
  have hE := z4expC_taylorRep hd hL hb T0 st ov hov σu σ z (z.length + 1) [] List.nil_prefix (dvd_zero L)
  have hP_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
      (z ∈ SC.Proj.nodes (actT b T0 (maskSp L b T0 B₁) st) ↔
        z ∈ SC.Proj.nodes (actT b T0 (maskSp L b T0 B₂) st)) := fun B₁ hB₁ B₂ hB₂ heq => by
    have hanc : B₁ ∩ anc z = B₂ ∩ anc z := by
      ext u; have := Finset.ext_iff.mp heq u; simp only [mem_inter] at this ⊢
      exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, anc_subset_chainShell z h2⟩).1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, anc_subset_chainShell z h2⟩).1, h2⟩⟩
    exact actT_mem_nodes_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) st hanc
  unfold SCShort.z4C
  refine ⟨fun B hB => ?_, TaylorRep.if_const _ hP_congr hE.2 (TaylorRep.const_indep 0)⟩
  by_cases hm : z ∈ SC.Proj.nodes (actT b T0 (maskSp L b T0 B) st)
  · simp only [if_pos hm]; exact hE.1 B hB
  · simp only [if_neg hm]; exact analyticAt_const

lemma z4K_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (ω : ℝ) (g : Option ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1)) (st : Pos n → Bool)
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    let Sg := match g with | none => ∅ | some g0 => anc (k4a L Bbuf ω g0 J)
    (∀ B ∈ (SCShort.regRootsT0 L b T0).powerset,
      AnalyticAt ℂ (fun w => SCShort.z4K L b Bbuf ω g T0 J (maskSp L b T0 B) st σu σ w z) 0) ∧
    TaylorRep (SCShort.regRootsT0 L b T0) (chainShell n L z ∪ Sg) (2 * (n + 1) ^ L)
      (fun B w => SCShort.z4K L b Bbuf ω g T0 J (maskSp L b T0 B) st σu σ w z) := by
  dsimp only
  set U := SCShort.regRootsT0 L b T0
  cases g with
  | none =>
    simp only [union_empty, SCShort.z4K]
    exact z4C_taylorRep hd hL hb T0 st none (fun _ _ h => by cases h) σu σ z
  | some g0 =>
    set S := chainShell n L z ∪ anc (k4a L Bbuf ω g0 J)
    have hC0 := z4C_taylorRep hd hL hb T0 st none (fun _ _ h => by cases h) σu σ z
    have hCc := z4C_taylorRep hd hL hb T0 st (some (k4a L Bbuf ω g0 J, pN n))
      (fun _ _ h => by cases h; exact pN_le_four_fifths hd) σu σ z
    have hk4_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
        SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B₁ p = true) =
        SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B₂ p = true) :=
      fun B₁ hB₁ B₂ hB₂ heq => by
        have hanc : B₁ ∩ anc (k4a L Bbuf ω g0 J) = B₂ ∩ anc (k4a L Bbuf ω g0 J) := by
          ext u; have := Finset.ext_iff.mp heq u
          simp only [S, mem_inter, mem_union] at this ⊢; tauto
        exact k4case2_maskSp_congr ω g0 T0 J (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc
    have heq : ∀ B w, SCShort.z4K L b Bbuf ω (some g0) T0 J (maskSp L b T0 B) st σu σ w z =
        if SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B p = true) = .a then 0
        else if SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B p = true) = .c then
          SCShort.z4C L b T0 (maskSp L b T0 B) st (some (k4a L Bbuf ω g0 J, pN n)) σu σ w z
        else SCShort.z4C L b T0 (maskSp L b T0 B) st none σu σ w z := by
      intro B w; unfold SCShort.z4K; dsimp only
      cases SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B p = true) <;> simp
    simp_rw [heq]
    refine ⟨fun B hB => ?_, ?_⟩
    · by_cases h1 : SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B p = true) = .a
      · simp only [if_pos h1]; exact analyticAt_const
      · by_cases h2 : SC.Phi.K4.k4case2 L b Bbuf ω g0 T0 J (fun p => maskSp L b T0 B p = true) = .c
        · simp only [if_neg h1, if_pos h2]; exact hCc.1 B hB
        · simp only [if_neg h1, if_neg h2]; exact hC0.1 B hB
    · refine TaylorRep.if_const _ (fun B₁ hB₁ B₂ hB₂ h => by rw [hk4_congr B₁ hB₁ B₂ hB₂ h])
        (TaylorRep.const_indep 0) ?_
      exact TaylorRep.if_const _ (fun B₁ hB₁ B₂ hB₂ h => by rw [hk4_congr B₁ hB₁ B₂ hB₂ h])
        (hCc.2.mono subset_union_left le_rfl) (hC0.2.mono subset_union_left le_rfl)

lemma z4U_taylorRep {n : ℕ} (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (ω : ℝ) (g : ℕ) (T0 : PTree n) (J : ℕ → Fin (n + 1)) (st : Pos n → Bool)
    (σu : Bool) (σ : Pos n → Bool) :
    TaylorRep (SCShort.regRootsT0 L b T0) (chainShell n L (k4a L Bbuf ω g J)) (2 * (n + 1) ^ L)
      (fun B w => SCShort.z4U L b Bbuf ω g T0 J (maskSp L b T0 B) st σu σ w) := by
  set U := SCShort.regRootsT0 L b T0
  set a := k4a L Bbuf ω g J
  set S := chainShell n L a
  have hrad : 0 < 2 * diskRad (n + 1) L := by linarith [diskRad_pos hd L]
  have hnil_sub : anc ([] : Pos n) ⊆ S := (anc_subset_of_prefix List.nil_prefix).trans (anc_subset_chainShell a)
  have hf0_rep := (z4fAux_taylorRep hd (b := b) hL T0 st none (fun _ _ h => by cases h) σ (T0.mx + 1) []
    (dvd_zero L) (by omega)).mono hnil_sub le_rfl
  have hf0_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun w => SCShort.z4f L b T0 (maskSp L b T0 B) st none σ w []) 0 :=
    fun B _ => analyticAt_of_differentiableOn_ball hrad
      (z4fAux_disk_props hd L b T0 (maskSp L b T0 B) st none (fun _ _ h => by cases h) σ (T0.mx + 1) []).1
  have hfc_rep := (z4fAux_taylorRep hd (b := b) hL T0 st (some (a, pN n))
    (fun _ _ h => by cases h; exact ⟨(pN_le_four_fifths hd).1, (pN_le_four_fifths hd).2.trans (by norm_num)⟩)
    σ (T0.mx + 1) [] (dvd_zero L) (by omega)).mono hnil_sub le_rfl
  have hfc_an : ∀ B ∈ U.powerset, AnalyticAt ℂ
      (fun w => SCShort.z4f L b T0 (maskSp L b T0 B) st (some (a, pN n)) σ w []) 0 :=
    fun B _ => analyticAt_of_differentiableOn_ball hrad
      (z4fAux_disk_props hd L b T0 (maskSp L b T0 B) st (some (a, pN n))
        (fun _ _ h => by cases h; exact ⟨(pN_le_four_fifths hd).1, (pN_le_four_fifths hd).2.trans (by norm_num)⟩)
        σ (T0.mx + 1) []).1
  have hQ := z4expQ_taylorRep hd hL hb T0 st (some (a, pN n))
    (fun _ _ h => by cases h; exact pN_le_four_fifths hd) σu σ a (a.length + 1) [] List.nil_prefix (dvd_zero L)
  have hk4_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B₁ p = true) =
      SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B₂ p = true) :=
    fun B₁ hB₁ B₂ hB₂ heq => by
      have hanc : B₁ ∩ anc a = B₂ ∩ anc a := by
        ext u; have := Finset.ext_iff.mp heq u; simp only [mem_inter] at this ⊢
        exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, anc_subset_chainShell a h2⟩).1, h2⟩,
          fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, anc_subset_chainShell a h2⟩).1, h2⟩⟩
      exact k4case2_maskSp_congr ω g T0 J (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc
  have hcase_a : TaylorRep U S (2 * (n + 1) ^ L) (fun B w =>
      SCShort.z4f L b T0 (maskSp L b T0 B) st none σ w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σ [] : ℂ)) :=
    (hf0_rep.mul hf0_an (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)).sub
      (fun B hB => (hf0_an B hB).mul analyticAt_const) (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)
  have hcase_c : TaylorRep U S (2 * (n + 1) ^ L) (fun B w =>
      (SCShort.z4f L b T0 (maskSp L b T0 B) st none σ w [] -
        SCShort.z4f L b T0 (maskSp L b T0 B) st (some (a, pN n)) σ w []) * ((1 - bv σu : ℝ) : ℂ) +
      SCShort.z4Q L b T0 (maskSp L b T0 B) st (some (a, pN n)) σu σ w a * (yT (pN n) σu σ a : ℂ)) :=
    ((hf0_rep.sub hf0_an hfc_an hfc_rep).mul (fun B hB => (hf0_an B hB).sub (hfc_an B hB))
      (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)).add
      (fun B hB => ((hf0_an B hB).sub (hfc_an B hB)).mul analyticAt_const)
      (fun B hB => (hQ.1 B hB).mul analyticAt_const)
      (hQ.2.mul hQ.1 (fun _ _ => analyticAt_const) (TaylorRep.const_indep _))
  have heq : (fun B w => SCShort.z4U L b Bbuf ω g T0 J (maskSp L b T0 B) st σu σ w) =
      fun B w =>
        if SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B p = true) = .a then
          SCShort.z4f L b T0 (maskSp L b T0 B) st none σ w [] * ((1 - bv σu : ℝ) : ℂ) - (sp σ [] : ℂ)
        else if SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B p = true) = .c then
          (SCShort.z4f L b T0 (maskSp L b T0 B) st none σ w [] -
            SCShort.z4f L b T0 (maskSp L b T0 B) st (some (a, pN n)) σ w []) * ((1 - bv σu : ℝ) : ℂ) +
          SCShort.z4Q L b T0 (maskSp L b T0 B) st (some (a, pN n)) σu σ w a * (yT (pN n) σu σ a : ℂ)
        else 0 := by
    funext B w; unfold SCShort.z4U
    cases SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => maskSp L b T0 B p = true) <;> simp [a]
  rw [heq]
  exact TaylorRep.if_const _ (fun B₁ hB₁ B₂ hB₂ h => by rw [hk4_congr B₁ hB₁ B₂ hB₂ h]) hcase_a
    (TaylorRep.if_const _ (fun B₁ hB₁ B₂ hB₂ h => by rw [hk4_congr B₁ hB₁ B₂ hB₂ h])
      hcase_c (TaylorRep.const_indep 0))

end Z4TaylorRep

/-! ## 3. `D8.change` and `Masks.Inspects` for all 5 channels -/

section ChangeInspects

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => plan hd Q ε h

/-- `ρ`-independent per-order trie length slope. -/
def inspectSlope (d L : ℕ) : ℕ := (4 + d) * (2 * d ^ L) + 2

/-- Order-0 test-length base for request `a`. -/
def inspectBase (L : Plan d) (x : Instc d) (a : D8.Request x) : ℕ :=
  let r := a.inc.1
  let K := L.block
  (D5.header x a.recd a.inc).length + (D5.window L x a.path a.recd.base r).length + 4 +
    (4 + d) *
      match r.ch with
      | .fore => 1
      | .stop => (D5.stopGap a.recd.base r.pos + 1) * (2 * d ^ K.Lblk + 1)
      | _ =>
        ((D4.mainLeg r).length + 1) * (2 * d ^ K.Lblk + 1) +
          ((r.alt.map Prod.fst).getD 0 + 1) + ((r.legs[1]?.map List.length).getD 0 + 1)

include hd in
private lemma d_eq_succ'' : d - 1 + 1 = d := by omega

/-- Convert a `TaylorRep` bound on `D8.change` into `P25.Masks.Inspects`. -/
private lemma inspects_of_taylorRep (η : Ω L₀ p x) (a : D8.Request x)
    {S : D8.Mask d} {P₀ : ℕ}
    (hS : (activePrefixes S).card ≤ P₀)
    (hrep : TaylorRep (D8.roots L₀ x a) S (2 * (d - 1 + 1) ^ (D0.layout hd ε).Lblk)
      (fun B v => D8.change L₀ p x η a B v)) (b : ℕ) :
    P25.Masks.Inspects L₀ p x η a b
      ((D5.header x a.recd a.inc).length + (D5.window L₀ x a.path a.recd.base a.inc.1).length + 4 +
        (4 + d) * P₀ + inspectSlope d (D0.layout hd ε).Lblk * b) := by
  obtain ⟨k, Δ, f, hΔ, hf⟩ := hrep b
  refine ⟨k, fun i => S ∪ Δ i, f, fun i => ?_, hf⟩
  simp only [P25.testLength, D8.address, D5.rdEnc, D5.address, D6.charge, Nat.unpair_pair,
    List.length_map, List.length_append, D8.lowBits, List.length_cons, List.length_nil,
    D5.tally, List.length_replicate]
  have htrie := trie_length_le_activePrefixes (S ∪ Δ i) (1 + a.inc.1.rho + 1)
  have hap : (activePrefixes (S ∪ Δ i)).card ≤ P₀ + b * (2 * d ^ (D0.layout hd ε).Lblk) := by
    refine (card_activePrefixes_union_le S (Δ i)).trans (Nat.add_le_add hS ?_)
    have h1 := hΔ i
    rwa [show (d - 1 + 1) ^ (D0.layout hd ε).Lblk = d ^ (D0.layout hd ε).Lblk by rw [d_eq_succ'' hd]] at h1
  rw [show 4 + (d - 1 + 1) = 4 + d by omega] at htrie
  have htrie' : (D5.trie ∅ (S ∪ Δ i) ∅ (1 + a.inc.1.rho + 1) []).length ≤
      (4 + d) * P₀ + (4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) * b + 1 := by
    calc (D5.trie ∅ (S ∪ Δ i) ∅ (1 + a.inc.1.rho + 1) []).length
        ≤ (4 + d) * (activePrefixes (S ∪ Δ i)).card + 1 := htrie
      _ ≤ (4 + d) * (P₀ + b * (2 * d ^ (D0.layout hd ε).Lblk)) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hap) 1
      _ = (4 + d) * P₀ + (4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) * b + 1 := by ring
  unfold inspectSlope
  have hmul : (4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) * b + b ≤
      ((4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) + 2) * b := by
    calc _ = ((4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) + 1) * b := by ring
      _ ≤ ((4 + d) * (2 * d ^ (D0.layout hd ε).Lblk) + 2) * b := Nat.mul_le_mul_right b (by omega)
  omega

private lemma wordOf_take_isSome {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (T : SCCutsPre.Cut V (n + 1)) :
    ∀ (p : Pos n) (γ : List (Fin (n + 1 + 1))) (k : ℕ),
      (CompT11.wordOf T γ p).isSome = true → (CompT11.wordOf T γ (p.take k)).isSome = true
  | [], _, _, _ => by simp [CompT11.wordOf]
  | j :: p', γ, 0, _ => by simp [CompT11.wordOf]
  | j :: p', γ, k + 1, h => by
      simp only [CompT11.wordOf, List.take_succ_cons] at h ⊢
      cases hs : CompT11.slotOf T γ j with
      | none => simp [hs] at h
      | some i => simp only [hs, Option.bind_some] at h ⊢; exact wordOf_take_isSome T p' (γ ++ [i]) k h

private lemma arm_isSome_of_layLab_isSome {d : ℕ} (x : Instc d) (D : D8.SlotD x.V d)
    {γ : Pos (d - 1)} (h : (CompT11.layLab D.c γ).isSome = true) :
    (D8.arm x D γ).isSome = true := by
  have hw : (CompT11.wordOf D.c [] γ).isSome = true := by
    unfold CompT11.layLab at h; simpa using h
  have hall : ∀ k ∈ List.range (γ.length + 1), (CompT11.layLab D.c (γ.take k)).isSome = true := by
    intro k _; unfold CompT11.layLab; simp [wordOf_take_isSome D.c γ [] k hw]
  have hmapM : ∀ (l : List (Option x.V)), (∀ o ∈ l, o.isSome = true) → (l.mapM id).isSome = true := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons o t ih =>
      intro ho
      cases ho0 : o with
      | none => have := ho none (ho0 ▸ List.mem_cons_self); simp at this
      | some v =>
        obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp (ih fun x hx => ho x (List.mem_cons_of_mem _ hx))
        simp [List.mapM_cons, hvs]
  have h1 : (((List.range (γ.length + 1)).map fun k => CompT11.layLab D.c (γ.take k)).mapM id).isSome = true :=
    hmapM _ fun o ho => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ho; exact hall k hk
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp h1
  simp [D8.arm, SCShort.armOf, hvs]

/-- `D8.output` preserves `TaylorRep` when `pins` comes from `D8.terminals ... (some (maskSp B, 0))`. -/
private lemma output_taylorRep (η : Ω L₀ p x) (a : D8.Request x)
    {z : Pos (d - 1)} {S : D8.Mask d}
    (hz_sub : anc z ⊆ S)
    (hrem_sub : ∀ γ : Pos (d - 1), (CompT11.layLab (D8.tree x a).c γ).isSome = true →
      D8.arm x (D8.tree x a) γ = a.inc.1.legs[1]? → anc γ ⊆ S)
    {M : ℕ} (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → D8.Mask d → ℂ → ℂ)
    (hRan : ∀ s, ∀ B ∈ (D8.roots L₀ x a).powerset, AnalyticAt ℂ (R s B) 0)
    (hRrep : ∀ s, TaylorRep (D8.roots L₀ x a) S M (R s)) :
    let K := D6.Grid L₀ p x
    let D := D8.tree x a
    (∀ B ∈ (D8.roots L₀ x a).powerset,
      AnalyticAt ℂ (fun v => D8.output L₀ p x η a.inc.1 D
        (D8.terminals x K D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z pm
        (fun s => R s B v)) 0) ∧
    TaylorRep (D8.roots L₀ x a) S M (fun B v =>
      D8.output L₀ p x η a.inc.1 D
        (D8.terminals x K D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z pm
        (fun s => R s B v)) := by
  dsimp only
  set K := D6.Grid L₀ p x
  set D := D8.tree x a
  set U := D8.roots L₀ x a
  let pins : D8.Mask d → D8.Mask d := fun B =>
    D8.terminals x K D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))
  let TB : D8.Mask d → Finset x.V := fun B =>
    ((pins B).filter fun γ => γ ≠ [] ∧ γ.dropLast = z).image (D8.zVD D)
  -- `TB B` depends only on `B ∩ anc z`, hence only on `B ∩ S`.
  have hT_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S → TB B₁ = TB B₂ := by
    intro B₁ hB₁ B₂ hB₂ heq
    have hanc : B₁ ∩ anc z = B₂ ∩ anc z := by
      ext u; have := Finset.ext_iff.mp heq u; simp only [mem_inter] at this ⊢
      exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, hz_sub h2⟩).1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, hz_sub h2⟩).1, h2⟩⟩
    dsimp only [TB]; congr 1; ext γ
    simp only [mem_filter, pins, D8.terminals, D8.layout]
    refine and_congr_left fun ⟨hne, hdl⟩ => and_congr_left fun _ => ?_
    refine shortAt_mem_leaves_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) fun u hu hune => ?_
    have huz : u ∈ anc z := by
      rw [mem_anc]
      have hlen : u.length ≤ z.length := by
        have hlt := prefix_length_lt hu hune
        have hdl_len : γ.dropLast.length = γ.length - 1 := List.length_dropLast
        rw [hdl] at hdl_len; omega
      have hpre : u <+: γ.take z.length := List.prefix_take_iff.mpr ⟨hu, hlen⟩
      have htake_eq : γ.take z.length = z := by
        have hdl_eq : γ.dropLast = γ.take (γ.length - 1) := List.dropLast_eq_take
        have hlen_z : z.length = γ.length - 1 := by rw [← hdl, List.length_dropLast]
        rw [hlen_z, ← hdl_eq, hdl]
      rwa [htake_eq] at hpre
    have := Finset.ext_iff.mp hanc u
    simpa only [mem_inter, huz, and_true] using this
  -- Factoring out `c` from `k8Rt`, `k8Field`, and `Bmat`.
  let y := D8.zVD D z
  let Qz := SC.Cover.incTags x.P.GS y
  let f := D8.fqT y
  let u := D8.cube L₀ p x η
  let ρ := D8.phase L₀ p x η
  have hfactor_field : ∀ (B : D8.Mask d) (q : D8.Dart x) (c : ℂ),
      @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c) (D8.WqT K y (TB B)) f q u =
      c * @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => 1) (D8.WqT K y (TB B)) f q u := by
    intro B q c; unfold SCCube.k8Field; split_ifs <;> ring
  have hfactor_Bmat : ∀ (B : D8.Mask d) (q e : D8.Dart x) (c : ℂ),
      SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c)
        (D8.WqT K y (TB B)) f) () q e u =
      c * SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => 1)
        (D8.WqT K y (TB B)) f) () q e u := by
    intro B q e c
    unfold SCCube.Bmat SCCube.pderiv
    let g0 : ℝ → ℂ := fun t =>
      @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => (1 : ℂ)) (D8.WqT K y (TB B)) f q
        (Function.update u e t)
    have hfn : (fun t : ℝ => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => c)
        (D8.WqT K y (TB B)) f q (Function.update u e t)) = fun t => c * g0 t := by
      funext t; dsimp only [g0]; unfold SCCube.k8Field; split_ifs <;> ring
    rw [hfn, deriv_const_mul_field]; ring
  change (∀ B ∈ U.powerset, AnalyticAt ℂ (fun v => D8.output L₀ p x η a.inc.1 D (pins B) z pm
      (fun s => R s B v)) 0) ∧
    TaylorRep U S M (fun B v => D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v))
  cases hch : a.inc.1.ch with
  | fore =>
    have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) = 0 :=
      fun B v => by unfold D8.output; simp only [hch]
    simp_rw [hfn]; exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  | stop =>
    have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) = 0 :=
      fun B v => by unfold D8.output; simp only [hch]
    simp_rw [hfn]; exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
  | phys =>
    let coeff : D8.Mask d → ℂ := fun B =>
      ∏ q ∈ Qz, ((SCCube.Lq (D8.WqT K y (TB B)) f q (u q) : ℝ) : ℂ)
    have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) =
        R pm B v * coeff B := by
      intro B v; unfold D8.output; simp only [hch]
      unfold SCCube.k8Rt; dsimp only [coeff, Qz, y, TB, pins, f, u]
      rw [Complex.ofReal_prod]
    simp_rw [hfn]
    have hc_rep : TaylorRep U S M (fun B _ => coeff B) :=
      TaylorRep.const coeff fun B₁ hB₁ B₂ hB₂ h => by simp only [coeff, hT_congr B₁ hB₁ B₂ hB₂ h]
    exact ⟨fun B hB => (hRan pm B hB).mul analyticAt_const,
      (hRrep pm).mul (hRan pm) (fun _ _ => analyticAt_const) hc_rep⟩
  | aux =>
    let q := D4.undart x (a.inc.1.phase.getD 0)
    let coeff : D8.Mask d → ℂ := fun B =>
      (ρ q - 1) * SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
        (fun _ => 1) (D8.WqT K y (TB B)) f) () q q u
    have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) =
        R pm B v * coeff B := by
      intro B v; unfold D8.output; simp only [hch]
      dsimp only [coeff, q, ρ, Qz, y, TB, pins, f, u]
      change (ρ q - 1) * SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
        (fun _ => R pm B v) (D8.WqT K y (TB B)) f) () q q u = _
      rw [hfactor_Bmat]; ring
    simp_rw [hfn]
    have hc_rep : TaylorRep U S M (fun B _ => coeff B) :=
      TaylorRep.const coeff fun B₁ hB₁ B₂ hB₂ h => by simp only [coeff, hT_congr B₁ hB₁ B₂ hB₂ h]
    exact ⟨fun B hB => (hRan pm B hB).mul analyticAt_const,
      (hRrep pm).mul (hRan pm) (fun _ _ => analyticAt_const) hc_rep⟩
  | mat =>
    rcases hio : a.inc.1.matIO.getD (0, 0) with ⟨a0, b0⟩
    let q := D4.undart x a0
    let e := D4.undart x b0
    by_cases he : e ∈ Qz
    · let coeff : D8.Mask d → ℂ := fun B =>
        ρ q * D8.matrixW L₀ p x η q * SCCube.Bmat (fun _ : Unit =>
          @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => 1) (D8.WqT K y (TB B)) f) () q e u
      have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) =
          R pm B v * coeff B := by
        intro B v; unfold D8.output; simp only [hch, hio]
        change ρ q * D8.matrixW L₀ p x η q *
          (if e ∈ Qz then SCCube.Bmat (fun _ : Unit => @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
            (fun _ => R pm B v) (D8.WqT K y (TB B)) f) () q e u else _) = _
        rw [if_pos he, hfactor_Bmat]; dsimp only [coeff]; ring
      simp_rw [hfn]
      have hc_rep : TaylorRep U S M (fun B _ => coeff B) :=
        TaylorRep.const coeff fun B₁ hB₁ B₂ hB₂ h => by simp only [coeff, hT_congr B₁ hB₁ B₂ hB₂ h]
      exact ⟨fun B hB => (hRan pm B hB).mul analyticAt_const,
        (hRrep pm).mul (hRan pm) (fun _ _ => analyticAt_const) hc_rep⟩
    · let Prem : D8.Mask d → Prop := fun B =>
        ∃ γ ∈ pins B, D8.occEdgeD D γ = e ∧ D8.arm x D γ = a.inc.1.legs[1]?
      have hPrem_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
          (Prem B₁ ↔ Prem B₂) := by
        intro B₁ hB₁ B₂ hB₂ heq
        have hstep : ∀ B₁' ∈ U.powerset, ∀ B₂' ∈ U.powerset, B₁' ∩ S = B₂' ∩ S →
            Prem B₁' → Prem B₂' := by
          rintro B₁' hB₁' B₂' hB₂' heq' ⟨γ, hγ_pin, hγ_e, hγ_arm⟩
          refine ⟨γ, ?_, hγ_e, hγ_arm⟩
          dsimp only [pins, D8.terminals, D8.layout] at hγ_pin ⊢
          simp only [mem_filter] at hγ_pin ⊢
          have hγ_sub : anc γ ⊆ S := hrem_sub γ hγ_pin.2 hγ_arm
          refine ⟨?_, hγ_pin.2⟩
          refine (shortAt_mem_leaves_congr (mem_powerset.mp hB₁') (mem_powerset.mp hB₂')
            fun u hu _ => ?_).mp hγ_pin.1
          have := Finset.ext_iff.mp heq' u
          have huS : u ∈ S := hγ_sub (mem_anc.mpr hu)
          simpa only [mem_inter, huS, and_true] using this
        exact ⟨hstep B₁ hB₁ B₂ hB₂ heq, hstep B₂ hB₂ B₁ hB₁ heq.symm⟩
      let coeff : D8.Mask d → ℂ := fun B =>
        ρ q * D8.matrixW L₀ p x η q *
          (-((deriv K.hProm (u e) : ℝ) : ℂ)) *
          @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz (fun _ => 1) (D8.WqT K y (TB B)) f q u
      have hc_rep : TaylorRep U S M (fun B _ => coeff B) :=
        TaylorRep.const coeff fun B₁ hB₁ B₂ hB₂ h => by simp only [coeff, hT_congr B₁ hB₁ B₂ hB₂ h]
      have hdiff_an : ∀ B ∈ U.powerset,
          AnalyticAt ℂ (fun v => (R (Function.update pm e true) B v - R (Function.update pm e false) B v) *
            coeff B) 0 :=
        fun B hB => ((hRan _ B hB).sub (hRan _ B hB)).mul analyticAt_const
      have hdiff_rep := ((hRrep (Function.update pm e true)).sub
          (hRan (Function.update pm e true)) (hRan (Function.update pm e false))
          (hRrep (Function.update pm e false))).mul
        (fun B hB => (hRan (Function.update pm e true) B hB).sub (hRan (Function.update pm e false) B hB))
        (fun _ _ => analyticAt_const) hc_rep
      have hfn : ∀ B v, D8.output L₀ p x η a.inc.1 D (pins B) z pm (fun s => R s B v) =
          if Prem B then
            (R (Function.update pm e true) B v - R (Function.update pm e false) B v) * coeff B
          else 0 := by
        intro B v; unfold D8.output; simp only [hch, hio]
        change ρ q * D8.matrixW L₀ p x η q *
          (if e ∈ Qz then _ else if Prem B then
            (-((deriv K.hProm (u e) : ℝ) : ℂ)) *
              @SCCube.k8Field (D8.Dart x) _ D8.ordVV Qz
                (fun _ => R (Function.update pm e true) B v - R (Function.update pm e false) B v)
                (D8.WqT K y (TB B)) f q u
          else 0) = _
        rw [if_neg he]; dsimp only [coeff]
        by_cases hp : Prem B
        · simp only [if_pos hp]; rw [hfactor_field]; ring
        · simp only [if_neg hp, mul_zero]
      simp_rw [hfn]
      refine ⟨fun B hB => ?_, TaylorRep.if_const Prem hPrem_congr hdiff_rep (TaylorRep.const_indep 0)⟩
      by_cases hp : Prem B
      · simp only [if_pos hp]; exact hdiff_an B hB
      · simp only [if_neg hp]; exact analyticAt_const

private lemma nodes_shortAt_subset {n : ℕ} (b : ℕ) : ∀ (T : PTree n) (sp : Pos n → Bool),
    SC.Proj.nodes (shortAt b T sp) ⊆ SC.Proj.nodes T
  | .leaf, _ => by simp [shortAt]
  | .node c, sp => by
      intro z hz
      rw [mem_nodes_iff_sub_node] at hz ⊢
      obtain ⟨ch, hch⟩ := hz
      unfold shortAt at hch
      split_ifs at hch
      · have hcap : ∀ (r : ℕ) (t : PTree n) (w : Pos n) (c0 : Fin (n + 1) → PTree n),
            (cap r t).sub w = some (.node c0) → ∃ c', t.sub w = some (.node c') := by
          intro r; induction r with
          | zero => intro t w c0 hw; rw [cap_zero] at hw; cases w <;> simp [PTree.sub] at hw
          | succ r ihr =>
            intro t w c0 hw; cases t with
            | leaf => rw [cap_leaf] at hw; cases w <;> simp [PTree.sub] at hw
            | node ch0 =>
              rw [cap_node] at hw; cases w with
              | nil => exact ⟨ch0, rfl⟩
              | cons j w' => simp only [PTree.sub] at hw ⊢; exact ihr (ch0 j) w' c0 hw
        exact hcap (b + 1) (.node c) z ch hch
      · cases z with
        | nil => exact ⟨c, rfl⟩
        | cons j z' =>
          simp only [PTree.sub] at hch ⊢
          have hmem : z' ∈ SC.Proj.nodes (shortAt b (c j) (fun δ => sp (j :: δ))) := by
            rw [mem_nodes_iff_sub_node]; exact ⟨ch, hch⟩
          rw [← mem_nodes_iff_sub_node]
          exact nodes_shortAt_subset b (c j) (fun δ => sp (j :: δ)) hmem

/-- Unified inspection lemma for `.phys`, `.aux`, and `.mat` channels. -/
private lemma short_change_inspects (η : Ω L₀ p x) (a : D8.Request x) (hw : x.P.live a.path)
    (hshort : a.inc.1.ch ≠ .fore ∧ a.inc.1.ch ≠ .stop) (b : ℕ) :
    P25.Masks.Inspects L₀ p x η a b
      ((D5.header x a.recd a.inc).length + (D5.window L₀ x a.path a.recd.base a.inc.1).length + 4 +
        (4 + d) * (((D4.mainLeg a.inc.1).length + 1) * (2 * d ^ (D0.layout hd ε).Lblk + 1) +
          ((a.inc.1.alt.map Prod.fst).getD 0 + 1) +
          ((a.inc.1.legs[1]?.map List.length).getD 0 + 1)) +
        inspectSlope d (D0.layout hd ε).Lblk * b) := by
  classical
  let K := D0.layout hd ε
  let D := D8.tree x a
  let U := D8.roots L₀ x a
  have hd' : 2 ≤ (d - 1) + 1 := by omega
  have hL : 1 ≤ K.Lblk := le_trans (by decide) (Lblk_ge_eight hd ε)
  have hb : 2 ≤ K.bblk := bblk_ge_two hd ε
  have hω : 0 ≤ K.omegaK4 := omegaK4_nonneg hd ε h
  have hkinj : KidsInj D.c := slot_kidsInj hd x a.path hw a.idx a.inc.1.rho
  have hat_eq : ∀ s : D8.Deform d, D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho s =
      ∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) D s),
        if D8.arm x D z = some (D4.mainLeg a.inc.1) then
          D8.endpoint x a.path a.inc.1 fun g =>
            D8.output L₀ p x η a.inc.1 D (D8.terminals x (D6.Grid L₀ p x) D s) z
              (D8.status L₀ p x a.path η a.idx)
              (D8.heat x (D6.Grid L₀ p x) D s (D8.terminals x (D6.Grid L₀ p x) D s)
                (D6.observed x L₀ p η.1).spin g z)
        else 0 := fun s => by
    unfold D8.atDepth
    cases hc : a.inc.1.ch with
    | fore => exact absurd hc hshort.1
    | stop => exact absurd hc hshort.2
    | phys => rfl
    | aux => rfl
    | mat => rfl
  by_cases hex : ∃ z₀ ∈ SC.Proj.nodes (D8.T0D D), D8.arm x D z₀ = some (D4.mainLeg a.inc.1)
  · obtain ⟨z₀, hz₀_mem, hz₀_arm⟩ := hex
    have hz₀_len : z₀.length ≤ (D4.mainLeg a.inc.1).length := by
      have := arm_length_eq x D hz₀_arm; omega
    let altAnc : D8.Mask d := match a.inc.1.alt with
      | none => ∅
      | some (g0, _) => anc (k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J)
    let remAnc : D8.Mask d :=
      match a.inc.1.legs[1]? with
      | none => ∅
      | some leg1 =>
        if hrem : ∃ γ₁ : Pos (d - 1), D8.arm x D γ₁ = some leg1 then anc hrem.choose else ∅
    let S : D8.Mask d := chainShell (d - 1) K.Lblk z₀ ∪ altAnc ∪ remAnc
    have halt_card : (activePrefixes altAnc).card ≤ (a.inc.1.alt.map Prod.fst).getD 0 + 1 := by
      cases ha : a.inc.1.alt with
      | none => simp [altAnc, ha, activePrefixes_empty]
      | some gp =>
        rcases gp with ⟨g0, s0⟩
        simp only [altAnc, ha, Option.map_some, Option.getD_some, activePrefixes_anc]
        exact (card_anc_le _).trans (Nat.add_le_add_right (k4a_length_le hL hω D.J) 1)
    have hrem_card : (activePrefixes remAnc).card ≤ (a.inc.1.legs[1]?.map List.length).getD 0 + 1 := by
      cases hl : a.inc.1.legs[1]? with
      | none => simp [remAnc, hl, activePrefixes_empty]
      | some leg1 =>
        simp only [remAnc, hl, Option.map_some, Option.getD_some]
        split_ifs with hrem
        · rw [activePrefixes_anc]
          have hlen := arm_length_eq x D hrem.choose_spec
          exact (card_anc_le _).trans (by omega)
        · rw [activePrefixes_empty]; simp
    have hS_card : (activePrefixes S).card ≤
        ((D4.mainLeg a.inc.1).length + 1) * (2 * d ^ K.Lblk + 1) +
          ((a.inc.1.alt.map Prod.fst).getD 0 + 1) +
          ((a.inc.1.legs[1]?.map List.length).getD 0 + 1) := by
      simp only [S, activePrefixes_union]
      refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) hrem_card)
      refine Nat.add_le_add ?_ halt_card
      refine (card_activePrefixes_chainShell_le hd' K.Lblk z₀).trans ?_
      rw [show (d - 1 + 1) ^ K.Lblk = d ^ K.Lblk by rw [d_eq_succ'' hd]]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hz₀_len 1)
    refine inspects_of_taylorRep hd Q ε h p x η a (S := S) hS_card ?_ b
    have hheat_clean : ∀ (B : D8.Mask d) (g : Option ℕ) (pm : D8.Dart x → Bool) (v : ℂ),
        D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
          (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
          (D6.observed x L₀ p η.1).spin g z₀ pm =
        SCShort.z4K K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
          (maskSp K.Lblk K.bblk (D8.T0D D) B)
          (marksClean x D (fun e => if e.2 = D8.zVD D z₀ then false else pm e))
          (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
          (D8.sigTD D (D6.observed x L₀ p η.1).spin) v z₀ *
          (SC.Proj.trD (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
            (D8.sigTD D (D6.observed x L₀ p η.1).spin) z₀ : ℂ) := by
      intro B g pm v
      unfold D8.heat
      refine congrArg (· * _) ?_
      exact z4K_congr_st K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
        (maskSp K.Lblk K.bblk (D8.T0D D) B) _ _
        (promAt_marks_eq_clean x (D6.Grid L₀ p x) D _ _)
        (actT_marks_eq_clean x (D6.Grid L₀ p x) D _ 0 _) _ _ v z₀
    have hheat_rep : ∀ (g : Option ℕ) (hg : g = none ∨ ∃ s, a.inc.1.alt = some (g.getD 0, s)),
        ∀ (pm : D8.Dart x → Bool),
        (∀ B ∈ U.powerset, AnalyticAt ℂ (fun v => D8.heat x (D6.Grid L₀ p x) D
          (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
          (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
          (D6.observed x L₀ p η.1).spin g z₀ pm) 0) ∧
        TaylorRep U S (2 * (d - 1 + 1) ^ K.Lblk) (fun B v => D8.heat x (D6.Grid L₀ p x) D
          (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
          (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
          (D6.observed x L₀ p η.1).spin g z₀ pm) := by
      intro g hg pm
      simp_rw [hheat_clean]
      cases g with
      | none =>
        have hK := z4K_taylorRep hd' (Bbuf := K.Bbuf) hL hb K.omegaK4 none (D8.T0D D) D.J
          (marksClean x D (fun e => if e.2 = D8.zVD D z₀ then false else pm e))
          (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
          (D8.sigTD D (D6.observed x L₀ p η.1).spin) z₀
        exact ⟨fun B hB => (hK.1 B hB).mul analyticAt_const,
          (hK.2.mono (by simp only [union_empty]; exact subset_union_left.trans subset_union_left)
            le_rfl).mul hK.1 (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)⟩
      | some g0 =>
        rcases hg with h0 | ⟨s, hs⟩
        · cases h0
        · simp only [Option.getD_some] at hs
          have hEq : altAnc = anc (k4a K.Lblk K.Bbuf K.omegaK4 g0 D.J) := by simp [altAnc, hs]
          have hK := z4K_taylorRep hd' (Bbuf := K.Bbuf) hL hb K.omegaK4 (some g0) (D8.T0D D) D.J
            (marksClean x D (fun e => if e.2 = D8.zVD D z₀ then false else pm e))
            (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
            (D8.sigTD D (D6.observed x L₀ p η.1).spin) z₀
          exact ⟨fun B hB => (hK.1 B hB).mul analyticAt_const,
            (hK.2.mono (by dsimp only; rw [← hEq]; exact subset_union_left) le_rfl).mul
              hK.1 (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)⟩
    have hout_rep : ∀ (g : Option ℕ) (hg : g = none ∨ ∃ s, a.inc.1.alt = some (g.getD 0, s)),
        (∀ B ∈ U.powerset, AnalyticAt ℂ (fun v => D8.output L₀ p x η a.inc.1 D
          (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
          (D8.status L₀ p x a.path η a.idx)
          (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
            (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
            (D6.observed x L₀ p η.1).spin g z₀ pm)) 0) ∧
        TaylorRep U S (2 * (d - 1 + 1) ^ K.Lblk) (fun B v => D8.output L₀ p x η a.inc.1 D
          (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
          (D8.status L₀ p x a.path η a.idx)
          (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
            (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
            (D6.observed x L₀ p η.1).spin g z₀ pm)) := by
      intro g hg
      refine output_taylorRep hd Q ε h p x η a
        ((anc_subset_chainShell z₀).trans (subset_union_left.trans subset_union_left))
        (fun γ hγ_lab hγ => ?_) (D8.status L₀ p x a.path η a.idx) _
        (fun pm => (hheat_rep g hg pm).1) (fun pm => (hheat_rep g hg pm).2)
      cases hl : a.inc.1.legs[1]? with
      | none =>
        have hsome := arm_isSome_of_layLab_isSome x D hγ_lab
        rw [hl] at hγ; rw [hγ] at hsome; cases hsome
      | some leg1 =>
        rw [hl] at hγ
        have hrem : ∃ γ₁ : Pos (d - 1), D8.arm x D γ₁ = some leg1 := ⟨γ, hγ⟩
        have huniq : γ = hrem.choose := arm_injective hd x hkinj hγ hrem.choose_spec
        have hre : remAnc = anc hrem.choose := by simp only [remAnc, hl, dif_pos hrem]
        rw [huniq, ← hre]; exact subset_union_right
    have hend_rep :
        (∀ B ∈ U.powerset, AnalyticAt ℂ (fun v => D8.endpoint x a.path a.inc.1 fun g =>
          D8.output L₀ p x η a.inc.1 D
            (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
            (D8.status L₀ p x a.path η a.idx)
            (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
              (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
              (D6.observed x L₀ p η.1).spin g z₀ pm)) 0) ∧
        TaylorRep U S (2 * (d - 1 + 1) ^ K.Lblk) (fun B v => D8.endpoint x a.path a.inc.1 fun g =>
          D8.output L₀ p x η a.inc.1 D
            (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
            (D8.status L₀ p x a.path η a.idx)
            (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
              (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
              (D6.observed x L₀ p η.1).spin g z₀ pm)) := by
      unfold D8.endpoint
      cases halt : a.inc.1.alt with
      | none => exact hout_rep none (Or.inl rfl)
      | some hp =>
        dsimp only
        have h1 := hout_rep (some hp.1) (Or.inr ⟨hp.2, halt⟩)
        have h0 := hout_rep none (Or.inl rfl)
        by_cases hs : D8.successor x a.path a.inc.1 = true
        · simp only [if_pos hs]
          by_cases hpos : hp.2 = true
          · simp only [if_pos hpos]
            exact ⟨fun B hB => (h1.1 B hB).sub (h0.1 B hB), h1.2.sub h1.1 h0.1 h0.2⟩
          · simp only [if_neg hpos]
            exact ⟨fun B hB => ((h1.1 B hB).sub (h0.1 B hB)).neg, (h1.2.sub h1.1 h0.1 h0.2).neg⟩
        · simp only [if_neg hs]; exact ⟨fun _ _ => analyticAt_const, TaylorRep.const_indep 0⟩
    have hnode_congr : ∀ B₁ ∈ U.powerset, ∀ B₂ ∈ U.powerset, B₁ ∩ S = B₂ ∩ S →
        (z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B₁)) ↔
          z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B₂))) :=
      fun B₁ hB₁ B₂ hB₂ heq => by
        have hz_sub : anc z₀ ⊆ S := (anc_subset_chainShell z₀).trans (subset_union_left.trans subset_union_left)
        have hanc : B₁ ∩ anc z₀ = B₂ ∩ anc z₀ := by
          ext u; have := Finset.ext_iff.mp heq u; simp only [mem_inter] at this ⊢
          exact ⟨fun ⟨h1, h2⟩ => ⟨(this.mp ⟨h1, hz_sub h2⟩).1, h2⟩,
            fun ⟨h1, h2⟩ => ⟨(this.mpr ⟨h1, hz_sub h2⟩).1, h2⟩⟩
        exact shortAt_mem_nodes_congr (mem_powerset.mp hB₁) (mem_powerset.mp hB₂) hanc
    have hch_eq : (fun B v => D8.change L₀ p x η a B v) =
        fun B v => (if z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B)) then
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D
                (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
                (D8.status L₀ p x a.path η a.idx)
                (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
                  (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
                  (D6.observed x L₀ p η.1).spin g z₀ pm)
          else 0) - D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none := by
      funext B v; unfold D8.change
      refine congrArg (· - _) ?_
      rw [hat_eq]
      change (∑ z ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B)),
          if D8.arm x D z = some (D4.mainLeg a.inc.1) then
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D
                (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z
                (D8.status L₀ p x a.path η a.idx)
                (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
                  (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
                  (D6.observed x L₀ p η.1).spin g z pm)
          else 0) = _
      by_cases hm : z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B))
      · rw [if_pos hm, Finset.sum_eq_single z₀]
        · rw [if_pos hz₀_arm]
        · intro z _ hne; rw [if_neg fun h' => hne (arm_injective hd x hkinj h' hz₀_arm)]
        · intro hnot; exact absurd hm hnot
      · rw [if_neg hm]
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [if_neg fun h' => hm (arm_injective hd x hkinj h' hz₀_arm ▸ hz)]
    rw [hch_eq]
    have hif_an : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun v =>
        if z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B)) then
          D8.endpoint x a.path a.inc.1 fun g =>
            D8.output L₀ p x η a.inc.1 D
              (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0))) z₀
              (D8.status L₀ p x a.path η a.idx)
              (fun pm => D8.heat x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v))
                (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, 0)))
                (D6.observed x L₀ p η.1).spin g z₀ pm)
        else 0) 0 := fun B hB => by
      by_cases hm : z₀ ∈ SC.Proj.nodes (shortAt K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B))
      · simp only [if_pos hm]; exact hend_rep.1 B hB
      · simp only [if_neg hm]; exact analyticAt_const
    exact (TaylorRep.if_const _ hnode_congr hend_rep.2 (TaylorRep.const_indep 0)).sub
      hif_an (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)
  · push Not at hex
    have hzero : (fun B v => D8.change L₀ p x η a B v) = fun _ _ => 0 := by
      funext B v; unfold D8.change; dsimp only; rw [hat_eq, hat_eq]
      have h1 : (∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) D (some (D8.stopped L₀ x a B, v))),
          if D8.arm x D z = some (D4.mainLeg a.inc.1) then
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D
                (D8.terminals x (D6.Grid L₀ p x) D (some (D8.stopped L₀ x a B, v))) z
                (D8.status L₀ p x a.path η a.idx)
                (D8.heat x (D6.Grid L₀ p x) D (some (D8.stopped L₀ x a B, v))
                  (D8.terminals x (D6.Grid L₀ p x) D (some (D8.stopped L₀ x a B, v)))
                  (D6.observed x L₀ p η.1).spin g z)
          else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => if_neg (hex z (nodes_shortAt_subset K.bblk (D8.T0D D) _ hz))
      have h2 : (∑ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L₀ p x) D none),
          if D8.arm x D z = some (D4.mainLeg a.inc.1) then
            D8.endpoint x a.path a.inc.1 fun g =>
              D8.output L₀ p x η a.inc.1 D
                (D8.terminals x (D6.Grid L₀ p x) D none) z
                (D8.status L₀ p x a.path η a.idx)
                (D8.heat x (D6.Grid L₀ p x) D none
                  (D8.terminals x (D6.Grid L₀ p x) D none)
                  (D6.observed x L₀ p η.1).spin g z)
          else 0) = 0 :=
        Finset.sum_eq_zero fun z hz => if_neg (hex z hz)
      rw [h1, h2, sub_self]
    refine inspects_of_taylorRep hd Q ε h p x η a (S := ∅) (by simp [activePrefixes_empty]) ?_ b
    rw [hzero]; exact TaylorRep.const_indep 0

/-- Main inspection theorem: `D8.change` satisfies `Masks.Inspects` with `ρ`-independent slope
`inspectSlope d (D0.layout hd ε).Lblk` for all 5 row channels and all orders `b`. -/
theorem change_inspects (η : Ω L₀ p x) (a : D8.Request x) (hw : x.P.live a.path) (b : ℕ) :
    P25.Masks.Inspects L₀ p x η a b
      (inspectBase L₀ x a + inspectSlope d (D0.layout hd ε).Lblk * b) := by
  let K := D0.layout hd ε
  let D := D8.tree x a
  let U := D8.roots L₀ x a
  have hd' : 2 ≤ (d - 1) + 1 := by omega
  have hL : 1 ≤ K.Lblk := le_trans (by decide) (Lblk_ge_eight hd ε)
  have hb : 2 ≤ K.bblk := bblk_ge_two hd ε
  have hω : 0 ≤ K.omegaK4 := omegaK4_nonneg hd ε h
  have hrad : 0 < 2 * diskRad (d - 1 + 1) K.Lblk := by linarith [diskRad_pos hd' K.Lblk]
  unfold inspectBase
  cases hch : a.inc.1.ch with
  | fore =>
    simp only [hch]
    refine inspects_of_taylorRep hd Q ε h p x η a (S := anc []) (P₀ := 1)
      (by rw [activePrefixes_anc]; exact card_anc_le []) ?_ b
    let st0 := marksClean x D (D8.status L₀ p x a.path η a.idx)
    have hch_eq : (fun B v => D8.change L₀ p x η a B v) =
        fun B v => if (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx then 0
        else -(D8.vacancy L₀ p x a.path η a.inc.1.pos *
          SCShort.z4DO_f K.Lblk K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B) st0
            (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v) := by
      funext B v
      unfold D8.change D8.atDepth; simp only [hch]
      by_cases hst : (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx = true
      · simp only [if_pos hst, sub_self]
      · simp only [if_neg hst]
        have hcon := z4DO_f_congr_st K.Lblk K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B)
          (D8.marks x D (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v)) ∪
            D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx)) st0
          (promAt_marks_eq_clean x (D6.Grid L₀ p x) D _ _)
          (actT_marks_eq_clean x (D6.Grid L₀ p x) D _ v _)
          (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v
        change D8.vacancy L₀ p x a.path η a.inc.1.pos *
            ((D6.atDepth x a.path L₀ (D6.observed x L₀ p η.1) a.idx a.inc.1.rho : ℂ) -
              SCShort.z4DO_f K.Lblk K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B)
                (D8.marks x D (D8.terminals x (D6.Grid L₀ p x) D (some (maskSp K.Lblk K.bblk (D8.T0D D) B, v)) ∪
                  D8.terminals x (D6.Grid L₀ p x) D none) (D8.status L₀ p x a.path η a.idx))
                (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v) -
          D8.vacancy L₀ p x a.path η a.inc.1.pos *
            (D6.atDepth x a.path L₀ (D6.observed x L₀ p η.1) a.idx a.inc.1.rho : ℂ) = _
        rw [hcon]; ring
    rw [hch_eq]
    by_cases hst : (D6.actual x a.path L₀ (D6.observed x L₀ p η.1).status).stat a.idx = true
    · simp only [if_pos hst]; exact TaylorRep.const_indep 0
    · simp only [if_neg hst]
      have hf := z4fAux_taylorRep hd' (b := K.bblk) hL (D8.T0D D) st0 none (fun _ _ h => by cases h)
        (D8.sigTD D (D6.observed x L₀ p η.1).redraw) ((D8.T0D D).mx + 1) [] (dvd_zero _) (by omega)
      have hfan : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun v =>
          SCShort.z4f K.Lblk K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B) st0 none
            (D8.sigTD D (D6.observed x L₀ p η.1).redraw) v []) 0 :=
        fun B _ => analyticAt_of_differentiableOn_ball hrad
          (z4fAux_disk_props hd' K.Lblk K.bblk (D8.T0D D) (maskSp K.Lblk K.bblk (D8.T0D D) B) st0 none
            (fun _ _ h => by cases h) (D8.sigTD D (D6.observed x L₀ p η.1).redraw) ((D8.T0D D).mx + 1) []).1
      unfold SCShort.z4DO_f
      exact ((hf.sub hfan (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)).const_mul _).neg
  | stop =>
    simp only [hch]
    let g := D5.stopGap a.recd.base a.inc.1.pos
    let ka := k4a K.Lblk K.Bbuf K.omegaK4 g D.J
    have hka_len : ka.length ≤ g := k4a_length_le hL hω D.J
    have hcard : (activePrefixes (chainShell (d - 1) K.Lblk ka)).card ≤
        (g + 1) * (2 * d ^ K.Lblk + 1) := by
      refine (card_activePrefixes_chainShell_le hd' K.Lblk ka).trans ?_
      rw [show (d - 1 + 1) ^ K.Lblk = d ^ K.Lblk by rw [d_eq_succ'' hd]]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hka_len 1)
    refine inspects_of_taylorRep hd Q ε h p x η a (S := chainShell (d - 1) K.Lblk ka) hcard ?_ b
    let st0 := marksClean x D (D8.status L₀ p x a.path η a.idx)
    have hch_eq : (fun B v => D8.change L₀ p x η a B v) =
        fun B v => SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
            (maskSp K.Lblk K.bblk (D8.T0D D) B) st0
            (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
            (D8.sigTD D (D6.observed x L₀ p η.1).spin) v -
          D8.atDepth L₀ p x a.path η a.recd a.inc.1 a.idx a.inc.1.rho none := by
      funext B v; unfold D8.change
      refine congrArg (· - _) ?_
      unfold D8.atDepth D8.link; simp only [hch]
      exact z4U_congr_st K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
        (maskSp K.Lblk K.bblk (D8.T0D D) B) _ st0
        (promAt_marks_eq_clean x (D6.Grid L₀ p x) D _ _)
        (actT_marks_eq_clean x (D6.Grid L₀ p x) D _ v _) _ _ v
    rw [hch_eq]
    have hUrep := z4U_taylorRep hd' (Bbuf := K.Bbuf) hL hb K.omegaK4 g (D8.T0D D) D.J st0
      (decide (D.u ∈ (D6.observed x L₀ p η.1).spin)) (D8.sigTD D (D6.observed x L₀ p η.1).spin)
    have hUan : ∀ B ∈ U.powerset, AnalyticAt ℂ (fun v =>
        SCShort.z4U K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J
          (maskSp K.Lblk K.bblk (D8.T0D D) B) st0
          (decide (D.u ∈ (D6.observed x L₀ p η.1).spin))
          (D8.sigTD D (D6.observed x L₀ p η.1).spin) v) 0 :=
      fun B _ => analyticAt_of_differentiableOn_ball hrad
        (z4U_disk_props hd' hL hb hω g (D8.T0D D) D.J
          (fun z => if z ∈ B then 1 else 0) (fun _ => 1) st0 _ _).1
    exact hUrep.sub hUan (fun _ _ => analyticAt_const) (TaylorRep.const_indep _)
  | phys | aux | mat =>
    simp only [hch]
    exact short_change_inspects hd Q ε h p x η a hw (by simp [hch]) b

end ChangeInspects

end CritFPTAS.CA1V2J.P25.altAgy.RowsZ4Inspects
end
