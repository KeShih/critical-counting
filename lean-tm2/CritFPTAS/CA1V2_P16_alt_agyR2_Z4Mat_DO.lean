import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat_D

/-!
# CA-1 v2, P16 (`altAgyR2`). Route-level override `nablaQ` and all-case `z4DO_K` / `z4DO_Delta`

Completes the matrix-entry `nablaQ` hierarchy built in `Z4Mat_Diff`, `Z4Mat_Blk`, `Z4Mat_Chain`,
and `Z4Mat_D`:
1. **`nablaQ_k3C_none_sub_ov_le_of_rate`**: mixed second difference for `k3C none - k3C ov`
   (branch `.d` of `k4case2`) for any `γ ∈ leaves T0` with `¬ (a <+: γ)`.
2. **`nablaQ_z4K_le_of_rate`** & **`nablaQ_z4KOrig_le_of_rate`**: first leaf-flip bounds for
   `z4K` and `z4KOrig` across `g = none` and all 4 `k4case2` cases.
3. **`nablaQ_z4DO_K_le_of_rate`**: mixed second difference `‖z4DO_K st₁ - z4DO_K st₀‖ ≤ CmixDO * ∑_{y ∈ S} d^{-(1-lam) unionLen [z, γ, y]}`
   for ALL `g : Option ℕ` and ALL 4 `k4case2` cases!
4. **`nablaQ_z4Delta_le_of_rate`**, **`nablaQ_z4DeltaOrig_le_of_rate`**, **`nablaQ_z4DO_Delta_le_of_rate`**:
   switch-difference corollaries (`2 * CflipC` and `2 * CmixDO`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgyR2

open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort
open Probe2Layout Probe2Layout.PTree

set_option maxHeartbeats 1200000
set_option maxRecDepth 2048

section RouteOverrideDO

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "Blast" => (D0.last d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

private lemma lC_abs_le_lastMaxDO (T : PTree (d - 1)) (r γ : Pos (d - 1))
    (hmx : ((T.sub r).getD PTree.leaf).mx ≤ Blast) (σu : Bool) (σ : Pos (d - 1) → Bool) :
    |lC T σu σ r γ| ≤ lastMax hd ε := by
  unfold lC
  split_ifs
  · simp [lastMax_nonneg hd ε]
  · cases hsub : T.sub r with
    | none => simp [lastMax_nonneg hd ε]
    | some s =>
      rw [hsub, Option.getD_some] at hmx
      exact lastC_abs_le_lastMax hd ε s hmx _ γ

private lemma sub_mem_nodes_of_mem_nodes_appendDO {n : ℕ} :
    ∀ (t : PTree n) (u p : Pos n), u ++ p ∈ nodes t → ∃ s, t.sub u = some s ∧ p ∈ nodes s
  | .leaf, _, _, hp => by simp [nodes] at hp
  | .node c, [], p, hp => ⟨.node c, rfl, hp⟩
  | .node c, i :: u', p, hp => by
      simp only [List.cons_append, nodes, Finset.mem_insert, reduceCtorEq, false_or,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq] at hp
      obtain ⟨j, q, hq, rfl, rfl⟩ := hp
      exact sub_mem_nodes_of_mem_nodes_appendDO (c j) u' p hq

private lemma mem_nodes_promAt_iff_of_not_dropLastDO {n : ℕ} :
    ∀ (t : PTree n) (st : Pos n → Bool) (γ z : Pos n),
      ¬ (γ ≠ [] ∧ γ.dropLast <+: z) →
      (z ∈ nodes (promAt t (Function.update st γ true)) ↔
       z ∈ nodes (promAt t (Function.update st γ false)))
  | .leaf, _, _, _, _ => by simp [promAt, nodes]
  | .node c, st, γ, z, hnd => by
      have hcond_iff :
          (∃ i, isLeaf (c i) = true ∧ Function.update st γ true [i] = true) ↔
          (∃ i, isLeaf (c i) = true ∧ Function.update st γ false [i] = true) := by
        refine exists_congr fun i => and_congr_right fun _ => ?_
        have hne : ([i] : Pos n) ≠ γ := by
          rintro rfl; exact hnd ⟨List.cons_ne_nil _ _, by simp⟩
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
      unfold promAt
      by_cases hp : ∃ i, isLeaf (c i) = true ∧ Function.update st γ false [i] = true
      · rw [if_pos (hcond_iff.mpr hp), if_pos hp]
      · rw [if_neg (mt hcond_iff.mp hp), if_neg hp]
        cases z with
        | nil => simp [nodes]
        | cons j z' =>
          simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
          have hmem : ∀ (f' : Fin (n + 1) → PTree n),
              (∃ i, ∃ q ∈ nodes (f' i), i = j ∧ q = z') ↔ z' ∈ nodes (f' j) := fun f' => by
            constructor
            · rintro ⟨i, q, hq, rfl, rfl⟩; exact hq
            · intro hq; exact ⟨j, z', hq, rfl, rfl⟩
          rw [hmem, hmem]
          cases γ with
          | nil =>
            have hfun : ∀ b, (fun δ => Function.update st [] b (j :: δ)) = fun δ => st (j :: δ) :=
              fun b => funext fun δ => Function.update_of_ne (List.cons_ne_nil j δ) _ _
            rw [hfun true, hfun false]
          | cons k γ' =>
            by_cases hjk : j = k
            · subst hjk
              have hfun : ∀ b, (fun δ => Function.update st (j :: γ') b (j :: δ)) =
                  Function.update (fun δ => st (j :: δ)) γ' b :=
                fun b => funext fun δ => by
                  by_cases hδ : δ = γ'
                  · subst hδ; simp
                  · rw [Function.update_of_ne (by simp [hδ]), Function.update_of_ne hδ]
              rw [hfun true, hfun false]
              refine mem_nodes_promAt_iff_of_not_dropLastDO (c j) (fun δ => st (j :: δ)) γ' z' ?_
              rintro ⟨hγ'ne, hpre⟩; apply hnd
              refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.dropLast_cons_of_ne_nil hγ'ne]
              exact List.cons_prefix_cons.mpr ⟨rfl, hpre⟩
            · have hfun : ∀ b, (fun δ => Function.update st (k :: γ') b (j :: δ)) =
                  fun δ => st (j :: δ) :=
                fun b => funext fun δ => Function.update_of_ne (by simp [hjk]) _ _
              rw [hfun true, hfun false]

private lemma promAt_sub_le_mxDO {n : ℕ} : ∀ (t : PTree n) (st : Pos n → Bool) (u : Pos n) (sa : PTree n),
    (promAt t st).sub u = some sa → ∃ sb, t.sub u = some sb ∧ sa.mx ≤ sb.mx
  | .leaf, _, [], sa, hsa => by
      simp only [promAt, PTree.sub, Option.some.injEq] at hsa; subst hsa; exact ⟨.leaf, rfl, le_rfl⟩
  | .leaf, _, _ :: _, _, hsa => by simp [promAt, PTree.sub] at hsa
  | .node c, st, u, sa, hsa => by
      unfold promAt at hsa; split_ifs at hsa
      · cases u with
        | nil => simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa; exact ⟨.node c, rfl, Nat.zero_le _⟩
        | cons _ _ => simp [PTree.sub] at hsa
      · cases u with
        | nil =>
          simp only [PTree.sub, Option.some.injEq] at hsa; subst hsa
          refine ⟨.node c, rfl, ?_⟩; simp only [PTree.mx]
          have hch : ∀ i : Fin (n + 1), (promAt (c i) (fun δ => st (i :: δ))).mx ≤ (c i).mx := fun i => by
            obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mxDO (c i) _ [] (promAt (c i) (fun δ => st (i :: δ))) (by cases promAt (c i) _ <;> rfl)
            have hnil : (c i).sub [] = some (c i) := by cases c i <;> rfl
            rw [hnil] at hsb; cases hsb; exact hle
          have := Finset.sup_le fun i (_ : i ∈ Finset.univ) =>
            (hch i).trans (Finset.le_sup (f := fun j => (c j).mx) (Finset.mem_univ i))
          omega
        | cons i u' => exact promAt_sub_le_mxDO (c i) _ u' sa hsa

private lemma T0_sub_mx_le_BlastDO {T0 : PTree (d - 1)} (hbal : Balanced 4 T0)
    {z : Pos (d - 1)} {m : ℕ} (hmL : m * Lblk ≤ z.length)
    (hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true)
    (hnr : isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = false)
    {s0 : PTree (d - 1)} (hs0 : T0.sub (z.take (m * Lblk)) = some s0) :
    s0.mx ≤ Blast := by
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  set vm := z.take (m * Lblk)
  have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL]
  have hbal_s0 : s0.mx ≤ 4 * s0.mn := (hbal.sub vm hs0).mx_le
  have hmn_lt : s0.mn < Lblk + bblk + 2 := by
    by_contra hge; push Not at hge
    have hvm_regR : vm ∈ regRootsT0 Lblk bblk T0 := by
      rw [mem_regRootsT0_iff hL1 T0 vm]
      refine ⟨⟨m, by rw [hvm_len]; ring⟩, fun k hk => ?_⟩
      rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
      by_cases hkm : k = m
      · subst hkm; rw [← hvm_len, List.take_length]; exact ⟨s0, hs0, hge⟩
      · have hlt : k < m := by omega
        have htake : vm.take (k * Lblk) = z.take (k * Lblk) := by
          dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hlt.le)]
        rw [htake]; exact (regRootsT0_sub hL1 (isRegOf_mem_regRootsT0 (hreg_lt k hlt))).2
    have hreg_t : isRegOf Lblk bblk T0 (fun _ => false) vm = true :=
      (isRegOf_false_iff_mem_regRootsT0 T0 vm).mpr hvm_regR
    rw [hnr] at hreg_t; exact Bool.noConfusion hreg_t
  omega

set_option maxHeartbeats 2600000 in
/-- **Route-level mixed second difference for `k3C none - k3C ov`** (branch `.d` of `k4case2`),
for ANY `γ ∈ leaves T0` with `¬ (a <+: γ)` and ANY `z`. -/
theorem nablaQ_k3C_none_sub_ov_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    {a : Pos (d - 1)} {m0 : ℕ} (hm0 : 1 ≤ m0) (hal : a.length = m0 * Lblk)
    (hreg0 : ∀ k < m0, isRegOf Lblk bblk T0 (fun _ => false) (a.take (k * Lblk)) = true)
    (hk3_none : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)))
    (hk3_ov : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) (some (a, pN (d - 1))) σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)))
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0) (hnot_aγ : ¬ (a <+: γ))
    (z : Pos (d - 1)) :
    let ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
      (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
      ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
      (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ))‖ ≤
      CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
  classical
  dsimp only
  set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hcast : d - 1 + 1 = d := by omega
  have hcastR : ((d - 1 + 1 : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast hcast
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hL8 : 8 ≤ Lblk := le_max_left 8 _
  have hL1 : 1 ≤ Lblk := by omega
  have hb2 : 2 ≤ bblk := (ConcreteCA1.L.blocks_pos d s₀).2
  have hBlast_eq : Blast = 4 * (Lblk + bblk + 1) := rfl
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hCm_nn : 0 ≤ CmixCD hd ε h := CmixCD_nonneg hd ε h
  have hdp_shift : ∀ {x y k : ℕ}, x ≤ y + k →
      dpow (d - 1) ((1 - lam) * (y : ℝ)) ≤ (d : ℝ) ^ k * dpow (d - 1) ((1 - lam) * (x : ℝ)) := by
    intro x y k hxy
    unfold dpow; rw [hcastR, ← Real.rpow_natCast (d : ℝ) k, ← Real.rpow_add hd0]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    have h1 : (x : ℝ) ≤ (y : ℝ) + (k : ℝ) := by exact_mod_cast hxy
    nlinarith only [h1, hlam0, hlam1]
  have hpow_mono : ∀ {x y : ℕ}, x ≤ y → (d : ℝ) ^ x ≤ (d : ℝ) ^ y := fun hxy =>
    pow_le_pow_right₀ (by linarith) hxy
  have hov_0 : OvOK Lblk bblk T0 (fun _ => false) ov := fun a' pa' heq => by
    simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    exact ⟨rfl, ⟨m0, hm0, hal, hreg0⟩⟩
  have hov_none0 : OvOK Lblk bblk T0 (fun _ => false) none := fun _ _ he => by cases he
  -- **Shortcut 1 (`a <+: z`)**: `unionLen [z, γ, a] = unionLen [z, γ]` ⇒ triangle inequality on `nablaQ_k3C_flip_le_of_rate`!
  by_cases haz : a <+: z
  · have hun_eq : unionLen [z, γ, a] = unionLen [z, γ] :=
      unionLen_triple_eq_pair_of_prefix (Or.inl haz)
    have hfl1 := nablaQ_k3C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st none σu σ hov_none0 hk3_none hγ z
    have hfl2 := nablaQ_k3C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st ov σu σ hov_0 hk3_ov hγ z
    have hdp_le : dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) ≤
        dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
      rw [hun_eq]; exact dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [z, γ])])
    have h2cf_le : 2 * CflipC hd ε h ≤ CmixCD hd ε h := by
      unfold CmixCD
      have h1 : 1 ≤ (d : ℝ) ^ (3 * Blast) := one_le_pow₀ (by linarith)
      have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
      have hnn : 0 ≤ CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
          3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε + 2 * CdiffCD hd ε :=
        add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQD_nonneg hd ε h) hmax_nn)
          (CmixBCD_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
          (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h)))
          (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
      nlinarith [CflipC_nonneg hd ε h, h1, hnn]
    calc _ ≤ 2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
          linarith [(norm_sub_le _ _).trans (add_le_add hfl1 hfl2)]
      _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) :=
          mul_le_mul h2cf_le hdp_le (SC.Proj.dpow_nonneg _ _) hCm_nn
  · -- **Shortcut 2 (`¬ (a <+: z)` and `γ ≠ [] ∧ γ.dropLast <+: z`)**: triangle inequality on `k3C_none_sub_ov_le_of_rate`!
    by_cases hdrop : γ ≠ [] ∧ γ.dropLast <+: z
    · have hk1 := k3C_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st₁ σu σ hm0 hal hreg0 hγ hnot_aγ haz
      have hk0 := k3C_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st₀ σu σ hm0 hal hreg0 hγ hnot_aγ haz
      rw [show ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
          ((k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) by ring]
      have h1 : ‖(k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
          (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
          CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
        rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h0 : ‖(k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
          (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
          CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
        rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hun_le : unionLen [z, γ, a] ≤ unionLen [z, a] + 1 := by
        have h1' := (unionLen_triple_le_add_of_dropLast_prefix (γ := a) hdrop.1 hdrop.2 (List.prefix_refl γ)).2
        have heq : unionLen [z, γ, a] = unionLen [z, a, γ] := by
          simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
          congr 1; rw [Finset.union_comm (routeE γ) (routeE a)]
        rw [heq]; exact h1'
      have hc_le : 2 * CdiffCD hd ε * (d : ℝ) ^ 1 ≤ CmixCD hd ε h := by
        unfold CmixCD
        have h1' : (d : ℝ) ^ 1 ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
        have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
        have hnn : 0 ≤ CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
            3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε + 2 * CflipC hd ε h :=
          add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQD_nonneg hd ε h) hmax_nn)
            (CmixBCD_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
            (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h)))
            (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h))
        calc 2 * CdiffCD hd ε * (d : ℝ) ^ 1
            ≤ 2 * CdiffCD hd ε * (d : ℝ) ^ (3 * Blast) :=
              mul_le_mul_of_nonneg_left h1' (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
      calc _ ≤ 2 * CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
            linarith [(norm_sub_le _ _).trans (add_le_add h1 h0)]
        _ ≤ 2 * CdiffCD hd ε * ((d : ℝ) ^ 1 * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) :=
            mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
        _ = (2 * CdiffCD hd ε * (d : ℝ) ^ 1) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by ring
        _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) :=
            mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
    · -- **Main case (`¬ (a <+: z)` and `¬ (γ ≠ [] ∧ γ.dropLast <+: z)`)**:
      have hzn_iff : z ∈ nodes (promAt T0 st₁) ↔ z ∈ nodes (promAt T0 st₀) :=
        mem_nodes_promAt_iff_of_not_dropLastDO T0 st γ z hdrop
      by_cases hzn : z ∈ nodes (promAt T0 st₁)
      · have hzn0 : z ∈ nodes (promAt T0 st₀) := hzn_iff.mp hzn
        set mMax := z.length / Lblk
        set m := if hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = false
                 then Nat.find hex else mMax
        have hm_le : m ≤ mMax := by dsimp only [m]; split_ifs with hex; exact (Nat.find_spec hex).1; exact le_rfl
        have hmL_le : m * Lblk ≤ z.length := (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hm_le
        have hm_le_mL : m ≤ m * Lblk := Nat.le_mul_of_pos_right m (by omega)
        have hreg_lt : ∀ k < m, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = true := by
          intro k hk; dsimp only [m] at hk
          by_cases hex : ∃ k' ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k' * Lblk)) = false
          · rw [dif_pos hex] at hk
            have hne := Nat.find_min hex hk; push Not at hne
            exact Bool.eq_true_of_not_eq_false (hne (hk.le.trans (Nat.find_spec hex).1))
          · rw [dif_neg hex] at hk; push Not at hex
            exact Bool.eq_true_of_not_eq_false (hex k hk.le)
        have hreg_end : isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = false ∨
            (isRegOf Lblk bblk T0 (fun _ => false) (z.take (m * Lblk)) = true ∧ z.length < m * Lblk + Lblk) := by
          dsimp only [m]
          by_cases hex : ∃ k ≤ mMax, isRegOf Lblk bblk T0 (fun _ => false) (z.take (k * Lblk)) = false
          · rw [dif_pos hex]; exact Or.inl (Nat.find_spec hex).2
          · rw [dif_neg hex]; push Not at hex
            refine Or.inr ⟨Bool.eq_true_of_not_eq_false (hex mMax le_rfl), ?_⟩
            have := Nat.lt_div_mul_add (a := z.length) (b := Lblk) (by omega)
            dsimp only [mMax]; omega
        set vm : Pos (d - 1) := z.take (m * Lblk)
        have hvm_len : vm.length = m * Lblk := by rw [List.length_take, min_eq_left hmL_le]
        have hvm_pre_z : vm <+: z := List.take_prefix _ _
        have hno_ov_hit : ∀ k < m, ov.map Prod.fst ≠ some (z.take ((k + 1) * Lblk)) := fun k _ heq => by
          simp only [ov, Option.map_some, Option.some.injEq] at heq
          exact haz (heq ▸ List.take_prefix _ _)
        have hact_le : ∀ k ≤ m, P8.Active ov (z.take (k * Lblk)) := fun k _ a' pa' heq hpre => by
          simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
          exact haz (hpre.trans (List.take_prefix _ _))
        -- Zero-stopping setup:
        have hS_zero : stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1) = ∅ := by
          ext p; simp only [stopSet, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _ _ h10; linarith
        have hf_zero : stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1) = fun _ => false := by
          funext p; simp [stoppedFn, hS_zero]
        have hshort_zero : shortAt bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) = T0 := by
          rw [hf_zero]; exact shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)
        have hs_zero : ∀ u, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u = true →
            P8.energy dec (stopSet Lblk bblk T0 (fun _ => 0) (fun _ => 1)) u ≤ 2 := fun u _ => by
          rw [hS_zero]; simp [P8.energy]
        have hw0 : (0 : ℂ) ∈ dom L₀ := by
          refine (P8.dom_tube hd Q ε h).2 ⟨0, le_rfl, zero_le_one, ?_⟩
          simp only [Complex.ofReal_zero, sub_self, norm_zero]
          exact (D0.tube_pos hd ε h).le
        have hov_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) ov := hf_zero.symm ▸ hov_0
        have hov_none_z : OvOK Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) none :=
          fun _ _ he => by cases he
        -- Define the 4 block factor sequences (`f = none`, `g = ov`):
        set f₁ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₁) none σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
        set f₀ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₀) none σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
        set g₁ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₁) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
        set g₀ : ℕ → ℂ := fun k => (bA Lblk (promAt T0 st₀) ov σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)
        set Q_n1 : ℂ := ∏ k ∈ range m, f₁ k
        set Q_n0 : ℂ := ∏ k ∈ range m, f₀ k
        set Q_o1 : ℂ := ∏ k ∈ range m, g₁ k
        set Q_o0 : ℂ := ∏ k ∈ range m, g₀ k
        have hs_len : ∀ k < m, ((z.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := fun k hk => by
          rw [List.length_drop, List.length_take, min_eq_left (by nlinarith),
            show (k + 1) * Lblk = k * Lblk + Lblk by ring, Nat.add_sub_cancel_left]
        have hvk_len : ∀ k ≤ m, (z.take (k * Lblk)).length = k * Lblk := fun k hk => by
          rw [List.length_take, min_eq_left (by nlinarith)]
        have hvk_take : ∀ k ≤ m, vm.take (k * Lblk) = z.take (k * Lblk) := fun k hk => by
          dsimp only [vm]; rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk hk)]
        have hvk_app : ∀ k < m, z.take (k * Lblk) ++ (z.take ((k + 1) * Lblk)).drop (k * Lblk) =
            z.take ((k + 1) * Lblk) := fun k _ => by
          have h1 : z.take (k * Lblk) = (z.take ((k + 1) * Lblk)).take (k * Lblk) := by
            rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.le_succ k))]
          rw [h1, List.take_append_drop]
        have hnorm : ∀ k < m,
            ‖f₁ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) ∧ ‖f₀ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) ∧
            ‖g₁ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) ∧ ‖g₀ k‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := fun k hk => by
          have hle := dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) Lblk] : (1 - lam) * (Lblk : ℝ) ≤ (1 - lam / 2) * (Lblk : ℝ))
          refine ⟨
            (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
              st₁ none σu σ hs_zero hov_none_z hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (fun _ _ he => by cases he) (hs_len k hk)).2.1.trans hle,
            (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
              st₀ none σu σ hs_zero hov_none_z hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (fun _ _ he => by cases he) (hs_len k hk)).2.1.trans hle,
            (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
              st₁ ov σu σ hs_zero hov_z hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)).2.1.trans hle,
            (z4bA_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
              st₀ ov σu σ hs_zero hov_z hw0 (z.take (k * Lblk)) _ (by rw [hf_zero]; exact hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)).2.1.trans hle⟩
        have hprod_le : ∀ (A : Finset ℕ) (u : ℕ → ℂ), (∀ i ∈ A, i < m ∧ ‖u i‖ ≤ dpow (d - 1) ((1 - lam) * (Lblk : ℝ))) →
            ‖∏ i ∈ A, u i‖ ≤ dpow (d - 1) ((1 - lam) * ((A.card * Lblk : ℕ) : ℝ)) := fun A u hu => by
          calc ‖∏ i ∈ A, u i‖ ≤ ∏ i ∈ A, ‖u i‖ := Finset.norm_prod_le _ _
            _ ≤ ∏ _i ∈ A, dpow (d - 1) ((1 - lam) * (Lblk : ℝ)) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => (hu i hi).2
            _ = dpow (d - 1) ((1 - lam) * ((A.card * Lblk : ℕ) : ℝ)) := by
                rw [Finset.prod_const, ← dpow_nat_mul_eq]; congr 1; push_cast; ring
        have hQo0_norm : ‖Q_o0‖ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) := by
          have h1 := hprod_le (range m) g₀ fun i hi => ⟨Finset.mem_range.mp hi, (hnorm i (Finset.mem_range.mp hi)).2.2.2⟩
          rwa [Finset.card_range, ← hvm_len] at h1
        -- Product flip bound `‖Q_o1 - Q_o0‖ ≤ 3 * CflipA * dpow ((1 - lam) * unionLen [vm, γ])`:
        have hQo_flip : ‖Q_o1 - Q_o0‖ ≤ 3 * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ)) := by
          have h1 := (nablaQ_z4Q_prod_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal (fun _ => 0) (fun _ => 1)
            st ov σu σ hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) z m hmL_le
            (fun k hk => by rw [hf_zero]; exact hreg_lt k hk) (fun k hk => hact_le k hk.le)).2.1
          dsimp only at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (unionLen [vm, γ])]))
            (by linarith [CflipA_nonneg hd ε h]))
        -- Per-block bounds for `f₁ - g₁`, `f₀ - g₀`, `g₁ - g₀`, and `(f₁ - f₀) - (g₁ - g₀)`:
        have hblk_diff : ∀ k < m,
            (¬ (z.take (k * Lblk) <+: a) → f₁ k = g₁ k ∧ f₀ k = g₀ k) ∧
            (z.take (k * Lblk) <+: a →
              ‖f₁ k - g₁ k‖ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ)) ∧
              ‖f₀ k - g₀ k‖ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ)) ∧
              (¬ (z.take (k * Lblk) <+: γ) → f₁ k = f₀ k ∧ g₁ k = g₀ k) ∧
              (z.take (k * Lblk) <+: γ →
                ‖(f₁ k - f₀ k) - (g₁ k - g₀ k)‖ ≤
                  CmixAD hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom (z.take (k * Lblk)) [γ, a] : ℕ) : ℝ)))) := fun k hk => by
          have hnb := nablaQ_bA_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σu σ hm0 hal hreg0 hγ hnot_aγ
            (z.take (k * Lblk)) _ (hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)
          refine ⟨fun hnp => ⟨congrArg Complex.ofReal (hnb.1 hnp).1, congrArg Complex.ofReal (hnb.1 hnp).2⟩, fun hpre => ?_⟩
          have hb := hnb.2 hpre
          rw [hvk_app k hk] at hb
          exact ⟨by simpa only [f₁, g₁, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hb.1,
            by simpa only [f₀, g₀, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hb.2.1,
            fun hnpγ => ⟨congrArg Complex.ofReal (hb.2.2.1 hnpγ).1, congrArg Complex.ofReal (hb.2.2.1 hnpγ).2⟩,
            hb.2.2.2⟩
        have hblk_flip_g : ∀ k < m,
            (¬ (z.take (k * Lblk) <+: γ) → g₁ k = g₀ k) ∧
            (z.take (k * Lblk) <+: γ →
              ‖g₁ k - g₀ k‖ ≤ CflipA hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ))) := fun k hk => by
          have hnb := nablaQ_z4bA_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal (fun _ => 0) (fun _ => 1)
            st ov σu σ hs_zero hov_z hw0 (hshort_zero.symm ▸ hγ) (z.take (k * Lblk)) _
            (by rw [hf_zero]; exact hreg_lt k hk) (hact_le k hk.le) (hs_len k hk)
          dsimp only at hnb
          refine ⟨fun hnp => congrArg Complex.ofReal (hnb.1 hnp).2, fun hpre => ?_⟩
          have h1 := (hnb.2 hpre).2.1
          rw [hvk_len k hk.le] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (Lblk + (γ.length - k * Lblk))]))
            (CflipA_nonneg hd ε h))
        set ca := (routeE vm ∩ routeE a).card
        set cγ := (routeE vm ∩ routeE γ).card
        have hca_le_a : ca ≤ a.length := inter_card_le_right _ _
        have hcγ_le_γ : cγ ≤ γ.length := inter_card_le_right _ _
        -- Product override diff `‖Q_n0 - Q_o0‖ ≤ 4 * CdiffAD * dpow ((1 - lam) * unionLen [vm, a])`:
        have hQ0_diff : ‖Q_n0 - Q_o0‖ ≤ 4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) := by
          rw [prod_range_sub_eq_sum m]
          have hfilt : ∑ k ∈ range m, (∏ i ∈ range k, f₀ i) * (f₀ k - g₀ k) * (∏ i ∈ Ico (k + 1) m, g₀ i) =
              ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
                (∏ i ∈ range k, f₀ i) * (f₀ k - g₀ k) * (∏ i ∈ Ico (k + 1) m, g₀ i) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun k hk => ?_
            have hkm := Finset.mem_range.mp hk
            by_cases hkc : k * Lblk ≤ ca
            · rw [if_pos hkc]
            · rw [if_neg hkc]
              have hnp : ¬ (z.take (k * Lblk) <+: a) := by
                rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
                exact hkc
              rw [((hblk_diff k hkm).1 hnp).2, sub_self, mul_zero, zero_mul]
          rw [hfilt]
          refine (norm_sum_le _ _).trans ?_
          have hterm_k : ∀ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
              ‖(∏ i ∈ range k, f₀ i) * (f₀ k - g₀ k) * (∏ i ∈ Ico (k + 1) m, g₀ i)‖ ≤
              CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) *
                dpow (d - 1) ((1 - lam) * ((ca - (k + 1) * Lblk : ℕ) : ℝ)) := by
            intro k hk
            obtain ⟨hkm', hkc⟩ := Finset.mem_filter.mp hk
            have hkm := Finset.mem_range.mp hkm'
            have hpre : z.take (k * Lblk) <+: a := by
              rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
              exact hkc
            have hA := hprod_le (range k) f₀ fun i hi => ⟨(Finset.mem_range.mp hi).trans hkm, (hnorm i ((Finset.mem_range.mp hi).trans hkm)).2.1⟩
            have hB := hprod_le (Ico (k + 1) m) g₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.2.2⟩
            rw [Finset.card_range] at hA; rw [Nat.card_Ico] at hB
            have hD := ((hblk_diff k hkm).2 hpre).2.1
            have hst := unionLen_step_ge_add_tail hkm hmL_le hpre
            change Lblk + (a.length - ca) + (ca - (k + 1) * Lblk) ≤
              unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] at hst
            have hun_eq := unionLen_pair_eq vm a
            rw [hvm_len] at hun_eq
            have hm_split : k * Lblk + (m - (k + 1)) * Lblk + Lblk = m * Lblk := by
              have : k + (m - (k + 1)) + 1 = m := by omega
              calc k * Lblk + (m - (k + 1)) * Lblk + Lblk = (k + (m - (k + 1)) + 1) * Lblk := by ring
                _ = m * Lblk := by rw [this]
            have hexp : unionLen [vm, a] + (ca - (k + 1) * Lblk) ≤
                k * Lblk + unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] + (m - (k + 1)) * Lblk := by omega
            rw [norm_mul, norm_mul]
            calc _ ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                  (CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] : ℝ))) *
                  dpow (d - 1) ((1 - lam) * (((m - (k + 1)) * Lblk : ℕ) : ℝ)) :=
                  mul_le_mul (mul_le_mul hA hD (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB (norm_nonneg _)
                    (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _)))
              _ = CdiffAD hd ε * dpow (d - 1) ((1 - lam) * ((k * Lblk +
                    unionLenFrom (z.take (k * Lblk)) [z.take ((k + 1) * Lblk), a] + (m - (k + 1)) * Lblk : ℕ) : ℝ)) := by
                  rw [mul_left_comm (dpow _ _), mul_assoc (CdiffAD hd ε), ← dpow_add_eq, ← dpow_add_eq]; congr 2; push_cast; ring
              _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * ((unionLen [vm, a] + (ca - (k + 1) * Lblk) : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hexp) (by linarith)))
                    (CdiffAD_nonneg hd ε)
              _ = _ := by rw [mul_assoc, ← dpow_add_eq]; congr 2; push_cast; ring
          calc _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) *
                ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ ca),
                  dpow (d - 1) ((1 - lam) * ((ca - (k + 1) * Lblk : ℕ) : ℝ)) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_k
            _ ≤ CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) * 4 :=
                mul_le_mul_of_nonneg_left (sum_geom_dpow_shift_le hd Q ε h hlam_le hL1 m ca)
                  (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _))
            _ = 4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ)) := by ring
        -- Product mixed second difference `‖(Q_n1 - Q_n0) - (Q_o1 - Q_o0)‖ ≤ CmixQD * dpow ((1-lam)*unionLen [vm, γ, a])`:
        have hQ_mix : ‖(Q_n1 - Q_n0) - (Q_o1 - Q_o0)‖ ≤
            CmixQD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by
          dsimp only [Q_n1, Q_n0, Q_o1, Q_o0]
          rw [prod_range_mixed_eq_sum f₁ f₀ g₁ g₀ m]
          refine (norm_add_le _ _).trans ?_
          -- Part A: Diagonal sum `≤ 3 * CmixAD * dpow ((1 - lam) * unionLen [vm, γ, a])`
          have hDiag : ‖∑ k ∈ range m, (∏ i ∈ range k, f₁ i) *
                ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) m, f₀ i)‖ ≤
              3 * CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by
            set cU := (routeE vm ∩ (routeE γ ∪ routeE a)).card
            have hfilt : ∑ k ∈ range m, (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) m, f₀ i) =
                ∑ k ∈ (range m).filter (fun k => z.take (k * Lblk) <+: a ∧ z.take (k * Lblk) <+: γ),
                  (∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) m, f₀ i) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun k hk => ?_
              have hkm := Finset.mem_range.mp hk
              by_cases hboth : z.take (k * Lblk) <+: a ∧ z.take (k * Lblk) <+: γ
              · rw [if_pos hboth]
              · rw [if_neg hboth]
                by_cases hpa : z.take (k * Lblk) <+: a
                · have hnpγ : ¬ (z.take (k * Lblk) <+: γ) := fun h' => hboth ⟨hpa, h'⟩
                  have he := ((hblk_diff k hkm).2 hpa).2.2.1 hnpγ
                  rw [he.1, he.2, sub_self, sub_self, sub_self, mul_zero, zero_mul]
                · have he := (hblk_diff k hkm).1 hpa
                  rw [he.1, he.2, sub_self, mul_zero, zero_mul]
            rw [hfilt]
            refine (norm_sum_le _ _).trans ?_
            have hterm_k : ∀ k ∈ (range m).filter (fun k => z.take (k * Lblk) <+: a ∧ z.take (k * Lblk) <+: γ),
                ‖(∏ i ∈ range k, f₁ i) * ((f₁ k - f₀ k) - (g₁ k - g₀ k)) * (∏ i ∈ Ico (k + 1) m, f₀ i)‖ ≤
                CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                  dpow (d - 1) ((1 - lam) * ((cU - k * Lblk : ℕ) : ℝ)) := by
              intro k hk
              obtain ⟨hkm', hpa, hpγ⟩ := Finset.mem_filter.mp hk
              have hkm := Finset.mem_range.mp hkm'
              have hA := hprod_le (range k) f₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hkm, (hnorm i ((Finset.mem_range.mp hi).trans hkm)).1⟩
              have hB := hprod_le (Ico (k + 1) m) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.1⟩
              rw [Finset.card_range] at hA; rw [Nat.card_Ico] at hB
              have hM := ((hblk_diff k hkm).2 hpa).2.2.2 hpγ
              have hvz : z.take (k * Lblk) <+: vm := by rw [← hvk_take k hkm.le]; exact List.take_prefix _ _
              have htri := unionLen_triple_add_inter_eq hvz hpγ hpa
              rw [hvm_len, hvk_len k hkm.le] at htri
              have hm_split : k * Lblk + (m - (k + 1)) * Lblk + Lblk = m * Lblk := by
                have : k + (m - (k + 1)) + 1 = m := by omega
                calc k * Lblk + (m - (k + 1)) * Lblk + Lblk = (k + (m - (k + 1)) + 1) * Lblk := by ring
                  _ = m * Lblk := by rw [this]
              have hexp : k * Lblk + (Lblk + unionLenFrom (z.take (k * Lblk)) [γ, a]) + (m - (k + 1)) * Lblk =
                  unionLen [vm, γ, a] + (cU - k * Lblk) := by omega
              rw [norm_mul, norm_mul]
              calc _ ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                    (CmixAD hd ε * dpow (d - 1) ((1 - lam) * ((Lblk + unionLenFrom (z.take (k * Lblk)) [γ, a] : ℕ) : ℝ))) *
                    dpow (d - 1) ((1 - lam) * (((m - (k + 1)) * Lblk : ℕ) : ℝ)) :=
                    mul_le_mul (mul_le_mul hA hM (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB (norm_nonneg _)
                      (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CmixAD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)))
                _ = CmixAD hd ε * dpow (d - 1) ((1 - lam) * ((k * Lblk +
                      (Lblk + unionLenFrom (z.take (k * Lblk)) [γ, a]) + (m - (k + 1)) * Lblk : ℕ) : ℝ)) := by
                    rw [mul_left_comm (dpow _ _), mul_assoc (CmixAD hd ε), ← dpow_add_eq, ← dpow_add_eq]; congr 2; push_cast; ring
                _ = _ := by rw [hexp, mul_assoc, ← dpow_add_eq]; congr 2; push_cast; ring
            have hsub : (range m).filter (fun k => z.take (k * Lblk) <+: a ∧ z.take (k * Lblk) <+: γ) ⊆
                (range m).filter (fun k => k * Lblk ≤ cU) := by
              intro k hk
              obtain ⟨hkm', hpa, hpγ⟩ := Finset.mem_filter.mp hk
              have hkm := Finset.mem_range.mp hkm'
              have hvz : z.take (k * Lblk) <+: vm := by rw [← hvk_take k hkm.le]; exact List.take_prefix _ _
              have hle := (unionLen_triple_add_inter_eq hvz hpγ hpa).1
              rw [hvk_len k hkm.le] at hle
              exact Finset.mem_filter.mpr ⟨hkm', hle⟩
            calc _ ≤ CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                  ∑ k ∈ (range m).filter (fun k => z.take (k * Lblk) <+: a ∧ z.take (k * Lblk) <+: γ),
                    dpow (d - 1) ((1 - lam) * ((cU - k * Lblk : ℕ) : ℝ)) := by
                  rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_k
              _ ≤ CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                  ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ cU),
                    dpow (d - 1) ((1 - lam) * ((cU - k * Lblk : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => SC.Proj.dpow_nonneg _ _)
                    (mul_nonneg (CmixAD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
              _ ≤ CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) * 3 :=
                  mul_le_mul_of_nonneg_left (sum_geom_dpow_prefix_le hd Q ε h hlam_le hL1 m cU)
                    (mul_nonneg (CmixAD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
              _ = 3 * CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by ring
          -- Part B: Off-diagonal sum `≤ 12 * CdiffAD * CflipA * dpow ((1 - lam) * unionLen [vm, γ, a])`
          have hOff : ‖∑ k ∈ range m,
                (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) m, f₀ i) +
                  (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) m, f₀ i) - (∏ i ∈ Ico (k + 1) m, g₀ i))) *
                (g₁ k - g₀ k)‖ ≤
              12 * CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by
            have hbrack : ∀ k < m,
                ‖((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) m, f₀ i) +
                  (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) m, f₀ i) - (∏ i ∈ Ico (k + 1) m, g₀ i))‖ ≤
                CdiffAD hd ε * ∑ j ∈ ((range m).erase k).filter (fun j => j * Lblk ≤ ca),
                  dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) *
                    dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ)) := by
              intro k hk
              rw [prod_range_sub_eq_sum (f := f₁) (g := g₁) k,
                prod_Ico_sub_eq_sum (f := f₀) (g := g₀) (k + 1) m hk]
              have hL : ‖(∑ j ∈ range k, (∏ i ∈ range j, f₁ i) * (f₁ j - g₁ j) * (∏ i ∈ Ico (j + 1) k, g₁ i)) *
                    (∏ i ∈ Ico (k + 1) m, f₀ i)‖ ≤
                  CdiffAD hd ε * ∑ j ∈ (range k).filter (fun j => j * Lblk ≤ ca),
                    dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ)) := by
                have hfL : ∑ j ∈ range k, (∏ i ∈ range j, f₁ i) * (f₁ j - g₁ j) * (∏ i ∈ Ico (j + 1) k, g₁ i) =
                    ∑ j ∈ (range k).filter (fun j => j * Lblk ≤ ca),
                      (∏ i ∈ range j, f₁ i) * (f₁ j - g₁ j) * (∏ i ∈ Ico (j + 1) k, g₁ i) := by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j hj => ?_
                  have hjm := (Finset.mem_range.mp hj).trans hk
                  by_cases hjc : j * Lblk ≤ ca
                  · rw [if_pos hjc]
                  · rw [if_neg hjc]
                    have hnp : ¬ (z.take (j * Lblk) <+: a) := by
                      rw [← hvk_take j hjm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hjm.le)]
                      exact hjc
                    rw [((hblk_diff j hjm).1 hnp).1, sub_self, mul_zero, zero_mul]
                rw [hfL, norm_mul, Finset.mul_sum]
                have hR0 := hprod_le (Ico (k + 1) m) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.1⟩
                rw [Nat.card_Ico] at hR0
                refine (mul_le_mul (norm_sum_le _ _) hR0 (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)).trans ?_
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun j hj => ?_
                obtain ⟨hjk', hjc⟩ := Finset.mem_filter.mp hj
                have hjk := Finset.mem_range.mp hjk'; have hjm := hjk.trans hk
                have hpre : z.take (j * Lblk) <+: a := by
                  rw [← hvk_take j hjm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hjm.le)]
                  exact hjc
                have hA := hprod_le (range j) f₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hjm, (hnorm i ((Finset.mem_range.mp hi).trans hjm)).1⟩
                have hB := hprod_le (Ico (j + 1) k) g₁ fun i hi => ⟨(Finset.mem_Ico.mp hi).2.trans hk, (hnorm i ((Finset.mem_Ico.mp hi).2.trans hk)).2.2.1⟩
                rw [Finset.card_range] at hA; rw [Nat.card_Ico] at hB
                have hd1 := ((hblk_diff j hjm).2 hpre).1
                have hcnt : j * Lblk + (k - (j + 1)) * Lblk + (m - (k + 1)) * Lblk = (m - 2) * Lblk := by
                  have : j + (k - (j + 1)) + (m - (k + 1)) = m - 2 := by omega
                  calc j * Lblk + (k - (j + 1)) * Lblk + (m - (k + 1)) * Lblk = (j + (k - (j + 1)) + (m - (k + 1))) * Lblk := by ring
                    _ = (m - 2) * Lblk := by rw [this]
                rw [norm_mul, norm_mul]
                calc _ ≤ dpow (d - 1) ((1 - lam) * ((j * Lblk : ℕ) : ℝ)) *
                      (CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ))) *
                      dpow (d - 1) ((1 - lam) * (((k - (j + 1)) * Lblk : ℕ) : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (((m - (k + 1)) * Lblk : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hA hd1 (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB
                      (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _))))
                      (SC.Proj.dpow_nonneg _ _)
                  _ = _ := by
                    have hprod_dp : dpow (d - 1) ((1 - lam) * ((j * Lblk : ℕ) : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (((k - (j + 1)) * Lblk : ℕ) : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (((m - (k + 1)) * Lblk : ℕ) : ℝ)) =
                        dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) := by
                      rw [← dpow_add_eq, ← dpow_add_eq, ← hcnt]; congr 1; push_cast; ring
                    rw [← hprod_dp]; ring
              have hR : ‖(∏ i ∈ range k, g₁ i) *
                    (∑ j ∈ Ico (k + 1) m, (∏ i ∈ Ico (k + 1) j, f₀ i) * (f₀ j - g₀ j) * (∏ i ∈ Ico (j + 1) m, g₀ i))‖ ≤
                  CdiffAD hd ε * ∑ j ∈ (Ico (k + 1) m).filter (fun j => j * Lblk ≤ ca),
                    dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) *
                      dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ)) := by
                have hfR : ∑ j ∈ Ico (k + 1) m, (∏ i ∈ Ico (k + 1) j, f₀ i) * (f₀ j - g₀ j) * (∏ i ∈ Ico (j + 1) m, g₀ i) =
                    ∑ j ∈ (Ico (k + 1) m).filter (fun j => j * Lblk ≤ ca),
                      (∏ i ∈ Ico (k + 1) j, f₀ i) * (f₀ j - g₀ j) * (∏ i ∈ Ico (j + 1) m, g₀ i) := by
                  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j hj => ?_
                  have hjm := (Finset.mem_Ico.mp hj).2
                  by_cases hjc : j * Lblk ≤ ca
                  · rw [if_pos hjc]
                  · rw [if_neg hjc]
                    have hnp : ¬ (z.take (j * Lblk) <+: a) := by
                      rw [← hvk_take j hjm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hjm.le)]
                      exact hjc
                    rw [((hblk_diff j hjm).1 hnp).2, sub_self, mul_zero, zero_mul]
                rw [hfR, norm_mul, Finset.mul_sum]
                have hL0 := hprod_le (range k) g₁ fun i hi => ⟨(Finset.mem_range.mp hi).trans hk, (hnorm i ((Finset.mem_range.mp hi).trans hk)).2.2.1⟩
                rw [Finset.card_range] at hL0
                refine (mul_le_mul hL0 (norm_sum_le _ _) (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)).trans ?_
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun j hj => ?_
                obtain ⟨hjI, hjc⟩ := Finset.mem_filter.mp hj
                obtain ⟨hkj, hjm⟩ := Finset.mem_Ico.mp hjI
                have hpre : z.take (j * Lblk) <+: a := by
                  rw [← hvk_take j hjm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hjm.le)]
                  exact hjc
                have hA := hprod_le (Ico (k + 1) j) f₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2.trans hjm, (hnorm i ((Finset.mem_Ico.mp hi).2.trans hjm)).2.1⟩
                have hB := hprod_le (Ico (j + 1) m) g₀ fun i hi => ⟨(Finset.mem_Ico.mp hi).2, (hnorm i (Finset.mem_Ico.mp hi).2).2.2.2⟩
                rw [Nat.card_Ico] at hA hB
                have hd0' := ((hblk_diff j hjm).2 hpre).2.1
                have hcnt : k * Lblk + (j - (k + 1)) * Lblk + (m - (j + 1)) * Lblk = (m - 2) * Lblk := by
                  have : k + (j - (k + 1)) + (m - (j + 1)) = m - 2 := by omega
                  calc k * Lblk + (j - (k + 1)) * Lblk + (m - (j + 1)) * Lblk = (k + (j - (k + 1)) + (m - (j + 1))) * Lblk := by ring
                    _ = (m - 2) * Lblk := by rw [this]
                rw [norm_mul, norm_mul]
                calc _ ≤ dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                      (dpow (d - 1) ((1 - lam) * (((j - (k + 1)) * Lblk : ℕ) : ℝ)) *
                        (CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ))) *
                        dpow (d - 1) ((1 - lam) * (((m - (j + 1)) * Lblk : ℕ) : ℝ))) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul hA hd0' (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)) hB
                      (norm_nonneg _) (mul_nonneg (SC.Proj.dpow_nonneg _ _) (mul_nonneg (CdiffAD_nonneg hd ε) (SC.Proj.dpow_nonneg _ _))))
                      (SC.Proj.dpow_nonneg _ _)
                  _ = _ := by
                    have hprod_dp : dpow (d - 1) ((1 - lam) * ((k * Lblk : ℕ) : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (((j - (k + 1)) * Lblk : ℕ) : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (((m - (j + 1)) * Lblk : ℕ) : ℝ)) =
                        dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) := by
                      rw [← dpow_add_eq, ← dpow_add_eq, ← hcnt]; congr 1; push_cast; ring
                    rw [← hprod_dp]; ring
              have hunion : (range k).filter (fun j => j * Lblk ≤ ca) ∪ (Ico (k + 1) m).filter (fun j => j * Lblk ≤ ca) =
                  ((range m).erase k).filter (fun j => j * Lblk ≤ ca) := by
                ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_erase]; omega
              have hdisj : Disjoint ((range k).filter (fun j => j * Lblk ≤ ca)) ((Ico (k + 1) m).filter (fun j => j * Lblk ≤ ca)) := by
                rw [Finset.disjoint_left]; intro j hj1 hj2
                have := Finset.mem_range.mp (Finset.mem_filter.mp hj1).1
                have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj2).1).1; omega
              refine (norm_add_le _ _).trans ((add_le_add hL hR).trans ?_)
              rw [← mul_add, ← Finset.sum_union hdisj, hunion]
            have hfilt : ∑ k ∈ range m,
                  (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) m, f₀ i) +
                    (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) m, f₀ i) - (∏ i ∈ Ico (k + 1) m, g₀ i))) *
                  (g₁ k - g₀ k) =
                ∑ k ∈ (range m).filter (fun k => k * Lblk ≤ cγ),
                  (((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) m, f₀ i) +
                    (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) m, f₀ i) - (∏ i ∈ Ico (k + 1) m, g₀ i))) *
                  (g₁ k - g₀ k) := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k hk => ?_
              have hkm := Finset.mem_range.mp hk
              by_cases hkc : k * Lblk ≤ cγ
              · rw [if_pos hkc]
              · rw [if_neg hkc]
                have hnp : ¬ (z.take (k * Lblk) <+: γ) := by
                  rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm γ (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
                  exact hkc
                rw [(hblk_flip_g k hkm).1 hnp, sub_self, mul_zero]
            rw [hfilt]
            refine (norm_sum_le _ _).trans ?_
            have hterm_k : ∀ k ∈ (range m).filter (fun k => k * Lblk ≤ cγ),
                ‖(((∏ i ∈ range k, f₁ i) - (∏ i ∈ range k, g₁ i)) * (∏ i ∈ Ico (k + 1) m, f₀ i) +
                    (∏ i ∈ range k, g₁ i) * ((∏ i ∈ Ico (k + 1) m, f₀ i) - (∏ i ∈ Ico (k + 1) m, g₀ i))) *
                  (g₁ k - g₀ k)‖ ≤
                CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                  dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                  ∑ j ∈ (range m).filter (fun j => j * Lblk ≤ ca),
                    dpow (d - 1) ((1 - lam) * ((ca - (j + 1) * Lblk : ℕ) : ℝ)) := by
              intro k hk
              obtain ⟨hkm', hkc⟩ := Finset.mem_filter.mp hk
              have hkm := Finset.mem_range.mp hkm'
              have hpreγ : z.take (k * Lblk) <+: γ := by
                rw [← hvk_take k hkm.le, take_prefix_iff_le_inter vm γ (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hkm.le)]
                exact hkc
              have hg_le := (hblk_flip_g k hkm).2 hpreγ
              rw [norm_mul]
              refine (mul_le_mul (hbrack k hkm) hg_le (norm_nonneg _)
                (mul_nonneg (CdiffAD_nonneg hd ε) (sum_nonneg fun _ _ => mul_nonneg (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _)))).trans ?_
              by_cases hm2 : m < 2
              · have hem : ((range m).erase k).filter (fun j => j * Lblk ≤ ca) = ∅ := by
                  ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
                rw [hem, Finset.sum_empty, mul_zero, zero_mul]
                exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (CdiffAD_nonneg hd ε) (CflipA_nonneg hd ε h))
                  (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _)) (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _)
              · push Not at hm2
                have hrearr : ∀ (A B C D : ℝ), (A * B) * (C * D) = A * C * (B * D) := fun _ _ _ _ => by ring
                rw [hrearr]
                have hsum_le : (∑ j ∈ ((range m).erase k).filter (fun j => j * Lblk ≤ ca),
                      dpow (d - 1) ((1 - lam) * (((m - 2) * Lblk : ℕ) : ℝ)) *
                        dpow (d - 1) ((1 - lam) * (unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] : ℝ))) *
                    dpow (d - 1) ((1 - lam) * ((Lblk + (γ.length - k * Lblk) : ℕ) : ℝ)) ≤
                    dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                      dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                      ∑ j ∈ (range m).filter (fun j => j * Lblk ≤ ca),
                        dpow (d - 1) ((1 - lam) * ((ca - (j + 1) * Lblk : ℕ) : ℝ)) := by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  have hsub : ((range m).erase k).filter (fun j => j * Lblk ≤ ca) ⊆
                      (range m).filter (fun j => j * Lblk ≤ ca) :=
                    Finset.filter_subset_filter _ (Finset.erase_subset _ _)
                  refine (Finset.sum_le_sum fun j hj => ?_).trans
                    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                      mul_nonneg (mul_nonneg (SC.Proj.dpow_nonneg _ _) (SC.Proj.dpow_nonneg _ _)) (SC.Proj.dpow_nonneg _ _))
                  obtain ⟨hje, hjc⟩ := Finset.mem_filter.mp hj
                  have hjm := Finset.mem_range.mp (Finset.mem_of_mem_erase hje)
                  have hprea : z.take (j * Lblk) <+: a := by
                    rw [← hvk_take j hjm.le, take_prefix_iff_le_inter vm a (by rw [hvm_len]; exact Nat.mul_le_mul_right Lblk hjm.le)]
                    exact hjc
                  have hst := unionLen_step_ge_add_tail hjm hmL_le hprea
                  change Lblk + (a.length - ca) + (ca - (j + 1) * Lblk) ≤
                    unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] at hst
                  have hoff := unionLen_triple_le_offdiag vm γ a
                  rw [hvm_len] at hoff
                  change unionLen [vm, γ, a] ≤ m * Lblk + (γ.length - cγ) + (a.length - ca) at hoff
                  have hrm2 : (m - 2) * Lblk + Lblk + Lblk = m * Lblk := by
                    have : m - 2 + 2 = m := by omega
                    calc (m - 2) * Lblk + Lblk + Lblk = (m - 2 + 2) * Lblk := by ring
                      _ = m * Lblk := by rw [this]
                  have hexp : unionLen [vm, γ, a] + (cγ - k * Lblk) + (ca - (j + 1) * Lblk) ≤
                      (m - 2) * Lblk + unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] +
                        (Lblk + (γ.length - k * Lblk)) := by omega
                  rw [← dpow_add_eq, ← dpow_add_eq, ← dpow_add_eq, ← dpow_add_eq]
                  refine dpow_mono_le hd' ?_
                  have hR : ((unionLen [vm, γ, a] + (cγ - k * Lblk) + (ca - (j + 1) * Lblk) : ℕ) : ℝ) ≤
                      (((m - 2) * Lblk + unionLenFrom (z.take (j * Lblk)) [z.take ((j + 1) * Lblk), a] +
                        (Lblk + (γ.length - k * Lblk)) : ℕ) : ℝ) := by exact_mod_cast hexp
                  simp only [Nat.cast_add] at hR ⊢; nlinarith only [hR, hlam0, hlam1]
                calc _ ≤ CdiffAD hd ε * CflipA hd ε * (dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) *
                        dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ)) *
                        ∑ j ∈ (range m).filter (fun j => j * Lblk ≤ ca),
                          dpow (d - 1) ((1 - lam) * ((ca - (j + 1) * Lblk : ℕ) : ℝ))) :=
                      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (CdiffAD_nonneg hd ε) (CflipA_nonneg hd ε h))
                  _ = _ := by ring
            calc _ ≤ (CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ))) *
                  (∑ k ∈ (range m).filter (fun k => k * Lblk ≤ cγ),
                    dpow (d - 1) ((1 - lam) * ((cγ - k * Lblk : ℕ) : ℝ))) *
                  (∑ j ∈ (range m).filter (fun j => j * Lblk ≤ ca),
                    dpow (d - 1) ((1 - lam) * ((ca - (j + 1) * Lblk : ℕ) : ℝ))) :=
                  (Finset.sum_le_sum hterm_k).trans_eq (by rw [← Finset.sum_mul, ← Finset.mul_sum])
              _ ≤ (CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ))) * 3 * 4 := by
                  have hnn : 0 ≤ CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) :=
                    mul_nonneg (mul_nonneg (CdiffAD_nonneg hd ε) (CflipA_nonneg hd ε h)) (SC.Proj.dpow_nonneg _ _)
                  exact mul_le_mul (mul_le_mul_of_nonneg_left (sum_geom_dpow_prefix_le hd Q ε h hlam_le hL1 m cγ) hnn)
                    (sum_geom_dpow_shift_le hd Q ε h hlam_le hL1 m ca)
                    (sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _) (mul_nonneg hnn (by norm_num))
              _ = 12 * CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by ring
          calc _ ≤ 3 * CmixAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) +
                12 * CdiffAD hd ε * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) :=
                add_le_add hDiag hOff
            _ = CmixQD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by unfold CmixQD; ring
        -- Split all 4 `k3C` values at `vm`:
        obtain ⟨fm, hfm⟩ : ∃ fm, z.length + 1 - m = fm + 1 := ⟨z.length + 1 - m - 1, by omega⟩
        have hsp_k3 : ∀ (st' : Pos (d - 1) → Bool) (ov' : Option (Pos (d - 1) × ℝ)),
            z ∈ nodes (promAt T0 st') → (∀ k < m, ov'.map Prod.fst ≠ some (z.take ((k + 1) * Lblk))) →
            (k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov' σu σ z : ℂ) =
            (∏ k ∈ range m, (bA Lblk (promAt T0 st') ov' σu σ (z.take (k * Lblk)) ((z.take ((k + 1) * Lblk)).drop (k * Lblk)) : ℂ)) *
              (expC Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov' σu σ (fm + 1) vm z : ℂ) :=
          fun st' ov' hzn' hno' => by
            unfold k3C; rw [if_pos hzn']
            have h1 := expC_split_regular hd ε (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false))
              ov' σu σ z m (z.length + 1) 0 (Nat.zero_le _) hmL_le (by omega)
              (fun k _ hk => hreg_lt k hk) (fun k _ hk => hno' k hk)
            simp only [zero_mul, List.take_zero, Nat.sub_zero, Nat.Ico_zero_eq_range, hfm] at h1
            rw [h1, Complex.ofReal_mul, Complex.ofReal_prod]
        have hsp_n1 := hsp_k3 st₁ none hzn (fun _ _ he => by cases he)
        have hsp_n0 := hsp_k3 st₀ none hzn0 (fun _ _ he => by cases he)
        have hsp_o1 := hsp_k3 st₁ ov hzn hno_ov_hit
        have hsp_o0 := hsp_k3 st₀ ov hzn0 hno_ov_hit
        rcases hreg_end with hnr | ⟨hreg_vm, hlt_vm⟩
        · -- **Branch A (`isRegOf (fun _ => false) vm = false`)**:
          by_cases hvmγ : vm <+: γ
          · -- Subbranch A1 (`vm <+: γ`): `γ.length ≤ vm.length + Blast + 4 ≤ vm.length + 2 * Blast`!
            have hvm_reg_prev : ∀ k < vm.length / Lblk, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 (fun _ => 0) (fun _ => 1)) (vm.take (k * Lblk)) = true := by
              intro k hk
              rw [hvm_len, Nat.mul_div_cancel _ (by omega)] at hk
              rw [hvk_take k hk.le, hf_zero]; exact hreg_lt k hk
            have hγ_le := leaf_shortAt_length_le_add_Blast hd ε hbal (fun _ => 0) (fun _ => 1)
              (hshort_zero.symm ▸ hγ) hvmγ ⟨m, by rw [hvm_len]; ring⟩ hvm_reg_prev (by rw [hf_zero]; exact hnr)
            have hk1 := k3C_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st₁ σu σ hm0 hal hreg0 hγ hnot_aγ haz
            have hk0 := k3C_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st₀ σu σ hm0 hal hreg0 hγ hnot_aγ haz
            rw [show ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
                  (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
                ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
                  (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
                ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
                  (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
                ((k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
                  (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) by ring]
            have h1 : ‖(k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
                (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
                CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
              rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have h0 : ‖(k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
                (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)‖ ≤
                CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
              rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            have hun_le : unionLen [z, γ, a] ≤ unionLen [z, a] + 2 * Blast := by
              have h1' := unionLen_triple_le_pair_add_sub (y := a) hvm_pre_z hvmγ; omega
            have hc_le : 2 * CdiffCD hd ε * (d : ℝ) ^ (2 * Blast) ≤ CmixCD hd ε h := by
              unfold CmixCD
              have h1' : (d : ℝ) ^ (2 * Blast) ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
              have hmax_nn : 0 ≤ max (CbC hd ε) (lastMax hd ε) := le_trans (CbC_nonneg hd ε) (le_max_left _ _)
              have hnn : 0 ≤ CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
                  3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε + 2 * CflipC hd ε h :=
                add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQD_nonneg hd ε h) hmax_nn)
                  (CmixBCD_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
                  (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h)))
                  (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h))
              calc 2 * CdiffCD hd ε * (d : ℝ) ^ (2 * Blast)
                  ≤ 2 * CdiffCD hd ε * (d : ℝ) ^ (3 * Blast) :=
                    mul_le_mul_of_nonneg_left h1' (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
                _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
            calc _ ≤ 2 * CdiffCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [z, a] : ℝ)) := by
                  linarith [(norm_sub_le _ _).trans (add_le_add h1 h0)]
              _ ≤ 2 * CdiffCD hd ε * ((d : ℝ) ^ (2 * Blast) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
              _ = (2 * CdiffCD hd ε * (d : ℝ) ^ (2 * Blast)) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by ring
              _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
          · -- Subbranch A2 (`¬ (vm <+: γ)`): ALL FOUR last pieces are IDENTICAL `Lval`!
            have hmn_T0 : ∀ k < vm.length, ∀ s', T0.sub (vm.take k) = some s' → 2 ≤ s'.mn := by
              by_cases hm0' : m = 0
              · intro k hk; rw [hvm_len, hm0', zero_mul] at hk; omega
              · have hsplit_vm : vm = z.take ((m - 1) * Lblk) ++ (z.take (m * Lblk)).drop ((m - 1) * Lblk) := by
                  have h1 : z.take ((m - 1) * Lblk) = (z.take (m * Lblk)).take ((m - 1) * Lblk) := by
                    rw [List.take_take, min_eq_left (Nat.mul_le_mul_right Lblk (Nat.sub_le m 1))]
                  rw [h1, List.take_append_drop]
                have hdrop_len : ((z.take (m * Lblk)).drop ((m - 1) * Lblk)).length ≤ Lblk := by
                  rw [List.length_drop, List.length_take, min_eq_left hmL_le]
                  have : (m - 1) * Lblk + Lblk = m * Lblk := by
                    calc (m - 1) * Lblk + Lblk = (m - 1 + 1) * Lblk := by ring
                      _ = m * Lblk := by rw [Nat.sub_add_cancel (by omega)]
                  omega
                rw [hsplit_vm]
                exact mn_ge_two_strict_prefixes hL1 hb2 (isRegOf_mem_regRootsT0 (hreg_lt (m - 1) (by omega))) _ hdrop_len
            have hprom_eq : (promAt T0 st₁).sub vm = (promAt T0 st₀).sub vm :=
              promAt_sub_eq_of_agree_below vm T0 st₁ st₀ hmn_T0 fun δ => by
                dsimp only [st₁, st₀]
                have hne : vm ++ δ ≠ γ := fun he => hvmγ ⟨δ, he⟩
                rw [Function.update_of_ne hne, Function.update_of_ne hne]
            set Lval : ℂ := (lC (promAt T0 st₀) σu σ vm (z.drop (m * Lblk)) : ℂ)
            have hsub_mx : ((promAt T0 st₀).sub vm |>.getD PTree.leaf).mx ≤ Blast := by
              cases ha : (promAt T0 st₀).sub vm with
              | none => simp
              | some sa =>
                obtain ⟨sb, hsb, hle⟩ := promAt_sub_le_mxDO T0 st₀ vm sa ha
                have hmxB := T0_sub_mx_le_BlastDO hd ε hbal hmL_le hreg_lt hnr hsb
                simp only [Option.getD_some]; omega
            have hz_le : z.length ≤ vm.length + Blast := by
              have happ : vm ++ z.drop (m * Lblk) = z := List.take_append_drop _ _
              obtain ⟨sa, hsa, hmem_sa⟩ := sub_mem_nodes_of_mem_nodes_appendDO (promAt T0 st₀) vm (z.drop (m * Lblk)) (happ.symm ▸ hzn0)
              have hlt_sa := length_lt_mx_of_mem_nodes hmem_sa
              rw [hsa, Option.getD_some] at hsub_mx; rw [List.length_drop] at hlt_sa; omega
            have hL_norm : ‖Lval‖ ≤ lastMax hd ε := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact lC_abs_le_lastMaxDO hd ε _ vm _ hsub_mx σu σ
            have he_n1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) = Q_n1 * Lval := by
              rw [hsp_n1, expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]; congr 1; unfold Lval lC; rw [hprom_eq]
            have he_n0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) = Q_n0 * Lval := by
              rw [hsp_n0, expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
            have he_o1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_o1 * Lval := by
              rw [hsp_o1, expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]; congr 1; unfold Lval lC; rw [hprom_eq]
            have he_o0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_o0 * Lval := by
              rw [hsp_o0, expC, if_pos hvm_pre_z, if_neg (by rw [hnr]; simp), hvm_len]
            rw [he_n1, he_n0, he_o1, he_o0,
              show (Q_n1 * Lval - Q_n0 * Lval) - (Q_o1 * Lval - Q_o0 * Lval) =
                ((Q_n1 - Q_n0) - (Q_o1 - Q_o0)) * Lval by ring, norm_mul]
            have hun_le : unionLen [z, γ, a] ≤ unionLen [vm, γ, a] + Blast := by
              have := unionLen_triple_le_take_add_sub (γ := γ) (y := a) hvm_pre_z; omega
            have hc_le : CmixQD hd ε * lastMax hd ε * (d : ℝ) ^ Blast ≤ CmixCD hd ε h := by
              unfold CmixCD
              have h1' : lastMax hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_right _ _
              have h2' : (d : ℝ) ^ Blast ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
              have hnn : 0 ≤ CmixBCD hd ε + 3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε +
                  2 * CflipC hd ε h + 2 * CdiffCD hd ε :=
                add_nonneg (add_nonneg (add_nonneg (add_nonneg (CmixBCD_nonneg hd ε h)
                  (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
                  (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h)))
                  (mul_nonneg (by norm_num) (CflipC_nonneg hd ε h)))
                  (mul_nonneg (by norm_num) (CdiffCD_nonneg hd ε))
              calc CmixQD hd ε * lastMax hd ε * (d : ℝ) ^ Blast
                  ≤ CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) * (d : ℝ) ^ (3 * Blast) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left h1' (CmixQD_nonneg hd ε h)) h2'
                      (pow_nonneg hd0.le _) (mul_nonneg (CmixQD_nonneg hd ε h) (le_trans (CbC_nonneg hd ε) (le_max_left _ _)))
                _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hd0.le _)
            calc _ ≤ (CmixQD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ))) * lastMax hd ε :=
                  mul_le_mul hQ_mix hL_norm (norm_nonneg _) (mul_nonneg (CmixQD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
              _ ≤ CmixQD hd ε * lastMax hd ε * ((d : ℝ) ^ Blast * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) := by
                  rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le)
                    (mul_nonneg (CmixQD_nonneg hd ε h) (lastMax_nonneg hd ε))
              _ = (CmixQD hd ε * lastMax hd ε * (d : ℝ) ^ Blast) * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by ring
              _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) :=
                  mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
        · -- **Branch B (`isRegOf (fun _ => false) vm = true`, `z.length < m * Lblk + Lblk`)**:
          set c_n1 : ℂ := (bC Lblk (promAt T0 st₁) none σu σ vm (z.drop (m * Lblk)) : ℂ)
          set c_n0 : ℂ := (bC Lblk (promAt T0 st₀) none σu σ vm (z.drop (m * Lblk)) : ℂ)
          set c_o1 : ℂ := (bC Lblk (promAt T0 st₁) ov σu σ vm (z.drop (m * Lblk)) : ℂ)
          set c_o0 : ℂ := (bC Lblk (promAt T0 st₀) ov σu σ vm (z.drop (m * Lblk)) : ℂ)
          have he_n1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) = Q_n1 * c_n1 := by
            rw [hsp_n1, expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          have he_n0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) = Q_n0 * c_n0 := by
            rw [hsp_n0, expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          have he_o1 : (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_o1 * c_o1 := by
            rw [hsp_o1, expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          have he_o0 : (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) = Q_o0 * c_o0 := by
            rw [hsp_o0, expC, if_pos hvm_pre_z, if_pos hreg_vm, if_pos (by rw [hvm_len]; exact hlt_vm), hvm_len]
          rw [he_n1, he_n0, he_o1, he_o0,
            show (Q_n1 * c_n1 - Q_n0 * c_n0) - (Q_o1 * c_o1 - Q_o0 * c_o0) =
              ((Q_n1 - Q_n0) - (Q_o1 - Q_o0)) * c_n1 +
              (Q_o1 - Q_o0) * (c_n1 - c_o1) +
              (Q_n0 - Q_o0) * (c_n1 - c_n0) +
              Q_o0 * ((c_n1 - c_n0) - (c_o1 - c_o0)) by ring]
          have hcn1_n : ‖c_n1‖ ≤ CbC hd ε :=
            (z4bC_norm_and_diff_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 (fun _ => 0) (fun _ => 1)
              st₁ none σu σ hs_zero hov_none_z hw0 vm (z.drop (m * Lblk)) (by rw [hf_zero]; exact hreg_vm)
              (fun _ _ he => by cases he) (by rw [List.length_drop]; omega)).2.1
          have hnbC := nablaQ_bC_none_sub_ov_le hd Q ε h hlam0 hlam_le h150 T0 hbal st σu σ hm0 hal hreg0 hγ hnot_aγ
            vm (z.drop (m * Lblk)) hreg_vm (hact_le m le_rfl)
          have hfl_bC := nablaQ_z4bC_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal (fun _ => 0) (fun _ => 1)
            st none σu σ hs_zero hov_none_z hw0 (hshort_zero.symm ▸ hγ) vm (z.drop (m * Lblk))
            (by rw [hf_zero]; exact hreg_vm) (fun _ _ he => by cases he)
          dsimp only at hfl_bC
          have hun_le : unionLen [z, γ, a] ≤ unionLen [vm, γ, a] + Lblk := by
            have := unionLen_triple_le_take_add_sub (γ := γ) (y := a) hvm_pre_z; omega
          have hT1 : ‖((Q_n1 - Q_n0) - (Q_o1 - Q_o0)) * c_n1‖ ≤
              CmixQD hd ε * CbC hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
            rw [norm_mul]
            calc _ ≤ (CmixQD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ))) * CbC hd ε :=
                  mul_le_mul hQ_mix hcn1_n (norm_nonneg _) (mul_nonneg (CmixQD_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _))
              _ ≤ CmixQD hd ε * CbC hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) := by
                  rw [mul_right_comm]; exact mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (CmixQD_nonneg hd ε h) (CbC_nonneg hd ε))
              _ = _ := by ring
          have hT2 : ‖(Q_o1 - Q_o0) * (c_n1 - c_o1)‖ ≤
              3 * CflipA hd ε * CdiffBCD hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
            by_cases hvma : vm <+: a
            · rw [norm_mul]
              have hc_d : ‖c_n1 - c_o1‖ ≤ CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - vm.length : ℕ) : ℝ)) := by
                simpa only [c_n1, c_o1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using (hnbC.2 hvma).1
              have hle_u : unionLen [vm, γ, a] ≤ unionLen [vm, γ] + (a.length - vm.length) := by
                have h1 := unionLen_triple_le_pair_add_sub (y := γ) (List.prefix_refl vm) hvma
                have hcomm : unionLen [vm, γ, a] = unionLen [vm, a, γ] := by
                  simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
                  congr 1; rw [Finset.union_comm (routeE γ) (routeE a)]
                rw [hcomm]; exact h1
              calc _ ≤ (3 * CflipA hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ] : ℝ))) *
                    (CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * ((a.length - vm.length : ℕ) : ℝ))) :=
                    mul_le_mul hQo_flip hc_d (norm_nonneg _) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (SC.Proj.dpow_nonneg _ _))
                _ = 3 * CflipA hd ε * CdiffBCD hd ε *
                    dpow (d - 1) ((1 - lam) * ((unionLen [vm, γ] + (a.length - vm.length) : ℕ) : ℝ)) := by
                    rw [mul_assoc (3 * CflipA hd ε), mul_left_comm (dpow _ _), ← dpow_add_eq, ← mul_assoc]
                    congr 2; push_cast; ring
                _ ≤ 3 * CflipA hd ε * CdiffBCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) :=
                    mul_le_mul_of_nonneg_left (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hle_u) (by linarith)))
                      (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (CdiffBCD_nonneg hd ε))
                _ ≤ 3 * CflipA hd ε * CdiffBCD hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (CdiffBCD_nonneg hd ε))
                _ = _ := by ring
            · dsimp only [c_n1, c_o1]
              rw [congrArg Complex.ofReal (hnbC.1 hvma).1, sub_self, mul_zero, norm_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [CflipA_nonneg hd ε h]) (CdiffBCD_nonneg hd ε))
                (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
          have hT3 : ‖(Q_n0 - Q_o0) * (c_n1 - c_n0)‖ ≤
              4 * CdiffAD hd ε * CflipBC hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
            by_cases hvmγ : vm <+: γ
            · rw [norm_mul]
              have hc_f : ‖c_n1 - c_n0‖ ≤ CflipBC hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ)) :=
                (hfl_bC.2 hvmγ).2.1.trans (mul_le_mul_of_nonneg_left
                  (dpow_mono_le hd' (by nlinarith only [hlam0, Nat.cast_nonneg (α := ℝ) (γ.length - vm.length)]))
                  (CflipBC_nonneg hd ε h))
              have hle_u : unionLen [vm, γ, a] ≤ unionLen [vm, a] + (γ.length - vm.length) :=
                unionLen_triple_le_pair_add_sub (y := a) (List.prefix_refl vm) hvmγ
              calc _ ≤ (4 * CdiffAD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, a] : ℝ))) *
                    (CflipBC hd ε * dpow (d - 1) ((1 - lam) * ((γ.length - vm.length : ℕ) : ℝ))) :=
                    mul_le_mul hQ0_diff hc_f (norm_nonneg _) (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (SC.Proj.dpow_nonneg _ _))
                _ = 4 * CdiffAD hd ε * CflipBC hd ε *
                    dpow (d - 1) ((1 - lam) * ((unionLen [vm, a] + (γ.length - vm.length) : ℕ) : ℝ)) := by
                    rw [mul_assoc (4 * CdiffAD hd ε), mul_left_comm (dpow _ _), ← dpow_add_eq, ← mul_assoc]
                    congr 2; push_cast; ring
                _ ≤ 4 * CdiffAD hd ε * CflipBC hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) :=
                    mul_le_mul_of_nonneg_left (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hle_u) (by linarith)))
                      (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (CflipBC_nonneg hd ε h))
                _ ≤ 4 * CdiffAD hd ε * CflipBC hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hdp_shift hun_le) (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (CflipBC_nonneg hd ε h))
                _ = _ := by ring
            · dsimp only [c_n1, c_n0]
              rw [congrArg Complex.ofReal (hfl_bC.1 hvmγ).2, sub_self, mul_zero, norm_zero]
              exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith [CdiffAD_nonneg hd ε]) (CflipBC_nonneg hd ε h))
                (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
          have hT4 : ‖Q_o0 * ((c_n1 - c_n0) - (c_o1 - c_o0))‖ ≤
              CmixBCD hd ε * (d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by
            by_cases hboth : vm <+: a ∧ vm <+: γ
            · rw [norm_mul]
              have hc_m := (hnbC.2 hboth.1).2.2.2 hboth.2
              have hlen_eq : vm.length + unionLenFrom vm [γ, a] = unionLen [vm, γ, a] := by
                have h1 := length_add_unionLenFrom_eq hboth.2 hboth.1
                have hsub : routeE vm ⊆ routeE γ ∪ routeE a := fun p hp =>
                  Finset.mem_union_left _ (by
                    obtain ⟨h1', hpre⟩ := (mem_routeE_iff vm p).mp hp
                    exact (mem_routeE_iff γ p).mpr ⟨h1', hpre.trans hboth.2⟩)
                have hu : unionLen [vm, γ, a] = unionLen [γ, a] := by
                  simp only [unionLen, List.foldr_cons, List.foldr_nil, Finset.union_empty]
                  congr 1; exact Finset.union_eq_right.mpr hsub
                rw [hu]; exact h1
              calc _ ≤ dpow (d - 1) ((1 - lam) * (vm.length : ℝ)) *
                    (CmixBCD hd ε * dpow (d - 1) ((1 - lam) * (unionLenFrom vm [γ, a] : ℝ))) :=
                    mul_le_mul hQo0_norm hc_m (norm_nonneg _) (SC.Proj.dpow_nonneg _ _)
                _ = CmixBCD hd ε * dpow (d - 1) ((1 - lam) * (unionLen [vm, γ, a] : ℝ)) := by
                    rw [← mul_assoc, mul_comm (dpow _ _) (CmixBCD hd ε), mul_assoc, ← dpow_add_eq, ← hlen_eq]
                    congr 2; push_cast; ring
                _ ≤ CmixBCD hd ε * ((d : ℝ) ^ Lblk * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ))) :=
                    mul_le_mul_of_nonneg_left (hdp_shift hun_le) (CmixBCD_nonneg hd ε h)
                _ = _ := by ring
            · have hzero : (c_n1 - c_n0) - (c_o1 - c_o0) = 0 := by
                by_cases hvma : vm <+: a
                · have hnpγ : ¬ (vm <+: γ) := fun h' => hboth ⟨hvma, h'⟩
                  have he := (hnbC.2 hvma).2.2.1 hnpγ
                  dsimp only [c_n1, c_n0, c_o1, c_o0]; rw [he.1, he.2]; ring
                · have he := hnbC.1 hvma
                  dsimp only [c_n1, c_n0, c_o1, c_o0]; rw [he.1, he.2]; ring
              rw [hzero, mul_zero, norm_zero]
              exact mul_nonneg (mul_nonneg (CmixBCD_nonneg hd ε h) (pow_nonneg hd0.le _)) (SC.Proj.dpow_nonneg _ _)
          have hc_le : (CmixQD hd ε * CbC hd ε + CmixBCD hd ε + 3 * CflipA hd ε * CdiffBCD hd ε +
              4 * CdiffAD hd ε * CflipBC hd ε) * (d : ℝ) ^ Lblk ≤ CmixCD hd ε h := by
            unfold CmixCD
            have h1' : CbC hd ε ≤ max (CbC hd ε) (lastMax hd ε) := le_max_left _ _
            have h2' : (d : ℝ) ^ Lblk ≤ (d : ℝ) ^ (3 * Blast) := hpow_mono (by omega)
            have h3' : CmixQD hd ε * CbC hd ε + CmixBCD hd ε + 3 * CflipA hd ε * CdiffBCD hd ε +
                4 * CdiffAD hd ε * CflipBC hd ε ≤
                CmixQD hd ε * max (CbC hd ε) (lastMax hd ε) + CmixBCD hd ε +
                  3 * CflipA hd ε * CdiffBCD hd ε + 4 * CdiffAD hd ε * CflipBC hd ε +
                  2 * CflipC hd ε h + 2 * CdiffCD hd ε := by
              linarith only [mul_le_mul_of_nonneg_left h1' (CmixQD_nonneg hd ε h),
                CflipC_nonneg hd ε h, CdiffCD_nonneg hd ε]
            have hnn : 0 ≤ CmixQD hd ε * CbC hd ε + CmixBCD hd ε + 3 * CflipA hd ε * CdiffBCD hd ε +
                4 * CdiffAD hd ε * CflipBC hd ε :=
              add_nonneg (add_nonneg (add_nonneg (mul_nonneg (CmixQD_nonneg hd ε h) (CbC_nonneg hd ε))
                (CmixBCD_nonneg hd ε h)) (mul_nonneg (mul_nonneg (by norm_num) (CflipA_nonneg hd ε h)) (CdiffBCD_nonneg hd ε)))
                (mul_nonneg (mul_nonneg (by norm_num) (CdiffAD_nonneg hd ε)) (CflipBC_nonneg hd ε h))
            exact mul_le_mul h3' h2' (pow_nonneg hd0.le _) (hnn.trans h3')
          have htri := ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add hT1 hT2)) hT3)) hT4))
          calc _ ≤ (CmixQD hd ε * CbC hd ε + CmixBCD hd ε + 3 * CflipA hd ε * CdiffBCD hd ε +
                  4 * CdiffAD hd ε * CflipBC hd ε) * (d : ℝ) ^ Lblk *
                  dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := by linarith
            _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) :=
                mul_le_mul_of_nonneg_right hc_le (SC.Proj.dpow_nonneg _ _)
      · have hzn0 : z ∉ nodes (promAt T0 st₀) := mt hzn_iff.mpr hzn
        simp only [k3C, hzn, hzn0, ↓reduceIte, Complex.ofReal_zero, sub_self, norm_zero]
        exact mul_nonneg hCm_nn (SC.Proj.dpow_nonneg _ _)

end RouteOverrideDO

/-! ## 2. All-case `nablaQ` bounds for `z4K`, `z4KOrig`, `z4DO_K`, `z4Delta`, `z4DeltaOrig`, `z4DO_Delta` -/

section AllCaseZ4DO

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "Lblk" => (D0.len d (D0.small hd ε))
local notation "bblk" => (ConcreteCA1.L.bblkT d (D0.small hd ε))
local notation "Bbuf" => (D0.buffer d (D0.small hd ε))
local notation "dec" => (D8.decay L₀)

/-- Combined `(d, ε)` constant for the mixed second difference of `z4DO_K` across ALL `k4case2` cases. -/
def CmixDO : ℝ := CmixC hd ε h + CmixCD hd ε h

include h in
lemma CmixDO_nonneg : 0 ≤ CmixDO hd ε h :=
  add_nonneg (CmixC_nonneg hd ε h) (CmixCD_nonneg hd ε h)

/-- First leaf-flip bound for `z4K` (`g = none` and all 4 `k4case2` cases) for any `γ ∈ leaves (shortAt)`. -/
theorem nablaQ_z4K_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (g : Option ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖z4K Lblk bblk Bbuf ω g T0 J f st₁ σu σ w z -
      z4K Lblk bblk Bbuf ω g T0 J f st₀ σu σ w z‖ ≤
      CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hov_none : OvOK Lblk bblk T0 f none := fun _ _ he => by cases he
  have hnone := nablaQ_z4C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st none σu σ hs hov_none hw hγ z
  cases g with
  | none => simpa [z4K] using hnone
  | some g0 =>
    unfold z4K; dsimp only
    cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g0 T0 J (fun p => f p = true) with
    | a =>
      simp only [sub_self, norm_zero]
      exact mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)
    | b => exact hnone
    | d => exact hnone
    | c =>
      have hov_c : OvOK Lblk bblk T0 f (some (k4a Lblk Bbuf ω g0 J, pN (d - 1))) := fun a' pa' heq => by
        simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, SC.Proj.k4c_reach hL1 hc⟩
      exact nablaQ_z4C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal W θ st _ σu σ hs hov_c hw hγ z

/-- First leaf-flip bound for `z4KOrig` (`g = none` and all `k4case2` cases) for any `γ ∈ leaves T0`. -/
theorem nablaQ_z4KOrig_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (J : ℕ → Fin (d - 1 + 1)) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : ∀ st', TFeas (promAt T0 st') σu σ)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0)
    (g : Option ℕ) (z : Pos (d - 1)) :
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖(z4KOrig Lblk bblk Bbuf ω g T0 J st₁ σu σ z : ℂ) -
      (z4KOrig Lblk bblk Bbuf ω g T0 J st₀ σu σ z : ℂ)‖ ≤
      CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  dsimp only
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hStop0 : StopOK Lblk bblk T0 (fun _ => false) := fun r hr => by simp at hr
  have hact0 : ∀ st', actT bblk T0 (fun _ => false) st' = promAt T0 st' := fun st' => by
    rw [actT, shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)]
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := proj6_const_le_reserve hd ε h
  have hk3_none : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun st' z' => by
    have h1 := hk6.1 T0 hbal (fun _ => false) hStop0 st' σu σ (hact0 st' ▸ hfeas st') z'
    rw [hact0 st'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
  have hov_none : OvOK Lblk bblk T0 (fun _ => false) none := fun _ _ he => by cases he
  have hnone := nablaQ_k3C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st none σu σ hov_none hk3_none hγ z
  cases g with
  | none => simpa [z4KOrig] using hnone
  | some g0 =>
    unfold z4KOrig k4C; dsimp only
    cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g0 T0 J (fun _ => False) with
    | a =>
      simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact mul_nonneg (CflipC_nonneg hd ε h) (SC.Proj.dpow_nonneg _ _)
    | b => exact hnone
    | d => exact hnone
    | c =>
      have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext p; simp
      have hov_c : OvOK Lblk bblk T0 (fun _ => false) (some (k4a Lblk Bbuf ω g0 J, pN (d - 1))) := fun a' pa' heq => by
        simp only [Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc)⟩
      have hk3_c : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false))
            (some (k4a Lblk Bbuf ω g0 J, pN (d - 1))) σu σ z'| ≤
          D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun st' z' => by
        have h1 := (hk6.2.2.1 T0 hbal (fun _ => false) hStop0 st' σu σ (hact0 st' ▸ hfeas st') Bbuf ω g0 J
          (by rw [hpf]; exact hc) z').1
        rw [hact0 st'] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
      exact nablaQ_k3C_flip_le_of_rate hd Q ε h hlam0 hlam_le h150 T0 hbal st _ σu σ hov_c hk3_c hγ z

/-- **All-case mixed second difference for `z4DO_K`** (`g = none` AND all 4 `k4case2` cases!)
on ALL of `dom L₀`, for ANY `γ ∈ leaves (shortAt) ∩ leaves T0` with `∀ y ∈ S, ¬ y <+: γ`. -/
theorem nablaQ_z4DO_K_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : ∀ st', TFeas (promAt T0 st') σu σ)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (hγT0 : γ ∈ leaves T0)
    (hno_γ : ∀ y ∈ stopSet Lblk bblk T0 W θ, ¬ y <+: γ)
    (g : Option ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖z4DO_K Lblk bblk Bbuf ω g T0 J f st₁ σu σ w z -
      z4DO_K Lblk bblk Bbuf ω g T0 J f st₀ σu σ w z‖ ≤
      CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
  classical
  dsimp only
  set f := stoppedFn Lblk bblk T0 W θ
  set S := stopSet Lblk bblk T0 W θ
  set st₁ := Function.update st γ true
  set st₀ := Function.update st γ false
  have hd' : 2 ≤ d - 1 + 1 := by omega
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hlam1 : lam ≤ 1 := hlam_le.trans (by
    have hb := beta_le_tiny_log hd ε h
    have hlog := ConcreteCA1.L.log_pos_of_two_le hd
    unfold D8.decay; change D0.beta hd ε / (4 * Real.log d) ≤ 1
    rw [div_le_one (by positivity)]; linarith)
  have hSum_nn : 0 ≤ ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
    Finset.sum_nonneg fun _ _ => SC.Proj.dpow_nonneg _ _
  have hStop0 : StopOK Lblk bblk T0 (fun _ => false) := fun r hr => by simp at hr
  have hact0 : ∀ st', actT bblk T0 (fun _ => false) st' = promAt T0 st' := fun st' => by
    rw [actT, shortAt_eq_self_of_all_false T0 _ (fun _ => rfl)]
  have hk6 := (D0.proj6 hd ε h).choose_spec.2
  have hC6 : (D0.proj6 hd ε h).choose ≤ D0.reserve hd ε h := proj6_const_le_reserve hd ε h
  have hk3_none : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z'| ≤
      D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun st' z' => by
    have h1 := hk6.1 T0 hbal (fun _ => false) hStop0 st' σu σ (hact0 st' ▸ hfeas st') z'
    rw [hact0 st'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
  have hov_none : OvOK Lblk bblk T0 f none := fun _ _ he => by cases he
  have hmix_none := nablaQ_z4C_mixed_le_of_rate hd Q ε h hlam0 hlam_le h150
    T0 hbal W θ st none σu σ hs hov_none hk3_none hw hγ hγT0 hno_γ z
  have hCc_le : CmixC hd ε h ≤ CmixDO hd ε h := le_add_of_nonneg_right (CmixCD_nonneg hd ε h)
  cases g with
  | none =>
    unfold z4DO_K z4K z4KOrig
    rw [show (z4C Lblk bblk T0 f st₁ none σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
        (z4C Lblk bblk T0 f st₀ none σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) =
        (z4C Lblk bblk T0 f st₁ none σu σ w z - z4C Lblk bblk T0 f st₀ none σu σ w z) -
        ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
          (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) by ring]
    exact hmix_none.trans (mul_le_mul_of_nonneg_right hCc_le hSum_nn)
  | some g0 =>
    unfold z4DO_K z4K z4KOrig k4C; dsimp only
    cases hc : SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g0 T0 J (fun p => f p = true) with
    | a =>
      have hc0 := k4case2_orig_of_eq.1 hc; rw [hc0]
      simp only [Complex.ofReal_zero, sub_self, norm_zero]
      exact mul_nonneg (CmixDO_nonneg hd ε h) hSum_nn
    | b =>
      have hc0 := k4case2_orig_of_eq.2.1 hc; rw [hc0]
      rw [show (z4C Lblk bblk T0 f st₁ none σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
          (z4C Lblk bblk T0 f st₀ none σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) =
          (z4C Lblk bblk T0 f st₁ none σu σ w z - z4C Lblk bblk T0 f st₀ none σu σ w z) -
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) by ring]
      exact hmix_none.trans (mul_le_mul_of_nonneg_right hCc_le hSum_nn)
    | c =>
      have hc0 := k4case2_orig_of_eq.2.2.2 hc; rw [hc0]
      set a := k4a Lblk Bbuf ω g0 J
      set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
      have hov_c : OvOK Lblk bblk T0 f ov := fun a' pa' heq => by
        simp only [ov, Option.some.injEq, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact ⟨rfl, SC.Proj.k4c_reach hL1 hc⟩
      have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext p; simp
      have hk3_c : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z'| ≤
          D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun st' z' => by
        have h1 := (hk6.2.2.1 T0 hbal (fun _ => false) hStop0 st' σu σ (hact0 st' ▸ hfeas st') Bbuf ω g0 J
          (by rw [hpf]; exact hc0) z').1
        rw [hact0 st'] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
      have hmix_c := nablaQ_z4C_mixed_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal W θ st ov σu σ hs hov_c hk3_c hw hγ hγT0 hno_γ z
      rw [show (z4C Lblk bblk T0 f st₁ ov σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
          (z4C Lblk bblk T0 f st₀ ov σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
          (z4C Lblk bblk T0 f st₁ ov σu σ w z - z4C Lblk bblk T0 f st₀ ov σu σ w z) -
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) by ring]
      exact hmix_c.trans (mul_le_mul_of_nonneg_right hCc_le hSum_nn)
    | d =>
      -- `z4K = z4C none`, `z4KOrig = k3C ov` (`hc0 = .c`), and `∃ y0 ∈ S, y0 <+: a` ⇒ `¬ (a <+: γ)`!
      obtain ⟨hc0, k0, hk0_le, hk0_stop⟩ := k4case2_orig_of_eq.2.2.1 hc
      rw [hc0]
      set a := k4a Lblk Bbuf ω g0 J
      set ov : Option (Pos (d - 1) × ℝ) := some (a, pN (d - 1))
      set y0 : Pos (d - 1) := SC.Phi.K4.chainPath J (k0 * Lblk)
      have hy0_S : y0 ∈ S := by simpa [f, stoppedFn, S] using hk0_stop
      have hy0_pre_a : y0 <+: a := by
        have h1 : k0 * Lblk ≤ la Lblk (lamK ω g0 Bbuf) :=
          (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk0_le
        have htake : SC.Phi.K4.chainPath J (k0 * Lblk) = (SC.Phi.K4.chainPath J (la Lblk (lamK ω g0 Bbuf))).take (k0 * Lblk) := by
          apply List.ext_getElem
          · simp [SC.Phi.K4.chainPath, min_eq_left h1]
          · intro i _ _; simp [SC.Phi.K4.chainPath]
        change SC.Phi.K4.chainPath J (k0 * Lblk) <+: SC.Phi.K4.chainPath J (la Lblk (lamK ω g0 Bbuf))
        rw [htake]; exact List.take_prefix _ _
      have hnot_aγ : ¬ (a <+: γ) := fun h_aγ => hno_γ y0 hy0_S (hy0_pre_a.trans h_aγ)
      have hpf : (fun p : Pos (d - 1) => (false : Bool) = true) = fun _ => False := by funext p; simp
      obtain ⟨m0, hm0, hal, hreg0⟩ := SC.Proj.k4c_reach hL1 (by rw [hpf]; exact hc0)
      have hk3_ov : ∀ st' z', |k3C Lblk (promAt T0 st') (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z'| ≤
          D0.reserve hd ε h * dpow (d - 1) (ConcreteCA1.L.alphaK5T d s₀ * (z'.length : ℝ)) := fun st' z' => by
        have h1 := (hk6.2.2.1 T0 hbal (fun _ => false) hStop0 st' σu σ (hact0 st' ▸ hfeas st') Bbuf ω g0 J
          (by rw [hpf]; exact hc0) z').1
        rw [hact0 st'] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hC6 (SC.Proj.dpow_nonneg _ _))
      have hmix_d := nablaQ_k3C_none_sub_ov_le_of_rate hd Q ε h hlam0 hlam_le h150
        T0 hbal st σu σ hm0 hal hreg0 hk3_none hk3_ov hγT0 hnot_aγ z
      have hu_le : unionLen [z, γ, y0] ≤ unionLen [z, γ, a] := by
        have hsub : routeE z ∪ (routeE γ ∪ routeE y0) ⊆ routeE z ∪ (routeE γ ∪ routeE a) := by
          intro p hp
          rcases Finset.mem_union.mp hp with hpz | hrest
          · exact Finset.mem_union_left _ hpz
          · rcases Finset.mem_union.mp hrest with hpγ | hpy
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ hpγ)
            · obtain ⟨h1', hpre⟩ := (mem_routeE_iff y0 p).mp hpy
              exact Finset.mem_union_right _ (Finset.mem_union_right _ ((mem_routeE_iff a p).mpr ⟨h1', hpre.trans hy0_pre_a⟩))
        simpa [unionLen] using Finset.card_le_card hsub
      have hterm2 : ‖((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
          ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ))‖ ≤
          CmixCD hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
        calc _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, a] : ℝ)) := hmix_d
          _ ≤ CmixCD hd ε h * dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y0] : ℝ)) :=
              mul_le_mul_of_nonneg_left (dpow_mono_le hd' (mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le) (by linarith)))
                (CmixCD_nonneg hd ε h)
          _ ≤ CmixCD hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun y => dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)))
                  (fun _ _ => SC.Proj.dpow_nonneg _ _) hy0_S) (CmixCD_nonneg hd ε h)
      rw [show (z4C Lblk bblk T0 f st₁ none σu σ w z - (k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) -
          (z4C Lblk bblk T0 f st₀ none σu σ w z - (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ)) =
          ((z4C Lblk bblk T0 f st₁ none σu σ w z - z4C Lblk bblk T0 f st₀ none σu σ w z) -
            ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
              (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ))) +
          (((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) none σu σ z : ℂ)) -
           ((k3C Lblk (promAt T0 st₁) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ) -
            (k3C Lblk (promAt T0 st₀) (isRegOf Lblk bblk T0 (fun _ => false)) ov σu σ z : ℂ))) by ring]
      calc _ ≤ CmixC hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) +
            CmixCD hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) :=
            (norm_add_le _ _).trans (add_le_add hmix_none hterm2)
        _ = CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by unfold CmixDO; ring

/-- First leaf-flip bound for `z4Delta`. -/
theorem nablaQ_z4Delta_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (g0 : ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖z4Delta Lblk bblk Bbuf ω g0 T0 J f st₁ σu σ w z -
      z4Delta Lblk bblk Bbuf ω g0 T0 J f st₀ σu σ w z‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  dsimp only
  have h1 := nablaQ_z4K_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hs hw hγ (some g0) z
  have h0 := nablaQ_z4K_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hs hw hγ none z
  unfold z4Delta
  rw [show (z4K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z) -
      (z4K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z -
        z4K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) =
      (z4K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) -
      (z4K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) by ring]
  linarith [(norm_sub_le _ _).trans (add_le_add h1 h0)]

/-- First leaf-flip bound for `z4DeltaOrig`. -/
theorem nablaQ_z4DeltaOrig_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (J : ℕ → Fin (d - 1 + 1)) (st : Pos (d - 1) → Bool)
    (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : ∀ st', TFeas (promAt T0 st') σu σ)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves T0)
    (g0 : ℕ) (z : Pos (d - 1)) :
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖(z4DeltaOrig Lblk bblk Bbuf ω g0 T0 J st₁ σu σ z : ℂ) -
      (z4DeltaOrig Lblk bblk Bbuf ω g0 T0 J st₀ σu σ z : ℂ)‖ ≤
      2 * CflipC hd ε h * dpow (d - 1) ((1 - lam / 2) * (unionLen [z, γ] : ℝ)) := by
  dsimp only
  have h1 := nablaQ_z4KOrig_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal J st σu σ hfeas hγ (some g0) z
  have h0 := nablaQ_z4KOrig_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal J st σu σ hfeas hγ none z
  unfold z4DeltaOrig
  rw [show ((z4KOrig Lblk bblk Bbuf ω (some g0) T0 J (Function.update st γ true) σu σ z : ℂ) -
        (z4KOrig Lblk bblk Bbuf ω none T0 J (Function.update st γ true) σu σ z : ℂ)) -
      ((z4KOrig Lblk bblk Bbuf ω (some g0) T0 J (Function.update st γ false) σu σ z : ℂ) -
        (z4KOrig Lblk bblk Bbuf ω none T0 J (Function.update st γ false) σu σ z : ℂ)) =
      ((z4KOrig Lblk bblk Bbuf ω (some g0) T0 J (Function.update st γ true) σu σ z : ℂ) -
        (z4KOrig Lblk bblk Bbuf ω (some g0) T0 J (Function.update st γ false) σu σ z : ℂ)) -
      ((z4KOrig Lblk bblk Bbuf ω none T0 J (Function.update st γ true) σu σ z : ℂ) -
        (z4KOrig Lblk bblk Bbuf ω none T0 J (Function.update st γ false) σu σ z : ℂ)) by ring]
  linarith [(norm_sub_le _ _).trans (add_le_add h1 h0)]

/-- **All-case mixed second difference for `z4DO_Delta`** on ALL of `dom L₀`. -/
theorem nablaQ_z4DO_Delta_le_of_rate {lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ dec)
    (h150 : 150 * s₀ ≤ lam * Real.log d) (ω : ℝ)
    (T0 : PTree (d - 1)) (hbal : Balanced 4 T0)
    (W θ : Pos (d - 1) → ℝ) (J : ℕ → Fin (d - 1 + 1))
    (st : Pos (d - 1) → Bool) (σu : Bool) (σ : Pos (d - 1) → Bool)
    (hfeas : ∀ st', TFeas (promAt T0 st') σu σ)
    (hs : ∀ v, isRegOf Lblk bblk T0 (stoppedFn Lblk bblk T0 W θ) v = true →
      P8.energy dec (stopSet Lblk bblk T0 W θ) v ≤ 2)
    {w : ℂ} (hw : w ∈ dom L₀)
    {γ : Pos (d - 1)} (hγ : γ ∈ leaves (shortAt bblk T0 (stoppedFn Lblk bblk T0 W θ)))
    (hγT0 : γ ∈ leaves T0)
    (hno_γ : ∀ y ∈ stopSet Lblk bblk T0 W θ, ¬ y <+: γ)
    (g0 : ℕ) (z : Pos (d - 1)) :
    let f := stoppedFn Lblk bblk T0 W θ
    let S := stopSet Lblk bblk T0 W θ
    let st₁ := Function.update st γ true
    let st₀ := Function.update st γ false
    ‖z4DO_Delta Lblk bblk Bbuf ω g0 T0 J f st₁ σu σ w z -
      z4DO_Delta Lblk bblk Bbuf ω g0 T0 J f st₀ σu σ w z‖ ≤
      2 * CmixDO hd ε h * ∑ y ∈ S, dpow (d - 1) ((1 - lam) * (unionLen [z, γ, y] : ℝ)) := by
  dsimp only
  have h1 := nablaQ_z4DO_K_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hfeas hs hw hγ hγT0 hno_γ (some g0) z
  have h0 := nablaQ_z4DO_K_le_of_rate hd Q ε h hlam0 hlam_le h150 ω T0 hbal W θ J st σu σ hfeas hs hw hγ hγT0 hno_γ none z
  have heq : ∀ st', z4DO_Delta Lblk bblk Bbuf ω g0 T0 J (stoppedFn Lblk bblk T0 W θ) st' σu σ w z =
      z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) st' σu σ w z -
      z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) st' σu σ w z := fun _ => by
    unfold z4DO_Delta z4Delta z4DeltaOrig z4DO_K; ring
  rw [heq, heq,
    show (z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z) -
      (z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z -
        z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) =
      (z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4DO_K Lblk bblk Bbuf ω (some g0) T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) -
      (z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ true) σu σ w z -
        z4DO_K Lblk bblk Bbuf ω none T0 J (stoppedFn Lblk bblk T0 W θ) (Function.update st γ false) σu σ w z) by ring]
  linarith [(norm_sub_le _ _).trans (add_le_add h1 h0)]

end AllCaseZ4DO

end CritFPTAS.CA1V2J.P16.altAgyR2
end
