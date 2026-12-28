import CritFPTAS.SCProjDefs

/-!
Proof of the SC-PROJECTION divided-difference node (`proof/stops.md:69`).

`k4_divdiff_of_le_one` is the identity with the hypothesis `pa ≤ 1` on the artificial shell value;
`k4_divdiff_frozen_false` shows that the v1 frozen form (no hypothesis on `pa`) is false. The node was
re-frozen on 2026-12-25 with `(hpa : pa ≤ 1)` (`SCProjNodes.lean:343`), and `k4_divdiff_proof` proves
the re-frozen statement verbatim. Sorry-free.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

/-! ### Chain paths -/

/-- `chainPath J 0 = []` (`SCPhi2Filter.lean:234`). -/
private lemma chainPath_zero (J : ℕ → Fin (n + 1)) : Phi.K4.chainPath J 0 = ([] : Pos n) := by
  simp [Phi.K4.chainPath]

/-- One chain step (`SCPhi2Filter.lean:234`). -/
private lemma chainPath_succ (J : ℕ → Fin (n + 1)) (k : ℕ) :
    Phi.K4.chainPath J (k + 1) = Phi.K4.chainPath J k ++ [J k] := by
  simp [Phi.K4.chainPath, List.range_succ]

/-- The chain path splits at any depth (`SCPhi2Filter.lean:234`). -/
private lemma chainPath_add (J : ℕ → Fin (n + 1)) (k : ℕ) :
    ∀ m : ℕ, Phi.K4.chainPath J (k + m)
      = Phi.K4.chainPath J k ++ (List.range m).map (fun j => J (k + j))
  | 0 => by simp [Phi.K4.chainPath]
  | m + 1 => by
      rw [← Nat.add_assoc, chainPath_succ, chainPath_add J k m, List.range_succ]
      simp

/-- The chain path below depth `k` starts with the step `J k` (`SCPhi2Filter.lean:234`). -/
private lemma chainPath_split (J : ℕ → Fin (n + 1)) (k m : ℕ) :
    Phi.K4.chainPath J (k + 1 + m)
      = Phi.K4.chainPath J k ++ J k :: (List.range m).map (fun j => J (k + 1 + j)) := by
  rw [chainPath_add, chainPath_succ]
  simp

/-! ### Tree positions and cuts -/

/-- Interior positions are exactly the `node` subtrees (`SCProjDefs.lean:75`; the copy in
`SCProjN_exp_ident.lean:16` is `private`, hence not importable). -/
private lemma mem_nodes_iff_sub (T : PTree n) (z : Pos n) :
    z ∈ nodes T ↔ ∃ c, T.sub z = some (node c) := by
  induction T generalizing z with
  | leaf => cases z <;> simp [nodes, PTree.sub]
  | node c ih =>
      cases z with
      | nil => simp [nodes]
      | cons i z =>
          simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
            Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, sub_cons]
          constructor
          · rintro ⟨j, γ, hγ, rfl, rfl⟩
            exact (ih _ _).1 hγ
          · intro h
            exact ⟨i, z, (ih i z).2 h, rfl, rfl⟩

/-- `cutAt` at the root (`SCProjDefs.lean:91`). -/
private lemma cutAt_nil (T : PTree n) : cutAt T ([] : Pos n) = PTree.leaf := by
  cases T <;> rfl

/-- One `cutAt` step (`SCProjDefs.lean:91`). -/
private lemma cutAt_node (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) (p : Pos n) :
    cutAt (PTree.node c) (i :: p)
      = PTree.node (fun j => if j = i then cutAt (c j) p else c j) := rfl

/-- `cutAt` commutes with subtrees along a prefix of the cut position (`SCProjDefs.lean:91`). -/
private lemma sub_cutAt_prefix : ∀ (γ : Pos n) (T : PTree n) (ρ : Pos n),
    PTree.sub (cutAt T (γ ++ ρ)) γ = (PTree.sub T γ).map (fun s => cutAt s ρ)
  | [], T, ρ => by simp
  | i :: γ, PTree.leaf, ρ => rfl
  | i :: γ, PTree.node c, ρ => by
      rw [List.cons_append, cutAt_node, sub_cons, sub_cons, if_pos rfl]
      exact sub_cutAt_prefix γ (c i) ρ

/-- The cut position carries a leaf (`SCProjDefs.lean:91`). -/
private lemma sub_cutAt_self (T : PTree n) (A : Pos n) :
    PTree.sub (cutAt T A) A = (PTree.sub T A).map (fun _ => PTree.leaf) := by
  have h := sub_cutAt_prefix A T []
  rw [List.append_nil] at h
  simpa only [cutAt_nil] using h

/-- Side subtrees of a cut chain step are untouched (`SCProjDefs.lean:91`). -/
private lemma sub_cutAt_side (i j : Fin (n + 1)) (hij : i ≠ j) (ρ : Pos n) :
    ∀ (p : Pos n) (T : PTree n),
      PTree.sub (cutAt T (p ++ j :: ρ)) (p ++ [i]) = PTree.sub T (p ++ [i]) := by
  intro p
  induction p with
  | nil =>
      intro T
      cases T with
      | leaf => rfl
      | node c =>
          simp only [List.nil_append]
          rw [cutAt_node, sub_cons, sub_cons, if_neg hij]
  | cons m p ih =>
      intro T
      cases T with
      | leaf => rfl
      | node c =>
          rw [List.cons_append, List.cons_append, cutAt_node, sub_cons, sub_cons, if_pos rfl]
          exact ih (c m)

/-! ### Forward values -/

/-- The value at a position with a known subtree (`SCProjBridge.lean:43`). -/
private lemma occ_some {t s : PTree n} {f : Pos n → ℝ} {γ : Pos n} (h : PTree.sub t γ = some s) :
    Bridge.occ t f γ = Bridge.val s (fun δ => f (γ ++ δ)) := by
  unfold Bridge.occ; rw [h]

/-- `0 ≤ λ_c(n+1)` for every `n` (`Basic.lean:19`). -/
private lemma lamc_nonneg (n : ℕ) : (0 : ℝ) ≤ lamc (n + 1) := by
  have hc : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  unfold lamc
  rw [hc]
  positivity

/-- Pin values `≤ 1` give forward values `≤ 1` (`SCProjBridge.lean:38`). -/
private lemma val_le_one : ∀ (t : PTree n) (f : Pos n → ℝ), (∀ γ, f γ ≤ 1) → Bridge.val t f ≤ 1
  | PTree.leaf, f, hf => hf []
  | PTree.node c, f, hf => by
      have hch : ∀ i, Bridge.val (c i) (fun δ => f (i :: δ)) ≤ 1 := fun i =>
        val_le_one (c i) _ (fun _ => hf _)
      have hprod : (0 : ℝ) ≤ ∏ i, (1 - Bridge.val (c i) (fun δ => f (i :: δ))) :=
        Finset.prod_nonneg fun i _ => by linarith [hch i]
      have hx : (0 : ℝ) ≤ lamc (n + 1) * ∏ i, (1 - Bridge.val (c i) (fun δ => f (i :: δ))) :=
        mul_nonneg (lamc_nonneg n) hprod
      show SCAng.fwdV (lamc (n + 1)) (fun i => Bridge.val (c i) (fun δ => f (i :: δ))) ≤ 1
      unfold SCAng.fwdV
      rw [div_le_one (by linarith)]
      linarith

/-- Pin values `≤ 1` give occupancies `≤ 1` (`SCProjBridge.lean:43`). -/
private lemma occ_le_one (t : PTree n) (f : Pos n → ℝ) (hf : ∀ γ, f γ ≤ 1) (γ : Pos n) :
    Bridge.occ t f γ ≤ 1 := by
  unfold Bridge.occ
  split
  · exact val_le_one _ _ fun _ => hf _
  · exact zero_le_one

/-- Spins are `≤ 1` (`SCProjDefs.lean:118`). -/
private lemma sp_le_one (σ : Pos n → Bool) (γ : Pos n) : sp σ γ ≤ 1 := by
  unfold sp bv; split <;> norm_num

/-- Forward occupancies are `≤ 1` (`SCProjDefs.lean:152`). -/
private lemma tv_le_one (T : PTree n) (σ : Pos n → Bool) (γ : Pos n) : tv T σ γ ≤ 1 :=
  occ_le_one _ _ (sp_le_one σ) γ

/-- Recalculated occupancies are `≤ 1` when the shell value is (`SCProjDefs.lean:157`). -/
private lemma tvO_le_one {pa : ℝ} (hpa : pa ≤ 1) (T : PTree n) (σ : Pos n → Bool) (A γ : Pos n) :
    tvO T σ A pa γ ≤ 1 := by
  refine occ_le_one _ _ (fun δ => ?_) γ
  by_cases h : δ = A
  · simpa [h] using hpa
  · simpa [h] using sp_le_one σ δ

/-- The recalculated value at the cut position is the shell value (`SCProjDefs.lean:157`). -/
private lemma tvO_self {T : PTree n} {A : Pos n} (h : (PTree.sub T A).isSome)
    (σ : Pos n → Bool) (pa : ℝ) : tvO T σ A pa A = pa := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 h
  have h2 : PTree.sub (cutAt T A) A = some PTree.leaf := by rw [sub_cutAt_self, hs]; rfl
  unfold tvO
  rw [occ_some h2]
  simp [Bridge.val]

/-- Side values are unchanged by a cut below the chain step (`SCProjDefs.lean:157`). -/
private lemma tvO_side {T : PTree n} {σ : Pos n → Bool} {pa : ℝ} {p ρ : Pos n}
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    tvO T σ (p ++ j :: ρ) pa (p ++ [i]) = tv T σ (p ++ [i]) := by
  have hsub : PTree.sub (cutAt T (p ++ j :: ρ)) (p ++ [i]) = PTree.sub T (p ++ [i]) :=
    sub_cutAt_side i j hij ρ p T
  unfold tvO tv Bridge.occ
  rw [hsub]
  cases hT : PTree.sub T (p ++ [i]) with
  | none => rfl
  | some s =>
      simp only
      congr 1
      funext δ
      rw [if_neg]
      intro hcon
      rw [List.append_assoc, List.singleton_append] at hcon
      have h2 : i :: δ = j :: ρ := by
        have := hcon
        exact (List.append_cancel_left this)
      simp only [List.cons.injEq] at h2
      exact hij h2.1

/-! ### The divided difference and the telescope -/

/-- The divided difference of the critical forward map in its chain input (`stops.md:69`). -/
private lemma dividedDifference (c v w : ℝ)
    (hv : 1 + c * (1 - v) ≠ 0) (hw : 1 + c * (1 - w) ≠ 0) :
    c * (1 - v) / (1 + c * (1 - v)) - c * (1 - w) / (1 + c * (1 - w)) =
      (v - w) * (-c / ((1 + c * (1 - v)) * (1 + c * (1 - w)))) := by
  field_simp
  ring

/-- Telescoping a chain of one-step factors (`stops.md:69`). -/
private lemma telescope_gen {f g D : ℕ → ℝ} {l : ℕ}
    (h : ∀ k < l, f k - g k = (f (k + 1) - g (k + 1)) * D k) :
    ∀ m, m ≤ l → f 0 - g 0 = (f m - g m) * ∏ k ∈ range m, D k := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
      intro hm
      rw [ih (by omega), h m (by omega), prod_range_succ]
      ring

/-- One chain step of the (K4) difference (`stops.md:69`). -/
private lemma k4_step (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (pa : ℝ)
    (hpa : pa ≤ 1) (k : ℕ) (ρ : Pos n) {A : Pos n}
    (hA : A = Phi.K4.chainPath J k ++ J k :: ρ)
    (hk : Phi.K4.chainPath J k ∈ nodes T) :
    tv T σ (Phi.K4.chainPath J k) - tvO T σ A pa (Phi.K4.chainPath J k) =
      (tv T σ (Phi.K4.chainPath J (k + 1)) - tvO T σ A pa (Phi.K4.chainPath J (k + 1))) *
        (-(lamc (n + 1) * ∏ i ∈ univ.erase (J k), (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
          ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
              (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
            (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
              (1 - tvO T σ A pa (Phi.K4.chainPath J (k + 1)))))) := by
  subst hA
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T (Phi.K4.chainPath J k)).1 hk
  set p : Pos n := Phi.K4.chainPath J k with hp
  set P : ℝ := ∏ i ∈ univ.erase (J k), (1 - tv T σ (p ++ [i])) with hP
  set v : ℝ := tv T σ (Phi.K4.chainPath J (k + 1)) with hv
  set w : ℝ := tvO T σ (p ++ J k :: ρ) pa (Phi.K4.chainPath J (k + 1)) with hw
  -- the two products over all slots
  have hstep : p ++ [J k] = Phi.K4.chainPath J (k + 1) := (chainPath_succ J k).symm
  have hprod1 : (∏ i, (1 - tv T σ (p ++ [i]))) = P * (1 - v) := by
    rw [hP, hv, ← hstep]
    exact (Finset.prod_erase_mul univ (fun i => 1 - tv T σ (p ++ [i])) (mem_univ (J k))).symm
  have hprod2 : (∏ i, (1 - tvO T σ (p ++ J k :: ρ) pa (p ++ [i]))) = P * (1 - w) := by
    rw [hw, ← hstep,
      ← Finset.prod_erase_mul univ (fun i => 1 - tvO T σ (p ++ J k :: ρ) pa (p ++ [i]))
        (mem_univ (J k)), hP]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [tvO_side (Finset.ne_of_mem_erase hi)]
  -- the two recursions
  have h1 : tv T σ p = lamc (n + 1) * P * (1 - v) / (1 + lamc (n + 1) * P * (1 - v)) := by
    have := Bridge.occ_node (σ := sp σ) (γ := p) hc
    rw [show tv T σ p = Bridge.occ T (sp σ) p from rfl, this]
    unfold SCAng.fwdV
    rw [show (∏ i, (1 - Bridge.occ T (sp σ) (p ++ [i]))) = P * (1 - v) from hprod1,
      ← mul_assoc]
  have hcut : PTree.sub (cutAt T (p ++ J k :: ρ)) p
      = some (PTree.node (fun m => if m = J k then cutAt (c m) ρ else c m)) := by
    rw [sub_cutAt_prefix, hc]; rfl
  have h2 : tvO T σ (p ++ J k :: ρ) pa p
      = lamc (n + 1) * P * (1 - w) / (1 + lamc (n + 1) * P * (1 - w)) := by
    have := Bridge.occ_node (σ := fun δ => if δ = p ++ J k :: ρ then pa else sp σ δ) (γ := p) hcut
    rw [show tvO T σ (p ++ J k :: ρ) pa p
        = Bridge.occ (cutAt T (p ++ J k :: ρ))
            (fun δ => if δ = p ++ J k :: ρ then pa else sp σ δ) p from rfl, this]
    unfold SCAng.fwdV
    rw [show (∏ i, (1 - Bridge.occ (cutAt T (p ++ J k :: ρ))
          (fun δ => if δ = p ++ J k :: ρ then pa else sp σ δ) (p ++ [i]))) = P * (1 - w) from
      hprod2, ← mul_assoc]
  -- the denominators do not vanish
  have hPnn : (0 : ℝ) ≤ P := Finset.prod_nonneg fun i _ => by linarith [tv_le_one T σ (p ++ [i])]
  have hcnn : (0 : ℝ) ≤ lamc (n + 1) * P := mul_nonneg (lamc_nonneg n) hPnn
  have hv1 : v ≤ 1 := tv_le_one T σ _
  have hw1 : w ≤ 1 := tvO_le_one hpa T σ _ _
  have hvne : 1 + lamc (n + 1) * P * (1 - v) ≠ 0 := by
    have : (0 : ℝ) ≤ lamc (n + 1) * P * (1 - v) := mul_nonneg hcnn (by linarith)
    linarith
  have hwne : 1 + lamc (n + 1) * P * (1 - w) ≠ 0 := by
    have : (0 : ℝ) ≤ lamc (n + 1) * P * (1 - w) := mul_nonneg hcnn (by linarith)
    linarith
  rw [h1, h2]
  exact dividedDifference (lamc (n + 1) * P) v w hvne hwne

/-! ### The identity -/

/-- The (K4) divided-difference identity with the missing hypothesis `pa ≤ 1` (`stops.md:69`). -/
theorem k4_divdiff_of_le_one (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ)
    (pa : ℝ) (hpa : pa ≤ 1) (hnode : ∀ k < l, Phi.K4.chainPath J k ∈ nodes T) :
    tv T σ [] - tvO T σ (Phi.K4.chainPath J l) pa [] =
      (tv T σ (Phi.K4.chainPath J l) - pa) *
        ∏ k ∈ range l,
          (-(lamc (n + 1) * ∏ i ∈ univ.erase (J k), (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
            ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
              (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1)))))) := by
  have hsome : (PTree.sub T (Phi.K4.chainPath J l)).isSome := by
    cases l with
    | zero => simp [chainPath_zero]
    | succ l' =>
        obtain ⟨c, hc⟩ := (mem_nodes_iff_sub T (Phi.K4.chainPath J l')).1 (hnode l' (by omega))
        rw [chainPath_succ, sub_append _ _ hc, sub_cons, sub_nil]
        rfl
  have hstep : ∀ k < l,
      tv T σ (Phi.K4.chainPath J k) - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J k) =
        (tv T σ (Phi.K4.chainPath J (k + 1)) -
            tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1))) *
          (-(lamc (n + 1) * ∏ i ∈ univ.erase (J k),
                (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
            ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
              (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1)))))) := by
    intro k hk
    obtain ⟨m, hm⟩ : ∃ m, l = k + 1 + m := ⟨l - k - 1, by omega⟩
    subst hm
    exact k4_step T σ J pa hpa k _ (chainPath_split J k m) (hnode k (by omega))
  have h := telescope_gen hstep l le_rfl
  rw [chainPath_zero] at h
  rw [h, tvO_self hsome]

/-! ### The frozen form is false -/

/-- The v1 frozen node (`frozen/scproj-v1/SCProjNodes.lean:343`) has no bound on `pa` and is false
(`stops.md:69`); kept as the reason for the 2026-12-25 repair. -/
theorem k4_divdiff_frozen_false :
    ¬ ∀ (n : ℕ) (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ) (pa : ℝ),
        (∀ k < l, Phi.K4.chainPath J k ∈ nodes T) →
        tv T σ [] - tvO T σ (Phi.K4.chainPath J l) pa [] =
          (tv T σ (Phi.K4.chainPath J l) - pa) *
            ∏ k ∈ range l,
              (-(lamc (n + 1) *
                    ∏ i ∈ univ.erase (J k), (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
                ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                      (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                    (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
                  (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                      (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                    (1 - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1)))))) := by
  intro h
  have prod2 : ∀ f : Fin (1 + 1) → ℝ, ∏ i, f i = f 0 * f 1 := by
    intro f; rw [Fin.prod_univ_succ, Fin.prod_univ_one]; rfl
  have key := h 1 (PTree.node fun _ => PTree.leaf) (fun _ => false) (fun _ => 0) 1 (5 / 4)
    (by intro k hk; interval_cases k; simp [Phi.K4.chainPath, nodes])
  rw [Finset.prod_range_one] at key
  norm_num [Phi.K4.chainPath, tv, tvO, Bridge.occ, Bridge.val, SCAng.fwdV, sp, bv,
    PTree.sub, cutAt, lamc, prod2] at key

/-- **Node K4-DIVDIFF**, the re-frozen statement of `SCProjNodes.lean:343` verbatim (`stops.md:69`). -/
theorem k4_divdiff_proof (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ) (pa : ℝ)
    (hpa : pa ≤ 1) (hnode : ∀ k < l, Phi.K4.chainPath J k ∈ nodes T) :
    tv T σ [] - tvO T σ (Phi.K4.chainPath J l) pa [] =
      (tv T σ (Phi.K4.chainPath J l) - pa) *
        ∏ k ∈ range l,
          (-(lamc (n + 1) * ∏ i ∈ univ.erase (J k), (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) /
            ((1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tv T σ (Phi.K4.chainPath J (k + 1)))) *
              (1 + lamc (n + 1) * (∏ i ∈ univ.erase (J k),
                  (1 - tv T σ (Phi.K4.chainPath J k ++ [i]))) *
                (1 - tvO T σ (Phi.K4.chainPath J l) pa (Phi.K4.chainPath J (k + 1)))))) :=
  k4_divdiff_of_le_one T σ J l pa hpa hnode

end CritFPTAS.SC.Proj.N
