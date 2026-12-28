import CritFPTAS.SCShortDefs

/-!
# Proof of `z7_first` (`SCShortN_z7_first`, sorry-free)

Source: `proof/shortening.md:75–81` (first line of `(Z7)`).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## 1. `unionLenFrom` and `dpow` helpers -/

private lemma card_routeE {n : ℕ} (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ hEq
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have hlen := congrArg List.length hEq
  simp only [List.length_take] at hlen
  omega

private lemma unionLenFrom_singleton {n : ℕ} (v q : Pos n) :
    unionLenFrom v [q] = q.length - v.length := by
  simp [unionLenFrom, unionLen, card_routeE]

private lemma dpow_pos {n : ℕ} (hd : 2 ≤ n + 1) (x : ℝ) : 0 < dpow n x := by
  unfold dpow
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  exact Real.rpow_pos_of_pos hpos _

private lemma dpow_add {n : ℕ} (hd : 2 ≤ n + 1) (x y : ℝ) :
    dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  rw [neg_add, Real.rpow_add hpos]

private lemma dpow_le_dpow {n : ℕ} (hd : 2 ≤ n + 1) {x y : ℝ} (hxy : x ≤ y) :
    dpow n y ≤ dpow n x := by
  unfold dpow
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith)

private lemma one_le_mul_dpow_of_le {n : ℕ} (hd : 2 ≤ n + 1) {α : ℝ} (hα : 0 ≤ α)
    {B e : ℕ} (he : e ≤ B) :
    1 ≤ ((n + 1 : ℕ) : ℝ) ^ (α * (B : ℝ)) * dpow n (α * (e : ℝ)) := by
  unfold dpow
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  rw [← Real.rpow_add hpos]
  have hexp : 0 ≤ α * (B : ℝ) + -(α * (e : ℝ)) := by
    have heR : (e : ℝ) ≤ (B : ℝ) := by exact_mod_cast he
    nlinarith
  exact Real.one_le_rpow h1 hexp

private lemma linear_mul_dpow_le {n : ℕ} (hd : 2 ≤ n + 1) {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (e : ℕ) :
    (2 + (2 + τ) * (e : ℝ)) * dpow n ((3 * σ / 4) * (e : ℝ)) ≤
      2 + (2 + τ) / ((3 * σ / 4) * Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + 1)
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd_gt1
  set γ : ℝ := (3 * σ / 4) * Real.log ((n + 1 : ℕ) : ℝ)
  have hγ : 0 < γ := by positivity
  have hdp : dpow n ((3 * σ / 4) * (e : ℝ)) = Real.exp (-(γ * (e : ℝ))) := by
    unfold dpow
    rw [Real.rpow_def_of_pos hd_pos]
    congr 1
    dsimp [γ]
    ring
  rw [hdp]
  have hexp_ge : 1 + γ * (e : ℝ) ≤ Real.exp (γ * (e : ℝ)) := by
    linarith [Real.add_one_le_exp (γ * (e : ℝ))]
  have hexp_pos : 0 < Real.exp (γ * (e : ℝ)) := Real.exp_pos _
  have he_nn : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
  have h1 : Real.exp (-(γ * (e : ℝ))) ≤ 1 := by
    rw [Real.exp_neg, inv_le_one_iff₀]
    right
    linarith [mul_nonneg hγ.le he_nn]
  have h2 : (e : ℝ) * Real.exp (-(γ * (e : ℝ))) ≤ 1 / γ := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hγ]
    linarith
  have h2τ : 0 ≤ 2 + τ := by linarith
  calc (2 + (2 + τ) * (e : ℝ)) * Real.exp (-(γ * (e : ℝ)))
      = 2 * Real.exp (-(γ * (e : ℝ))) + (2 + τ) * ((e : ℝ) * Real.exp (-(γ * (e : ℝ)))) := by ring
    _ ≤ 2 * 1 + (2 + τ) * (1 / γ) := by nlinarith
    _ = 2 + (2 + τ) / γ := by ring

/-! ## 2. Tree, `shortAt`, `promAt`, `cutAt`, and `tf` helpers -/

private lemma mem_leaves_iff {n : ℕ} :
    ∀ (T : PTree n) (p : Pos n), p ∈ leaves T ↔ T.sub p = some .leaf
  | .leaf, [] => by simp [leaves]
  | .leaf, _ :: _ => by simp [leaves, PTree.sub]
  | .node c, [] => by simp [leaves]
  | .node c, i :: p => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        List.cons.injEq, PTree.sub]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        exact (mem_leaves_iff (c j) q).mp hq
      · intro h
        exact ⟨i, p, (mem_leaves_iff (c i) p).mpr h, rfl, rfl⟩

private lemma isLeaf_eq_true_iff {n : ℕ} (t : PTree n) : isLeaf t = true ↔ t = .leaf := by
  cases t <;> simp [isLeaf]

private lemma prom_promAt {n : ℕ} : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      simp only [promAt]
      split_ifs with h
      · rcases h with ⟨i, hi, -⟩
        exact Prom.cut c i ((isLeaf_eq_true_iff (c i)).mp hi)
      · exact Prom.node c _ (fun i => prom_promAt (c i) (fun δ => st (i :: δ)))

private lemma mx_shortAt_le {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (st : Pos n → Bool), (shortAt b T st).mx ≤ T.mx
  | .leaf, _ => le_rfl
  | .node c, st => by
      simp only [shortAt]
      split_ifs
      · rw [mx_cap]
        exact min_le_right _ _
      · exact mx_node_mono (fun i => mx_shortAt_le b (c i) (fun δ => st (i :: δ)))

private lemma mn_shortAt_ge {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n) (st : Pos n → Bool), min T.mn (b + 1) ≤ (shortAt b T st).mn
  | .leaf, _ => by simp [shortAt]
  | .node c, st => by
      simp only [shortAt]
      split_ifs
      · rw [mn_cap, min_comm]
      · set k := min (node c).mn (b + 1)
        have hpos : 1 ≤ (node c).mn := one_le_mn_node c
        have hk : 1 ≤ k := by omega
        have hchild : ∀ i : Fin (n + 1), k - 1 ≤ (shortAt b (c i) (fun δ => st (i :: δ))).mn := by
          intro i
          have h1 := mn_node_le c i
          have h2 := mn_shortAt_ge b (c i) (fun δ => st (i :: δ))
          omega
        have := le_mn_node hchild
        omega

private lemma mn_shortAt_of_no_stop_lt {n : ℕ} (b : ℕ) :
    ∀ (L : ℕ) (T : PTree n) (st : Pos n → Bool),
      (∀ p : Pos n, p.length < L → st p = false) →
      min T.mn (L + b + 1) ≤ (shortAt b T st).mn
  | 0, T, st, _ => by simpa using mn_shortAt_ge b T st
  | L + 1, .leaf, _, _ => by simp [shortAt]
  | L + 1, .node c, st, hno => by
      have h0 : st [] = false := hno [] (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte]
      set k := min (node c).mn (L + 1 + b + 1)
      have hpos : 1 ≤ (node c).mn := one_le_mn_node c
      have hk : 1 ≤ k := by omega
      have hchild : ∀ i : Fin (n + 1), k - 1 ≤ (shortAt b (c i) (fun δ => st (i :: δ))).mn := by
        intro i
        have h1 := mn_node_le c i
        have h2 := mn_shortAt_of_no_stop_lt b L (c i) (fun δ => st (i :: δ))
          (fun p hp => hno (i :: p) (by simp; omega))
        omega
      have := le_mn_node hchild
      omega

private lemma sub_shortAt_of_no_strict_stop {n : ℕ} (b : ℕ) :
    ∀ (v : Pos n) (T : PTree n) (st : Pos n → Bool) {sv : PTree n},
      T.sub v = some sv →
      (∀ u : Pos n, u <+: v → u ≠ v → st u = false) →
      (shortAt b T st).sub v = some (shortAt b sv (fun δ => st (v ++ δ)))
  | [], T, st, sv, hsub, _ => by
      rw [sub_nil] at hsub
      cases hsub
      simp
  | i :: v', .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: v', .node c, st, sv, hsub, hno => by
      have h0 : st [] = false := hno [] List.nil_prefix (List.cons_ne_nil i v').symm
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, PTree.sub] at hsub ⊢
      have ih := sub_shortAt_of_no_strict_stop b v' (c i) (fun δ => st (i :: δ)) hsub
        (fun u hu hne => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          (fun hEq => hne (List.cons.inj hEq).2))
      simpa only [List.cons_append] using ih

private lemma sub_promAt_congr {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) (st₁ st₀ : Pos n → Bool),
      (∀ δ : Pos n, st₁ (u ++ δ) = st₀ (u ++ δ)) →
      (∀ k < u.length, ∀ i : Fin (n + 1), st₁ (u.take k ++ [i]) = st₀ (u.take k ++ [i])) →
      (promAt T st₁).sub u = (promAt T st₀).sub u
  | [], T, st₁, st₀, h1, _ => by
      have hst : st₁ = st₀ := funext (fun δ => h1 δ)
      rw [hst]
  | j :: u', .leaf, _, _, _, _ => by simp [promAt, PTree.sub]
  | j :: u', .node c, st₁, st₀, h1, h2 => by
      have hroot : ∀ i : Fin (n + 1), st₁ [i] = st₀ [i] := fun i => h2 0 (by simp) i
      simp only [promAt, hroot]
      split_ifs
      · simp [PTree.sub]
      · simp only [PTree.sub]
        exact sub_promAt_congr u' (c j) (fun δ => st₁ (j :: δ)) (fun δ => st₀ (j :: δ))
          (fun δ => h1 δ)
          (fun k hk i => by
            have := h2 (k + 1) (by simp; omega) i
            simpa only [List.take_succ_cons, List.cons_append] using this)

private lemma sub_cutAt_none {n : ℕ} :
    ∀ (u : Pos n) (T : PTree n) (a : Pos n), T.sub u = none → (cutAt T a).sub u = none
  | [], T, _, h => by simp at h
  | _ :: _, .leaf, [], _ => by simp [cutAt, PTree.sub]
  | _ :: _, .leaf, _ :: _, _ => by simp [cutAt, PTree.sub]
  | _ :: _, .node _, [], _ => by simp [cutAt, PTree.sub]
  | i :: u', .node c, j :: a', h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      split_ifs with hij
      · subst hij
        exact sub_cutAt_none u' (c i) a' h
      · exact h

private lemma sub_cutAt_congr {n : ℕ} :
    ∀ (u : Pos n) (T₁ T₀ : PTree n) (a : Pos n),
      T₁.sub u = T₀.sub u → (cutAt T₁ a).sub u = (cutAt T₀ a).sub u
  | [], T₁, T₀, a, h => by
      simp only [sub_nil, Option.some.injEq] at h
      rw [h]
  | i :: u', T₁, T₀, [], _ => by simp [cutAt, PTree.sub]
  | i :: u', .leaf, .leaf, _ :: _, _ => rfl
  | i :: u', .leaf, .node c₀, j :: a', h => by
      simp only [PTree.sub] at h
      have h0 : (node c₀).sub (i :: u') = none := h.symm
      rw [sub_cutAt_none (i :: u') .leaf (j :: a') rfl,
          sub_cutAt_none (i :: u') (.node c₀) (j :: a') h0]
  | i :: u', .node c₁, .leaf, j :: a', h => by
      rw [sub_cutAt_none (i :: u') (.node c₁) (j :: a') h,
          sub_cutAt_none (i :: u') .leaf (j :: a') rfl]
  | i :: u', .node c₁, .node c₀, j :: a', h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub]
      split_ifs with hij
      · subst hij
        exact sub_cutAt_congr u' (c₁ i) (c₀ i) a' h
      · exact h

private lemma tf_congr_of_sub_eq {n : ℕ} {T₁ T₀ : PTree n} {σs : Pos n → Bool}
    {ov : Option (Pos n × ℝ)} {u : Pos n} (h : T₁.sub u = T₀.sub u) :
    tf T₁ σs ov u = tf T₀ σs ov u := by
  cases ov with
  | none =>
      simp only [tf, tv, Bridge.occ, h]
  | some x =>
      rcases x with ⟨a, pa⟩
      simp only [tf, tvO, Bridge.occ, sub_cutAt_congr u T₁ T₀ a h]

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (T : PTree n) (a : Pos n) (s : PTree n),
      T.sub a = some s → (cutAt T a).sub a = some .leaf
  | _, [], _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, i :: p, s, h => by
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_self (c i) p s h

private lemma mn_cutAt_ge {n : ℕ} :
    ∀ (T : PTree n) (p : Pos n) (k : ℕ),
      k ≤ T.mn → k ≤ p.length → k ≤ (cutAt T p).mn
  | _, [], k, _, hp => by simp at hp; omega
  | .leaf, _ :: _, k, hmn, _ => by simp at hmn; omega
  | .node _, _ :: _, 0, _, _ => Nat.zero_le _
  | .node c, i :: q, k + 1, hmn, hp => by
      simp only [cutAt]
      have hstep : ∀ j : Fin (n + 1), k ≤ (if j = i then cutAt (c j) q else c j).mn := by
        intro j
        have hcj : k ≤ (c j).mn := by
          have := mn_node_le c j
          omega
        split_ifs with hji
        · exact mn_cutAt_ge (c j) q k hcj (by simp at hp; omega)
        · exact hcj
      have := le_mn_node hstep
      omega

private lemma sub_cutAt_of_not_prefix {n : ℕ} :
    ∀ (T : PTree n) (a v : Pos n) {s : PTree n},
      ¬ (a <+: v) → T.sub v = some s →
      (¬ (v <+: a) ∧ (cutAt T a).sub v = some s) ∨
        ∃ p : Pos n, a = v ++ p ∧ (cutAt T a).sub v = some (cutAt s p)
  | T, a, [], s, _, hsub => by
      rw [sub_nil] at hsub
      cases hsub
      exact Or.inr ⟨a, rfl, sub_nil _⟩
  | .leaf, _, _ :: _, _, _, hsub => by simp [PTree.sub] at hsub
  | .node _, [], _ :: _, _, hnp, _ => False.elim (hnp List.nil_prefix)
  | .node c, j :: a', i :: v', s, hnp, hsub => by
      simp only [cutAt, PTree.sub] at hsub ⊢
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hnp' : ¬ (a' <+: v') := fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases sub_cutAt_of_not_prefix (c i) a' v' hnp' hsub with ⟨h1, h2⟩ | ⟨p, rfl, h⟩
        · exact Or.inl ⟨fun hp => h1 (List.cons_prefix_cons.mp hp).2, h2⟩
        · exact Or.inr ⟨p, rfl, h⟩
      · rw [if_neg hij]
        exact Or.inl ⟨fun hp => hij (List.cons_prefix_cons.mp hp).1, hsub⟩

private lemma pN_mem01 {n : ℕ} (hd : 2 ≤ n + 1) : 0 ≤ pN n ∧ pN n ≤ 1 := by
  unfold pN
  have hd' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

private lemma sp_mem01 {n : ℕ} (σ : Pos n → Bool) (γ : Pos n) :
    0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  unfold sp bv
  cases σ γ <;> simp

private lemma tf_mem01 {n : ℕ} (hd : 2 ≤ n + 1) (T : PTree n) (σs : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n) (v : Pos n) :
    0 ≤ tf T σs ov v ∧ tf T σs ov v ≤ 1 := by
  cases ov with
  | none =>
      exact Bridge.occ_mem hd T (sp_mem01 σs) v
  | some x =>
      rcases x with ⟨a, pa⟩
      have heq := hpa a pa rfl
      subst heq
      unfold tf tvO
      refine Bridge.occ_mem hd (cutAt T a) (fun δ => ?_) v
      split_ifs
      · exact pN_mem01 hd
      · exact sp_mem01 σs δ

private lemma occ_cutAt_mem_sandI {n : ℕ} (hd : 2 ≤ n + 1) :
    ∀ (b : ℕ), 1 ≤ b → ∀ (T : PTree n), b ≤ T.mn → ∀ (a : Pos n) (σ : Pos n → ℝ),
      (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) →
      Bridge.occ (cutAt T a) (fun δ => if δ = a then pN n else σ δ) [] ∈ SCAng.sandI (n + 1) b
  | 0, hb, _, _, _, _, _ => by omega
  | 1, _, T, hmn, a, σ, hσ => by
      cases a with
      | nil =>
          simp only [cutAt, Bridge.occ, sub_nil, Bridge.val, List.nil_append, ↓reduceIte]
          exact SCAng.sand_fixed hd (le_refl 1)
      | cons i a' =>
          obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ T.mn)
          simp only [cutAt, Bridge.occ, sub_nil, Bridge.val, List.nil_append]
          have hmem := SCAng.fwdV_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
            (q := fun j => Bridge.val (if j = i then cutAt (c j) a' else c j)
              (fun δ => if j :: δ = i :: a' then pN n else σ (j :: δ))) (fun j => by
                rw [Set.uIcc_of_le zero_le_one]
                refine Bridge.val_mem hd _ _ (fun δ => ?_)
                split_ifs
                · exact pN_mem01 hd
                · exact hσ _)
          rw [SCAng.fwd_one hd] at hmem
          rwa [SCAng.sandI_one]
  | k + 2, _, T, hmn, a, σ, hσ => by
      cases a with
      | nil =>
          simp only [cutAt, Bridge.occ, sub_nil, Bridge.val, List.nil_append, ↓reduceIte]
          exact SCAng.sand_fixed hd (by omega)
      | cons i a' =>
          obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ T.mn)
          simp only [cutAt, Bridge.occ, sub_nil, Bridge.val, List.nil_append]
          have hmem := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd (k + 1)) (SCAng.iter_mem hd k)
            (q := fun j => Bridge.val (if j = i then cutAt (c j) a' else c j)
              (fun δ => if j :: δ = i :: a' then pN n else σ (j :: δ))) (fun j => by
                have hmnj : k + 1 ≤ (c j).mn := by
                  have := mn_node_le c j
                  omega
                by_cases hji : j = i
                · subst hji
                  rw [if_pos rfl]
                  have ih := occ_cutAt_mem_sandI hd (k + 1) (by omega) (c j) hmnj a'
                    (fun δ => σ (j :: δ)) (fun δ => hσ _)
                  rw [SCAng.sandI_succ] at ih
                  simpa only [Bridge.occ, sub_nil, List.nil_append, List.cons.injEq,
                    true_and] using ih
                · rw [if_neg hji]
                  have hne : ∀ δ : Pos n, j :: δ ≠ i :: a' := fun δ h => hji (List.cons.inj h).1
                  have hval :
                      Bridge.val (c j) (fun δ => if j :: δ = i :: a' then pN n else σ (j :: δ)) =
                      Bridge.occ (c j) (fun δ => σ (j :: δ)) [] := by
                    simp only [Bridge.occ, sub_nil, List.nil_append, hne, ↓reduceIte]
                  rw [hval]
                  have hsm := SCAng.sand_mem hd (by omega : 1 ≤ k + 1)
                    (Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff _ _).mpr hmnj)
                      (σ := fun δ => σ (j :: δ)) (fun δ => hσ (j :: δ)))
                  rwa [SCAng.sandI_succ] at hsm)
          rw [SCAng.iter_succ' (k + 1), SCAng.iter_succ' k] at hmem
          rwa [SCAng.sandI_succ]

private lemma tf_mem_sandI {n : ℕ} (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) {T : PTree n}
    {σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    {v : Pos n} {sv : PTree n} (hsub : T.sub v = some sv) (hmn : b ≤ sv.mn)
    (hnb : NotBelowOv ov v) :
    tf T σs ov v ∈ SCAng.sandI (n + 1) b := by
  cases ov with
  | none =>
      have hocc : tf T σs none v = Bridge.occ sv (fun δ => sp σs (v ++ δ)) [] := by
        simp [tf, tv, Bridge.occ, hsub]
      rw [hocc]
      exact SCAng.sand_mem hd hb
        (Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff _ _).mpr hmn)
          (fun δ => sp_mem01 σs _))
  | some x =>
      rcases x with ⟨a, pa⟩
      have heq := hpa a pa rfl
      subst heq
      by_cases hva : v = a
      · subst hva
        have hcut := sub_cutAt_self T v sv hsub
        simp only [tf, tvO, Bridge.occ, hcut, Bridge.val, List.append_nil, ↓reduceIte]
        exact SCAng.sand_fixed hd hb
      · have hnp : ¬ (a <+: v) := fun hp => hnb a (pN n) rfl ⟨hp, Ne.symm hva⟩
        rcases sub_cutAt_of_not_prefix T a v hnp hsub with ⟨hnva, hcut⟩ | ⟨p, rfl, hcut⟩
        · have hne : ∀ δ : Pos n, v ++ δ ≠ a := fun δ h => hnva ⟨δ, h⟩
          have hocc : tf T σs (some (a, pN n)) v = Bridge.occ sv (fun δ => sp σs (v ++ δ)) [] := by
            simp only [tf, tvO, Bridge.occ, hcut, sub_nil, List.nil_append, hne, ↓reduceIte]
          rw [hocc]
          exact SCAng.sand_mem hd hb
            (Bridge.isCritOccTree_of_noPinBelow hd ((noPinBelow_iff _ _).mpr hmn)
              (fun δ => sp_mem01 σs _))
        · have hocc : tf T σs (some (v ++ p, pN n)) v =
              Bridge.occ (cutAt sv p) (fun δ => if δ = p then pN n else sp σs (v ++ δ)) [] := by
            simp only [tf, tvO, Bridge.occ, hcut, sub_nil, List.nil_append, List.append_right_inj]
          rw [hocc]
          exact occ_cutAt_mem_sandI hd b hb sv hmn p (fun δ => sp σs (v ++ δ))
            (fun δ => sp_mem01 σs _)

private lemma norm_sub_pN_of_mem_sandI {n : ℕ} (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b)
    {x : ℝ} (hx : x ∈ SCAng.sandI (n + 1) b) :
    ‖(x : ℂ) - ((pN n : ℝ) : ℂ)‖ ≤
      |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hp : pN n ∈ SCAng.sandI (n + 1) b := SCAng.sand_fixed hd hb
  unfold SCAng.sandI Set.uIcc at hx hp
  rcases le_total ((SCAng.fwd (n + 1))^[b] 0) ((SCAng.fwd (n + 1))^[b - 1] 0) with hle | hle
  · rw [min_eq_left hle, max_eq_right hle] at hx hp
    have hgap : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| =
        (SCAng.fwd (n + 1))^[b - 1] 0 - (SCAng.fwd (n + 1))^[b] 0 := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [hgap, abs_le]
    constructor <;> linarith [hx.1, hx.2, hp.1, hp.2]
  · rw [min_eq_right hle, max_eq_left hle] at hx hp
    have hgap : |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| =
        (SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0 :=
      abs_of_nonneg (by linarith)
    rw [hgap, abs_le]
    constructor <;> linarith [hx.1, hx.2, hp.1, hp.2]

/-! ## 3. Layout (`layoutAux`, `layoutT0`, `regRootsT0`, `isRegOf`) helpers -/

private lemma mem_pathsLen {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length {n : ℕ} (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (p : Pos n) (pk : PieceKind),
      (p, pk) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ p.length
  | 0, t, p, pk, hp => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, -⟩
      exact dvd_zero L
  | f + 1, t, p, pk, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp
      split_ifs at hp with hc
      · rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          exact dvd_zero L
        · rw [List.mem_flatMap] at h
          rcases h with ⟨q, hq, hmem⟩
          cases hsq : t.sub q with
          | none =>
              rw [hsq] at hmem
              simp at hmem
          | some s =>
              rw [hsq] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', k'⟩, hq', rfl, rfl⟩
              rw [List.length_append, (mem_pathsLen L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma layoutAux_root_mem {n : ℕ} (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n), ∃ pk : PieceKind, ([], pk) ∈ SC.Phi.Layout2.layoutAux L b f t
  | 0, t => ⟨SC.Phi.Layout2.blockKind L b t, by simp [SC.Phi.Layout2.layoutAux]⟩
  | f + 1, t => by
      unfold SC.Phi.Layout2.layoutAux
      split_ifs
      · exact ⟨.regular, List.mem_cons_self ..⟩
      · exact ⟨.last, by simp⟩

private lemma layoutAux_spec {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (p : Pos n) (pk : PieceKind),
      (p, pk) ∈ SC.Phi.Layout2.layoutAux L b f t →
      (pk = .regular ∨ pk = .last) ∧
      (∃ s, t.sub p = some s ∧
        (pk = .regular → L + b + 2 ≤ s.mn) ∧
        (pk = .last → s.mn < L + b + 2)) ∧
      (pk = .regular → ∀ r : Pos n, r.length = L →
        ∃ pk', (p ++ r, pk') ∈ SC.Phi.Layout2.layoutAux L b f t) ∧
      (pk = .regular → ∀ k : ℕ, k * L ≤ p.length →
        (p.take (k * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t)
  | 0, t, hmx, p, pk, hp => by
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      rw [hbk]
      refine ⟨Or.inr rfl, ⟨t, sub_nil t, fun h => PieceKind.noConfusion h, fun _ => by omega⟩,
        fun h => PieceKind.noConfusion h, fun h => PieceKind.noConfusion h⟩
  | f + 1, t, hmx, p, pk, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp ⊢
      split_ifs at hp with hc
      · rw [if_pos hc]
        rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨Or.inl rfl, ⟨t, sub_nil t, fun _ => hc.2, fun h => PieceKind.noConfusion h⟩,
            fun _ r hr => ?_, fun _ k hk => ?_⟩
          · obtain ⟨sr, hsr, -⟩ := sub_of_le_mn (t := t) r (by omega)
            obtain ⟨pk', hpk'⟩ := layoutAux_root_mem L b f sr
            refine ⟨pk', List.mem_cons_of_mem _ ?_⟩
            rw [List.mem_flatMap]
            refine ⟨r, (mem_pathsLen L r).mpr hr, ?_⟩
            rw [hsr, List.mem_map]
            exact ⟨([], pk'), hpk', by simp⟩
          · simp only [List.take_nil]
            exact List.mem_cons_self ..
        · rw [List.mem_flatMap] at h
          rcases h with ⟨r, hr, hmem⟩
          have hrlen : r.length = L := (mem_pathsLen L r).mp hr
          cases hsr : t.sub r with
          | none =>
              rw [hsr] at hmem
              simp at hmem
          | some sr =>
              rw [hsr] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q, pk'⟩, hq, rfl, rfl⟩
              have hsrmx : sr.mx ≤ f := by
                have := length_add_mx_sub_le r hsr
                omega
              obtain ⟨hpk, ⟨s, hs, hreg, hlast⟩, hchild, hanc⟩ :=
                layoutAux_spec hL f sr hsrmx q pk' hq
              refine ⟨hpk, ⟨s, by rw [sub_append r q hsr]; exact hs, hreg, hlast⟩,
                fun hpr r' hr' => ?_, fun hpr k hk => ?_⟩
              · obtain ⟨pk'', hpk''⟩ := hchild hpr r' hr'
                refine ⟨pk'', List.mem_cons_of_mem _ ?_⟩
                rw [List.mem_flatMap]
                refine ⟨r, hr, ?_⟩
                rw [hsr, List.mem_map]
                exact ⟨(q ++ r', pk''), hpk'', by simp [List.append_assoc]⟩
              · cases k with
                | zero =>
                    simp only [Nat.zero_mul, List.take_zero]
                    exact List.mem_cons_self ..
                | succ k' =>
                    have hmul : (k' + 1) * L = L + k' * L := by ring
                    have hk' : k' * L ≤ q.length := by
                      dsimp only at hk
                      rw [List.length_append, hrlen] at hk
                      omega
                    have htake : (r ++ q).take ((k' + 1) * L) = r ++ q.take (k' * L) := by
                      rw [hmul, ← hrlen, List.take_append]
                      simp
                    rw [htake]
                    refine List.mem_cons_of_mem _ ?_
                    rw [List.mem_flatMap]
                    refine ⟨r, hr, ?_⟩
                    rw [hsr, List.mem_map]
                    exact ⟨(q.take (k' * L), .regular), hanc hpr k' hk', rfl⟩
      · rw [if_neg hc]
        simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have hlt : t.mn < L + b + 2 := by omega
        exact ⟨Or.inr rfl, ⟨t, sub_nil t, fun h => PieceKind.noConfusion h, fun _ => hlt⟩,
          fun h => PieceKind.noConfusion h, fun h => PieceKind.noConfusion h⟩

private lemma regRootsT0_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {v : Pos n} :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp [regRootsT0]

private lemma regRootsT0_dvd_length {n : ℕ} {L b : ℕ} {T0 : PTree n} {v : Pos n}
    (hv : v ∈ regRootsT0 L b T0) : L ∣ v.length :=
  layoutAux_dvd_length L b T0.mx T0 v .regular (regRootsT0_iff.mp hv)

private lemma isRegOf_false_iff {n : ℕ} {L b : ℕ} {T0 : PTree n} {v : Pos n} :
    isRegOf L b T0 (fun _ => false) v = true ↔ v ∈ regRootsT0 L b T0 := by
  rw [isRegOf, decide_eq_true_eq]
  simp only [SC.Phi.Layout2.inheritLayout, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.mem_map, List.mem_filter, Bool.not_eq_true', List.any_eq_false, regRootsT0_iff]
  constructor
  · rintro ⟨⟨p, pk⟩, ⟨hp, -⟩, hEq⟩
    cases hEq
    exact hp
  · intro hv
    exact ⟨(v, .regular), ⟨hv, fun _ _ => not_false⟩, rfl⟩

private lemma isRegOf_imp_regRoots {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true) :
    v ∈ regRootsT0 L b T0 ∧ stopped v = false := by
  have hmem : (v, PieceKind.regular) ∈
      SC.Phi.Layout2.inheritLayout (SC.Phi.Layout2.layoutT0 L b T0) stopped :=
    of_decide_eq_true hreg
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨⟨p, pk⟩, ⟨hp, -⟩, hEq⟩
  by_cases hst : stopped p = true
  · rw [if_pos hst] at hEq
    simp only [Prod.mk.injEq] at hEq
    exact PieceKind.noConfusion hEq.2
  · rw [if_neg hst] at hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨regRootsT0_iff.mpr hp, Bool.eq_false_iff.mpr hst⟩

private lemma isRegOf_eq_false_of_not_reg {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {u : Pos n} (hu : u ∉ regRootsT0 L b T0) : isRegOf L b T0 stopped u = false :=
  Bool.eq_false_iff.mpr (fun h => hu (isRegOf_imp_regRoots h).1)

private lemma isRegOf_eq_false_of_stopped {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {u : Pos n} (hu : stopped u = true) : isRegOf L b T0 stopped u = false :=
  Bool.eq_false_iff.mpr (fun h => by
    have := (isRegOf_imp_regRoots h).2
    rw [hu] at this
    exact Bool.noConfusion this)

private lemma isRegOf_of_reached_lt {n : ℕ} {L b : ℕ} {T0 : PTree n} {W θ : Pos n → ℝ}
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) (hreach : isReached L b T0 W θ v)
    (hlt : W v < θ v) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) v = true := by
  classical
  rw [isRegOf, decide_eq_true_eq]
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter]
  refine ⟨(v, .regular), ⟨regRootsT0_iff.mp hv, ?_⟩, ?_⟩
  · simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
      not_and, Prod.forall]
    intro r pk _ ⟨hst, hpre⟩ hne
    have hrS : r ∈ stopSet L b T0 W θ := of_decide_eq_true hst
    have hrReg : r ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hrS).1
    have hrGe : θ r ≤ W r := (Finset.mem_filter.mp hrS).2.2
    have hrLt := hreach.2 r hrReg hpre hne
    linarith
  · have hnv : stoppedFn L b T0 W θ v = false := by
      change decide (v ∈ stopSet L b T0 W θ) = false
      rw [decide_eq_false_iff_not]
      intro hvS
      linarith [(Finset.mem_filter.mp hvS).2.2]
    simp [hnv]

private lemma isReached_append_shell {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {W θ : Pos n → ℝ} {v s : Pos n} (hv : v ∈ regRootsT0 L b T0)
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v)
    (hs : s.length = L) (hvs : v ++ s ∈ regRootsT0 L b T0) :
    isReached L b T0 W θ (v ++ s) := by
  refine ⟨hvs, fun u hu hpre hne => ?_⟩
  have hLv : L ∣ v.length := regRootsT0_dvd_length hv
  have hLu : L ∣ u.length := regRootsT0_dvd_length hu
  have hlt_len : u.length < v.length + L := by
    have hle := hpre.length_le
    rw [List.length_append, hs] at hle
    have hne_len : u.length ≠ v.length + L := by
      intro heq
      apply hne
      rcases hpre with ⟨t, ht⟩
      have htlen : t.length = 0 := by
        have := congrArg List.length ht
        simp [hs] at this
        omega
      have ht0 : t = [] := List.eq_nil_of_length_eq_zero htlen
      simpa [ht0] using ht
    omega
  rcases hLv with ⟨kv, hkv⟩
  rcases hLu with ⟨ku, hku⟩
  have hule : u.length ≤ v.length := by
    have : L * ku < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hkuv : ku < kv + 1 := Nat.lt_of_mul_lt_mul_left this
    rw [hku, hkv]
    exact Nat.mul_le_mul_left L (by omega)
  have huv : u <+: v := by
    rcases hpre with ⟨t, ht⟩
    have htake : u = v.take u.length := by
      calc u = (u ++ t).take u.length := by simp
        _ = (v ++ s).take u.length := by rw [ht]
        _ = v.take u.length := List.take_append_of_le_length hule
    rw [htake]
    exact List.take_prefix _ _
  by_cases huv_eq : u = v
  · subst huv_eq; exact hlt
  · exact hreach.2 u hu huv huv_eq

private lemma notBelowOv_append_shell {n : ℕ} {L : ℕ} {a v s : Pos n} {pa : ℝ}
    (hL : 1 ≤ L) (hnb : NotBelowOv (some (a, pa)) v) (hva : v ≠ a)
    (hLv : L ∣ v.length) (hLa : L ∣ a.length) (hs : s.length = L) :
    NotBelowOv (some (a, pa)) (v ++ s) := by
  intro a' pa' hEq ⟨hpref, hne⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  rcases hpref with ⟨t, ht⟩
  have htne : t ≠ [] := by
    intro ht0
    subst ht0
    simp at ht
    exact hne ht
  have halt : a.length < v.length + L := by
    have htpos : 0 < t.length := List.length_pos_of_ne_nil htne
    have hlen : a.length + t.length = v.length + L := by
      have := congrArg List.length ht
      simp [hs] at this
      exact this
    omega
  rcases hLv with ⟨kv, hkv⟩
  rcases hLa with ⟨ka, hka⟩
  have hle : a.length ≤ v.length := by
    have : L * ka < L * (kv + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    have hlt' : ka < kv + 1 := Nat.lt_of_mul_lt_mul_left this
    rw [hka, hkv]
    exact Nat.mul_le_mul_left L (by omega)
  have hav : a <+: v := by
    have htake : a = v.take a.length := by
      calc a = (a ++ t).take a.length := by simp
        _ = (v ++ s).take a.length := by rw [ht]
        _ = v.take a.length := List.take_append_of_le_length hle
    rw [htake]
    exact List.take_prefix _ _
  exact hnb a pa rfl ⟨hav, hva.symm⟩

private lemma stoppedFn_eq_false_of_lt_shell {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {W θ : Pos n → ℝ} {v : Pos n} (hv : v ∈ regRootsT0 L b T0)
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) {u : Pos n}
    (hu : u <+: v ∨ (∃ p : Pos n, p.length < L ∧ u = v ++ p)) :
    stoppedFn L b T0 W θ u = false := by
  classical
  simp only [stoppedFn, decide_eq_false_iff_not, stopSet, Finset.mem_filter, not_and]
  intro huReg _ hge
  rcases hu with huv | ⟨p, hp, rfl⟩
  · by_cases heq : u = v
    · subst heq; linarith
    · have := hreach.2 u huReg huv heq; linarith
  · have hLv : L ∣ v.length := regRootsT0_dvd_length hv
    have hLu : L ∣ (v ++ p).length := regRootsT0_dvd_length huReg
    rw [List.length_append] at hLu
    have hLp : L ∣ p.length := (Nat.dvd_add_right hLv).mp hLu
    have hp0 : p.length = 0 := by
      rcases hLp with ⟨k, hk⟩
      cases k with
      | zero => omega
      | succ k' =>
          have : L * (k' + 1) ≥ L := Nat.le_mul_of_pos_right L (Nat.succ_pos k')
          omega
    have hpnil : p = [] := List.eq_nil_of_length_eq_zero hp0
    subst hpnil
    simp only [List.append_nil] at hge
    linarith

private lemma shortAt_promAt_shell_mn {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    {T0 : PTree n} {W θ : Pos n → ℝ} {v : Pos n} (hv : v ∈ regRootsT0 L b T0)
    (hreach : isReached L b T0 W θ v) (hlt : W v < θ v) (st' : Pos n → Bool) :
    let stopped := stoppedFn L b T0 W θ
    (∃ sv', (shortAt b T0 stopped).sub v = some sv' ∧ L + b + 1 ≤ sv'.mn) ∧
    (∀ s : Pos n, s.length = L →
      (∃ su1, (actT b T0 stopped st').sub (v ++ s) = some su1 ∧ b ≤ su1.mn) ∧
      (∃ su0, (promAt T0 st').sub (v ++ s) = some su0 ∧ b + 1 ≤ su0.mn)) := by
  classical
  intro stopped
  obtain ⟨-, ⟨sv, hsv, hsv_mn, -⟩, -, hanc⟩ :=
    layoutAux_spec hL T0.mx T0 le_rfl v .regular (regRootsT0_iff.mp hv)
  have hmn_v : L + b + 2 ≤ sv.mn := hsv_mn rfl
  have hno_strict_v : ∀ u : Pos n, u <+: v → u ≠ v → stopped u = false := fun u hu _ =>
    stoppedFn_eq_false_of_lt_shell hL hv hreach hlt (Or.inl hu)
  have hsub_sv' : (shortAt b T0 stopped).sub v =
      some (shortAt b sv (fun δ => stopped (v ++ δ))) :=
    sub_shortAt_of_no_strict_stop b v T0 stopped hsv hno_strict_v
  have hmn_sv' : L + b + 1 ≤ (shortAt b sv (fun δ => stopped (v ++ δ))).mn := by
    have h := mn_shortAt_of_no_stop_lt b L sv (fun δ => stopped (v ++ δ))
      (fun p hp => stoppedFn_eq_false_of_lt_shell hL hv hreach hlt (Or.inr ⟨p, hp, rfl⟩))
    omega
  refine ⟨⟨_, hsub_sv', hmn_sv'⟩, fun s hs => ?_⟩
  -- Every prefix of `v ++ s` has `mn ≥ b + 1 ≥ 2` in `shortAt` and `mn ≥ b + 2 ≥ 2` in `T0`
  have hprefix_T0 : ∀ k ≤ (v ++ s).length,
      ∃ sw, T0.sub ((v ++ s).take k) = some sw ∧ b + 2 ≤ sw.mn := by
    intro k hk
    by_cases hkv : k ≤ v.length
    · set j := k / L
      have hjL : j * L ≤ v.length := by
        have : j * L ≤ k := Nat.div_mul_le_self k L
        omega
      have hr : v.take (j * L) ∈ regRootsT0 L b T0 :=
        regRootsT0_iff.mpr (hanc rfl j hjL)
      obtain ⟨-, ⟨sr, hsr, hsr_mn, -⟩, -, -⟩ :=
        layoutAux_spec hL T0.mx T0 le_rfl (v.take (j * L)) .regular (regRootsT0_iff.mp hr)
      have hsr_ge : L + b + 2 ≤ sr.mn := hsr_mn rfl
      set p := (v.take k).drop (j * L)
      have hplen : p.length ≤ L := by
        have hmod : k % L < L := Nat.mod_lt k (by omega)
        have hdm : j * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
        simp only [p, List.length_drop, List.length_take, min_eq_left hkv]
        omega
      obtain ⟨sw, hsw, hsw_mn⟩ := sub_of_le_mn (t := sr) p (by omega)
      have hconcat : v.take (j * L) ++ p = (v ++ s).take k := by
        rw [List.take_append_of_le_length hkv]
        have htake_j : (v.take k).take (j * L) = v.take (j * L) := by
          rw [List.take_take, min_eq_left (Nat.div_mul_le_self k L)]
        rw [← htake_j, List.take_append_drop]
      refine ⟨sw, ?_, by omega⟩
      rw [← hconcat, sub_append _ _ hsr]
      exact hsw
    · set p := s.take (k - v.length)
      have hplen : p.length ≤ L := by
        simp only [p, List.length_take, hs]
        exact min_le_right _ _
      obtain ⟨sw, hsw, hsw_mn⟩ := sub_of_le_mn (t := sv) p (by omega)
      have hconcat : v ++ p = (v ++ s).take k := by
        rw [List.take_append]
        have : v.take k = v := List.take_of_length_le (by omega)
        rw [this]
      refine ⟨sw, ?_, by omega⟩
      rw [← hconcat, sub_append _ _ hsv]
      exact hsw
  have hprefix_short : ∀ k ≤ (v ++ s).length,
      ∃ sw', (shortAt b T0 stopped).sub ((v ++ s).take k) = some sw' ∧ b + 1 ≤ sw'.mn := by
    intro k hk
    by_cases hkv : k ≤ v.length
    · set j := k / L
      have hjL : j * L ≤ v.length := by
        have : j * L ≤ k := Nat.div_mul_le_self k L
        omega
      have hr : v.take (j * L) ∈ regRootsT0 L b T0 :=
        regRootsT0_iff.mpr (hanc rfl j hjL)
      obtain ⟨-, ⟨sr, hsr, hsr_mn, -⟩, -, -⟩ :=
        layoutAux_spec hL T0.mx T0 le_rfl (v.take (j * L)) .regular (regRootsT0_iff.mp hr)
      have hsr_ge : L + b + 2 ≤ sr.mn := hsr_mn rfl
      have hno_r : ∀ u, u <+: v.take (j * L) → u ≠ v.take (j * L) → stopped u = false :=
        fun u hu _ => stoppedFn_eq_false_of_lt_shell hL hv hreach hlt
          (Or.inl (hu.trans (List.take_prefix _ _)))
      have hsub_sr' : (shortAt b T0 stopped).sub (v.take (j * L)) =
          some (shortAt b sr (fun δ => stopped (v.take (j * L) ++ δ))) :=
        sub_shortAt_of_no_strict_stop b (v.take (j * L)) T0 stopped hsr hno_r
      have hno_lt_r : ∀ q : Pos n, q.length < L → stopped (v.take (j * L) ++ q) = false := by
        intro q hq
        have hlen_r : (v.take (j * L)).length = j * L := by
          rw [List.length_take, min_eq_left hjL]
        by_cases hq0 : q = []
        · subst hq0
          simp only [List.append_nil]
          exact stoppedFn_eq_false_of_lt_shell hL hv hreach hlt (Or.inl (List.take_prefix _ _))
        · change decide (v.take (j * L) ++ q ∈ stopSet L b T0 W θ) = false
          rw [decide_eq_false_iff_not]
          intro hqS
          have hqReg : v.take (j * L) ++ q ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hqS).1
          have hLd : L ∣ (v.take (j * L) ++ q).length := regRootsT0_dvd_length hqReg
          rw [List.length_append, hlen_r] at hLd
          have hLq : L ∣ q.length := (Nat.dvd_add_right ⟨j, mul_comm j L⟩).mp hLd
          have hqpos : 0 < q.length := List.length_pos_of_ne_nil hq0
          have := Nat.le_of_dvd hqpos hLq
          omega
      have hmn_sr' : L + b + 1 ≤ (shortAt b sr (fun δ => stopped (v.take (j * L) ++ δ))).mn := by
        have := mn_shortAt_of_no_stop_lt b L sr (fun δ => stopped (v.take (j * L) ++ δ)) hno_lt_r
        omega
      set p := (v.take k).drop (j * L)
      have hplen : p.length ≤ L := by
        have hmod : k % L < L := Nat.mod_lt k (by omega)
        have hdm : j * L + k % L = k := by rw [mul_comm]; exact Nat.div_add_mod k L
        simp only [p, List.length_drop, List.length_take, min_eq_left hkv]
        omega
      obtain ⟨sw', hsw', hsw'_mn⟩ :=
        sub_of_le_mn (t := shortAt b sr (fun δ => stopped (v.take (j * L) ++ δ))) p (by omega)
      have hconcat : v.take (j * L) ++ p = (v ++ s).take k := by
        rw [List.take_append_of_le_length hkv]
        have htake_j : (v.take k).take (j * L) = v.take (j * L) := by
          rw [List.take_take, min_eq_left (Nat.div_mul_le_self k L)]
        rw [← htake_j, List.take_append_drop]
      refine ⟨sw', ?_, by omega⟩
      rw [← hconcat, sub_append _ _ hsub_sr']
      exact hsw'
    · set p := s.take (k - v.length)
      have hplen : p.length ≤ L := by
        simp only [p, List.length_take, hs]
        exact min_le_right _ _
      obtain ⟨sw', hsw', hsw'_mn⟩ :=
        sub_of_le_mn (t := shortAt b sv (fun δ => stopped (v ++ δ))) p (by omega)
      have hconcat : v ++ p = (v ++ s).take k := by
        rw [List.take_append]
        have : v.take k = v := List.take_of_length_le (by omega)
        rw [this]
      refine ⟨sw', ?_, by omega⟩
      rw [← hconcat, sub_append _ _ hsub_sv']
      exact hsw'
  constructor
  · obtain ⟨su_s, hsu_s, hsu_s_mn⟩ := hprefix_short (v ++ s).length le_rfl
    rw [List.take_length] at hsu_s
    obtain ⟨su1, hsu1, hprom1⟩ := Bridge.prom_sub (v ++ s) (prom_promAt _ st') hsu_s
      (fun k hk s' hs' => by
        obtain ⟨sw', hsw', hmn'⟩ := hprefix_short k hk
        rw [hsw'] at hs'; cases hs'; omega)
    exact ⟨su1, hsu1, by have := mn_le_prom hprom1; omega⟩
  · obtain ⟨su_0, hsu_0, hsu_0_mn⟩ := hprefix_T0 (v ++ s).length le_rfl
    rw [List.take_length] at hsu_0
    obtain ⟨su0, hsu0, hprom0⟩ := Bridge.prom_sub (v ++ s) (prom_promAt _ st') hsu_0
      (fun k hk s' hs' => by
        obtain ⟨sw, hsw, hmn⟩ := hprefix_T0 k hk
        rw [hsw] at hs'; cases hs'; omega)
    exact ⟨su0, hsu0, by have := mn_le_prom hprom0; omega⟩

/-! ## 4. Uniform `≤ 2` stop-set domination at reached regular roots -/

private lemma prefix_comparable_of_common {α : Type*} {y₁ y₂ w : List α}
    (h1 : y₁ <+: w) (h2 : y₂ <+: w) : y₁ <+: y₂ ∨ y₂ <+: y₁ := by
  rw [List.prefix_iff_eq_take] at h1 h2
  by_cases hle : y₁.length ≤ y₂.length
  · left
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [h2]
    rw [List.take_take, min_eq_left hle]
    exact h1
  · right
    push Not at hle
    rw [List.prefix_iff_eq_take]
    conv_rhs => rw [h1]
    rw [List.take_take, min_eq_left (le_of_lt hle)]
    exact h2

private lemma stopSet_sum_le_two {n : ℕ} (hd : 2 ≤ n + 1) {L b : ℕ} {lam σ : ℝ}
    (hσlam : σ ≤ 4 * lam) (T0 : PTree n) (Ostar : Finset ℕ) (mult : ℕ → ℕ)
    (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ) (hθ : ThOK θ) (hmult : MultOK Ostar mult)
    {u : Pos n} (hu : u ∈ regRootsT0 L b T0)
    (hreach : isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let S := stopSet L b T0 W θ
    ∑ y ∈ S.filter (fun y => u <+: y),
      dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤ 2 := by
  classical
  intro W S
  set d : ℝ := ((n + 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have hanti : ∀ y₁ ∈ S, ∀ y₂ ∈ S, y₁ ≠ y₂ → ¬ (y₁ <+: y₂) := by
    intro y₁ hy₁ y₂ hy₂ hne hpre
    have hy₁reg : y₁ ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hy₁).1
    have hy₁ge : θ y₁ ≤ W y₁ := (Finset.mem_filter.mp hy₁).2.2
    have hy₂reach : isReached L b T0 W θ y₂ := (Finset.mem_filter.mp hy₂).2.1
    linarith [hy₂reach.2 y₁ hy₁reg hpre hne]
  have hstep1 :
      ∑ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤
      ∑ y ∈ S.filter (fun y => u <+: y),
        d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    have hnn : (0 : ℝ) ≤ ((y.length - u.length : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : (1 - lam) * ((y.length - u.length : ℕ) : ℝ) ≤
        (1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ) := by nlinarith
    have hneg : -(1 - lam) * ((y.length - u.length : ℕ) : ℝ) =
        -((1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := by ring
    rw [hneg]
    exact dpow_le_dpow hd hle
  refine le_trans hstep1 ?_
  by_cases huS : θ u ≤ W u
  · have hu_mem : u ∈ S := Finset.mem_filter.mpr ⟨hu, hreach, huS⟩
    have hfilt : S.filter (fun y => u <+: y) = {u} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hyS, huy⟩
        by_contra hne
        exact hanti u hu_mem y hyS (Ne.symm hne) huy
      · rintro rfl
        exact ⟨hu_mem, List.prefix_rfl⟩
    rw [hfilt, Finset.sum_singleton, Nat.sub_self]
    norm_num
  · push Not at huS
    set f : Pos n → Pos n → ℝ := fun v w =>
      ∑ o ∈ Ostar,
        if isWit w o then
          (mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - v.length : ℕ) : ℝ))
        else 0
    have hf_nn : ∀ v w, 0 ≤ f v w := fun v w =>
      Finset.sum_nonneg fun o _ => by split_ifs <;> positivity
    have hW_eq : ∀ v, W v = d ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 v, f v w := fun _ => rfl
    have hshift : ∀ y, u <+: y →
        d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y =
        d ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 y, f u w := by
      intro y huy
      rw [hW_eq y, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun w hw => ?_
      have hyw : y <+: w := (Finset.mem_filter.mp hw).2
      have huy_len := huy.length_le
      have hyw_len := hyw.length_le
      dsimp [f]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs
      · have hadd : ((y.length - u.length : ℕ) : ℝ) + ((w.length - y.length : ℕ) : ℝ) =
            ((w.length - u.length : ℕ) : ℝ) := by exact_mod_cast (by omega :
            (y.length - u.length) + (w.length - y.length) = w.length - u.length)
        have hexp : -(1 - lam) * ((y.length - u.length : ℕ) : ℝ) +
            -(1 - lam) * ((w.length - y.length : ℕ) : ℝ) =
            -(1 - lam) * ((w.length - u.length : ℕ) : ℝ) := by rw [← hadd]; ring
        calc d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) *
              ((mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ)))
            = (mult o : ℝ) * (d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) *
                d ^ (-(1 - lam) * ((w.length - y.length : ℕ) : ℝ))) := by ring
          _ = (mult o : ℝ) * d ^ (-(1 - lam) * ((w.length - u.length : ℕ) : ℝ)) := by
              rw [← Real.rpow_add hd_pos, hexp]
      · simp
    set Su := S.filter (fun y => u <+: y)
    have hdisj : (Su : Set (Pos n)).PairwiseDisjoint (subPos T0) := by
      intro y₁ hy₁ y₂ hy₂ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases prefix_comparable_of_common (Finset.mem_filter.mp hw₁).2
          (Finset.mem_filter.mp hw₂).2 with h12 | h21
      · exact hanti y₁ (Finset.mem_filter.mp hy₁).1 y₂ (Finset.mem_filter.mp hy₂).1 hne h12
      · exact hanti y₂ (Finset.mem_filter.mp hy₂).1 y₁ (Finset.mem_filter.mp hy₁).1 hne.symm h21
    have hsub : Su.biUnion (subPos T0) ⊆ subPos T0 u := by
      intro w hw
      obtain ⟨y, hy, hwy⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hwy).1, (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hwy).2⟩
    have hdom : ∑ y ∈ Su, d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) ≤ 2 * W u := by
      calc ∑ y ∈ Su, d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ))
          ≤ ∑ y ∈ Su, d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * (2 * W y) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyS := (Finset.mem_filter.mp hy).1
            have hhalf : (1 / 2 : ℝ) ≤ W y := le_trans (hθ y).1 (Finset.mem_filter.mp hyS).2.2
            have hpos : 0 ≤ d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := by positivity
            nlinarith
        _ = 2 * ∑ y ∈ Su, d ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) * W y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ = 2 * ∑ y ∈ Su, d ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 y, f u w := by
            congr 1; exact Finset.sum_congr rfl fun y hy => hshift y (Finset.mem_filter.mp hy).2
        _ = 2 * d ^ (3 * Blast L b + 3) * ∑ y ∈ Su, ∑ w ∈ subPos T0 y, f u w := by
            rw [← Finset.mul_sum]; ring
        _ = 2 * d ^ (3 * Blast L b + 3) * ∑ w ∈ Su.biUnion (subPos T0), f u w := by
            rw [Finset.sum_biUnion hdisj]
        _ ≤ 2 * d ^ (3 * Blast L b + 3) * ∑ w ∈ subPos T0 u, f u w :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hf_nn u w) (by positivity)
        _ = 2 * W u := by rw [hW_eq u]; ring
    linarith [(hθ u).2]

/-! ## 5. `fullV`, `tvO`, and `z4f` recursion and branch-invariance helpers -/

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → x s = y s) → fullV (𝕜 := 𝕜) h x = fullV (𝕜 := 𝕜) h y
  | 0, x, y, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1
      funext i
      exact fullV_congr h _ _ (fun δ hδ => hxy (i :: δ) (by simp [hδ]))

private lemma fullV_extV_eq {n : ℕ} (L : ℕ) (g : Pos n → ℂ) :
    fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => g s.1)) = fullV (𝕜 := ℂ) L g :=
  fullV_congr L _ _ (fun s hs => by simp [extV, hs])

private lemma psiK_real {n : ℕ} (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV_occ {n : ℕ} :
    ∀ (h : ℕ) (T : PTree n) (σ : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T σ (v ++ δ)) = Bridge.occ T σ v
  | 0, _, _, _, _, _, _ => by simp [fullV]
  | h + 1, T, σ, v, s, hsub, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ s.mn)
      rw [Bridge.occ_node hsub]
      simp only [fullV, psiK_real]
      congr 1
      funext i
      have hsubi : T.sub (v ++ [i]) = some (c i) := by
        rw [sub_append _ _ hsub, sub_cons, sub_nil]
      have hmni : h ≤ (c i).mn := by
        have := mn_node_le c i
        omega
      simpa only [List.append_assoc, List.singleton_append] using
        fullV_occ h T σ (v ++ [i]) (c i) hsubi hmni

private lemma tvO_self {n : ℕ} {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {σs : Pos n → Bool} {a : Pos n} {pa : ℝ}
    (hPieces : PiecesOK L T isReg) (hReach : Reach L isReg a) :
    tvO T σs a pa a = pa := by
  rcases hReach with ⟨m, hm, halen, hreg⟩
  have hkm : m - 1 < m := by omega
  obtain ⟨sr, hsr, hmn⟩ := hPieces (a.take ((m - 1) * L)) (hreg (m - 1) hkm)
  set p := a.drop ((m - 1) * L)
  have hplen : p.length = L := by
    have hmul : (m - 1) * L + L = m * L := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]
    simp only [p, List.length_drop, halen]
    omega
  obtain ⟨sa, hsa, -⟩ := sub_of_le_mn (t := sr) p (by omega)
  have hsuba : T.sub a = some sa := by
    have haeq : a.take ((m - 1) * L) ++ p = a := List.take_append_drop _ _
    rw [← haeq, sub_append _ _ hsr]
    exact hsa
  have hcut := sub_cutAt_self T a sa hsuba
  unfold tvO Bridge.occ
  rw [hcut]
  simp [Bridge.val]

private lemma tf_eq_fullV {n : ℕ} (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L)
    {T0 : PTree n} {stopped st' σs : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    (hov : OvOK L b T0 stopped ov)
    (hPieces : PiecesOK L (promAt T0 st') (isRegOf L b T0 (fun _ => false)))
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) (hnb : NotBelowOv ov v)
    (hva : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    (tf (promAt T0 st') σs ov v : ℂ) =
      fullV (𝕜 := ℂ) L (fun s => (tf (promAt T0 st') σs ov (v ++ s) : ℂ)) := by
  rw [(hK1r L _).1]
  congr 1
  have hreg : isRegOf L b T0 (fun _ => false) v = true := isRegOf_false_iff.mpr hv
  obtain ⟨s₀, hs₀, hmn₀⟩ := hPieces v hreg
  cases ov with
  | none =>
      exact (fullV_occ L (promAt T0 st') (sp σs) v s₀ hs₀ (by omega)).symm
  | some x =>
      rcases x with ⟨a, pa⟩
      obtain ⟨_, hReach⟩ := hov a pa rfl
      have hvnea : v ≠ a := hva a pa rfl
      have hnp : ¬ (a <+: v) := fun hp => hnb a pa rfl ⟨hp, hvnea.symm⟩
      have hLv : L ∣ v.length := regRootsT0_dvd_length hv
      have hLa : L ∣ a.length := by
        rcases hReach with ⟨m, _, hm, _⟩
        exact ⟨m, by rw [hm, mul_comm]⟩
      have hcutSub : ∃ s', (cutAt (promAt T0 st') a).sub v = some s' ∧ L ≤ s'.mn := by
        rcases sub_cutAt_of_not_prefix (promAt T0 st') a v hnp hs₀ with ⟨_, h⟩ | ⟨p, ha, h⟩
        · exact ⟨s₀, h, by omega⟩
        · have hpne : p ≠ [] := by
            intro hp0
            subst hp0
            simp at ha
            exact hvnea ha.symm
          have hLp : L ∣ p.length := by
            have hlen : a.length = v.length + p.length := by rw [ha, List.length_append]
            exact (Nat.dvd_add_right hLv).mp (by rwa [← hlen])
          have hLple : L ≤ p.length := Nat.le_of_dvd (List.length_pos_of_ne_nil hpne) hLp
          exact ⟨cutAt s₀ p, h, mn_cutAt_ge s₀ p L (by omega) hLple⟩
      rcases hcutSub with ⟨s', hs', hmns'⟩
      exact (fullV_occ L (cutAt (promAt T0 st') a)
        (fun δ => if δ = a then pa else sp σs δ) v s' hs' hmns').symm

private lemma z4fAux_fuel_eq {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st ov_st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (w : ℂ) :
    ∀ (k fuel₁ fuel₂ : ℕ) (u : Pos n),
      T0.mx + 1 - u.length ≤ k →
      1 ≤ fuel₁ → 1 ≤ fuel₂ →
      T0.mx + 1 ≤ u.length + fuel₁ →
      T0.mx + 1 ≤ u.length + fuel₂ →
      z4fAux L b T0 stopped st ov ov_st w fuel₁ u =
        z4fAux L b T0 stopped st ov ov_st w fuel₂ u
  | k, 0, _, _, _, hf1, _, _, _ => by omega
  | k, _, 0, _, _, _, hf2, _, _ => by omega
  | k, f₁ + 1, f₂ + 1, u, hk, _, _, h1, h2 => by
      have hrec_step :
          isRegOf L b T0 stopped u = true →
          fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov ov_st w f₁ (u ++ s)) =
          fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov ov_st w f₂ (u ++ s)) := by
        intro hreg
        have huReg : u ∈ regRootsT0 L b T0 := (isRegOf_imp_regRoots hreg).1
        obtain ⟨-, ⟨su, hsu, hsu_mn, -⟩, -, -⟩ :=
          layoutAux_spec hL T0.mx T0 le_rfl u .regular (regRootsT0_iff.mp huReg)
        have hmxu : u.length + L ≤ T0.mx := by
          have := length_add_mx_sub_le u hsu
          have := mn_le_mx su
          have := hsu_mn rfl
          omega
        cases k with
        | zero => omega
        | succ k' =>
            refine fullV_congr L _ _ (fun s hs => ?_)
            exact z4fAux_fuel_eq hL T0 stopped st ov_st ov w k' f₁ f₂ (u ++ s)
              (by rw [List.length_append, hs]; omega)
              (by omega) (by omega)
              (by rw [List.length_append, hs]; omega)
              (by rw [List.length_append, hs]; omega)
      cases ov with
      | none =>
          simp only [z4fAux]
          by_cases hreg : isRegOf L b T0 stopped u = true
          · rw [if_pos hreg, if_pos hreg, hrec_step hreg]
          · rw [if_neg hreg, if_neg hreg]
      | some x =>
          rcases x with ⟨a, pa⟩
          simp only [z4fAux]
          by_cases hua : u = a
          · rw [if_pos hua, if_pos hua]
          · rw [if_neg hua, if_neg hua]
            by_cases hreg : isRegOf L b T0 stopped u = true
            · rw [if_pos hreg, if_pos hreg, hrec_step hreg]
            · rw [if_neg hreg, if_neg hreg]

private lemma z4f_eq_recur {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ} {v : Pos n}
    (hreg : isRegOf L b T0 stopped v = true)
    (hva : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σs w v =
      (tf (promAt T0 st) σs ov v : ℂ) +
        w * (fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st ov σs w (v ++ s)) -
          (tf (promAt T0 st) σs ov v : ℂ)) := by
  have hvReg : v ∈ regRootsT0 L b T0 := (isRegOf_imp_regRoots hreg).1
  obtain ⟨-, ⟨sv, hsv, hsv_mn, -⟩, -, -⟩ :=
    layoutAux_spec hL T0.mx T0 le_rfl v .regular (regRootsT0_iff.mp hvReg)
  have hmxv : v.length + L ≤ T0.mx := by
    have := length_add_mx_sub_le v hsv
    have := mn_le_mx sv
    have := hsv_mn rfl
    omega
  have hstep :
      fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s)) =
      fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st ov σs w (v ++ s)) := by
    refine fullV_congr L _ _ (fun s hs => ?_)
    exact z4fAux_fuel_eq hL T0 stopped st σs ov w (T0.mx + 1) T0.mx (T0.mx + 1) (v ++ s)
      (by omega) (by omega) (by omega)
      (by rw [List.length_append, hs]; omega)
      (by omega)
  cases ov with
  | none =>
      conv_lhs => unfold z4f; simp only [z4fAux, hreg, ↓reduceIte]; rw [hstep]
  | some x =>
      rcases x with ⟨a, pa⟩
      have hne : v ≠ a := hva a pa rfl
      conv_lhs => unfold z4f; simp only [z4fAux, hne, ↓reduceIte, hreg]; rw [hstep]

private lemma z4f_eq_of_not_reg {n : ℕ} {L b : ℕ} {T0 : PTree n}
    {stopped st σs : Pos n → Bool} {ov : Option (Pos n × ℝ)} {w : ℂ} {u : Pos n}
    (hnreg : isRegOf L b T0 stopped u = false)
    (hua : ∀ a pa, ov = some (a, pa) → u ≠ a) :
    z4f L b T0 stopped st ov σs w u = (tf (actT b T0 stopped st) σs ov u : ℂ) := by
  cases ov with
  | none =>
      unfold z4f
      simp [z4fAux, hnreg]
  | some x =>
      rcases x with ⟨a, pa⟩
      have hne : u ≠ a := hua a pa rfl
      unfold z4f
      simp [z4fAux, hne, hnreg]

private lemma z4f_eq_pa_of_eq_a {n : ℕ} {L b : ℕ} {T0 : PTree n}
    {stopped st σs : Pos n → Bool} {a : Pos n} {pa : ℝ} {w : ℂ} :
    z4f L b T0 stopped st (some (a, pa)) σs w a = (pa : ℂ) := by
  unfold z4f
  simp [z4fAux]

private lemma update_eq_on_other_branch {n : ℕ} {L : ℕ} {v q s u : Pos n}
    (hvq : v <+: q) (hqlen : v.length + L + 2 ≤ q.length)
    (hs : s.length = L) (hne : s ≠ (q.drop v.length).take L) (hvu : v ++ s <+: u)
    (st : Pos n → Bool) :
    let st₁ := Function.update st q true
    let st₀ := Function.update st q false
    (∀ δ : Pos n, st₁ (u ++ δ) = st₀ (u ++ δ)) ∧
    (∀ k < u.length, ∀ i : Fin (n + 1), st₁ (u.take k ++ [i]) = st₀ (u.take k ++ [i])) := by
  intro st₁ st₀
  have htake_q : q.take (v.length + L) = v ++ (q.drop v.length).take L := by
    have hqeq : v ++ q.drop v.length = q := by
      rcases hvq with ⟨t, rfl⟩
      simp
    conv_lhs => rw [← hqeq]
    rw [List.take_append]
    simp
  have htake_u : u.take (v.length + L) = v ++ s := by
    rcases hvu with ⟨t, rfl⟩
    rw [List.take_append_of_le_length (by simp [hs])]
    simp [hs]
  have hne_pref : v ++ s ≠ q.take (v.length + L) := by
    rw [htake_q]
    intro h
    exact hne (List.append_cancel_left h)
  have hne_of_eq : ∀ p : Pos n, p ≠ q → st₁ p = st₀ p := fun p hp => by
    simp [st₁, st₀, Function.update_of_ne hp]
  constructor
  · intro δ
    apply hne_of_eq
    intro hEq
    have h1 : (u ++ δ).take (v.length + L) = v ++ s := by
      have hulen : v.length + L ≤ u.length := by
        have := hvu.length_le
        simp [hs] at this
        exact this
      rw [List.take_append_of_le_length hulen, htake_u]
    rw [hEq] at h1
    exact hne_pref h1.symm
  · intro k hk i
    apply hne_of_eq
    intro hEq
    by_cases hkL : k < v.length + L
    · have hlen := congrArg List.length hEq
      simp only [List.length_append, List.length_take, List.length_singleton] at hlen
      omega
    · have hle : v.length + L ≤ k := by omega
      have h1 : (u.take k ++ [i]).take (v.length + L) = v ++ s := by
        have hlenk : v.length + L ≤ (u.take k).length := by
          rw [List.length_take]
          omega
        rw [List.take_append_of_le_length hlenk, List.take_take, min_eq_left hle, htake_u]
      rw [hEq] at h1
      exact hne_pref h1.symm

private lemma z4fAux_update_eq_of_other_branch {n : ℕ} {L b : ℕ} (T0 : PTree n)
    (stopped st σs : Pos n → Bool) (ov : Option (Pos n × ℝ)) (w : ℂ)
    {v q s : Pos n} (hvq : v <+: q) (hqlen : v.length + L + 2 ≤ q.length)
    (hs : s.length = L) (hne : s ≠ (q.drop v.length).take L) :
    ∀ (fuel : ℕ) (u : Pos n), v ++ s <+: u →
      z4fAux L b T0 stopped (Function.update st q true) ov σs w fuel u =
        z4fAux L b T0 stopped (Function.update st q false) ov σs w fuel u
  | 0, u, hvu => by
      obtain ⟨h1, h2⟩ := update_eq_on_other_branch hvq hqlen hs hne hvu st
      have hsub := sub_promAt_congr u (shortAt b T0 stopped) _ _ h1 h2
      simp only [z4fAux, actT, tf_congr_of_sub_eq hsub]
  | fuel + 1, u, hvu => by
      obtain ⟨h1, h2⟩ := update_eq_on_other_branch hvq hqlen hs hne hvu st
      have hsub0 := sub_promAt_congr u T0 _ _ h1 h2
      have hsub1 := sub_promAt_congr u (shortAt b T0 stopped) _ _ h1 h2
      have htf0 : tf (promAt T0 (Function.update st q true)) σs ov u =
          tf (promAt T0 (Function.update st q false)) σs ov u :=
        tf_congr_of_sub_eq hsub0
      have htf1 : tf (actT b T0 stopped (Function.update st q true)) σs ov u =
          tf (actT b T0 stopped (Function.update st q false)) σs ov u :=
        tf_congr_of_sub_eq hsub1
      have hrec :
          (fun s' => z4fAux L b T0 stopped (Function.update st q true) ov σs w fuel (u ++ s')) =
          (fun s' => z4fAux L b T0 stopped (Function.update st q false) ov σs w fuel (u ++ s')) := by
        funext s'
        exact z4fAux_update_eq_of_other_branch T0 stopped st σs ov w hvq hqlen hs hne fuel (u ++ s')
          (hvu.trans (List.prefix_append u s'))
      cases ov with
      | none =>
          simp only [z4fAux]
          by_cases hreg : isRegOf L b T0 stopped u = true
          · rw [if_pos hreg, if_pos hreg, htf0, hrec]
          · rw [if_neg hreg, if_neg hreg, htf1]
      | some x =>
          rcases x with ⟨a, pa⟩
          simp only [z4fAux]
          by_cases hua : u = a
          · rw [if_pos hua, if_pos hua]
          · rw [if_neg hua, if_neg hua]
            by_cases hreg : isRegOf L b T0 stopped u = true
            · rw [if_pos hreg, if_pos hreg, htf0, hrec]
            · rw [if_neg hreg, if_neg hreg, htf1]

/-! ## 6. Induction step and main theorem `z7_first_proof` -/

private lemma z7_first_ind {n : ℕ} (hd : 2 ≤ n + 1) (hK1r : IfK1OfReal n)
    (hLayout : IfLayoutPiecesOK n) {lam σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hσlam : σ ≤ 4 * lam) {L b : ℕ} (hL1 : 1 ≤ L) (hb2 : 2 ≤ b)
    {r₁ τ : ℝ} (hr₁ : 0 < r₁) (hτ_pos : 0 < τ)
    (hsand_lt : 3 * |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r₁)
    (hcontract : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)))
    (hPsi_lip : ∀ x ∈ Metric.ball (neut n L) r₁, ∀ y ∈ Metric.ball (neut n L) r₁,
      ‖fullV (𝕜 := ℂ) L (extV x) - fullV (𝕜 := ℂ) L (extV y)‖ ≤
        dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖x s - y s‖)
    {T0 : PTree n} (hbal : Balanced 4 T0)
    (Ostar : Finset ℕ) (mult : ℕ → ℕ) (isWit : Pos n → ℕ → Prop) (θ : Pos n → ℝ)
    (hθ : ThOK θ) (hmult : MultOK Ostar mult)
    (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : OvOK L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ) ov)
    {q : Pos n} (hq : q ∈ leaves (shortAt b T0
      (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)))
    {w : ℂ} (hw : ‖w‖ ≤ 1 + τ)
    (hZ5_1 : ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          (Function.update st q true) ov σs w u -
        (tf (promAt T0 (Function.update st q true)) σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
              (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)))
    (hZ5_0 : ∀ u ∈ regRootsT0 L b T0,
      isReached L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ u →
      NotBelowOv ov u →
      ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          (Function.update st q false) ov σs w u -
        (tf (promAt T0 (Function.update st q false)) σs ov u : ℂ)‖ ≤
        |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
          ∑ y ∈ (stopSet L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ).filter
              (fun y => u <+: y),
            dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) :
    let W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    let stopped := stoppedFn L b T0 W θ
    let M : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 - σ / 4) * (Blast L b : ℝ))
    ∀ (m : ℕ) (v : Pos n),
      q.length - v.length = m →
      v ∈ regRootsT0 L b T0 → isReached L b T0 W θ v → NotBelowOv ov v → v <+: q →
      ‖(tf (promAt T0 (Function.update st q true)) σs ov v : ℂ) -
        (tf (promAt T0 (Function.update st q false)) σs ov v : ℂ)‖ ≤
          M * dpow n ((1 - σ / 4) * (m : ℝ)) ∧
      ‖z4f L b T0 stopped (Function.update st q true) ov σs w v -
        z4f L b T0 stopped (Function.update st q false) ov σs w v‖ ≤
          (1 + (2 + τ) * (m : ℝ)) * M * dpow n ((1 - σ / 4) * (m : ℝ)) := by
  classical
  intro W stopped M
  set S := stopSet L b T0 W θ
  set st₁ := Function.update st q true
  set st₀ := Function.update st q false
  have hM_nn : 0 ≤ M := by positivity
  have hpa : ∀ a pa, ov = some (a, pa) → pa = pN n := fun a pa h => (hov a pa h).1
  have hStopFalse : StopOK L b T0 (fun _ => false) := fun r hr => by simp at hr
  have hshort_false : shortAt b T0 (fun _ => false) = T0 := by
    have aux : ∀ T : PTree n, shortAt b T (fun _ => false) = T := by
      intro T
      induction T with
      | leaf => rfl
      | node c ih =>
          simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
          congr 1; funext i; exact ih i
    exact aux T0
  have hPieces1' : PiecesOK L (promAt T0 st₁) (isRegOf L b T0 (fun _ => false)) := by
    have := hLayout hL1 hb2 T0 (fun _ => false) hStopFalse st₁
    simpa [actT, hshort_false] using this
  have hPieces0' : PiecesOK L (promAt T0 st₀) (isRegOf L b T0 (fun _ => false)) := by
    have := hLayout hL1 hb2 T0 (fun _ => false) hStopFalse st₀
    simpa [actT, hshort_false] using this
  set Δ0 : Pos n → ℝ := fun u =>
    ‖(tf (promAt T0 st₁) σs ov u : ℂ) - (tf (promAt T0 st₀) σs ov u : ℂ)‖
  set Δw : Pos n → ℝ := fun u =>
    ‖z4f L b T0 stopped st₁ ov σs w u - z4f L b T0 stopped st₀ ov σs w u‖
  have hΔ0_le_one : ∀ u : Pos n, Δ0 u ≤ 1 := by
    intro u
    dsimp [Δ0]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 := tf_mem01 hd (promAt T0 st₁) σs ov hpa u
    have h0 := tf_mem01 hd (promAt T0 st₀) σs ov hpa u
    rw [abs_le]; constructor <;> linarith
  have hΔw_le_one_of_not_reg : ∀ u : Pos n, isRegOf L b T0 stopped u = false → Δw u ≤ 1 := by
    intro u hnreg
    dsimp [Δw]
    by_cases hua : ∃ a pa, ov = some (a, pa) ∧ u = a
    · rcases hua with ⟨a, pa, rfl, rfl⟩
      rw [z4f_eq_pa_of_eq_a, z4f_eq_pa_of_eq_a, sub_self, norm_zero]
      exact zero_le_one
    · push Not at hua
      rw [z4f_eq_of_not_reg hnreg hua, z4f_eq_of_not_reg hnreg hua,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h1 := tf_mem01 hd (actT b T0 stopped st₁) σs ov hpa u
      have h0 := tf_mem01 hd (actT b T0 stopped st₀) σs ov hpa u
      rw [abs_le]; constructor <;> linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hm hv hreach hnb hvq
    -- Case 1: `v = a` where `ov = some (a, pa)`
    by_cases hva : ∃ a pa, ov = some (a, pa) ∧ v = a
    · rcases hva with ⟨a, pa, rfl, hveq⟩
      subst hveq
      obtain ⟨_, hReach_a⟩ := hov v pa rfl
      have hReach0 : Reach L (isRegOf L b T0 (fun _ => false)) v := by
        rcases hReach_a with ⟨m', hm', halen, hreg'⟩
        exact ⟨m', hm', halen, fun k hk =>
          isRegOf_false_iff.mpr (isRegOf_imp_regRoots (hreg' k hk)).1⟩
      have h0 : Δ0 v = 0 := by
        dsimp [Δ0, tf]
        rw [tvO_self hPieces1' hReach0, tvO_self hPieces0' hReach0, sub_self, norm_zero]
      have hw0 : Δw v = 0 := by
        dsimp [Δw]
        rw [z4f_eq_pa_of_eq_a, z4f_eq_pa_of_eq_a, sub_self, norm_zero]
      change Δ0 v ≤ _ ∧ Δw v ≤ _
      rw [h0, hw0]
      have hdp : 0 ≤ M * dpow n ((1 - σ / 4) * (m : ℝ)) := mul_nonneg hM_nn (dpow_pos hd _).le
      exact ⟨hdp, mul_nonneg (by positivity) (dpow_pos hd _).le⟩
    · push Not at hva
      -- Case 2: `v` is stopped (`θ v ≤ W v`)
      by_cases hstop : θ v ≤ W v
      · have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hreach, hstop⟩
        have hstv : stopped v = true := by
          change decide (v ∈ S) = true
          exact decide_eq_true hvS
        have hnreg : isRegOf L b T0 stopped v = false := isRegOf_eq_false_of_stopped hstv
        obtain ⟨-, ⟨sv, hsv, hsv_mn, -⟩, -, -⟩ :=
          layoutAux_spec hL1 T0.mx T0 le_rfl v .regular (regRootsT0_iff.mp hv)
        obtain ⟨cv, rfl⟩ := mn_pos_iff.mp (by have := hsv_mn rfl; omega : 1 ≤ sv.mn)
        have hno_strict : ∀ u, u <+: v → u ≠ v → stopped u = false := by
          intro u huv hne
          change decide (u ∈ S) = false
          rw [decide_eq_false_iff_not]
          intro huS
          have huReg : u ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp huS).1
          have huGe : θ u ≤ W u := (Finset.mem_filter.mp huS).2.2
          linarith [hreach.2 u huReg huv hne]
        have hsub_s : (shortAt b T0 stopped).sub v = some (cap (b + 1) (node cv)) := by
          rw [sub_shortAt_of_no_strict_stop b v T0 stopped hsv hno_strict]
          simp [shortAt, hstv]
        have hq_sub : (shortAt b T0 stopped).sub q = some .leaf :=
          (mem_leaves_iff _ q).mp hq
        have hdrop_sub : (cap (b + 1) (node cv)).sub (q.drop v.length) = some .leaf := by
          have hqeq : v ++ q.drop v.length = q := by rcases hvq with ⟨t, rfl⟩; simp
          rw [← sub_append _ _ hsub_s, hqeq]
          exact hq_sub
        have hm_le : m ≤ Blast L b := by
          have h1 := length_add_mx_sub_le (q.drop v.length) hdrop_sub
          have h2 := mx_cap_le (node cv) (b + 1)
          simp only [List.length_drop, mx_leaf, add_zero] at h1
          unfold Blast
          omega
        have h1le : 1 ≤ M * dpow n ((1 - σ / 4) * (m : ℝ)) :=
          one_le_mul_dpow_of_le hd (by linarith) hm_le
        have hΔ0 := hΔ0_le_one v
        have hΔw := hΔw_le_one_of_not_reg v hnreg
        have hfac : (1 : ℝ) ≤ 1 + (2 + τ) * (m : ℝ) := by
          have : (0 : ℝ) ≤ (2 + τ) * (m : ℝ) := by positivity
          linarith
        refine ⟨le_trans hΔ0 h1le, le_trans hΔw ?_⟩
        calc (1 : ℝ) ≤ 1 * (M * dpow n ((1 - σ / 4) * (m : ℝ))) := by linarith
          _ ≤ (1 + (2 + τ) * (m : ℝ)) * (M * dpow n ((1 - σ / 4) * (m : ℝ))) :=
              mul_le_mul_of_nonneg_right hfac (mul_nonneg hM_nn (dpow_pos hd _).le)
          _ = (1 + (2 + τ) * (m : ℝ)) * M * dpow n ((1 - σ / 4) * (m : ℝ)) := by ring
      · -- Case 3: `v` is unstopped reached regular root (`W v < θ v`) and `v ≠ a`
        push Not at hstop
        have hregv : isRegOf L b T0 stopped v = true :=
          isRegOf_of_reached_lt hv hreach hstop
        obtain ⟨⟨sv', hsv', hmn_sv'⟩, hshell_mn1⟩ :=
          shortAt_promAt_shell_mn hL1 hb2 hv hreach hstop st₁
        obtain ⟨-, hshell_mn0⟩ :=
          shortAt_promAt_shell_mn hL1 hb2 hv hreach hstop st₀
        have hq_sub : (shortAt b T0 stopped).sub q = some .leaf :=
          (mem_leaves_iff _ q).mp hq
        have hdrop_sub : sv'.sub (q.drop v.length) = some .leaf := by
          have hqeq : v ++ q.drop v.length = q := by rcases hvq with ⟨t, rfl⟩; simp
          rw [← sub_append _ _ hsv', hqeq]
          exact hq_sub
        have hm_ge : L + b + 1 ≤ m := by
          have h1 := mn_sub_le (q.drop v.length) hdrop_sub
          simp only [List.length_drop, mn_leaf, add_zero] at h1
          omega
        have hqlen : v.length + L + 2 ≤ q.length := by
          have := hvq.length_le
          omega
        set sstar : Pos n := (q.drop v.length).take L
        have hsstar_len : sstar.length = L := by
          simp only [sstar, List.length_take, List.length_drop]
          omega
        set ustar : Pos n := v ++ sstar
        have hustar_pref : ustar <+: q := by
          have hqeq : v ++ q.drop v.length = q := by rcases hvq with ⟨t, rfl⟩; simp
          rcases List.take_prefix L (q.drop v.length) with ⟨t, ht⟩
          exact ⟨t, by rw [← hqeq, ← ht, List.append_assoc]⟩
        set m' : ℕ := q.length - ustar.length
        have hm_eq : m = L + m' := by
          have hlenu : ustar.length = v.length + L := by rw [List.length_append, hsstar_len]
          have hqge : v.length + L ≤ q.length := by omega
          omega
        have hm'_lt : m' < m := by omega
        -- Shell vectors lie in `Metric.ball (neut n L) r₁` for `st₁` and `st₀`
        have hnb_shell : ∀ s : Pos n, s.length = L → NotBelowOv ov (v ++ s) := by
          intro s hs
          cases ov with
          | none => intro _ _ h; cases h
          | some x =>
              rcases x with ⟨a, pa⟩
              have hLa : L ∣ a.length := by
                rcases (hov a pa rfl).2 with ⟨k, _, hk, _⟩
                exact ⟨k, by rw [hk, mul_comm]⟩
              exact notBelowOv_append_shell hL1 hnb (hva a pa rfl)
                (regRootsT0_dvd_length hv) hLa hs
        have hball_f0 : ∀ (st' : Pos n → Bool),
            (∀ s : Pos n, s.length = L →
              ∃ su0, (promAt T0 st').sub (v ++ s) = some su0 ∧ b + 1 ≤ su0.mn) →
            (fun s : ShellIx n L => (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)) ∈
              Metric.ball (neut n L) r₁ := by
          intro st' hmn
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁]
          intro s
          obtain ⟨su0, hsu0, hsu0_mn⟩ := hmn s.1 s.2
          have hmem := tf_mem_sandI hd (by omega : 1 ≤ b) (σs := σs) hpa hsu0 (by omega)
            (hnb_shell s.1 s.2)
          have hdist := norm_sub_pN_of_mem_sandI hd (by omega : 1 ≤ b) hmem
          have hwnn : 0 ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| :=
            abs_nonneg _
          dsimp [neut]
          linarith
        have hball_z4 : ∀ (st' : Pos n → Bool),
            (∀ s : Pos n, s.length = L →
              (∃ su1, (actT b T0 stopped st').sub (v ++ s) = some su1 ∧ b ≤ su1.mn) ∧
              (∃ su0, (promAt T0 st').sub (v ++ s) = some su0 ∧ b + 1 ≤ su0.mn)) →
            (∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u → NotBelowOv ov u →
              ‖z4f L b T0 stopped st' ov σs w u - (tf (promAt T0 st') σs ov u : ℂ)‖ ≤
                |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| *
                  ∑ y ∈ S.filter (fun y => u <+: y),
                    dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ))) →
            (fun s : ShellIx n L => z4f L b T0 stopped st' ov σs w (v ++ s.1)) ∈
              Metric.ball (neut n L) r₁ := by
          intro st' hmn hZ5'
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr₁]
          intro s
          dsimp [neut]
          by_cases hus : v ++ s.1 ∈ regRootsT0 L b T0
          · have hreach_u := isReached_append_shell hL1 hv hreach hstop s.2 hus
            have hnb_u := hnb_shell s.1 s.2
            have h1 := hZ5' (v ++ s.1) hus hreach_u hnb_u
            have hsum2 := stopSet_sum_le_two hd hσlam T0 Ostar mult isWit θ hθ hmult hus hreach_u
            have hwnn : 0 ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| :=
              abs_nonneg _
            have hdiff : ‖z4f L b T0 stopped st' ov σs w (v ++ s.1) -
                (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ)‖ ≤
                2 * |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| := by
              nlinarith
            obtain ⟨su0, hsu0, hsu0_mn⟩ := (hmn s.1 s.2).2
            have hmem0 := tf_mem_sandI hd (by omega : 1 ≤ b) (σs := σs) hpa hsu0 (by omega) hnb_u
            have hdist0 := norm_sub_pN_of_mem_sandI hd (by omega : 1 ≤ b) hmem0
            have htri := norm_sub_le_norm_sub_add_norm_sub
              (z4f L b T0 stopped st' ov σs w (v ++ s.1))
              (tf (promAt T0 st') σs ov (v ++ s.1) : ℂ) ((pN n : ℝ) : ℂ)
            linarith
          · have hnreg_u : isRegOf L b T0 stopped (v ++ s.1) = false :=
              isRegOf_eq_false_of_not_reg hus
            by_cases hua_u : ∃ a pa, ov = some (a, pa) ∧ v ++ s.1 = a
            · rcases hua_u with ⟨a, pa, rfl, hEq⟩
              have hpa' := hpa a pa rfl
              subst hpa'
              rw [hEq, z4f_eq_pa_of_eq_a, sub_self, norm_zero]
              exact hr₁
            · push Not at hua_u
              rw [z4f_eq_of_not_reg hnreg_u hua_u]
              obtain ⟨su1, hsu1, hsu1_mn⟩ := (hmn s.1 s.2).1
              have hmem1 := tf_mem_sandI hd (by omega : 1 ≤ b) (σs := σs) hpa hsu1 hsu1_mn
                (hnb_shell s.1 s.2)
              have hdist1 := norm_sub_pN_of_mem_sandI hd (by omega : 1 ≤ b) hmem1
              have hwnn : 0 ≤ |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| :=
                abs_nonneg _
              linarith
        have hx1_ball := hball_f0 st₁ (fun s hs => (hshell_mn1 s hs).2)
        have hx0_ball := hball_f0 st₀ (fun s hs => (hshell_mn0 s hs).2)
        have hy1_ball := hball_z4 st₁ hshell_mn1 hZ5_1
        have hy0_ball := hball_z4 st₀ hshell_mn0 hZ5_0
        -- Step 3a: bound `Δ0 v` by `dpow n ((1 - σ / 4) * L) * Δ0 ustar`
        set sstarIx : ShellIx n L := ⟨sstar, hsstar_len⟩
        have hΔ0_step : Δ0 v ≤ dpow n ((1 - σ / 4) * (L : ℝ)) * Δ0 ustar := by
          have hf1 := tf_eq_fullV hK1r hL1 (σs := σs) hov hPieces1' hv hnb hva
          have hf0 := tf_eq_fullV hK1r hL1 (σs := σs) hov hPieces0' hv hnb hva
          dsimp [Δ0]
          rw [hf1, hf0,
              ← fullV_extV_eq L (fun s => (tf (promAt T0 st₁) σs ov (v ++ s) : ℂ)),
              ← fullV_extV_eq L (fun s => (tf (promAt T0 st₀) σs ov (v ++ s) : ℂ))]
          have hlip := hPsi_lip _ hx1_ball _ hx0_ball
          have hsum_eq :
              ∑ s : ShellIx n L,
                ‖(tf (promAt T0 st₁) σs ov (v ++ s.1) : ℂ) -
                  (tf (promAt T0 st₀) σs ov (v ++ s.1) : ℂ)‖ = Δ0 ustar := by
            exact Finset.sum_eq_single sstarIx
              (fun s _ hne => by
                have hne1 : s.1 ≠ sstar := fun h => hne (Subtype.ext h)
                obtain ⟨h1, h2⟩ := update_eq_on_other_branch hvq hqlen s.2 hne1 List.prefix_rfl st
                have hsub := sub_promAt_congr (v ++ s.1) T0 st₁ st₀ h1 h2
                rw [tf_congr_of_sub_eq hsub, sub_self, norm_zero])
              (fun h => absurd (Finset.mem_univ _) h)
          rw [hsum_eq] at hlip
          have hdp_le : dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)) :=
            dpow_le_dpow hd (by nlinarith)
          exact le_trans hlip (mul_le_mul_of_nonneg_right hdp_le (norm_nonneg _))
        -- Step 3b: bound `Δw v` by `(2 + τ) * Δ0 v + dpow n ((1 - σ / 4) * L) * Δw ustar`
        have hΔw_step :
            Δw v ≤ (2 + τ) * Δ0 v + dpow n ((1 - σ / 4) * (L : ℝ)) * Δw ustar := by
          have hz1 := z4f_eq_recur hL1 hregv hva (st := st₁) (σs := σs) (w := w)
          have hz0 := z4f_eq_recur hL1 hregv hva (st := st₀) (σs := σs) (w := w)
          have hsub_eq :
              z4f L b T0 stopped st₁ ov σs w v - z4f L b T0 stopped st₀ ov σs w v =
                (1 - w) * ((tf (promAt T0 st₁) σs ov v : ℂ) - (tf (promAt T0 st₀) σs ov v : ℂ)) +
                w * (fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s)) -
                  fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s))) := by
            rw [hz1, hz0]; ring
          have h1w : ‖(1 : ℂ) - w‖ ≤ 2 + τ := by
            calc ‖(1 : ℂ) - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
              _ = 1 + ‖w‖ := by simp
              _ ≤ 2 + τ := by linarith
          have hfull_lip :
              ‖fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s)) -
                fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s))‖ ≤
                dpow n ((1 - σ / 8) * (L : ℝ)) * Δw ustar := by
            rw [← fullV_extV_eq L (fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s)),
                ← fullV_extV_eq L (fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s))]
            have hlip := hPsi_lip _ hy1_ball _ hy0_ball
            have hsum_eq :
                ∑ s : ShellIx n L,
                  ‖z4f L b T0 stopped st₁ ov σs w (v ++ s.1) -
                    z4f L b T0 stopped st₀ ov σs w (v ++ s.1)‖ = Δw ustar := by
              exact Finset.sum_eq_single sstarIx
                (fun s _ hne => by
                  have hne1 : s.1 ≠ sstar := fun h => hne (Subtype.ext h)
                  have heq : z4f L b T0 stopped st₁ ov σs w (v ++ s.1) =
                      z4f L b T0 stopped st₀ ov σs w (v ++ s.1) :=
                    z4fAux_update_eq_of_other_branch (b := b) T0 stopped st σs ov w hvq hqlen
                      s.2 hne1 (T0.mx + 1) (v ++ s.1) List.prefix_rfl
                  rw [heq, sub_self, norm_zero])
                (fun h => absurd (Finset.mem_univ _) h)
            rwa [hsum_eq] at hlip
          dsimp [Δw, Δ0]
          rw [hsub_eq]
          have htri := norm_add_le
            ((1 - w) * ((tf (promAt T0 st₁) σs ov v : ℂ) - (tf (promAt T0 st₀) σs ov v : ℂ)))
            (w * (fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s)) -
              fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s))))
          rw [norm_mul, norm_mul] at htri
          have hterm1 : ‖(1 : ℂ) - w‖ *
              ‖(tf (promAt T0 st₁) σs ov v : ℂ) - (tf (promAt T0 st₀) σs ov v : ℂ)‖ ≤
              (2 + τ) * Δ0 v :=
            mul_le_mul_of_nonneg_right h1w (norm_nonneg _)
          have hterm2 : ‖w‖ *
              ‖fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₁ ov σs w (v ++ s)) -
                fullV (𝕜 := ℂ) L (fun s => z4f L b T0 stopped st₀ ov σs w (v ++ s))‖ ≤
              dpow n ((1 - σ / 4) * (L : ℝ)) * Δw ustar := by
            calc ‖w‖ * _
                ≤ (1 + τ) * (dpow n ((1 - σ / 8) * (L : ℝ)) * Δw ustar) :=
                  mul_le_mul hw hfull_lip (norm_nonneg _) (by linarith)
              _ = ((1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))) * Δw ustar := by ring
              _ ≤ dpow n ((1 - σ / 4) * (L : ℝ)) * Δw ustar :=
                  mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)
          linarith
        -- Bounds at `ustar` (Subcase 3a: regular root via IH; Subcase 3b: last piece via `Blast`)
        have hustar_bd :
            Δ0 ustar ≤ M * dpow n ((1 - σ / 4) * (m' : ℝ)) ∧
            Δw ustar ≤ (1 + (2 + τ) * (m' : ℝ)) * M * dpow n ((1 - σ / 4) * (m' : ℝ)) := by
          by_cases hustar_reg : ustar ∈ regRootsT0 L b T0
          · exact ih m' hm'_lt ustar rfl hustar_reg
              (isReached_append_shell hL1 hv hreach hstop hsstar_len hustar_reg)
              (hnb_shell sstar hsstar_len) hustar_pref
          · have hnreg_u : isRegOf L b T0 stopped ustar = false :=
              isRegOf_eq_false_of_not_reg hustar_reg
            obtain ⟨-, -, hchild, -⟩ :=
              layoutAux_spec hL1 T0.mx T0 le_rfl v .regular (regRootsT0_iff.mp hv)
            obtain ⟨pk', hpk'⟩ := hchild rfl sstar hsstar_len
            obtain ⟨hpk_or, ⟨su, hsu, -, hsu_last⟩, -, -⟩ :=
              layoutAux_spec hL1 T0.mx T0 le_rfl ustar pk' hpk'
            have hpk_last : pk' = .last := by
              rcases hpk_or with rfl | rfl
              · exact False.elim (hustar_reg (regRootsT0_iff.mpr hpk'))
              · rfl
            have hsu_mx : su.mx ≤ Blast L b := by
              have hbal_u : Balanced 4 su := hbal.sub ustar hsu
              have hmn_lt : su.mn < L + b + 2 := hsu_last hpk_last
              have := hbal_u.mx_le
              unfold Blast
              omega
            have hno_strict_u : ∀ u, u <+: ustar → u ≠ ustar → stopped u = false := by
              intro u hu hne
              by_cases hlen : u.length ≤ v.length
              · have huv : u <+: v := by
                  rcases hu with ⟨t, ht⟩
                  have htake : u = v.take u.length := by
                    calc u = (u ++ t).take u.length := by simp
                      _ = (v ++ sstar).take u.length := by rw [ht]
                      _ = v.take u.length := List.take_append_of_le_length hlen
                  rw [htake]; exact List.take_prefix _ _
                exact stoppedFn_eq_false_of_lt_shell hL1 hv hreach hstop (Or.inl huv)
              · have htake_v : v <+: u := by
                  rcases hu with ⟨t, ht⟩
                  dsimp only [ustar] at ht
                  have h1 : v = u.take v.length := by
                    calc v = (v ++ sstar).take v.length := by simp
                      _ = (u ++ t).take v.length := by rw [← ht]
                      _ = u.take v.length := List.take_append_of_le_length (by omega)
                  rw [h1]; exact List.take_prefix _ _
                rcases htake_v with ⟨p, rfl⟩
                have hplen : p.length < L := by
                  have hle := hu.length_le
                  rw [List.length_append, List.length_append, hsstar_len] at hle
                  have hne_len : (v ++ p).length ≠ ustar.length := by
                    intro heq
                    apply hne
                    rcases hu with ⟨t, ht⟩
                    have htlen : t.length = 0 := by
                      have h := congrArg List.length ht
                      simp only [List.length_append] at h heq
                      omega
                    simpa [List.eq_nil_of_length_eq_zero htlen] using ht
                  rw [List.length_append, List.length_append, hsstar_len] at hne_len
                  omega
                exact stoppedFn_eq_false_of_lt_shell hL1 hv hreach hstop (Or.inr ⟨p, hplen, rfl⟩)
            have hsub_su' : (shortAt b T0 stopped).sub ustar =
                some (shortAt b su (fun δ => stopped (ustar ++ δ))) :=
              sub_shortAt_of_no_strict_stop b ustar T0 stopped hsu hno_strict_u
            have hdrop_u : (shortAt b su (fun δ => stopped (ustar ++ δ))).sub
                (q.drop ustar.length) = some .leaf := by
              have hqeq : ustar ++ q.drop ustar.length = q := by
                rcases hustar_pref with ⟨t, ht⟩
                rw [← ht]
                simp
              rw [← sub_append _ _ hsub_su', hqeq]
              exact hq_sub
            have hm'_le : m' ≤ Blast L b := by
              have h1 := length_add_mx_sub_le (q.drop ustar.length) hdrop_u
              have h2 := mx_shortAt_le b su (fun δ => stopped (ustar ++ δ))
              simp only [List.length_drop, mx_leaf, add_zero] at h1
              omega
            have h1le : 1 ≤ M * dpow n ((1 - σ / 4) * (m' : ℝ)) :=
              one_le_mul_dpow_of_le hd (by linarith) hm'_le
            have hfac : (1 : ℝ) ≤ 1 + (2 + τ) * (m' : ℝ) := by
              have : (0 : ℝ) ≤ (2 + τ) * (m' : ℝ) := by positivity
              linarith
            refine ⟨le_trans (hΔ0_le_one ustar) h1le,
              le_trans (hΔw_le_one_of_not_reg ustar hnreg_u) ?_⟩
            calc (1 : ℝ) ≤ 1 * (M * dpow n ((1 - σ / 4) * (m' : ℝ))) := by linarith
              _ ≤ (1 + (2 + τ) * (m' : ℝ)) * (M * dpow n ((1 - σ / 4) * (m' : ℝ))) :=
                  mul_le_mul_of_nonneg_right hfac (mul_nonneg hM_nn (dpow_pos hd _).le)
              _ = (1 + (2 + τ) * (m' : ℝ)) * M * dpow n ((1 - σ / 4) * (m' : ℝ)) := by ring
        -- Combine `ustar_bd` with `hΔ0_step` and `hΔw_step`
        have hdp_mul :
            dpow n ((1 - σ / 4) * (L : ℝ)) * dpow n ((1 - σ / 4) * (m' : ℝ)) =
              dpow n ((1 - σ / 4) * (m : ℝ)) := by
          rw [← dpow_add hd]
          congr 1
          have hmR : (m : ℝ) = (L : ℝ) + (m' : ℝ) := by exact_mod_cast hm_eq
          rw [hmR]; ring
        have hΔ0_v : Δ0 v ≤ M * dpow n ((1 - σ / 4) * (m : ℝ)) := by
          calc Δ0 v ≤ dpow n ((1 - σ / 4) * (L : ℝ)) * Δ0 ustar := hΔ0_step
            _ ≤ dpow n ((1 - σ / 4) * (L : ℝ)) * (M * dpow n ((1 - σ / 4) * (m' : ℝ))) :=
                mul_le_mul_of_nonneg_left hustar_bd.1 (dpow_pos hd _).le
            _ = M * (dpow n ((1 - σ / 4) * (L : ℝ)) * dpow n ((1 - σ / 4) * (m' : ℝ))) := by ring
            _ = M * dpow n ((1 - σ / 4) * (m : ℝ)) := by rw [hdp_mul]
        have hΔw_v : Δw v ≤ (1 + (2 + τ) * (m : ℝ)) * M * dpow n ((1 - σ / 4) * (m : ℝ)) := by
          have hm'_step : (m' : ℝ) + 1 ≤ (m : ℝ) := by
            have : m' + 1 ≤ m := by omega
            exact_mod_cast this
          have h2τ_nn : 0 ≤ 2 + τ := by linarith
          calc Δw v ≤ (2 + τ) * Δ0 v + dpow n ((1 - σ / 4) * (L : ℝ)) * Δw ustar := hΔw_step
            _ ≤ (2 + τ) * (M * dpow n ((1 - σ / 4) * (m : ℝ))) +
                  dpow n ((1 - σ / 4) * (L : ℝ)) *
                    ((1 + (2 + τ) * (m' : ℝ)) * M * dpow n ((1 - σ / 4) * (m' : ℝ))) := by
                have h1 := mul_le_mul_of_nonneg_left hΔ0_v h2τ_nn
                have h2 := mul_le_mul_of_nonneg_left hustar_bd.2
                  (dpow_pos hd ((1 - σ / 4) * (L : ℝ))).le
                linarith
            _ = (2 + τ) * (M * dpow n ((1 - σ / 4) * (m : ℝ))) +
                  (1 + (2 + τ) * (m' : ℝ)) * M *
                    (dpow n ((1 - σ / 4) * (L : ℝ)) * dpow n ((1 - σ / 4) * (m' : ℝ))) := by ring
            _ = (1 + (2 + τ) * ((m' : ℝ) + 1)) * M * dpow n ((1 - σ / 4) * (m : ℝ)) := by
                rw [hdp_mul]; ring
            _ = (1 + (2 + τ) * ((m' : ℝ) + 1)) * (M * dpow n ((1 - σ / 4) * (m : ℝ))) := by ring
            _ ≤ (1 + (2 + τ) * (m : ℝ)) * (M * dpow n ((1 - σ / 4) * (m : ℝ))) := by
                have hcoeff : 1 + (2 + τ) * ((m' : ℝ) + 1) ≤ 1 + (2 + τ) * (m : ℝ) := by nlinarith
                exact mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hM_nn (dpow_pos hd _).le)
            _ = (1 + (2 + τ) * (m : ℝ)) * M * dpow n ((1 - σ / 4) * (m : ℝ)) := by ring
        exact ⟨hΔ0_v, hΔw_v⟩

/-- Proof of node `z7_first` (`proof/shortening.md:75–81`). -/
theorem z7_first_proof (n : ℕ) : Z5DiskStmt n → PsiDerivNeutStmt n → Z7FirstStmt n := by
  intro hZ5 hPsi hd hK1h hK1r hLayout lam σ hσ0 hσ1 hσlam hlam1
  obtain ⟨L₀_Z5, hL₀_Z5, hZ5_L⟩ := hZ5 hd hK1h hK1r hLayout lam σ hσ0 hσ1 hσlam hlam1
  obtain ⟨L₀_Psi, hL₀_Psi, hPsi_L⟩ := hPsi hd hK1h σ hσ0
  obtain ⟨Cw, hCw0, hCw⟩ := SCAng.sand_width hd
  refine ⟨max L₀_Z5 L₀_Psi, le_trans hL₀_Z5 (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans hL₀_Z5 (le_trans (le_max_left _ _) hL)
  obtain ⟨r, hr, b₀_Z5, hb₀_Z5, hZ5_b⟩ := hZ5_L L (le_trans (le_max_left _ _) hL)
  obtain ⟨r₁, hr₁, _, _, hPsi_lip⟩ := hPsi_L L (le_trans (le_max_right _ _) hL) r hr
  set b₀ : ℕ := max b₀_Z5 (Nat.ceil ((3 * Cw / r₁) ^ 2) + 1)
  refine ⟨b₀, le_trans hb₀_Z5 (le_max_left _ _), fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans hb₀_Z5 (le_trans (le_max_left _ _) hb)
  have hsand_lt : 3 * |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0| < r₁ := by
    have hb_ge : Nat.ceil ((3 * Cw / r₁) ^ 2) + 1 ≤ b := le_trans (le_max_right _ _) hb
    have hb_gt : (3 * Cw / r₁) ^ 2 < (b : ℝ) := by
      have hceil : (3 * Cw / r₁) ^ 2 ≤ (Nat.ceil ((3 * Cw / r₁) ^ 2) : ℝ) := Nat.le_ceil _
      have hbR : (Nat.ceil ((3 * Cw / r₁) ^ 2) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hb_ge
      linarith
    have hsqrt_gt : 3 * Cw / r₁ < Real.sqrt (b : ℝ) := by
      have hnn : 0 ≤ 3 * Cw / r₁ := by positivity
      calc 3 * Cw / r₁ = Real.sqrt ((3 * Cw / r₁) ^ 2) := (Real.sqrt_sq hnn).symm
        _ < Real.sqrt (b : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hb_gt
    have hsqrt_pos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
    have hCw_lt : 3 * (Cw / Real.sqrt (b : ℝ)) < r₁ := by
      rw [← mul_div_assoc, div_lt_iff₀ hsqrt_pos]
      rw [div_lt_iff₀ hr₁] at hsqrt_gt
      linarith
    have hwb := hCw b (by omega)
    linarith
  obtain ⟨τ_Z5, hτ_Z5, hZ5_main⟩ := hZ5_b b (le_trans (le_max_left _ _) hb)
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hpow_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) :=
    Real.one_lt_rpow hd_gt1 (by positivity)
  set τ : ℝ := min τ_Z5 ((((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1) / 2)
  have hτ_pos : 0 < τ := lt_min hτ_Z5 (by linarith)
  have hτ_le_Z5 : τ ≤ τ_Z5 := min_le_left _ _
  have h1τ_le : 1 + τ ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) := by
    have : τ ≤ (((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1) / 2 := min_le_right _ _
    linarith
  have hcontract : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) ≤ dpow n ((1 - σ / 4) * (L : ℝ)) := by
    calc (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ))
        ≤ ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) * dpow n ((1 - σ / 8) * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h1τ_le (dpow_pos hd _).le
      _ = dpow n ((1 - σ / 4) * (L : ℝ)) := by
          unfold dpow
          rw [← Real.rpow_add hd_pos]
          congr 1
          ring
  set M : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((1 - σ / 4) * (Blast L b : ℝ))
  have hM_nn : 0 ≤ M := by positivity
  have hlog_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd_gt1
  set C : ℝ := (2 + (2 + τ) / ((3 * σ / 4) * Real.log ((n + 1 : ℕ) : ℝ))) * M
  have hC_nn : 0 ≤ C := by
    dsimp [C]
    have : 0 ≤ (2 + τ) / ((3 * σ / 4) * Real.log ((n + 1 : ℕ) : ℝ)) := by positivity
    nlinarith
  refine ⟨τ, C, hτ_pos, hC_nn, ?_⟩
  intro T0 hbal Ostar mult isWit θ hθ hmult
  dsimp only
  intro st σs ov hov q hq w hw v hv hreach hnb hvq
  have hZ5_1 := ((hZ5_main T0 hbal Ostar mult isWit θ hθ hmult
    (Function.update st q true) σs ov hov).2 w (by linarith)).1
  have hZ5_0 := ((hZ5_main T0 hbal Ostar mult isWit θ hθ hmult
    (Function.update st q false) σs ov hov).2 w (by linarith)).1
  set e : ℕ := q.length - v.length
  obtain ⟨hΔ0_e, hΔw_e⟩ := z7_first_ind hd hK1r hLayout hσ0 hσ1 hσlam hL1 hb2 hr₁ hτ_pos
    hsand_lt hcontract hPsi_lip hbal Ostar mult isWit θ hθ hmult st σs ov hov hq hw
    hZ5_1 hZ5_0 e v rfl hv hreach hnb hvq
  rw [unionLenFrom_singleton]
  have hdp_split :
      dpow n ((1 - σ / 4) * (e : ℝ)) =
        dpow n ((3 * σ / 4) * (e : ℝ)) * dpow n ((1 - σ) * (e : ℝ)) := by
    rw [← dpow_add hd]
    congr 1
    ring
  have hlin := linear_mul_dpow_le hd hσ0 hτ_pos e
  unfold nablaQ
  calc ‖z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          (Function.update st q true) ov σs w v -
        z4f L b T0 (stoppedFn L b T0 (z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit) θ)
          (Function.update st q false) ov σs w v‖ +
      ‖(tf (promAt T0 (Function.update st q true)) σs ov v : ℂ) -
        (tf (promAt T0 (Function.update st q false)) σs ov v : ℂ)‖
      ≤ (1 + (2 + τ) * (e : ℝ)) * M * dpow n ((1 - σ / 4) * (e : ℝ)) +
          M * dpow n ((1 - σ / 4) * (e : ℝ)) := by linarith
    _ = ((2 + (2 + τ) * (e : ℝ)) * dpow n ((3 * σ / 4) * (e : ℝ))) * M *
          dpow n ((1 - σ) * (e : ℝ)) := by rw [hdp_split]; ring
    _ ≤ (2 + (2 + τ) / ((3 * σ / 4) * Real.log ((n + 1 : ℕ) : ℝ))) * M *
          dpow n ((1 - σ) * (e : ℝ)) := by
        have hMd : 0 ≤ M * dpow n ((1 - σ) * (e : ℝ)) := mul_nonneg hM_nn (dpow_pos hd _).le
        nlinarith
    _ = C * dpow n ((1 - σ) * (e : ℝ)) := rfl

end CritFPTAS.SCShort
