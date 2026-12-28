import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjLayout
import CritFPTAS.SCProjN_layout_pieces_ok
import CritFPTAS.SCProjN_layout_k5_short
import CritFPTAS.SCGeomRates

/-!
# SC-PROJECTION node proof: one terminal status change (`SCProjNodes.lean:650`)

Source `proof/projection.md:81, 87–91`. A promotion of the pin `e` cuts the actual tree at
`p = e.dropLast`; the forward values change only on the route to `p`, by the K5 chain contraction;
the coefficient `C_z` changes only in blocks whose shell meets that route (MixedBlock first
differences), and the remaining factors keep their Lemma T decay. Reused: `Bridge.occ_mem`,
`K5.k5_tree_chain`, `layout_k5_short_proof`, `layout_pieces_ok_proof`, `norm_poissonSolve_le`,
`last_piece_le`, `mn_sub_le`, `length_add_mx_sub_le`, `sub_append`, `SCGeom.poly_absorb`. Private layout helpers of
`SCProjN_layout_pieces_ok.lean` are copied with the suffix `_k6t` (private, not importable).
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
variable {n : ℕ}

/-! ## Powers of `d` -/

private lemma d_one_le_k6t : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
  have : (1 : ℕ) ≤ n + 1 := by omega
  exact_mod_cast this

private lemma dpow_pos_k6t (x : ℝ) : 0 < dpow n x := by unfold dpow; positivity

private lemma dpow_mul_k6t (x y : ℝ) : dpow n x * dpow n y = dpow n (x + y) := by
  unfold dpow
  rw [← Real.rpow_add (by positivity)]
  congr 1; ring

private lemma dpow_anti_k6t {x y : ℝ} (h : x ≤ y) : dpow n y ≤ dpow n x := by
  unfold dpow
  exact Real.rpow_le_rpow_of_exponent_le d_one_le_k6t (by linarith)

private lemma one_le_dpow_k6t {x : ℝ} (h : x ≤ 0) : 1 ≤ dpow n x := by
  have : dpow n 0 = 1 := by simp [dpow]
  rw [← this]; exact dpow_anti_k6t h

private lemma dpow_le_one_k6t {x : ℝ} (h : 0 ≤ x) : dpow n x ≤ 1 := by
  have : dpow n 0 = 1 := by simp [dpow]
  rw [← this]; exact dpow_anti_k6t h

/-- Polynomial slack, from the root `SCGeom.poly_absorb` (`SCGeomRates.lean:62`; `projection.md:90`). -/
private lemma poly_absorb_k6t (hd : 2 ≤ n + 1) {α₁ α₂ : ℝ} (h12 : α₁ < α₂) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x : ℝ, 0 ≤ x → (x + 1) * dpow n (α₂ * x) ≤ C₀ * dpow n (α₁ * x) := by
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨K, hK, hp⟩ := SCGeom.poly_absorb hd1 (sub_pos.2 h12) 1
  refine ⟨K, hK.le, fun x hx => ?_⟩
  have h1 := hp x hx
  rw [pow_one] at h1
  have hsplit : ((n + 1 : ℕ) : ℝ) ^ ((α₂ - α₁) * x) * dpow n (α₂ * x) = dpow n (α₁ * x) := by
    unfold dpow
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  calc (x + 1) * dpow n (α₂ * x)
      ≤ (K * ((n + 1 : ℕ) : ℝ) ^ ((α₂ - α₁) * x)) * dpow n (α₂ * x) :=
        mul_le_mul_of_nonneg_right (by linarith) (dpow_pos_k6t _).le
    _ = K * dpow n (α₁ * x) := by rw [mul_assoc, hsplit]

/-! ## Route unions -/

private lemma unionLen_two_k6t (z e : Pos n) : unionLen [z, e] = (routeE z ∪ routeE e).card := by
  simp [unionLen]

private lemma card_routeE_k6t (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  have := congrArg List.length hab
  simp only [List.length_take] at this
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  omega

private lemma length_le_unionLen_k6t (z e : Pos n) : z.length ≤ unionLen [z, e] := by
  rw [unionLen_two_k6t, ← card_routeE_k6t z]
  exact Finset.card_le_card Finset.subset_union_left

private lemma take_succ_of_prefix_k6t {w z : Pos n} (h : w <+: z) {k : ℕ} (hk : k < w.length) :
    z.take (k + 1) = w.take (k + 1) := by
  obtain ⟨u, rfl⟩ := h
  rw [List.take_append_of_le_length (by omega)]

private lemma unionLen_le_k6t {w z e : Pos n} (hz : w <+: z) (he : w <+: e) :
    unionLen [z, e] ≤ z.length + (e.length - w.length) := by
  rw [unionLen_two_k6t]
  have hsub : routeE z ∪ routeE e ⊆
      routeE z ∪ (Finset.Ico w.length e.length).image (fun k => e.take (k + 1)) := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact Finset.mem_union_left _ h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_range] at hk
      by_cases hkw : k < w.length
      · apply Finset.mem_union_left
        refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (lt_of_lt_of_le hkw hz.length_le), ?_⟩
        rw [take_succ_of_prefix_k6t hz hkw, take_succ_of_prefix_k6t he hkw]
      · exact Finset.mem_union_right _
          (Finset.mem_image.2 ⟨k, Finset.mem_Ico.2 ⟨by omega, hk⟩, rfl⟩)
  calc (routeE z ∪ routeE e).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (routeE z).card + ((Finset.Ico w.length e.length).image (fun k => e.take (k + 1))).card :=
        Finset.card_union_le _ _
    _ ≤ z.length + (e.length - w.length) := by
        rw [card_routeE_k6t]
        exact Nat.add_le_add_left ((Finset.card_image_le).trans (by simp)) _

/-! ## Tree positions -/

private lemma cons_mem_nodes_k6t (c : Fin (n + 1) → PTree n) (i : Fin (n + 1)) (δ : Pos n) :
    i :: δ ∈ nodes (node c) ↔ δ ∈ nodes (c i) := by
  simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, reduceCtorEq, false_or, List.cons.injEq]
  constructor
  · rintro ⟨j, δ', hδ', rfl, rfl⟩; exact hδ'
  · intro h; exact ⟨i, δ, h, rfl, rfl⟩

private lemma nil_mem_nodes_k6t (c : Fin (n + 1) → PTree n) : ([] : Pos n) ∈ nodes (node c) := by
  simp [nodes]

private lemma not_mem_nodes_leaf_k6t (γ : Pos n) : γ ∉ nodes (leaf : PTree n) := by
  simp [nodes]

private lemma mem_nodes_iff_sub_k6t :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ nodes T ↔ ∃ c, T.sub γ = some (node c)
  | leaf, [] => by simp [nodes]
  | leaf, _ :: _ => by simp [nodes, PTree.sub]
  | node c, [] => by simp [nodes]
  | node c, i :: δ => by
      rw [cons_mem_nodes_k6t, sub_cons]; exact mem_nodes_iff_sub_k6t (c i) δ

private lemma length_lt_mx_k6t : ∀ (s : PTree n) (δ : Pos n), δ ∈ nodes s → δ.length < s.mx
  | leaf, δ, h => absurd h (not_mem_nodes_leaf_k6t δ)
  | node c, [], _ => by
      have := mx_node_ge c 0
      simp only [List.length_nil]; omega
  | node c, i :: δ, h => by
      rw [cons_mem_nodes_k6t] at h
      have := length_lt_mx_k6t (c i) δ h
      have h2 := mx_node_ge c i
      simp only [List.length_cons]; omega

private lemma mem_nodes_sub_k6t {T s : PTree n} {r δ : Pos n} (hr : T.sub r = some s)
    (h : r ++ δ ∈ nodes T) : δ ∈ nodes s := by
  rw [mem_nodes_iff_sub_k6t] at h ⊢
  rwa [sub_append r δ hr] at h

private lemma sub_prefix_k6t :
    ∀ (T : PTree n) (r δ : Pos n) {x : PTree n}, T.sub (r ++ δ) = some x → ∃ s, T.sub r = some s
  | T, [], _, _, _ => ⟨T, sub_nil T⟩
  | leaf, _ :: _, _, _, h => by simp [PTree.sub] at h
  | node c, i :: r, δ, _, h => by
      rw [List.cons_append, sub_cons] at h
      rw [sub_cons]; exact sub_prefix_k6t (c i) r δ h

private lemma sub_of_mem_nodes_prefix_k6t {T : PTree n} {r γ : Pos n} (hr : r <+: γ)
    (hγ : γ ∈ nodes T) : ∃ s, T.sub r = some s := by
  obtain ⟨δ, rfl⟩ := hr
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub_k6t T _).1 hγ
  exact sub_prefix_k6t T r δ hc

/-! ## Cuts -/

private lemma cutAt_nil_k6t (T : PTree n) : cutAt T [] = leaf := by cases T <;> rfl

private lemma sub_cutAt_incomp_k6t :
    ∀ (T : PTree n) (p γ : Pos n), ¬ p <+: γ → ¬ γ <+: p → (cutAt T p).sub γ = T.sub γ
  | _, [], _, h1, _ => absurd List.nil_prefix h1
  | _, _ :: _, [], _, h2 => absurd List.nil_prefix h2
  | leaf, _ :: _, _ :: _, _, _ => by simp [cutAt]
  | node c, i :: p, j :: γ, h1, h2 => by
      simp only [cutAt, sub_cons]
      by_cases hji : j = i
      · subst hji
        rw [if_pos rfl]
        exact sub_cutAt_incomp_k6t (c j) p γ (fun h => h1 (List.cons_prefix_cons.2 ⟨rfl, h⟩))
          (fun h => h2 (List.cons_prefix_cons.2 ⟨rfl, h⟩))
      · rw [if_neg hji]

private lemma not_mem_nodes_cutAt_k6t :
    ∀ (T : PTree n) (p γ : Pos n), p <+: γ → γ ∉ nodes (cutAt T p)
  | T, [], γ, _ => by rw [cutAt_nil_k6t]; exact not_mem_nodes_leaf_k6t γ
  | leaf, _ :: _, γ, _ => by simp only [cutAt]; exact not_mem_nodes_leaf_k6t γ
  | node _, _ :: _, [], h => absurd h.length_le (by simp)
  | node c, i :: p, j :: γ, h => by
      obtain ⟨rfl, h'⟩ := List.cons_prefix_cons.1 h
      simp only [cutAt]
      rw [cons_mem_nodes_k6t, if_pos rfl]
      exact not_mem_nodes_cutAt_k6t (c i) p γ h'

private lemma mem_nodes_cutAt_k6t :
    ∀ (T : PTree n) (p γ : Pos n), ¬ p <+: γ → (γ ∈ nodes (cutAt T p) ↔ γ ∈ nodes T)
  | _, [], _, h => absurd List.nil_prefix h
  | leaf, _ :: _, _, _ => by simp only [cutAt]
  | node c, i :: p, [], _ => by
      simp only [cutAt]; exact ⟨fun _ => nil_mem_nodes_k6t c, fun _ => nil_mem_nodes_k6t _⟩
  | node c, i :: p, j :: γ, h => by
      simp only [cutAt]
      rw [cons_mem_nodes_k6t, cons_mem_nodes_k6t]
      by_cases hji : j = i
      · subst hji; rw [if_pos rfl]
        exact mem_nodes_cutAt_k6t (c j) p γ (fun h' => h (List.cons_prefix_cons.2 ⟨rfl, h'⟩))
      · rw [if_neg hji]

private lemma cutAt_of_not_mem_k6t : ∀ (T : PTree n) (p : Pos n), p ∉ nodes T → cutAt T p = T
  | leaf, [], _ => rfl
  | node c, [], h => absurd (nil_mem_nodes_k6t c) h
  | leaf, _ :: _, _ => rfl
  | node c, i :: p, h => by
      rw [cons_mem_nodes_k6t] at h
      simp only [cutAt]
      congr 1; funext j
      split_ifs with hj
      · subst hj; exact cutAt_of_not_mem_k6t (c j) p h
      · rfl

private lemma sub_cutAt_self_k6t :
    ∀ (T : PTree n) (p : Pos n), p ∈ nodes T → (cutAt T p).sub p = some leaf
  | T, [], _ => by rw [cutAt_nil_k6t]; rfl
  | leaf, _ :: _, h => absurd h (not_mem_nodes_leaf_k6t _)
  | node c, i :: p, h => by
      rw [cons_mem_nodes_k6t] at h
      simp only [cutAt, sub_cons]
      exact sub_cutAt_self_k6t (c i) p h

/-- Promoting the pin `e` cuts the actual tree at `e.dropLast` (`projection.md:104`). -/
private lemma promAt_update_k6t : ∀ (S : PTree n) (st : Pos n → Bool) (e : Pos n), e ∈ leaves S →
    promAt S (Function.update st e true) = cutAt (promAt S st) e.dropLast
  | leaf, st, e, he => by
      have : e = [] := by simpa [leaves] using he
      subst this; simp [promAt, cutAt]
  | node c, st, e, he => by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
      obtain ⟨i, e', he', rfl⟩ := he
      by_cases he0 : e' = []
      · subst he0
        have hci : c i = leaf := by
          cases hc : c i with
          | leaf => rfl
          | node c' => rw [hc] at he'; simp [leaves] at he'
        have hcond : ∃ k, isLeaf (c k) = true ∧ Function.update st [i] true [k] = true :=
          ⟨i, by simp [hci, isLeaf]⟩
        simp only [promAt, if_pos hcond]
        simp [cutAt]
      · rw [List.dropLast_cons_of_ne_nil he0]
        have hsame : ∀ k, Function.update st (i :: e') true [k] = st [k] := fun k => by
          rw [Function.update_of_ne]
          intro h
          exact he0 (List.cons.inj h).2.symm
        simp only [promAt, hsame]
        by_cases hc : ∃ k, isLeaf (c k) = true ∧ st [k] = true
        · rw [if_pos hc, if_pos hc]; simp [cutAt]
        · rw [if_neg hc, if_neg hc]
          simp only [cutAt]
          congr 1; funext k
          by_cases hk : k = i
          · subst hk; rw [if_pos rfl]
            have hfun : (fun δ => Function.update st (k :: e') true (k :: δ)) =
                Function.update (fun δ => st (k :: δ)) e' true := by
              funext δ
              by_cases hδ : δ = e'
              · subst hδ; simp
              · rw [Function.update_of_ne (fun h => hδ (List.cons.inj h).2),
                  Function.update_of_ne hδ]
            rw [hfun]; exact promAt_update_k6t (c k) _ e' he'
          · rw [if_neg hk]
            congr 1; funext δ
            rw [Function.update_of_ne (fun h => hk (List.cons.inj h).1)]

/-! ## Forward values off the cut route -/

private lemma tv_cutAt_k6t (T : PTree n) (σ : Pos n → Bool) {p γ : Pos n} (h1 : ¬ p <+: γ)
    (h2 : ¬ γ <+: p) : tv (cutAt T p) σ γ = tv T σ γ := by
  unfold tv Bridge.occ
  rw [sub_cutAt_incomp_k6t T p γ h1 h2]

private lemma lC_cutAt_k6t (T : PTree n) (σu : Bool) (σ : Pos n → Bool) {p r : Pos n}
    (h1 : ¬ p <+: r) (h2 : ¬ r <+: p) (γ : Pos n) : lC (cutAt T p) σu σ r γ = lC T σu σ r γ := by
  unfold lC; rw [sub_cutAt_incomp_k6t T p r h1 h2]

private lemma sp01_k6t (σ : Pos n → Bool) (γ : Pos n) : 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  unfold sp bv; split_ifs <;> norm_num

private lemma tv01_k6t (hd : 2 ≤ n + 1) (T : PTree n) (σ : Pos n → Bool) (γ : Pos n) :
    0 ≤ tv T σ γ ∧ tv T σ γ ≤ 1 :=
  Bridge.occ_mem hd T (sp01_k6t σ) γ

/-! ## Block coefficients read the shell values only -/

private lemma fullV_congr_k6t {𝕜 : Type*} [RCLike 𝕜] : ∀ (h : ℕ) (x y : Pos n → 𝕜),
    (∀ γ : Pos n, γ.length = h → x γ = y γ) → fullV h x = fullV h y
  | 0, _, _, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_congr_k6t h _ _ (fun γ hγ => hxy (i :: γ) (by simp [hγ]))

private lemma hK_congr_k6t {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) {t u : Pos n → 𝕜}
    (htu : ∀ γ : Pos n, γ.length = h + 1 → t γ = u γ) (τ : Pos n → Bool) (k : Fin (n + 1)) :
    hK h t τ k = hK h u τ k := by
  unfold hK
  rw [fullV_congr_k6t h (fun δ => t (k :: δ)) (fun δ => u (k :: δ))
    (fun δ hδ => htu (k :: δ) (by simp [hδ]))]

private lemma k2F_congr_k6t {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) {t u : Pos n → 𝕜}
    (htu : ∀ γ : Pos n, γ.length = h + 1 → t γ = u γ) (τ : Pos n → Bool) (j : Fin (n + 1))
    (s : Pos n) : k2F h t τ j s = k2F h u τ j s := by
  unfold k2F
  rw [fullV_congr_k6t (h + 1) t u htu, fullV_congr_k6t h (fun δ => t (j :: δ))
    (fun δ => u (j :: δ)) (fun δ hδ => htu (j :: δ) (by simp [hδ]))]
  simp only [hK_congr_k6t h htu]

private lemma blkA_congr_k6t {𝕜 : Type*} [RCLike 𝕜] : ∀ (h : ℕ) {t u : Pos n → 𝕜},
    (∀ γ : Pos n, γ.length = h → t γ = u γ) → ∀ (τ : Pos n → Bool) (s : Pos n),
      blkA h t τ s = blkA h u τ s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, _, [] => rfl
  | h + 1, t, u, htu, τ, j :: s => by
      simp only [blkA]
      rw [k2F_congr_k6t h htu, blkA_congr_k6t h (t := fun δ => t (j :: δ))
        (u := fun δ => u (j :: δ)) (fun δ hδ => htu (j :: δ) (by simp [hδ]))]

private lemma blkW_congr_k6t (h : ℕ) {t u : Pos n → ℝ}
    (htu : ∀ γ : Pos n, γ.length = h → t γ = u γ) (τ : Pos n → Bool) (I : Finset (Pos n)) :
    blkW (𝕜 := ℝ) h t τ I = blkW (𝕜 := ℝ) h u τ I := by
  unfold blkW
  rw [fullV_congr_k6t h t u htu]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [blkA_congr_k6t h htu τ s, htu s ((mem_leaves_full h s).1 hs)]

private lemma blkC_congr_k6t (h : ℕ) {t u : Pos n → ℝ}
    (htu : ∀ γ : Pos n, γ.length = h → t γ = u γ) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℝ) h t σ z = blkC (𝕜 := ℝ) h u σ z := by
  unfold blkC
  have hW : (fun I : hcΩ (tG n) (blkFree h σ) => blkW (𝕜 := ℝ) h t σ I.1) =
      (fun I => blkW (𝕜 := ℝ) h u σ I.1) := funext fun I => blkW_congr_k6t h htu σ I.1
  rw [hW]

/-! ## Uniform bounds of the final coefficients (Poisson constants of finitely many site sets) -/

private lemma psiK_real_k6t (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV01_k6t (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (t : Pos n → ℝ),
    (∀ γ : Pos n, γ.length = h → 0 ≤ t γ ∧ t γ ≤ 1) →
      0 ≤ fullV (𝕜 := ℝ) h t ∧ fullV (𝕜 := ℝ) h t ≤ 1
  | 0, _, ht => ht [] rfl
  | h + 1, t, ht => by
      simp only [fullV, psiK_real_k6t]
      exact Bridge.fwdV_mem01 (lamc_pos hd).le
        (fun i => fullV01_k6t hd h (fun δ => t (i :: δ)) (fun δ hδ => ht (i :: δ) (by simp [hδ])))

/-- The sum of the Poisson constants over all site sets inside `P`. -/
private def KP_k6t (P : Finset (Pos n)) : ℝ :=
  ∑ S ∈ P.powerset,
    poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S

private lemma poissonConst_nonneg_k6t (S : Finset (Pos n)) :
    0 ≤ poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S := by
  unfold poissonConst; exact norm_nonneg _

private lemma KP_nonneg_k6t (P : Finset (Pos n)) : 0 ≤ KP_k6t P :=
  Finset.sum_nonneg fun S _ => poissonConst_nonneg_k6t S

private lemma poissonConst_le_KP_k6t {P S : Finset (Pos n)} (hS : S ⊆ P) :
    poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S ≤
      KP_k6t P := by
  unfold KP_k6t
  exact Finset.single_le_sum (f := fun S : Finset (Pos n) =>
    poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S)
    (fun S _ => poissonConst_nonneg_k6t S) (Finset.mem_powerset.2 hS)

private lemma abs_gExt_le_k6t {S : Finset (Pos n)} (g : hcΩ (tG n) S → ℝ) (J : Finset (Pos n)) :
    |gExt (tG n) g J| ≤ ‖g‖ := by
  unfold gExt
  split_ifs with h
  · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm g _
  · simp

private lemma abs_poisC_le_k6t {P S : Finset (Pos n)} (hS : S ⊆ P) (W : hcΩ (tG n) S → ℝ)
    (I : Finset (Pos n)) (z : Pos n) {B : ℝ} (hB : 0 ≤ B) (hW : ∀ J, |W J| ≤ B) :
    |poisC W I z| ≤ 2 * (KP_k6t P * B) := by
  have hWn : ‖W‖ ≤ B :=
    (pi_norm_le_iff_of_nonneg hB).2 (fun J => by rw [Real.norm_eq_abs]; exact hW J)
  set g := poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W with hg
  have hg1 : ‖g‖ ≤ KP_k6t P * B :=
    (norm_poissonSolve_le (𝕜 := ℝ) _ _ S W).trans
      (mul_le_mul (poissonConst_le_KP_k6t hS) hWn (norm_nonneg _) (KP_nonneg_k6t P))
  unfold poisC
  rw [← hg]
  have h1 := abs_gExt_le_k6t g (insert z (I.erase z))
  have h2 := abs_gExt_le_k6t g (I.erase z)
  calc |gExt (tG n) g (insert z (I.erase z)) - gExt (tG n) g (I.erase z)|
      ≤ |gExt (tG n) g (insert z (I.erase z))| + |gExt (tG n) g (I.erase z)| := abs_sub _ _
    _ ≤ 2 * (KP_k6t P * B) := by linarith

private lemma abs_y_le_k6t {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (b₁ b₂ : Bool) :
    |x * (1 - bK (𝕜 := ℝ) b₁) - bK (𝕜 := ℝ) b₂| ≤ 1 := by
  unfold bK; rw [abs_le]
  split_ifs <;> constructor <;> nlinarith

/-- The block coefficient bound `M_C` (`projection.md:29`: bounded coefficients). -/
private def MC_k6t (n L : ℕ) : ℝ :=
  2 * (KP_k6t (nodes (full L : PTree n)) * (2 + ((leaves (full L : PTree n)).card : ℝ)))

/-- The last-piece coefficient bound `M_L` for pieces of depth `≤ H`. -/
private def ML_k6t (n H : ℕ) : ℝ := 2 * (KP_k6t (nodes (full H : PTree n)) * 1)

private lemma abs_blkC_le_k6t (hd : 2 ≤ n + 1) (h : ℕ) (t : Pos n → ℝ)
    (ht : ∀ s ∈ leaves (full h : PTree n), 0 ≤ t s ∧ t s ≤ 1)
    (hA : ∀ (τ : Pos n → Bool) (s : Pos n), |blkA (𝕜 := ℝ) h t τ s| ≤ 1)
    (σ : Pos n → Bool) (z : Pos n) : |blkC (𝕜 := ℝ) h t σ z| ≤ MC_k6t n h := by
  unfold blkC MC_k6t
  refine abs_poisC_le_k6t (Finset.filter_subset _ _) _ _ z (by positivity) (fun J => ?_)
  unfold blkW
  have hV := fullV01_k6t hd h t (fun γ hγ => ht γ ((mem_leaves_full h γ).2 hγ))
  have h1 : |fullV (𝕜 := ℝ) h t - bK (𝕜 := ℝ) (blkSpin h σ J.1 [])| ≤ 1 := by
    unfold bK; rw [abs_le]; split_ifs <;> constructor <;> linarith [hV.1, hV.2]
  have h2 : |∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s *
      (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin h σ J.1) s)) - bK (𝕜 := ℝ) (σ s))| ≤
      ((leaves (full h : PTree n)).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ leaves (full h : PTree n), |blkA (𝕜 := ℝ) h t σ s *
          (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin h σ J.1) s)) - bK (𝕜 := ℝ) (σ s))|
        ≤ ∑ s ∈ leaves (full h : PTree n), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro s hs
          rw [abs_mul]
          have := abs_y_le_k6t (ht s hs).1 (ht s hs).2
            (parS false (blkSpin h σ J.1) s) (σ s)
          nlinarith [hA σ s, abs_nonneg (blkA (𝕜 := ℝ) h t σ s),
            abs_nonneg (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin h σ J.1) s)) -
              bK (𝕜 := ℝ) (σ s))]
      _ = ((leaves (full h : PTree n)).card : ℝ) := by simp
  calc |(fullV (𝕜 := ℝ) h t - bK (𝕜 := ℝ) (blkSpin h σ J.1 [])) - ∑ s ∈ leaves (full h : PTree n),
        blkA (𝕜 := ℝ) h t σ s * (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin h σ J.1) s)) -
          bK (𝕜 := ℝ) (σ s))| ≤ 1 + ((leaves (full h : PTree n)).card : ℝ) :=
        (abs_sub _ _).trans (add_le_add h1 h2)
    _ ≤ 2 + ((leaves (full h : PTree n)).card : ℝ) := by linarith

private lemma abs_lastC_le_k6t (hd : 2 ≤ n + 1) {H : ℕ} (s : PTree n) (hs : s.mx ≤ H)
    (σ : Pos n → Bool) (z : Pos n) : |lastC s σ z| ≤ ML_k6t n H := by
  unfold lastC ML_k6t
  refine abs_poisC_le_k6t (P := nodes (full H : PTree n)) ?_ _ _ z zero_le_one (fun J => ?_)
  · intro γ hγ
    rw [mem_nodes_full]
    exact lt_of_lt_of_le (length_lt_mx_k6t s γ (Finset.mem_filter.1 hγ).1) hs
  · unfold lastW
    have hv := Bridge.val_mem hd s (sp σ) (sp01_k6t σ)
    unfold bv; rw [abs_le]; split_ifs <;> constructor <;> linarith [hv.1, hv.2]

/-! ## Layout (helpers copied from `SCProjN_layout_pieces_ok.lean:12–206`, plus completeness) -/

private lemma mem_pathsLen_k6t :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen_k6t k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen_k6t k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length_k6t (L b : ℕ) :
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
          | none => rw [hsq] at hmem; simp at hmem
          | some s =>
              rw [hsq] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', k'⟩, hq', rfl, rfl⟩
              rw [List.length_append, (mem_pathsLen_k6t L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length_k6t L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma layoutAux_regular_k6t {L b : ℕ} :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (p : Pos n),
      (p, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t →
      ∃ s, t.sub p = some s ∧ L + b + 2 ≤ s.mn
  | 0, t, hmx, p, hp => by
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq, hbk] at hp
      exact PieceKind.noConfusion hp.2
  | f + 1, t, hmx, p, hp => by
      unfold SC.Phi.Layout2.layoutAux at hp
      split_ifs at hp with hc
      · rcases List.mem_cons.mp hp with h | h
        · simp only [Prod.mk.injEq] at h
          rcases h with ⟨rfl, -⟩
          exact ⟨t, sub_nil t, hc.2⟩
        · rw [List.mem_flatMap] at h
          rcases h with ⟨r, hr, hmem⟩
          have hrlen : r.length = L := (mem_pathsLen_k6t L r).mp hr
          cases hsr : t.sub r with
          | none => rw [hsr] at hmem; simp at hmem
          | some sr =>
              rw [hsr] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q, pk'⟩, hq, rfl, rfl⟩
              have hsrmx : sr.mx ≤ f := by
                have := length_add_mx_sub_le r hsr
                omega
              obtain ⟨s, hs, hsmn⟩ := layoutAux_regular_k6t f sr hsrmx q hq
              exact ⟨s, by rw [sub_append r q hsr]; exact hs, hsmn⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        exact PieceKind.noConfusion hp.2

private lemma isRegOf_spec_k6t {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) {r : Pos n} (hreg : isRegOf L b T0 stopped r = true) :
    (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 ∧ stopped r = false ∧
      ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at hreg
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at hreg
  rcases hreg with ⟨⟨q, pk⟩, ⟨hq, hfilt⟩, hmap⟩
  by_cases hst : stopped q = true
  · rw [if_pos hst] at hmap
    simp at hmap
  · rw [if_neg hst] at hmap
    simp only [Prod.mk.injEq] at hmap
    rcases hmap with ⟨rfl, rfl⟩
    refine ⟨hq, Bool.eq_false_iff.mpr hst, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
    intro u hu hne
    cases hs : stopped u
    · rfl
    · exfalso
      have hbad := hfilt (u, PieceKind.regular) (hstop u hs).2
      simp [hs, hu, hne] at hbad

/-- Converse of `isRegOf_spec_k6t`. -/
private lemma isRegOf_of_k6t {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool} {r : Pos n}
    (hlay : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0) (hns : stopped r = false)
    (hpre : ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false) :
    isRegOf L b T0 stopped r = true := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter]
  refine ⟨(r, PieceKind.regular), ⟨hlay, ?_⟩, by simp [hns]⟩
  simp only [Bool.not_eq_true', List.any_eq_false]
  intro x _
  cases hs : stopped x.1
  · simp
  · by_cases hx : x.1 <+: r
    · by_cases hxr : x.1 = r
      · simp [hxr]
      · rw [hpre x.1 hx hxr] at hs; exact absurd hs (by simp)
    · simp [hx]

/-- The root of the layout carries the block kind of the tree. -/
private lemma layoutAux_root_k6t {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), ([], SC.Phi.Layout2.blockKind L b t) ∈ SC.Phi.Layout2.layoutAux L b f t
  | 0, t => by simp [SC.Phi.Layout2.layoutAux]
  | f + 1, t => by
      unfold SC.Phi.Layout2.layoutAux
      split_ifs with hc
      · have : SC.Phi.Layout2.blockKind L b t = .regular := by
          unfold SC.Phi.Layout2.blockKind; rw [if_pos hc.2]
        rw [this]; exact List.mem_cons_self ..
      · have : SC.Phi.Layout2.blockKind L b t = .last := by
          unfold SC.Phi.Layout2.blockKind; rw [if_neg (fun h => hc ⟨hL, h⟩)]
        rw [this]; exact List.mem_singleton_self _

/-- Completeness: every shell site of a regular root is a root of the layout, with its block kind. -/
private lemma layoutAux_child_k6t {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f : ℕ) (t : PTree n), t.mx ≤ f → ∀ (r : Pos n),
      (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutAux L b f t → ∀ (q : Pos n), q.length = L →
      ∀ s', t.sub (r ++ q) = some s' →
        (r ++ q, SC.Phi.Layout2.blockKind L b s') ∈ SC.Phi.Layout2.layoutAux L b f t
  | 0, t, hmx, r, hr, q, hq, s', hs' => by
      exfalso
      have hmn0 : t.mn = 0 := by have := mn_le_mx t; omega
      have hbk : SC.Phi.Layout2.blockKind L b t = .last := by
        unfold SC.Phi.Layout2.blockKind
        rw [if_neg (by omega)]
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq, hbk] at hr
      exact PieceKind.noConfusion hr.2
  | f + 1, t, hmx, r, hr, q, hq, s', hs' => by
      unfold SC.Phi.Layout2.layoutAux at hr ⊢
      split_ifs at hr with hc
      · rw [if_pos hc]
        rcases List.mem_cons.mp hr with h | h
        · simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨q, (mem_pathsLen_k6t L q).2 hq, ?_⟩)
          rw [List.nil_append] at hs' ⊢
          rw [hs', List.mem_map]
          exact ⟨([], SC.Phi.Layout2.blockKind L b s'), layoutAux_root_k6t hL f s', by simp⟩
        · rw [List.mem_flatMap] at h
          obtain ⟨p₀, hp₀, hmem⟩ := h
          have hp₀len : p₀.length = L := (mem_pathsLen_k6t L p₀).mp hp₀
          cases hs₀ : t.sub p₀ with
          | none => rw [hs₀] at hmem; simp at hmem
          | some s₀ =>
            rw [hs₀] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨r', k'⟩, hr', rfl, rfl⟩ := hmem
            have hs₀mx : s₀.mx ≤ f := by have := length_add_mx_sub_le p₀ hs₀; omega
            have hs'' : s₀.sub (r' ++ q) = some s' := by
              rw [List.append_assoc, sub_append p₀ _ hs₀] at hs'; exact hs'
            have ih := layoutAux_child_k6t hL f s₀ hs₀mx r' hr' q hq s' hs''
            refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨p₀, hp₀, ?_⟩)
            rw [hs₀, List.mem_map]
            exact ⟨(r' ++ q, _), ih, by simp [List.append_assoc]⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hr
        exact PieceKind.noConfusion hr.2

private lemma prom_promAt_k6t : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      simp only [promAt]
      split_ifs with h
      · rcases h with ⟨i, hi, -⟩
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hi
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt_k6t (c i) (fun δ => st (i :: δ)))

private lemma promAt_sub_mx_k6t : ∀ (S : PTree n) (st : Pos n → Bool) (r : Pos n) {s : PTree n},
    (promAt S st).sub r = some s → ∃ s₁, S.sub r = some s₁ ∧ s.mx ≤ s₁.mx
  | S, st, [], s, h => by
      rw [sub_nil] at h; cases h
      exact ⟨S, sub_nil S, mx_prom_le (prom_promAt_k6t S st)⟩
  | leaf, _, _ :: _, _, h => by simp [promAt, PTree.sub] at h
  | node c, st, i :: r, s, h => by
      simp only [promAt] at h
      split_ifs at h with hc
      · simp [PTree.sub] at h
      · rw [sub_cons] at h ⊢
        exact promAt_sub_mx_k6t (c i) _ r h

private lemma mx_shortAt_le_k6t (b : ℕ) :
    ∀ (T : PTree n) (st : Pos n → Bool), (shortAt b T st).mx ≤ T.mx
  | leaf, _ => by simp [shortAt]
  | node c, st => by
      simp only [shortAt]
      split_ifs
      · rw [mx_cap]; exact min_le_right _ _
      · exact mx_node_mono (fun i => mx_shortAt_le_k6t b (c i) _)

private lemma sub_shortAt_k6t (b : ℕ) :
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
      have ih := sub_shortAt_k6t b v' (c i) (fun δ => st (i :: δ)) hsub
        (fun u hu hne => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          (fun hEq => hne (List.cons.inj hEq).2))
      simpa only [List.cons_append] using ih

private lemma isRegOf_T0_k6t {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) {r : Pos n} (h : isRegOf L b T0 stopped r = true) :
    (∃ s, T0.sub r = some s ∧ IsRegular L b s) ∧ stopped r = false := by
  obtain ⟨hlay, hns, -⟩ := isRegOf_spec_k6t hstop h
  exact ⟨layoutAux_regular_k6t T0.mx T0 le_rfl r hlay, hns⟩

/-- Last pieces of the actual tree have depth `≤ B_last` (`projection.md:19`, `last_piece_le`). -/
private lemma last_piece_k6t {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} (hbal : Balanced 4 T0)
    {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) {γ : Pos n}
    (hγ : γ ∈ nodes (actT b T0 stopped st)) {j : ℕ} (hj : j * L ≤ γ.length)
    (hreg : ∀ i < j, isRegOf L b T0 stopped (γ.take (i * L)) = true)
    (hlast : isRegOf L b T0 stopped (γ.take (j * L)) = false) :
    ∃ s, (actT b T0 stopped st).sub (γ.take (j * L)) = some s ∧ s.mx ≤ Blast L b := by
  set r := γ.take (j * L) with hr
  have hrlen : r.length = j * L := by rw [hr, List.length_take]; omega
  have htake : ∀ i ≤ j, r.take (i * L) = γ.take (i * L) := by
    intro i hi; rw [hr, List.take_take, min_eq_left (Nat.mul_le_mul_right L hi)]
  have hpre : ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false := by
    intro u hu hne
    cases hs : stopped u with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨-, hlay⟩ := hstop u hs
      obtain ⟨i, hi⟩ := layoutAux_dvd_length_k6t L b _ T0 u _ hlay
      have hlt : u.length < r.length := by
        rcases lt_or_eq_of_le hu.length_le with h | h
        · exact h
        · exact absurd (hu.eq_of_length h) hne
      have hij : i < j := by
        rw [hrlen, hi] at hlt
        by_contra hc
        have : j * L ≤ i * L := Nat.mul_le_mul_right L (by omega)
        rw [mul_comm L i] at hlt; omega
      have hu' : u = γ.take (i * L) := by
        rw [List.prefix_iff_eq_take.1 hu, hi, mul_comm, htake i hij.le]
      have := (isRegOf_spec_k6t hstop (hreg i hij)).2.1
      rw [← hu', hs] at this; exact absurd this (by simp)
  have hsub0 : ∃ s0, T0.sub r = some s0 ∧
      (IsRegular L b s0 → (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · have hr0 : r = [] := by rw [hr, hj0, Nat.zero_mul, List.take_zero]
      rw [hr0]
      refine ⟨T0, sub_nil T0, fun hreg0 => ?_⟩
      have := layoutAux_root_k6t (b := b) hL T0.mx T0
      unfold SC.Phi.Layout2.blockKind at this
      rw [if_pos (show L + b + 2 ≤ T0.mn from hreg0)] at this
      exact this
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨hlay', -, -⟩ := isRegOf_spec_k6t hstop (hreg j' (by omega))
      obtain ⟨s', hs', hmn'⟩ := layoutAux_regular_k6t T0.mx T0 le_rfl _ hlay'
      have hrq : r = γ.take (j' * L) ++ r.drop (j' * L) := by
        rw [← htake j' (by omega), List.take_append_drop]
      have hqlen : (r.drop (j' * L)).length = L := by
        rw [List.length_drop, hrlen]; rw [Nat.add_mul, one_mul]; omega
      obtain ⟨s0, hs0, -⟩ := sub_of_le_mn (t := s') (r.drop (j' * L)) (by rw [hqlen]; omega)
      have hT0 : T0.sub r = some s0 := by
        rw [hrq, sub_append _ _ hs']; exact hs0
      refine ⟨s0, hT0, fun hreg0 => ?_⟩
      have := layoutAux_child_k6t hL T0.mx T0 le_rfl _ hlay' (r.drop (j' * L)) hqlen s0
        (by rw [← hrq]; exact hT0)
      unfold SC.Phi.Layout2.blockKind at this
      rw [if_pos (show L + b + 2 ≤ s0.mn from hreg0), ← hrq] at this
      exact this
  obtain ⟨s0, hs0, hkind⟩ := hsub0
  have hS := sub_shortAt_k6t b r T0 stopped hs0 hpre
  have hmxS : (shortAt b s0 (fun δ => stopped (r ++ δ))).mx ≤ Blast L b := by
    by_cases hsr : stopped r = true
    · cases s0 with
      | leaf => simp [shortAt]
      | node c =>
        simp only [shortAt, List.append_nil, hsr, if_true]
        exact (mx_cap_le _ _).trans (by unfold Blast; omega)
    · have hnreg : ¬ IsRegular L b s0 := by
        intro hreg0
        have := isRegOf_of_k6t (hkind hreg0) (Bool.eq_false_iff.2 hsr) hpre
        rw [hlast] at this; exact absurd this (by simp)
      have h1 := last_piece_le (PTree.Balanced.sub r hbal hs0) hnreg
      exact (mx_shortAt_le_k6t b s0 _).trans (by unfold Blast; omega)
  obtain ⟨sT, hsT⟩ := sub_of_mem_nodes_prefix_k6t (List.take_prefix (j * L) γ) hγ
  obtain ⟨s₁, hs₁, hmx₁⟩ := promAt_sub_mx_k6t (shortAt b T0 stopped) st r hsT
  rw [hS] at hs₁
  cases hs₁
  exact ⟨sT, hsT, hmx₁.trans hmxS⟩

/-! ## Chains of regular roots -/

/-- The chain slots of a word `w`. -/
private def chJ_k6t (w : Pos n) : ℕ → Fin (n + 1) := fun k => w.getD k 0

private lemma node_chJ_k6t (w : Pos n) : ∀ k, k ≤ w.length → K5.node (chJ_k6t w) k = w.take k
  | 0, _ => rfl
  | k + 1, hk => by
      rw [K5.node_succ, node_chJ_k6t w k (by omega), List.take_add_one,
        List.getElem?_eq_getElem (show k < w.length by omega)]
      simp [chJ_k6t, List.getD, List.getElem?_eq_getElem (show k < w.length by omega)]

private lemma node_shift_k6t (J : ℕ → Fin (n + 1)) (a k : ℕ) :
    K5.node J a ++ K5.node (fun i => J (a + i)) k = K5.node J (a + k) := by
  rw [Bridge.node_add]
  congr 1
  unfold K5.node
  rw [List.range'_eq_map_range, List.map_map]
  rfl

private lemma side_incomp_k6t (p : Pos n) {k : ℕ} (hk : k < p.length) {i : Fin (n + 1)}
    (hi : i ≠ chJ_k6t p k) : ¬ p <+: p.take k ++ [i] ∧ ¬ p.take k ++ [i] <+: p := by
  have hJ : chJ_k6t p k = p[k] := by simp [chJ_k6t, List.getD, List.getElem?_eq_getElem hk]
  have hlen : (p.take k ++ [i]).length = k + 1 := by
    rw [List.length_append, List.length_take, min_eq_left hk.le, List.length_singleton]
  have h2 : ¬ p.take k ++ [i] <+: p := by
    intro h
    have h' := List.prefix_iff_eq_take.1 h
    rw [hlen, List.take_add_one, List.getElem?_eq_getElem hk] at h'
    simp only [Option.toList_some, List.append_cancel_left_eq, List.cons.injEq, and_true] at h'
    exact hi (hJ ▸ h')
  refine ⟨fun h => h2 ?_, h2⟩
  have := h.eq_of_length (le_antisymm h.length_le (by rw [hlen]; omega))
  rw [← this]

/-- Chain facts along a word `w` through `m` regular roots (`layout_k5_short_proof`). -/
private lemma chain_facts_k6t (hd : 2 ≤ n + 1) {L b m : ℕ} (hL : 1 ≤ L) (hm : 0 < m)
    {T0 : PTree n} {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st σ : Pos n → Bool)
    (w : Pos n) (hw : m * L ≤ w.length)
    (hreg : ∀ i < m, isRegOf L b T0 stopped (w.take (i * L)) = true) :
    (∀ k < m * L, tv (actT b T0 stopped st) σ (w.take k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => tv (actT b T0 stopped st) σ (w.take k ++ [i]))) ∧
      (∀ k < m * L, ∀ i, i ≠ chJ_k6t w k → SCAng.IsCritOccTree (n + 1) b
        (fun δ => tv (actT b T0 stopped st) σ (w.take k ++ [i] ++ δ))) ∧
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (w.take (m * L) ++ δ)) := by
  have hnode : ∀ k ≤ m * L, K5.node (chJ_k6t w) k = w.take k :=
    fun k hk => node_chJ_k6t w k (hk.trans hw)
  obtain ⟨h1, h2, h3⟩ := layout_k5_short_proof hd hL hm T0 stopped hstop st (chJ_k6t w)
    (fun j hj => by
      rw [hnode _ (Nat.mul_le_mul_right L hj.le)]; exact (isRegOf_T0_k6t hstop (hreg j hj)).1)
    (fun j hj => by
      rw [hnode _ (Nat.mul_le_mul_right L hj.le)]; exact (isRegOf_T0_k6t hstop (hreg j hj)).2) σ
  refine ⟨fun k hk => ?_, fun k hk i hi => ?_, ?_⟩
  · have := h1 k hk; rwa [hnode k hk.le] at this
  · have := h2 k hk i hi; rwa [hnode k hk.le] at this
  · rwa [hnode _ le_rfl] at h3

/-- Shell probabilities of a regular block on a route lie in `I_b`. -/
private lemma shell_sand_k6t (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {T0 : PTree n}
    {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st σ : Pos n → Bool) {z : Pos n}
    {j : ℕ} (hjz : j * L ≤ z.length)
    (hreg : ∀ i ≤ j, isRegOf L b T0 stopped (z.take (i * L)) = true) (γ : Pos n)
    (hγ : γ.length = L) :
    tv (actT b T0 stopped st) σ (z.take (j * L) ++ γ) ∈ SCAng.sandI (n + 1) b := by
  set w := z.take (j * L) ++ γ with hw
  have hwlen : w.length = (j + 1) * L := by
    rw [hw, List.length_append, List.length_take, hγ, min_eq_left hjz]; ring
  have htk : ∀ i ≤ j, w.take (i * L) = z.take (i * L) := by
    intro i hi
    have hiL : i * L ≤ j * L := Nat.mul_le_mul_right L hi
    have hle : i * L ≤ (z.take (j * L)).length := by rw [List.length_take, min_eq_left hjz]; exact hiL
    rw [hw, List.take_append_of_le_length hle, List.take_take, min_eq_left hiL]
  obtain ⟨-, -, h3⟩ := chain_facts_k6t hd hL (Nat.succ_pos j) hstop st σ w (le_of_eq hwlen.symm)
    (fun i hi => by rw [htk i (by omega)]; exact hreg i (by omega))
  have hwt : w.take ((j + 1) * L) = w := by rw [← hwlen, List.take_length]
  rw [hwt] at h3
  simpa using SCAng.sand_mem hd hb h3

private lemma sand_one_k6t (hd : 2 ≤ n + 1) :
    ∀ {b : ℕ}, 1 ≤ b → ∀ {x : ℝ}, x ∈ SCAng.sandI (n + 1) b → x ∈ SCAng.sandI (n + 1) 1
  | 0, hb, _, _ => absurd hb (by omega)
  | 1, _, _, hx => hx
  | b + 2, _, _, hx => sand_one_k6t hd (by omega) (SCAng.sand_nested hd (by omega) hx)

/-- Chain contraction below a promoted cut (`projection.md:87`, `K5.k5_tree_chain`). -/
private lemma contraction_k6t (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {α₂ : ℝ}
    (hK5 : ∀ (l : ℕ) (J : ℕ → Fin (n + 1)) (q q' : List (Fin (n + 1)) → ℝ),
      (∀ k < l, q (K5.node J k) = SCAng.fwdV (lamc (n + 1)) fun i => q (K5.node J k ++ [i])) →
      (∀ k < l, q' (K5.node J k) = SCAng.fwdV (lamc (n + 1)) fun i => q' (K5.node J k ++ [i])) →
      (∀ k < l, ∀ i, i ≠ J k → SCAng.IsCritOccTree (n + 1) b fun δ => q (K5.node J k ++ [i] ++ δ)) →
      (∀ k < l, ∀ i, i ≠ J k → q (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
      (SCAng.IsCritOccTree (n + 1) b fun δ => q (K5.node J l ++ δ)) →
      q' (K5.node J l) ∈ SCAng.sandI (n + 1) b →
      |q [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α₂ * (l : ℝ))) * |q (K5.node J l) - q' (K5.node J l)|)
    {T0 : PTree n} {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped)
    (st st' σ : Pos n → Bool) {p : Pos n}
    (hT' : actT b T0 stopped st' = cutAt (actT b T0 stopped st) p)
    {m : ℕ} (hm : 0 < m) (hmp : m * L ≤ p.length)
    (hreg : ∀ i < m, isRegOf L b T0 stopped (p.take (i * L)) = true) {k₀ : ℕ} (hk₀ : k₀ ≤ m) :
    |tv (actT b T0 stopped st) σ (p.take (k₀ * L)) - tv (actT b T0 stopped st') σ (p.take (k₀ * L))|
      ≤ dpow n (α₂ * ((m : ℝ) * L - k₀ * L)) := by
  obtain ⟨h1, h2, h3⟩ := chain_facts_k6t hd hL hm hstop st σ p hmp hreg
  obtain ⟨h1', -, h3'⟩ := chain_facts_k6t hd hL hm hstop st' σ p hmp hreg
  have hkm : k₀ * L ≤ m * L := Nat.mul_le_mul_right L hk₀
  set a := k₀ * L with ha
  set l := m * L - a with hl
  have hal : a + l = m * L := by omega
  have hnode : ∀ k ≤ l, p.take a ++ K5.node (fun i => chJ_k6t p (a + i)) k = p.take (a + k) := by
    intro k hk
    rw [← node_chJ_k6t p a (by omega), node_shift_k6t, node_chJ_k6t p _ (by omega)]
  have key := hK5 l (fun i => chJ_k6t p (a + i))
    (fun δ => tv (actT b T0 stopped st) σ (p.take a ++ δ))
    (fun δ => tv (actT b T0 stopped st') σ (p.take a ++ δ))
    (fun k hk => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h1 (a + k) (by omega))
    (fun k hk => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h1' (a + k) (by omega))
    (fun k hk i hi => by
      simp only [← List.append_assoc, hnode k hk.le]
      exact h2 (a + k) (by omega) i hi)
    (fun k hk i hi => by
      simp only [← List.append_assoc, hnode k hk.le]
      obtain ⟨hi1, hi2⟩ := side_incomp_k6t p (k := a + k) (by omega) hi
      rw [hT', tv_cutAt_k6t _ σ hi1 hi2])
    (by simp only [← List.append_assoc, hnode l le_rfl, hal]; exact h3)
    (by
      simp only [hnode l le_rfl, hal]
      simpa using SCAng.sand_mem hd hb h3')
  have hq1 : |tv (actT b T0 stopped st) σ (p.take a ++ K5.node (fun i => chJ_k6t p (a + i)) l) -
      tv (actT b T0 stopped st') σ (p.take a ++ K5.node (fun i => chJ_k6t p (a + i)) l)| ≤ 1 := by
    have e1 := tv01_k6t hd (actT b T0 stopped st) σ
      (p.take a ++ K5.node (fun i => chJ_k6t p (a + i)) l)
    have e2 := tv01_k6t hd (actT b T0 stopped st') σ
      (p.take a ++ K5.node (fun i => chJ_k6t p (a + i)) l)
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hlr : (l : ℝ) = (m : ℝ) * L - k₀ * L := by
    have e3 : ((m * L - a : ℕ) : ℝ) = ((m * L : ℕ) : ℝ) - ((a : ℕ) : ℝ) := Nat.cast_sub hkm
    rw [hl, e3, ha]; push_cast; ring
  simp only [List.append_nil] at key
  calc _ ≤ _ := key
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α₂ * (l : ℝ))) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
    _ = dpow n (α₂ * ((m : ℝ) * L - k₀ * L)) := by rw [mul_one, hlr]; rfl

/-! ## One block: Lemma T, MixedBlock first differences, unchanged shells -/

/-- The K5 chain contraction at rate `α₂` and depth `b` (`K5.k5_tree_chain`). -/
private abbrev K5Chain_k6t (n b : ℕ) (α₂ : ℝ) : Prop :=
  ∀ (l : ℕ) (J : ℕ → Fin (n + 1)) (q q' : List (Fin (n + 1)) → ℝ),
    (∀ k < l, q (K5.node J k) = SCAng.fwdV (lamc (n + 1)) fun i => q (K5.node J k ++ [i])) →
    (∀ k < l, q' (K5.node J k) = SCAng.fwdV (lamc (n + 1)) fun i => q' (K5.node J k ++ [i])) →
    (∀ k < l, ∀ i, i ≠ J k → SCAng.IsCritOccTree (n + 1) b fun δ => q (K5.node J k ++ [i] ++ δ)) →
    (∀ k < l, ∀ i, i ≠ J k → q (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
    (SCAng.IsCritOccTree (n + 1) b fun δ => q (K5.node J l ++ δ)) →
    q' (K5.node J l) ∈ SCAng.sandI (n + 1) b →
    |q [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α₂ * (l : ℝ))) * |q (K5.node J l) - q' (K5.node J l)|

/-- Lemma T at fixed `α₂, L, b`. -/
private abbrev LT_k6t (n L b : ℕ) (α₂ : ℝ) : Prop :=
  ∀ t : Pos n → ℝ, (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) b) →
    ∀ (τ : Pos n → Bool) (s : Pos n), |blkA (𝕜 := ℝ) L t τ s| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α₂ * (L : ℝ)))

/-- First differences of the block coefficients at fixed `L, M` (from `MixedBlock`). -/
private abbrev MB_k6t (n L : ℕ) (M : ℝ) : Prop :=
  ∀ (t : Pos n → ℝ) (g : Pos n) (δ : ℝ),
    (∀ s ∈ leaves (full L : PTree n),
      t s ∈ SCAng.sandI (n + 1) 1 ∧ bump t g δ s ∈ SCAng.sandI (n + 1) 1) →
    (∀ (τ : Pos n → Bool) (s : Pos n),
      |blkA (𝕜 := ℝ) L (bump t g δ) τ s - blkA (𝕜 := ℝ) L t τ s| ≤ M * |δ|) ∧
    (∀ (σ : Pos n → Bool) (z : Pos n),
      |blkC (𝕜 := ℝ) L (bump t g δ) σ z - blkC (𝕜 := ℝ) L t σ z| ≤ M * |δ|)

private lemma bump_zero_k6t (t : Pos n → ℝ) (g : Pos n) : bump t g 0 = t := by
  simp [bump]

private lemma mixed_first_k6t (hMB : MixedBlock n) (L : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ MB_k6t n L M := by
  obtain ⟨M, hM0, hM⟩ := hMB L
  refine ⟨M, hM0, fun t g δ ht => ?_⟩
  have h := hM t g g δ 0 (fun s hs => by
    rw [bump_zero_k6t, bump_zero_k6t]
    exact ⟨(ht s hs).1, (ht s hs).2, (ht s hs).1, (ht s hs).2⟩)
  exact ⟨fun τ s => (h.1 τ s).2, fun σ z => (h.2.1 σ z).2⟩

private lemma MC_nonneg_k6t (n L : ℕ) : 0 ≤ MC_k6t n L := by
  unfold MC_k6t; have := KP_nonneg_k6t (nodes (full L : PTree n)); positivity

private lemma ML_nonneg_k6t (n H : ℕ) : 0 ≤ ML_k6t n H := by
  unfold ML_k6t; have := KP_nonneg_k6t (nodes (full H : PTree n)); positivity

private lemma abs_bA_le_k6t {L b : ℕ} {α₂ : ℝ} (hLT : LT_k6t n L b α₂) (T : PTree n) (σu : Bool)
    (σ : Pos n → Bool) (r s : Pos n)
    (hsand : ∀ γ : Pos n, γ.length = L → tv T σ (r ++ γ) ∈ SCAng.sandI (n + 1) b) :
    |bA L T none σu σ r s| ≤ dpow n (α₂ * L) := by
  unfold bA
  split_ifs
  · rw [abs_zero]; exact (dpow_pos_k6t _).le
  · exact hLT _ (fun s hs => hsand s ((mem_leaves_full L s).1 hs)) _ s

private lemma abs_bC_le_k6t (hd : 2 ≤ n + 1) {L b : ℕ} {α₂ : ℝ} (hα₂ : 0 ≤ α₂)
    (hLT : LT_k6t n L b α₂) (T : PTree n) (σu : Bool) (σ : Pos n → Bool) (r γ : Pos n)
    (hsand : ∀ γ : Pos n, γ.length = L → tv T σ (r ++ γ) ∈ SCAng.sandI (n + 1) b) :
    |bC L T none σu σ r γ| ≤ MC_k6t n L := by
  unfold bC
  split_ifs
  · rw [abs_zero]; exact MC_nonneg_k6t n L
  · exact abs_blkC_le_k6t hd L _ (fun s _ => tv01_k6t hd T σ (r ++ s))
      (fun τ s => (hLT _ (fun s hs => hsand s ((mem_leaves_full L s).1 hs)) τ s).trans
        (dpow_le_one_k6t (mul_nonneg hα₂ (Nat.cast_nonneg L)))) _ γ

private lemma abs_lC_le_k6t (hd : 2 ≤ n + 1) {H : ℕ} (T : PTree n) (σu : Bool) (σ : Pos n → Bool)
    (r γ : Pos n) {s : PTree n} (hs : T.sub r = some s) (hsmx : s.mx ≤ H) :
    |lC T σu σ r γ| ≤ ML_k6t n H := by
  unfold lC
  split_ifs
  · rw [abs_zero]; exact ML_nonneg_k6t n H
  · rw [hs]; exact abs_lastC_le_k6t hd s hsmx _ γ

private lemma bA_eq_k6t (L : ℕ) (T T' : PTree n) (σu : Bool) (σ : Pos n → Bool) (r s : Pos n)
    (h : ∀ γ : Pos n, γ.length = L → tv T σ (r ++ γ) = tv T' σ (r ++ γ)) :
    bA L T none σu σ r s = bA L T' none σu σ r s := by
  unfold bA
  split_ifs
  · rfl
  · exact blkA_congr_k6t L (fun γ hγ => h γ hγ) _ s

private lemma bC_eq_k6t (L : ℕ) (T T' : PTree n) (σu : Bool) (σ : Pos n → Bool) (r γ : Pos n)
    (h : ∀ γ : Pos n, γ.length = L → tv T σ (r ++ γ) = tv T' σ (r ++ γ)) :
    bC L T none σu σ r γ = bC L T' none σu σ r γ := by
  unfold bC
  split_ifs
  · rfl
  · exact blkC_congr_k6t L (fun γ hγ => h γ hγ) _ γ

/-- One changed shell input: MixedBlock first differences (`projection.md:89`). -/
private lemma bA_diff_k6t {L : ℕ} {M : ℝ} (hM : MB_k6t n L M) (T T' : PTree n) (σu : Bool)
    (σ : Pos n → Bool) (r s g : Pos n)
    (hsame : ∀ γ : Pos n, γ.length = L → γ ≠ g → tv T σ (r ++ γ) = tv T' σ (r ++ γ))
    (hs1 : ∀ γ : Pos n, γ.length = L → tv T σ (r ++ γ) ∈ SCAng.sandI (n + 1) 1)
    (hs1' : ∀ γ : Pos n, γ.length = L → tv T' σ (r ++ γ) ∈ SCAng.sandI (n + 1) 1) :
    |bA L T none σu σ r s - bA L T' none σu σ r s| ≤ M * |tv T σ (r ++ g) - tv T' σ (r ++ g)| ∧
    |bC L T none σu σ r s - bC L T' none σu σ r s| ≤ M * |tv T σ (r ++ g) - tv T' σ (r ++ g)| := by
  set t : Pos n → ℝ := fun γ => tv T σ (r ++ γ) with ht
  set δ := tv T' σ (r ++ g) - tv T σ (r ++ g) with hδ
  have hagree : ∀ γ : Pos n, γ.length = L → bump t g δ γ = tv T' σ (r ++ γ) := by
    intro γ hγ
    simp only [bump, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp [ht, hδ]
    · simp [ht, hsame γ hγ h]
  have hcond : ∀ s ∈ leaves (full L : PTree n),
      t s ∈ SCAng.sandI (n + 1) 1 ∧ bump t g δ s ∈ SCAng.sandI (n + 1) 1 := by
    intro s hs
    have hl := (mem_leaves_full L s).1 hs
    exact ⟨hs1 s hl, by rw [hagree s hl]; exact hs1' s hl⟩
  obtain ⟨hA, hC⟩ := hM t g δ hcond
  have hδabs : |δ| = |tv T σ (r ++ g) - tv T' σ (r ++ g)| := abs_sub_comm _ _
  have hM0 : 0 ≤ M * |tv T σ (r ++ g) - tv T' σ (r ++ g)| := by
    rw [← hδabs]
    exact le_trans (abs_nonneg _) (hA (fun _ => false) [])
  constructor
  · unfold bA
    split_ifs
    · rw [sub_self, abs_zero]; exact hM0
    · have h1 := hA (fun γ => σ (r ++ γ)) s
      rw [blkA_congr_k6t L hagree] at h1
      rw [abs_sub_comm, ← hδabs]
      exact h1
  · unfold bC
    split_ifs
    · rw [sub_self, abs_zero]; exact hM0
    · have h1 := hC (fun γ => σ (r ++ γ)) s
      rw [blkC_congr_k6t L hagree] at h1
      rw [abs_sub_comm, ← hδabs]
      exact h1

/-- A block off the cut route sees no change. -/
private lemma nochange_k6t (T : PTree n) (σ : Pos n → Bool) {p z r : Pos n} (hrz : r <+: z)
    (hpz : ¬ p <+: z) (hrp : ¬ r <+: p) (γ : Pos n) : tv (cutAt T p) σ (r ++ γ) = tv T σ (r ++ γ) := by
  apply tv_cutAt_k6t
  · intro h
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append r γ) with h' | h'
    · exact hpz (h'.trans hrz)
    · exact hrp h'
  · intro h
    exact hrp ((List.prefix_append r γ).trans h)

/-- A regular block on the cut route: one shell input changes, by the chain contraction. -/
private lemma change_facts_k6t (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {α₂ : ℝ}
    (hK5 : K5Chain_k6t n b α₂) {T0 : PTree n} {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) (st st' σ : Pos n → Bool) {p z : Pos n}
    (hT' : actT b T0 stopped st' = cutAt (actT b T0 stopped st) p)
    (hp : p ∈ nodes (actT b T0 stopped st)) {m : ℕ}
    (hmreg : ∀ i < m, isRegOf L b T0 stopped (p.take (i * L)) = true) (hmp : m * L ≤ p.length)
    (hmax : ∀ m' : ℕ, m' * L ≤ p.length →
      (∀ i < m', isRegOf L b T0 stopped (p.take (i * L)) = true) → m' ≤ m)
    {j : ℕ} (hjz : j * L ≤ z.length)
    (hreg : ∀ i ≤ j, isRegOf L b T0 stopped (z.take (i * L)) = true) (hP : z.take (j * L) <+: p) :
    ∃ g : Pos n, g.length = L ∧
      (∀ γ : Pos n, γ.length = L → γ ≠ g → tv (actT b T0 stopped st) σ (z.take (j * L) ++ γ) =
        tv (actT b T0 stopped st') σ (z.take (j * L) ++ γ)) ∧
      |tv (actT b T0 stopped st) σ (z.take (j * L) ++ g) -
          tv (actT b T0 stopped st') σ (z.take (j * L) ++ g)| ≤
        dpow n (α₂ * ((m : ℝ) * L - (j + 1) * L)) := by
  set r := z.take (j * L) with hr
  have hrlen : r.length = j * L := by rw [hr, List.length_take]; omega
  obtain ⟨δ, hδ⟩ := hP
  obtain ⟨s, hs, hsmn⟩ := layout_pieces_ok_proof hL hb T0 stopped hstop st' r (hreg j le_rfl)
  have hleaf : (actT b T0 stopped st').sub p = some leaf := by
    rw [hT']; exact sub_cutAt_self_k6t _ p hp
  rw [← hδ, sub_append r δ hs] at hleaf
  have hmn := mn_sub_le δ hleaf
  rw [mn_leaf] at hmn
  have hplen : j * L + L + 2 ≤ p.length := by
    rw [← hδ, List.length_append, hrlen]; omega
  have hrp : r = p.take (j * L) := by
    rw [← hδ, List.take_append_of_le_length (by omega), ← hrlen, List.take_length]
  have hjm : j + 1 ≤ m := hmax (j + 1) (by rw [Nat.succ_mul]; omega) (fun i hi => by
    have hiL : i * L ≤ j * L := Nat.mul_le_mul_right L (by omega)
    have : p.take (i * L) = z.take (i * L) := by
      rw [← min_eq_left hiL, ← List.take_take, ← hrp, hr, List.take_take, min_eq_left hiL]
    rw [this]; exact hreg i (by omega))
  set g := (p.take ((j + 1) * L)).drop (j * L) with hg
  have hjL : j * L ≤ (j + 1) * L := Nat.mul_le_mul_right L (by omega)
  have hrg : r ++ g = p.take ((j + 1) * L) := by
    have h1 : (p.take ((j + 1) * L)).take (j * L) = r := by
      rw [List.take_take, min_eq_left hjL, ← hrp]
    rw [← h1]; exact List.take_append_drop _ _
  have hglen : g.length = L := by
    rw [hg, List.length_drop, List.length_take, min_eq_left (by rw [Nat.succ_mul]; omega),
      Nat.succ_mul]; omega
  refine ⟨g, hglen, fun γ hγ hne => ?_, ?_⟩
  · rw [hT']
    symm
    apply tv_cutAt_k6t
    · intro h
      have := h.length_le
      rw [List.length_append, hrlen, hγ] at this; omega
    · intro h
      have h' := List.prefix_iff_eq_take.1 h
      rw [List.length_append, hrlen, hγ, ← Nat.succ_mul, ← hrg] at h'
      exact hne (List.append_cancel_left h')
  · rw [hrg]
    have := contraction_k6t hd hL (by omega) hK5 hstop st st' σ hT' (by omega : 0 < m) hmp hmreg hjm
    push_cast at this ⊢
    exact this

/-! ## The coefficient along a route: absolute bound and the change -/

/-- `M_F`: the bound of every final coefficient. -/
private def MF_k6t (n L b : ℕ) : ℝ := MC_k6t n L + ML_k6t n (Blast L b)

private lemma MF_nonneg_k6t (n L b : ℕ) : 0 ≤ MF_k6t n L b :=
  add_nonneg (MC_nonneg_k6t n L) (ML_nonneg_k6t n _)

/-- The constant of the change bound. -/
private def GG_k6t (n L b : ℕ) (α₂ M : ℝ) : ℝ :=
  M * MF_k6t n L b * dpow n (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1))) +
    M * dpow n (-(α₂ * (2 * L + (Blast L b : ℝ) + 1))) +
    2 * MF_k6t n L b * dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) +
    MF_k6t n L b * dpow n (-(α₂ * ((Blast L b : ℝ) + 1)))

private lemma GG_parts_k6t (n L b : ℕ) (α₂ : ℝ) {M : ℝ} (hM0 : 0 ≤ M) :
    0 ≤ GG_k6t n L b α₂ M ∧
    M * MF_k6t n L b * dpow n (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1))) ≤ GG_k6t n L b α₂ M ∧
    M * dpow n (-(α₂ * (2 * L + (Blast L b : ℝ) + 1))) ≤ GG_k6t n L b α₂ M ∧
    2 * MF_k6t n L b * dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) ≤ GG_k6t n L b α₂ M ∧
    MF_k6t n L b * dpow n (-(α₂ * ((Blast L b : ℝ) + 1))) ≤ GG_k6t n L b α₂ M := by
  have hF := MF_nonneg_k6t n L b
  have e1 := dpow_pos_k6t (n := n) (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1)))
  have e2 := dpow_pos_k6t (n := n) (-(α₂ * (2 * L + (Blast L b : ℝ) + 1)))
  have e3 := dpow_pos_k6t (n := n) (-(α₂ * (2 * (Blast L b : ℝ) + 1)))
  have e4 := dpow_pos_k6t (n := n) (-(α₂ * ((Blast L b : ℝ) + 1)))
  have t1 : 0 ≤ M * MF_k6t n L b * dpow n (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1))) := by positivity
  have t2 : 0 ≤ M * dpow n (-(α₂ * (2 * L + (Blast L b : ℝ) + 1))) := by positivity
  have t3 : 0 ≤ 2 * MF_k6t n L b * dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) := by positivity
  have t4 : 0 ≤ MF_k6t n L b * dpow n (-(α₂ * ((Blast L b : ℝ) + 1))) := by positivity
  unfold GG_k6t
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma dpow_shift_k6t {α₂ x y c : ℝ} (hα₂ : 0 ≤ α₂) (h : y - c ≤ x) :
    dpow n (α₂ * x) ≤ dpow n (-(α₂ * c)) * dpow n (α₂ * y) := by
  rw [dpow_mul_k6t]
  apply dpow_anti_k6t
  nlinarith

/-- Absolute bound of the route coefficient from the `j`-th block root (`projection.md:87–90`). -/
private lemma expC_abs_k6t (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {α₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (hLT : LT_k6t n L b α₂) {T0 : PTree n} (hbal : Balanced 4 T0)
    {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) (σu : Bool)
    (σ : Pos n → Bool) {z : Pos n} (hz : z ∈ nodes (actT b T0 stopped st)) :
    ∀ (f j : ℕ), z.length < j * L + f → j * L ≤ z.length →
      (∀ i < j, isRegOf L b T0 stopped (z.take (i * L)) = true) →
      |expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ f (z.take (j * L)) z| ≤
        MF_k6t n L b * dpow n (α₂ * ((z.length : ℝ) - j * L - Blast L b)) := by
  intro f
  induction f with
  | zero => intro j h1 h2 _; omega
  | succ f ih =>
    intro j h1 h2 hreg
    have hpre : z.take (j * L) <+: z := List.take_prefix _ _
    have hrlen : (z.take (j * L)).length = j * L := by rw [List.length_take]; omega
    have hF0 := MF_nonneg_k6t n L b
    have hBL : L ≤ Blast L b := by unfold Blast; omega
    simp only [expC, if_pos hpre]
    by_cases hr : isRegOf L b T0 stopped (z.take (j * L)) = true
    · rw [if_pos hr]
      have hreg' : ∀ i ≤ j, isRegOf L b T0 stopped (z.take (i * L)) = true := fun i hi =>
        (lt_or_eq_of_le hi).elim (hreg i) (fun h => h ▸ hr)
      have hsand := shell_sand_k6t hd hL hb hstop st σ h2 hreg'
      by_cases hlt : z.length < (z.take (j * L)).length + L
      · rw [if_pos hlt]
        have hb1 := abs_bC_le_k6t hd hα₂ hLT (actT b T0 stopped st) σu σ (z.take (j * L))
          (z.drop (z.take (j * L)).length) hsand
        have hone : 1 ≤ dpow n (α₂ * ((z.length : ℝ) - j * L - Blast L b)) := by
          apply one_le_dpow_k6t
          have : (z.length : ℝ) < j * L + Blast L b := by
            have : z.length < j * L + Blast L b := by omega
            exact_mod_cast this
          nlinarith
        calc _ ≤ MC_k6t n L := hb1
          _ ≤ MF_k6t n L b * 1 := by rw [mul_one]; unfold MF_k6t; linarith [ML_nonneg_k6t n (Blast L b)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hone hF0
      · rw [if_neg hlt, if_neg (by simp)]
        have hnext : z.take ((z.take (j * L)).length + L) = z.take ((j + 1) * L) := by
          rw [hrlen, Nat.succ_mul]
        rw [hnext, abs_mul]
        have ih' := ih (j + 1) (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
          (fun i hi => (lt_or_eq_of_le (Nat.lt_succ_iff.1 hi)).elim (hreg i) (fun h => h ▸ hr))
        have hA := abs_bA_le_k6t hLT (actT b T0 stopped st) σu σ (z.take (j * L))
          ((z.take ((j + 1) * L)).drop (z.take (j * L)).length) hsand
        calc _ ≤ dpow n (α₂ * L) * (MF_k6t n L b *
              dpow n (α₂ * ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) * L - Blast L b))) :=
            mul_le_mul hA ih' (abs_nonneg _) (dpow_pos_k6t _).le
          _ = MF_k6t n L b * dpow n (α₂ * ((z.length : ℝ) - j * L - Blast L b)) := by
            rw [mul_left_comm, dpow_mul_k6t]; congr 2; push_cast; ring
    · rw [if_neg hr]
      obtain ⟨s, hs, hsmx⟩ := last_piece_k6t hL hbal hstop st hz h2 hreg (Bool.eq_false_iff.2 hr)
      have hmem := mem_nodes_sub_k6t (δ := z.drop (j * L)) hs (by rw [List.take_append_drop]; exact hz)
      have hzl := length_lt_mx_k6t s _ hmem
      rw [List.length_drop] at hzl
      have hone : 1 ≤ dpow n (α₂ * ((z.length : ℝ) - j * L - Blast L b)) := by
        apply one_le_dpow_k6t
        have : (z.length : ℝ) < j * L + Blast L b := by
          have : z.length < j * L + Blast L b := by omega
          exact_mod_cast this
        nlinarith
      calc _ ≤ ML_k6t n (Blast L b) := abs_lC_le_k6t hd _ σu σ _ _ hs hsmx
        _ ≤ MF_k6t n L b * 1 := by rw [mul_one]; unfold MF_k6t; linarith [MC_nonneg_k6t n L]
        _ ≤ _ := mul_le_mul_of_nonneg_left hone hF0

/-- Change of the route coefficient under one promotion (`projection.md:81, 89–91`). -/
private lemma expC_diff_k6t (hd : 2 ≤ n + 1) {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {α₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (hLT : LT_k6t n L b α₂) {M : ℝ} (hM0 : 0 ≤ M) (hM : MB_k6t n L M)
    (hK5 : K5Chain_k6t n b α₂) {T0 : PTree n} (hbal : Balanced 4 T0) {stopped : Pos n → Bool}
    (hstop : StopOK L b T0 stopped) (st st' : Pos n → Bool) (σu : Bool) (σ : Pos n → Bool)
    {p z : Pos n} (hT' : actT b T0 stopped st' = cutAt (actT b T0 stopped st) p)
    (hp : p ∈ nodes (actT b T0 stopped st)) (hpz : ¬ p <+: z)
    (hz : z ∈ nodes (actT b T0 stopped st)) (hz' : z ∈ nodes (actT b T0 stopped st'))
    {m : ℕ} (hmreg : ∀ i < m, isRegOf L b T0 stopped (p.take (i * L)) = true)
    (hmp : m * L ≤ p.length) (hpH : p.length < m * L + Blast L b)
    (hmax : ∀ m' : ℕ, m' * L ≤ p.length →
      (∀ i < m', isRegOf L b T0 stopped (p.take (i * L)) = true) → m' ≤ m)
    {U : ℝ} (hU : ∀ w : Pos n, w <+: z → w <+: p →
      U ≤ (z.length : ℝ) + p.length + 1 - w.length) :
    ∀ (f j : ℕ), z.length < j * L + f → j * L ≤ z.length →
      (∀ i < j, isRegOf L b T0 stopped (z.take (i * L)) = true) →
      |expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ f (z.take (j * L)) z -
        expC L (actT b T0 stopped st') (isRegOf L b T0 stopped) none σu σ f (z.take (j * L)) z| ≤
        GG_k6t n L b α₂ M * ((z.length : ℝ) - j + 1) * dpow n (α₂ * (U - j * L)) := by
  obtain ⟨hG0, hG1, hG2, hG3, -⟩ := GG_parts_k6t n L b α₂ hM0
  have hF0 := MF_nonneg_k6t n L b
  have hBL : L ≤ Blast L b := by unfold Blast; omega
  have hpR : (p.length : ℝ) < m * L + Blast L b := by exact_mod_cast hpH
  intro f
  induction f with
  | zero => intro j h1 h2 _; omega
  | succ f ih =>
    intro j h1 h2 hreg
    have hpre : z.take (j * L) <+: z := List.take_prefix _ _
    have hrlen : (z.take (j * L)).length = j * L := by rw [List.length_take]; omega
    have hjz : (j : ℝ) ≤ z.length := by
      have : j ≤ z.length := le_trans (Nat.le_mul_of_pos_right j hL) h2
      exact_mod_cast this
    have hdU := dpow_pos_k6t (n := n) (α₂ * (U - j * L))
    have hrhs : GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) ≤
        GG_k6t n L b α₂ M * ((z.length : ℝ) - j + 1) * dpow n (α₂ * (U - j * L)) := by
      have h0 := mul_nonneg hG0 hdU.le
      have h1 : 0 ≤ GG_k6t n L b α₂ M * ((z.length : ℝ) - j) * dpow n (α₂ * (U - j * L)) :=
        mul_nonneg (mul_nonneg hG0 (by linarith)) hdU.le
      nlinarith
    have hrhs0 : 0 ≤ GG_k6t n L b α₂ M * ((z.length : ℝ) - j + 1) * dpow n (α₂ * (U - j * L)) :=
      le_trans (mul_nonneg hG0 hdU.le) hrhs
    simp only [expC, if_pos hpre]
    by_cases hr : isRegOf L b T0 stopped (z.take (j * L)) = true
    · rw [if_pos hr, if_pos hr]
      have hreg' : ∀ i ≤ j, isRegOf L b T0 stopped (z.take (i * L)) = true := fun i hi =>
        (lt_or_eq_of_le hi).elim (hreg i) (fun h => h ▸ hr)
      have hsand := shell_sand_k6t hd hL (by omega) hstop st σ h2 hreg'
      have hsand' := shell_sand_k6t hd hL (by omega) hstop st' σ h2 hreg'
      have hs1 : ∀ γ : Pos n, γ.length = L →
          tv (actT b T0 stopped st) σ (z.take (j * L) ++ γ) ∈ SCAng.sandI (n + 1) 1 :=
        fun γ hγ => sand_one_k6t hd (by omega) (hsand γ hγ)
      have hs1' : ∀ γ : Pos n, γ.length = L →
          tv (actT b T0 stopped st') σ (z.take (j * L) ++ γ) ∈ SCAng.sandI (n + 1) 1 :=
        fun γ hγ => sand_one_k6t hd (by omega) (hsand' γ hγ)
      by_cases hlt : z.length < (z.take (j * L)).length + L
      · rw [if_pos hlt, if_pos hlt]
        by_cases hP : z.take (j * L) <+: p
        · obtain ⟨g, hg, hsame, hΔ⟩ := change_facts_k6t hd hL hb hK5 hstop st st' σ hT' hp hmreg
            hmp hmax h2 hreg' hP
          have hdiff := (bA_diff_k6t hM (actT b T0 stopped st) (actT b T0 stopped st') σu σ
            (z.take (j * L)) (z.drop (z.take (j * L)).length) g hsame hs1 hs1').2
          have hUb := hU _ hpre hP
          rw [hrlen] at hUb
          have hzR : (z.length : ℝ) < j * L + L := by
            have : z.length < j * L + L := by omega
            exact_mod_cast this
          calc _ ≤ M * |tv (actT b T0 stopped st) σ (z.take (j * L) ++ g) -
                tv (actT b T0 stopped st') σ (z.take (j * L) ++ g)| := hdiff
            _ ≤ M * dpow n (α₂ * ((m : ℝ) * L - (j + 1) * L)) := mul_le_mul_of_nonneg_left hΔ hM0
            _ ≤ M * (dpow n (-(α₂ * (2 * L + (Blast L b : ℝ) + 1))) *
                dpow n (α₂ * (U - j * L))) := by
                apply mul_le_mul_of_nonneg_left _ hM0
                apply dpow_shift_k6t hα₂
                push_cast at hUb ⊢
                linarith
            _ = M * dpow n (-(α₂ * (2 * L + (Blast L b : ℝ) + 1))) * dpow n (α₂ * (U - j * L)) := by
                ring
            _ ≤ GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) :=
                mul_le_mul_of_nonneg_right hG2 hdU.le
            _ ≤ _ := hrhs
        · have hall : ∀ γ : Pos n, γ.length = L →
              tv (actT b T0 stopped st) σ (z.take (j * L) ++ γ) =
                tv (actT b T0 stopped st') σ (z.take (j * L) ++ γ) := fun γ _ => by
            rw [hT', nochange_k6t _ σ hpre hpz hP γ]
          rw [bC_eq_k6t L _ _ σu σ _ _ hall, sub_self, abs_zero]
          exact hrhs0
      · rw [if_neg hlt, if_neg hlt, if_neg (by simp), if_neg (by simp)]
        have hnext : z.take ((z.take (j * L)).length + L) = z.take ((j + 1) * L) := by
          rw [hrlen, Nat.succ_mul]
        rw [hnext]
        have hreg1 : ∀ i < j + 1, isRegOf L b T0 stopped (z.take (i * L)) = true :=
          fun i hi => hreg' i (Nat.lt_succ_iff.1 hi)
        have hf1 : z.length < (j + 1) * L + f := by rw [Nat.succ_mul]; omega
        have hj1 : (j + 1) * L ≤ z.length := by rw [Nat.succ_mul]; omega
        have hIH := ih (j + 1) hf1 hj1 hreg1
        have habs := expC_abs_k6t hd hL (by omega) hα₂ hLT hbal hstop st σu σ hz f (j + 1) hf1 hj1
          hreg1
        set sl := (z.take ((j + 1) * L)).drop (z.take (j * L)).length with hsl
        have hA' := abs_bA_le_k6t hLT (actT b T0 stopped st') σu σ (z.take (j * L)) sl hsand'
        set X := expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ f
          (z.take ((j + 1) * L)) z with hX
        set X' := expC L (actT b T0 stopped st') (isRegOf L b T0 stopped) none σu σ f
          (z.take ((j + 1) * L)) z with hX'
        set a := bA L (actT b T0 stopped st) none σu σ (z.take (j * L)) sl with ha
        set a' := bA L (actT b T0 stopped st') none σu σ (z.take (j * L)) sl with ha'
        have hsecond : |a'| * |X - X'| ≤
            GG_k6t n L b α₂ M * ((z.length : ℝ) - j) * dpow n (α₂ * (U - j * L)) := by
          have e : dpow n (α₂ * L) * dpow n (α₂ * (U - ((j + 1 : ℕ) : ℝ) * L)) =
              dpow n (α₂ * (U - j * L)) := by
            rw [dpow_mul_k6t]; congr 1; push_cast; ring
          calc |a'| * |X - X'| ≤ dpow n (α₂ * L) * (GG_k6t n L b α₂ M *
                ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) *
                dpow n (α₂ * (U - ((j + 1 : ℕ) : ℝ) * L))) :=
                mul_le_mul hA' hIH (abs_nonneg _) (dpow_pos_k6t _).le
            _ = GG_k6t n L b α₂ M * ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) + 1) *
                (dpow n (α₂ * L) * dpow n (α₂ * (U - ((j + 1 : ℕ) : ℝ) * L))) := by ring
            _ = GG_k6t n L b α₂ M * ((z.length : ℝ) - j) * dpow n (α₂ * (U - j * L)) := by
                rw [e]; push_cast; ring
        by_cases hP : z.take (j * L) <+: p
        · obtain ⟨g, hg, hsame, hΔ⟩ := change_facts_k6t hd hL hb hK5 hstop st st' σ hT' hp hmreg
            hmp hmax h2 hreg' hP
          have hdiff := (bA_diff_k6t hM (actT b T0 stopped st) (actT b T0 stopped st') σu σ
            (z.take (j * L)) sl g hsame hs1 hs1').1
          have hUb := hU _ hpre hP
          rw [hrlen] at hUb
          have hineq : (U - j * L) - (2 * L + 2 * (Blast L b : ℝ) + 1) ≤
              ((m : ℝ) * L - (j + 1) * L) +
                ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) * L - Blast L b) := by
            push_cast at hUb ⊢
            linarith
          have hfirst : |a - a'| * |X| ≤ GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) := by
            calc |a - a'| * |X| ≤ (M * dpow n (α₂ * ((m : ℝ) * L - (j + 1) * L))) *
                  (MF_k6t n L b * dpow n (α₂ * ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) * L -
                    Blast L b))) :=
                  mul_le_mul (hdiff.trans (mul_le_mul_of_nonneg_left hΔ hM0)) habs (abs_nonneg _)
                    (mul_nonneg hM0 (dpow_pos_k6t _).le)
              _ = M * MF_k6t n L b * (dpow n (α₂ * ((m : ℝ) * L - (j + 1) * L)) *
                  dpow n (α₂ * ((z.length : ℝ) - ((j + 1 : ℕ) : ℝ) * L - Blast L b))) := by ring
              _ ≤ M * MF_k6t n L b * (dpow n (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1))) *
                  dpow n (α₂ * (U - j * L))) := by
                  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM0 hF0)
                  rw [dpow_mul_k6t, dpow_mul_k6t]
                  apply dpow_anti_k6t
                  have := mul_le_mul_of_nonneg_left hineq hα₂
                  linarith
              _ = M * MF_k6t n L b * dpow n (-(α₂ * (2 * L + 2 * (Blast L b : ℝ) + 1))) *
                  dpow n (α₂ * (U - j * L)) := by ring
              _ ≤ GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) :=
                  mul_le_mul_of_nonneg_right hG1 hdU.le
          have halg : a * X - a' * X' = (a - a') * X + a' * (X - X') := by ring
          rw [halg]
          calc |(a - a') * X + a' * (X - X')| ≤ |a - a'| * |X| + |a'| * |X - X'| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) +
                GG_k6t n L b α₂ M * ((z.length : ℝ) - j) * dpow n (α₂ * (U - j * L)) :=
                add_le_add hfirst hsecond
            _ = GG_k6t n L b α₂ M * ((z.length : ℝ) - j + 1) * dpow n (α₂ * (U - j * L)) := by
                ring
        · have hall : ∀ γ : Pos n, γ.length = L →
              tv (actT b T0 stopped st) σ (z.take (j * L) ++ γ) =
                tv (actT b T0 stopped st') σ (z.take (j * L) ++ γ) := fun γ _ => by
            rw [hT', nochange_k6t _ σ hpre hpz hP γ]
          have haa : a = a' := bA_eq_k6t L _ _ σu σ _ sl hall
          rw [haa, ← mul_sub, abs_mul]
          have h0 := mul_nonneg hG0 hdU.le
          calc |a'| * |X - X'| ≤ GG_k6t n L b α₂ M * ((z.length : ℝ) - j) *
                dpow n (α₂ * (U - j * L)) := hsecond
            _ ≤ _ := by nlinarith
    · rw [if_neg hr, if_neg hr]
      by_cases hP : z.take (j * L) <+: p
      · obtain ⟨s, hs, hsmx⟩ := last_piece_k6t hL hbal hstop st hz h2 hreg
          (Bool.eq_false_iff.2 hr)
        obtain ⟨s', hs', hs'mx⟩ := last_piece_k6t hL hbal hstop st' hz' h2 hreg
          (Bool.eq_false_iff.2 hr)
        have hl1 := abs_lC_le_k6t hd _ σu σ _ (z.drop (z.take (j * L)).length) hs hsmx
        have hl2 := abs_lC_le_k6t hd _ σu σ _ (z.drop (z.take (j * L)).length) hs' hs'mx
        have hzH : z.length < j * L + Blast L b := by
          have hmem := mem_nodes_sub_k6t (δ := z.drop (j * L)) hs
            (by rw [List.take_append_drop]; exact hz)
          have := length_lt_mx_k6t s _ hmem
          rw [List.length_drop] at this; omega
        have hpH' : p.length < j * L + Blast L b := by
          obtain ⟨δ, hδ⟩ := hP
          have hmem := mem_nodes_sub_k6t (δ := δ) hs (by rw [hδ]; exact hp)
          have := length_lt_mx_k6t s _ hmem
          rw [← hδ, List.length_append, hrlen]; omega
        have hUb := hU _ hpre hP
        rw [hrlen] at hUb
        have hone : 1 ≤ dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) * dpow n (α₂ * (U - j * L)) := by
          rw [dpow_mul_k6t]; apply one_le_dpow_k6t
          have h3 : (z.length : ℝ) < j * L + Blast L b := by exact_mod_cast hzH
          have h4 : (p.length : ℝ) < j * L + Blast L b := by exact_mod_cast hpH'
          have hy : (U - j * L) - (2 * (Blast L b : ℝ) + 1) ≤ 0 := by
            push_cast at hUb ⊢; linarith
          have := mul_le_mul_of_nonneg_left hy hα₂
          linarith
        calc _ ≤ |lC (actT b T0 stopped st) σu σ (z.take (j * L)) (z.drop (z.take (j * L)).length)| +
              |lC (actT b T0 stopped st') σu σ (z.take (j * L)) (z.drop (z.take (j * L)).length)| :=
              abs_sub _ _
          _ ≤ 2 * MF_k6t n L b := by unfold MF_k6t; linarith [MC_nonneg_k6t n L]
          _ ≤ 2 * MF_k6t n L b * (dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) *
              dpow n (α₂ * (U - j * L))) := le_mul_of_one_le_right (by linarith) hone
          _ = 2 * MF_k6t n L b * dpow n (-(α₂ * (2 * (Blast L b : ℝ) + 1))) *
              dpow n (α₂ * (U - j * L)) := by ring
          _ ≤ GG_k6t n L b α₂ M * dpow n (α₂ * (U - j * L)) :=
              mul_le_mul_of_nonneg_right hG3 hdU.le
          _ ≤ _ := hrhs
      · rw [hT', lC_cutAt_k6t _ σu σ (fun h => hpz (h.trans hpre)) hP, sub_self, abs_zero]
        exact hrhs0

/-- **Node K6-TERM** (`SCProjNodes.lean:650`; `proof/projection.md:81, 89–91`). -/
theorem k6_term_proof (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6Term n α L b C := by
  intro α hα
  set α₁ := max α 0 with hα₁
  have hα₁0 : 0 ≤ α₁ := le_max_right _ _
  have hα₁1 : α₁ < 1 := max_lt hα one_pos
  set α₂ := (α₁ + 1) / 2 with hα₂
  have hα₂0 : 0 ≤ α₂ := by rw [hα₂]; linarith
  have hα₂1 : α₂ < 1 := by rw [hα₂]; linarith
  have hα₁₂ : α₁ < α₂ := by rw [hα₂]; linarith
  obtain ⟨L₁, b₁, hL₁, hb₁, hLT⟩ := hT α₂ hα₂1
  obtain ⟨b₂, hb₂, hK5⟩ := K5.k5_tree_chain hd hα₂1
  obtain ⟨C₀, hC₀, hpoly⟩ := poly_absorb_k6t hd hα₁₂
  refine ⟨L₁, max (max b₁ b₂) 2, hL₁, le_max_right _ _, fun L hL b hb => ?_⟩
  have hb1 : b₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hb2' : b₂ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hb2 : 2 ≤ b := le_trans (le_max_right _ _) hb
  have hL1 : 1 ≤ L := le_trans hL₁ hL
  obtain ⟨M, hM0, hMB⟩ := mixed_first_k6t hM L
  have hLT' : LT_k6t n L b α₂ := hLT L hL b hb1
  have hK5' : K5Chain_k6t n b α₂ := hK5 b hb2'
  obtain ⟨hG0, -, -, -, hG4⟩ := GG_parts_k6t n L b α₂ hM0
  have hF0 := MF_nonneg_k6t n L b
  refine ⟨GG_k6t n L b α₂ M * C₀, mul_nonneg hG0 hC₀, ?_⟩
  intro T0 hbal stopped hstop st σu σ e he _ _ z
  have hT' : actT b T0 stopped (Function.update st e true) =
      cutAt (actT b T0 stopped st) e.dropLast := promAt_update_k6t _ st e he
  set st' := Function.update st e true with hst'
  set p := e.dropLast with hpdef
  set U : ℝ := (unionLen [z, e] : ℝ) with hUdef
  have hU0 : 0 ≤ U := Nat.cast_nonneg _
  have hdU := dpow_pos_k6t (n := n) (α₂ * U)
  have hrhs0 : 0 ≤ GG_k6t n L b α₂ M * (U + 1) * dpow n (α₂ * U) :=
    mul_nonneg (mul_nonneg hG0 (by linarith)) hdU.le
  suffices hX : |k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ z -
      k3C L (actT b T0 stopped st') (isRegOf L b T0 stopped) none σu σ z| ≤
      GG_k6t n L b α₂ M * (U + 1) * dpow n (α₂ * U) by
    have h1 := hpoly U hU0
    have h2 : dpow n (α₁ * U) ≤ dpow n (α * U) :=
      dpow_anti_k6t (mul_le_mul_of_nonneg_right (le_max_left _ _) hU0)
    calc _ ≤ GG_k6t n L b α₂ M * (U + 1) * dpow n (α₂ * U) := hX
      _ = GG_k6t n L b α₂ M * ((U + 1) * dpow n (α₂ * U)) := by ring
      _ ≤ GG_k6t n L b α₂ M * (C₀ * dpow n (α₁ * U)) := mul_le_mul_of_nonneg_left h1 hG0
      _ ≤ GG_k6t n L b α₂ M * (C₀ * dpow n (α * U)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC₀) hG0
      _ = GG_k6t n L b α₂ M * C₀ * dpow n (α * U) := by ring
  by_cases hp : p ∈ nodes (actT b T0 stopped st)
  swap
  · rw [hT', cutAt_of_not_mem_k6t _ p hp, sub_self, abs_zero]; exact hrhs0
  have hpe : p <+: e := List.dropLast_prefix e
  have hel : e.length ≤ p.length + 1 := by rw [hpdef, List.length_dropLast]; omega
  have hU' : ∀ w : Pos n, w <+: z → w <+: p → U ≤ (z.length : ℝ) + p.length + 1 - w.length := by
    intro w hwz hwp
    have h1 := unionLen_le_k6t hwz (hwp.trans hpe)
    have hwl : w.length ≤ e.length := (hwp.trans hpe).length_le
    have h2 : (unionLen [z, e] : ℝ) ≤ z.length + ((e.length - w.length : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [Nat.cast_sub hwl] at h2
    have h3 : (e.length : ℝ) ≤ p.length + 1 := by exact_mod_cast hel
    rw [hUdef]; linarith
  have hzU : (z.length : ℝ) ≤ U := by rw [hUdef]; exact_mod_cast length_le_unionLen_k6t z e
  classical
  let P : ℕ → Prop := fun m' =>
    m' * L ≤ p.length ∧ ∀ i < m', isRegOf L b T0 stopped (p.take (i * L)) = true
  have hP0 : P 0 := ⟨by simp, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  have hPb : ∀ m', P m' → m' ≤ p.length := fun m' h =>
    le_trans (Nat.le_mul_of_pos_right m' hL1) h.1
  set m := Nat.findGreatest P p.length with hmdef
  have hPm : P m := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hmax : ∀ m' : ℕ, m' * L ≤ p.length →
      (∀ i < m', isRegOf L b T0 stopped (p.take (i * L)) = true) → m' ≤ m :=
    fun m' h1 h2 => Nat.le_findGreatest (hPb m' ⟨h1, h2⟩) ⟨h1, h2⟩
  have hpH : p.length < m * L + Blast L b := by
    have hBL : L ≤ Blast L b := by unfold Blast; omega
    by_cases hreg_m : isRegOf L b T0 stopped (p.take (m * L)) = true
    · by_contra hcon
      have h1 : (m + 1) * L ≤ p.length := by rw [Nat.succ_mul]; omega
      have := hmax (m + 1) h1 (fun i hi =>
        (lt_or_eq_of_le (Nat.lt_succ_iff.1 hi)).elim (hPm.2 i) (fun h => h ▸ hreg_m))
      omega
    · obtain ⟨s, hs, hsmx⟩ := last_piece_k6t hL1 hbal hstop st hp hPm.1 hPm.2
        (Bool.eq_false_iff.2 hreg_m)
      have hmem := mem_nodes_sub_k6t (δ := p.drop (m * L)) hs
        (by rw [List.take_append_drop]; exact hp)
      have := length_lt_mx_k6t s _ hmem
      rw [List.length_drop] at this; omega
  unfold k3C
  by_cases hpz : p <+: z
  · have hz'n : z ∉ nodes (actT b T0 stopped st') := by
      rw [hT']; exact not_mem_nodes_cutAt_k6t _ p z hpz
    rw [if_neg hz'n, sub_zero]
    split_ifs with hz
    · have habs := expC_abs_k6t hd hL1 (by omega) hα₂0 hLT' hbal hstop st σu σ hz
        (z.length + 1) 0 (by simp) (by simp) (fun i hi => absurd hi (Nat.not_lt_zero _))
      simp only [List.take_zero, Nat.cast_zero, zero_mul, sub_zero] at habs
      have hUz : U ≤ z.length + 1 := by
        have := hU' p hpz (List.prefix_refl p); linarith
      calc _ ≤ MF_k6t n L b * dpow n (α₂ * ((z.length : ℝ) - Blast L b)) := habs
        _ ≤ MF_k6t n L b * (dpow n (-(α₂ * ((Blast L b : ℝ) + 1))) * dpow n (α₂ * U)) :=
            mul_le_mul_of_nonneg_left (dpow_shift_k6t hα₂0 (by linarith)) hF0
        _ = MF_k6t n L b * dpow n (-(α₂ * ((Blast L b : ℝ) + 1))) * dpow n (α₂ * U) := by ring
        _ ≤ GG_k6t n L b α₂ M * dpow n (α₂ * U) := mul_le_mul_of_nonneg_right hG4 hdU.le
        _ ≤ GG_k6t n L b α₂ M * (U + 1) * dpow n (α₂ * U) := by
            have := mul_nonneg hG0 hdU.le
            nlinarith
    · rw [abs_zero]; exact hrhs0
  · by_cases hz : z ∈ nodes (actT b T0 stopped st)
    · have hz' : z ∈ nodes (actT b T0 stopped st') := by
        rw [hT', mem_nodes_cutAt_k6t _ p z hpz]; exact hz
      rw [if_pos hz, if_pos hz']
      have hdiff := expC_diff_k6t hd hL1 hb2 hα₂0 hLT' hM0 hMB hK5' hbal hstop st st' σu σ hT' hp
        hpz hz hz' hPm.2 hPm.1 hpH hmax hU' (z.length + 1) 0 (by simp) (by simp)
        (fun i hi => absurd hi (Nat.not_lt_zero _))
      simp only [List.take_zero, Nat.cast_zero, zero_mul, sub_zero] at hdiff
      calc _ ≤ GG_k6t n L b α₂ M * ((z.length : ℝ) + 1) * dpow n (α₂ * U) := hdiff
        _ ≤ GG_k6t n L b α₂ M * (U + 1) * dpow n (α₂ * U) := by
            have := mul_nonneg hG0 hdU.le
            nlinarith
    · have hz' : z ∉ nodes (actT b T0 stopped st') := by
        rw [hT', mem_nodes_cutAt_k6t _ p z hpz]; exact hz
      rw [if_neg hz, if_neg hz', sub_self, abs_zero]; exact hrhs0

end CritFPTAS.SC.Proj.N
