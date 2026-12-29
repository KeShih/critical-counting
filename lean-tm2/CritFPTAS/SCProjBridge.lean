import CritFPTAS.Probe2LAYOUTTree
import CritFPTAS.SCProjK5Chain
-- PROMOTED (SC-PROJECTION, obligation scproj, 2026-12-23): verbatim copy of the probe module
-- `Probe2LAYOUTBridge.lean` (sha256 6d69d0cdf68277109da25aed8b826411aa2f4d305764248806afa87432f9c2eb), namespace changed to `CritFPTAS.SC.Proj.Bridge` (K5-VERDICT §8 item 2,
-- LAYOUT-VERDICT §6.1; REUSE FIRST). Proof bodies unchanged.

/-!
# Probe 2, track LAYOUT, part 5: layout ⇒ `IsCritOccTree d b` (`Probe2LAYOUTBridge`)

Probe round 2, track LAYOUT.  Report: `reports/simplify/probe2/LAYOUT-lean.md`.  Outside the root;
imports `Probe2LAYOUTTree` and the round-1 probe module `ProbeK5Chain` (compiled into the private
farm; it imports the root module `SCAngSSM`).  Everything here is **proved** (no `sorry`).

This is the bridge lemma "layout D-5 ⇒ `IsCritOccTree d b`" that PROBE-SYNTHESIS §3.3 lists for
SC-PROJECTION, in the repaired form: test on `T⁰` (LA-2), then one-step promotions.

* `val t σ`: the critical forward value at the root of a slot tree, with pin values `σ` (indexed by
  the path from the root): `projection.md:19` "At pins use the assigned spin.  Even on a repeated
  pin this is an exact recursion".  `occ t σ γ` is the value at path `γ`.
* `isCritOccTree_of_noPinBelow`: if no pin lies at relative depth `< h` (the `I_h` convention of
  LA-3 / LR3), the values form an `IsCritOccTree (n+1) h`.
* `prom_sub`: promotions commute with taking subtrees along a path whose vertices have `mn ≥ 2`.
* **`layout_k5_bridge`**: let the chain roots `K5.node J (jL)`, `j < m`, of `T⁰` be regular (the test
  on `T⁰`), and let `T¹` be `T⁰` after promotions.  Then `q = occ T¹ σ` satisfies the three
  `q`-hypotheses of `K5.k5_tree_chain` at `l = mL`: the recursion along the chain, the sides
  `IsCritOccTree d b`, and the bottom `IsCritOccTree d b`.
* `layout_k5_chain`: composed with `K5.k5_tree_chain`, the K5 contraction
  `|q[] − q'[]| ≤ d^{−α mL}·|q(a) − q'(a)|` holds in the tree model for every hat expansion `q'`.
-/

namespace CritFPTAS.SC.Proj.Bridge

open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS CritFPTAS.SCAng

variable {n : ℕ}

/-- **The critical forward value at the root** (`projection.md:19`). -/
noncomputable def val : PTree n → (List (Fin (n + 1)) → ℝ) → ℝ
  | leaf, σ => σ []
  | node c, σ => fwdV (lamc (n + 1)) (fun i => val (c i) (fun δ => σ (i :: δ)))

/-- **The value at path `γ`** (`0` off the tree). -/
noncomputable def occ (t : PTree n) (σ : List (Fin (n + 1)) → ℝ) (γ : List (Fin (n + 1))) : ℝ :=
  match sub t γ with
  | some s => val s (fun δ => σ (γ ++ δ))
  | none => 0

lemma fwdV_mem01 {d : ℕ} {lam : ℝ} (hl : 0 ≤ lam) {q : Fin d → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    0 ≤ fwdV lam q ∧ fwdV lam q ≤ 1 := by
  unfold fwdV
  have hp : 0 ≤ ∏ i, (1 - q i) := Finset.prod_nonneg fun i _ => by linarith [(hq i).2]
  have hx : 0 ≤ lam * ∏ i, (1 - q i) := mul_nonneg hl hp
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

lemma val_mem (hd : 2 ≤ n + 1) : ∀ (t : PTree n) (σ : List (Fin (n + 1)) → ℝ),
    (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) → 0 ≤ val t σ ∧ val t σ ≤ 1
  | leaf, _, hσ => hσ []
  | node c, _, hσ => fwdV_mem01 (lamc_pos hd).le (fun i => val_mem hd (c i) _ (fun _ => hσ _))

lemma occ_mem (hd : 2 ≤ n + 1) (t : PTree n) {σ : List (Fin (n + 1)) → ℝ}
    (hσ : ∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) (γ : List (Fin (n + 1))) : 0 ≤ occ t σ γ ∧ occ t σ γ ≤ 1 := by
  unfold occ
  split
  · exact val_mem hd _ _ (fun _ => hσ _)
  · exact ⟨le_rfl, zero_le_one⟩

/-- At an interior vertex the values satisfy the critical recursion. -/
lemma occ_node {t : PTree n} {σ : List (Fin (n + 1)) → ℝ} {γ : List (Fin (n + 1))}
    {c : Fin (n + 1) → PTree n} (h : sub t γ = some (node c)) :
    occ t σ γ = fwdV (lamc (n + 1)) (fun i => occ t σ (γ ++ [i])) := by
  have hi : ∀ i, sub t (γ ++ [i]) = some (c i) := fun i => by
    rw [sub_append _ _ h, sub_cons, sub_nil]
  unfold occ
  rw [h]
  simp only [hi, val]
  congr 1
  funext i
  congr 1
  funext δ
  rw [List.append_assoc, List.singleton_append]

/-- Shifting to a subtree. -/
lemma occ_shift {t s : PTree n} {σ : List (Fin (n + 1)) → ℝ} {γ₀ : List (Fin (n + 1))}
    (h : sub t γ₀ = some s) :
    (fun δ => occ t σ (γ₀ ++ δ)) = occ s (fun δ => σ (γ₀ ++ δ)) := by
  funext δ
  unfold occ
  rw [sub_append _ _ h]
  split
  · congr 1; funext δ'; rw [List.append_assoc]
  · rfl

/-- **No pin at relative depth `< h` gives an `IsCritOccTree (n+1) h`** (the `I_h` convention of
LA-3 / LR3 equals the `IsCritOccTree` convention, `SCAngSSM.lean:493`). -/
theorem isCritOccTree_of_noPinBelow (hd : 2 ≤ n + 1) {h : ℕ} {t : PTree n}
    (ht : NoPinBelow h t) {σ : List (Fin (n + 1)) → ℝ} (hσ : ∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) :
    IsCritOccTree (n + 1) h (occ t σ) where
  recur γ hγ := by
    have hm := (noPinBelow_iff h t).1 ht
    obtain ⟨s, hs, hms⟩ := sub_of_le_mn (t := t) γ (by omega)
    obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ mn s)
    exact occ_node hs
  leaf_nonneg γ _ := (occ_mem hd t hσ γ).1
  leaf_le γ _ := (occ_mem hd t hσ γ).2

/-- **Promotions commute with subtrees** along a path all of whose vertices (prefixes) have
`mn ≥ 2` (so none is cut, `prom_node_of_two_le`). -/
theorem prom_sub : ∀ {t t₁ : PTree n} (p : List (Fin (n + 1))) {s : PTree n}, Prom t t₁ →
    sub t p = some s →
    (∀ k ≤ p.length, ∀ s', sub t (p.take k) = some s' → 2 ≤ mn s') →
    ∃ s₁, sub t₁ p = some s₁ ∧ Prom s s₁
  | t, t₁, [], s, hp, hs, _ => by
      rw [sub_nil] at hs; cases hs; exact ⟨t₁, sub_nil _, hp⟩
  | t, t₁, i :: p, s, hp, hs, hpre => by
      have h0 : 2 ≤ mn t := hpre 0 (by simp) t (by simp)
      obtain ⟨c, c', rfl, rfl, hcc⟩ := prom_node_of_two_le hp h0
      rw [sub_cons] at hs
      rw [sub_cons]
      refine prom_sub p (hcc i) hs (fun k hk s' hs' => ?_)
      have := hpre (k + 1) (by simp; omega) s' (by
        rw [List.take_succ_cons, sub_cons]; exact hs')
      exact this

lemma node_add (J : ℕ → Fin (n + 1)) (a r : ℕ) :
    K5.node J (a + r) = K5.node J a ++ (List.range' a r).map J := by
  unfold K5.node
  rw [← List.map_append, List.range_eq_range', List.range_eq_range']
  congr 1
  have := List.range'_append_1 (s := 0) (m := a) (n := r)
  rw [Nat.zero_add] at this
  exact this.symm

lemma node_take (J : ℕ → Fin (n + 1)) {k k' : ℕ} (h : k' ≤ k) :
    (K5.node J k).take k' = K5.node J k' := by
  unfold K5.node
  rw [← List.map_take, List.take_range, min_eq_left h]

lemma node_length (J : ℕ → Fin (n + 1)) (k : ℕ) : (K5.node J k).length = k := by
  simp [K5.node]

/-- **Margins along a chain of regular roots in `T⁰`**: every chain vertex at depth `≤ mL`, and
every side child of a chain vertex at depth `< mL`, has `mn ≥ b+2` (A LAYOUT (i), B (a)/(g)). -/
theorem chain_margin {L b m : ℕ} (hL : 1 ≤ L) {t : PTree n} (J : ℕ → Fin (n + 1))
    (hreg : ∀ j < m, ∃ s, sub t (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s) :
    (∀ k ≤ m * L, 0 < m → ∃ s, sub t (K5.node J k) = some s ∧ b + 2 ≤ mn s) ∧
    (∀ k < m * L, ∀ i, ∃ s, sub t (K5.node J k ++ [i]) = some s ∧ b + 2 ≤ mn s) := by
  -- a vertex at relative depth `r ≤ L` below a regular chain root keeps `mn ≥ b+2`
  have key : ∀ j < m, ∀ (rest : List (Fin (n + 1))), rest.length ≤ L →
      ∃ s, sub t (K5.node J (j * L) ++ rest) = some s ∧ b + 2 ≤ mn s := by
    intro j hj rest hr
    obtain ⟨sj, hsj, hreg⟩ := hreg j hj
    unfold PTree.IsRegular at hreg
    obtain ⟨s, hs, hms⟩ := sub_of_le_mn (t := sj) rest (by omega)
    exact ⟨s, by rw [sub_append _ _ hsj]; exact hs, by omega⟩
  constructor
  · intro k hk hm
    -- write `k = jL + r` with `j < m`, `r ≤ L`
    by_cases hkL : k = m * L
    · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      have e : k = j * L + L := by rw [hkL]; ring
      rw [e, node_add]
      exact key j (by omega) _ (by simp)
    · have hlt : k < m * L := lt_of_le_of_ne hk hkL
      have hj : k / L < m := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hlt
      have e : k = (k / L) * L + k % L := by
        have := Nat.div_add_mod k L; rw [mul_comm] at this; omega
      rw [e, node_add]
      exact key (k / L) hj _ (by simp; exact (Nat.mod_lt k (by omega)).le)
  · intro k hk i
    have hj : k / L < m := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact hk
    have e : k = (k / L) * L + k % L := by
      have := Nat.div_add_mod k L; rw [mul_comm] at this; omega
    rw [e, node_add, List.append_assoc]
    exact key (k / L) hj _ (by simp; exact Nat.mod_lt k (by omega))

/-- **The layout bridge to K5** (PROBE-SYNTHESIS §3.3 "Bridge lemma: layout D-5 ⇒
`IsCritOccTree d b`"; A §2.5 (iii)/(vi), B §3.2 (i)).  Let the chain roots `K5.node J (jL)`,
`j < m`, of `T⁰ = t` pass the layout test on `T⁰` (LA-2), let `T¹ = t₁` be `t` after one-step
promotions, and let `σ` be pin values in `[0,1]`.  Then `q = occ t₁ σ` satisfies, at `l = mL`, the
three `q`-hypotheses of `K5.k5_tree_chain`:
* the critical recursion at every chain vertex `K5.node J k`, `k < mL`;
* `IsCritOccTree (n+1) b` at every side child `K5.node J k ++ [i]`, `k < mL`, `i ≠ J k`;
* `IsCritOccTree (n+1) b` at the bottom `K5.node J (mL)`. -/
theorem layout_k5_bridge (hd : 2 ≤ n + 1) {L b m : ℕ} (hL : 1 ≤ L) (hm : 0 < m) {t t₁ : PTree n}
    (J : ℕ → Fin (n + 1))
    (hreg : ∀ j < m, ∃ s, sub t (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hp : Prom t t₁) {σ : List (Fin (n + 1)) → ℝ} (hσ : ∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) :
    (∀ k, k < m * L →
      occ t₁ σ (K5.node J k) = fwdV (lamc (n + 1)) (fun i => occ t₁ σ (K5.node J k ++ [i]))) ∧
    (∀ k, k < m * L → ∀ i, i ≠ J k →
      IsCritOccTree (n + 1) b (fun δ => occ t₁ σ (K5.node J k ++ [i] ++ δ))) ∧
    IsCritOccTree (n + 1) b (fun δ => occ t₁ σ (K5.node J (m * L) ++ δ)) := by
  obtain ⟨hchain, hside⟩ := chain_margin hL J hreg
  -- every prefix of a chain path has `mn ≥ 2` in `T⁰`
  have hpre_chain : ∀ k ≤ m * L, ∀ k' ≤ (K5.node J k).length, ∀ s',
      sub t ((K5.node J k).take k') = some s' → 2 ≤ mn s' := by
    intro k hk k' hk' s' hs'
    rw [node_length] at hk'
    rw [node_take J hk'] at hs'
    obtain ⟨s, hs, hms⟩ := hchain k' (by omega) hm
    rw [hs] at hs'; cases hs'; omega
  -- transport a `T⁰` vertex with margin `b+2` to `T¹`, losing at most one level
  have transport : ∀ (p : List (Fin (n + 1))) (s : PTree n), sub t p = some s → b + 2 ≤ mn s →
      (∀ k' ≤ p.length, ∀ s', sub t (p.take k') = some s' → 2 ≤ mn s') →
      ∃ s₁, sub t₁ p = some s₁ ∧ b + 1 ≤ mn s₁ := by
    intro p s hs hms hpre
    obtain ⟨s₁, hs₁, hp₁⟩ := prom_sub p hp hs hpre
    exact ⟨s₁, hs₁, by have := mn_le_prom hp₁; omega⟩
  refine ⟨fun k hk => ?_, fun k hk i _ => ?_, ?_⟩
  · obtain ⟨s, hs, hms⟩ := hchain k hk.le hm
    obtain ⟨s₁, hs₁, hm₁⟩ := transport _ s hs hms (hpre_chain k hk.le)
    obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ mn s₁)
    exact occ_node hs₁
  · obtain ⟨s, hs, hms⟩ := hside k hk i
    have hpre : ∀ k' ≤ (K5.node J k ++ [i]).length, ∀ s',
        sub t ((K5.node J k ++ [i]).take k') = some s' → 2 ≤ mn s' := by
      intro k' hk' s' hs'
      simp only [List.length_append, node_length, List.length_singleton] at hk'
      by_cases hk'' : k' ≤ k
      · rw [List.take_append_of_le_length (by rw [node_length]; exact hk'')] at hs'
        exact hpre_chain k hk.le k' (by rw [node_length]; exact hk'') s' hs'
      · have : k' = (K5.node J k ++ [i]).length := by
          simp only [List.length_append, node_length, List.length_singleton]; omega
        rw [this, List.take_length, hs] at hs'
        cases hs'; omega
    obtain ⟨s₁, hs₁, hm₁⟩ := transport _ s hs hms hpre
    rw [occ_shift hs₁]
    exact isCritOccTree_of_noPinBelow hd ((noPinBelow_iff _ _).2 (by omega))
      (fun γ => hσ _)
  · obtain ⟨s, hs, hms⟩ := hchain (m * L) le_rfl hm
    obtain ⟨s₁, hs₁, hm₁⟩ := transport _ s hs hms (hpre_chain (m * L) le_rfl)
    rw [occ_shift hs₁]
    exact isCritOccTree_of_noPinBelow hd ((noPinBelow_iff _ _).2 (by omega))
      (fun γ => hσ _)

/-- **The layout feeds round-1 `k5_tree_chain` verbatim** (composition check).  The constant `b₀`
comes from `k5_tree_chain` and depends on `(d, α)` only.  For every `b ≥ b₀`, every block length
`L` and every chain of `m` regular roots in `T⁰`, after promotions, the K5 contraction holds for
every recomputed expansion `q'` with the hat properties of `projection.md:68` (recursion along
the chain, agreement at the sides, `q'(a) ∈ I_b`). -/
theorem layout_k5_chain (hd : 2 ≤ n + 1) {α : ℝ} (hα : α < 1) :
    ∃ b₀ : ℕ, 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b → ∀ (L m : ℕ), 1 ≤ L → 0 < m →
      ∀ (t t₁ : PTree n) (J : ℕ → Fin (n + 1)),
      (∀ j < m, ∃ s, sub t (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s) →
      Prom t t₁ → ∀ (σ : List (Fin (n + 1)) → ℝ), (∀ γ, 0 ≤ σ γ ∧ σ γ ≤ 1) →
      ∀ q' : List (Fin (n + 1)) → ℝ,
      (∀ k, k < m * L →
        q' (K5.node J k) = fwdV (lamc (n + 1)) (fun i => q' (K5.node J k ++ [i]))) →
      (∀ k, k < m * L → ∀ i, i ≠ J k →
        occ t₁ σ (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
      q' (K5.node J (m * L)) ∈ sandI (n + 1) b →
      |occ t₁ σ [] - q' []| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α * (m * L : ℕ))) *
        |occ t₁ σ (K5.node J (m * L)) - q' (K5.node J (m * L))| := by
  obtain ⟨b₀, hb₀, h⟩ := K5.k5_tree_chain hd hα
  refine ⟨b₀, hb₀, fun b hb L m hL hm t t₁ J hreg hp σ hσ q' hq' hagree hsand => ?_⟩
  obtain ⟨h1, h2, h3⟩ := layout_k5_bridge hd hL hm J hreg hp hσ
  exact h b hb (m * L) J (occ t₁ σ) q' h1 hq' h2 hagree h3 hsand

end CritFPTAS.SC.Proj.Bridge
