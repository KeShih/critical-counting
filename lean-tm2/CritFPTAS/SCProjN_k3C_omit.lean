import CritFPTAS.SCProjN_blkC_omit
import CritFPTAS.SCProjN_easy

/-!
# SC-PROJECTION node proof: route coefficient omission
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
variable {n : ℕ}

private theorem not_leaf_of_mem_nodes {T : PTree n} {z : Pos n} (hz : z ∈ nodes T) :
    z ∉ leaves T := by
  induction T generalizing z with
  | leaf => simp [nodes] at hz
  | node c ih =>
    simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hz
    simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    rintro ⟨i, γ, hγ, rfl⟩
    rcases hz with h | ⟨j, δ, hδ, hEq⟩
    · cases h
    · cases hEq
      exact ih i hδ hγ

private theorem eq_cutAt_of_mem_nodes {T : PTree n} {z a : Pos n} (hz : z ∈ nodes T)
    (hzc : z ∈ leaves (cutAt T a)) : z = a := by
  induction T generalizing z a with
  | leaf => simp [nodes] at hz
  | node c ih =>
    cases a with
    | nil =>
      simp only [cutAt, leaves, Finset.mem_singleton] at hzc
      exact hzc
    | cons i a =>
      cases z with
      | nil => simp [cutAt, leaves] at hzc
      | cons j z =>
        simp only [nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at hz
        rcases hz with h | ⟨k, δ, hδ, hEq⟩
        · cases h
        · cases hEq
          simp only [cutAt, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image] at hzc
          obtain ⟨k, γ, hγ, hEq⟩ := hzc
          cases hEq
          by_cases hji : j = i
          · subst j
            have hγ' : z ∈ leaves (cutAt (c i) a) := by simpa using hγ
            exact congrArg (List.cons i) (ih i hδ hγ')
          · simp only [if_neg hji] at hγ
            exact (not_leaf_of_mem_nodes hδ hγ).elim

private theorem val_congr (T : PTree n) (σ τ : Pos n → ℝ)
    (h : ∀ γ, γ ∈ leaves T → σ γ = τ γ) : Bridge.val T σ = Bridge.val T τ := by
  induction T generalizing σ τ with
  | leaf => exact h [] (by simp [leaves])
  | node c ih =>
    simp only [Bridge.val]
    congr 1
    funext i
    apply ih i
    intro γ hγ
    exact h (i :: γ) (by
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, γ, hγ, rfl⟩)

private theorem occ_congr (T : PTree n) (σ τ : Pos n → ℝ)
    (h : ∀ γ, γ ∈ leaves T → σ γ = τ γ) (γ : Pos n) :
    Bridge.occ T σ γ = Bridge.occ T τ γ := by
  induction T generalizing σ τ γ with
  | leaf =>
    cases γ with
    | nil => exact h [] (by simp [leaves])
    | cons i γ => rfl
  | node c ih =>
    cases γ with
    | nil =>
      simp only [Bridge.occ, sub_nil]
      apply val_congr
      intro δ hδ
      simpa using h δ hδ
    | cons i γ =>
      change Bridge.occ (c i) (fun δ => σ (i :: δ)) γ =
        Bridge.occ (c i) (fun δ => τ (i :: δ)) γ
      apply ih i
      intro δ hδ
      exact h (i :: δ) (by
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨i, δ, hδ, rfl⟩)

private theorem tv_update (T : PTree n) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T)
    (b : Bool) : tv T (Function.update σ z b) = tv T σ := by
  funext γ
  apply occ_congr
  intro δ hδ
  unfold sp
  rw [Function.update_of_ne]
  intro h
  subst δ
  exact not_leaf_of_mem_nodes hz hδ

private theorem tvO_update (T : PTree n) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T)
    (a : Pos n) (pa : ℝ) (b : Bool) :
    tvO T (Function.update σ z b) a pa = tvO T σ a pa := by
  funext γ
  apply occ_congr
  intro δ hδ
  by_cases hδa : δ = a
  · simp [hδa]
  · have hδz : δ ≠ z := by
      intro h
      subst δ
      exact hδa (eq_cutAt_of_mem_nodes hz hδ)
    simp [hδa, sp, Function.update_of_ne hδz]

private theorem tf_update (T : PTree n) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T)
    (ov : Option (Pos n × ℝ)) (b : Bool) :
    tf T (Function.update σ z b) ov = tf T σ ov := by
  cases ov with
  | none => exact tv_update T σ z hz b
  | some v => exact tvO_update T σ z hz v.1 v.2 b

private theorem update_append {r z : Pos n} (hr : r <+: z) (σ : Pos n → Bool) (b : Bool) :
    (fun γ => Function.update σ z b (r ++ γ)) =
      Function.update (fun γ => σ (r ++ γ)) (z.drop r.length) b := by
  obtain ⟨t, rfl⟩ := hr
  simp only [List.drop_left]
  funext γ
  by_cases hγ : γ = t
  · subst γ
    simp
  · rw [Function.update_of_ne hγ, Function.update_of_ne]
    intro h
    apply hγ
    exact List.append_cancel_left h

private theorem parS_update {r z : Pos n} (hr : r <+: z) (σu : Bool) (σ : Pos n → Bool)
    (b : Bool) : parS σu (Function.update σ z b) r = parS σu σ r := by
  unfold parS
  split_ifs with hr0
  · rfl
  · rw [Function.update_of_ne]
    intro h
    have hlen := congrArg List.length h
    rw [List.length_dropLast] at hlen
    have hle := hr.length_le
    have hrpos : 0 < r.length := by
      cases r with
      | nil => exact (hr0 rfl).elim
      | cons => simp
    omega

private theorem mem_nodes_append_drop {T : PTree n} {r t : Pos n} {s : PTree n}
    (hs : sub T r = some s) (hz : r ++ t ∈ nodes T) : t ∈ nodes s := by
  induction r generalizing T with
  | nil =>
    rw [sub_nil] at hs
    cases hs
    simpa using hz
  | cons i r ih =>
    cases T with
    | leaf => simp [nodes] at hz
    | node c =>
      simp only [List.cons_append, nodes, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image] at hz
      rcases hz with h | ⟨j, γ, hγ, hEq⟩
      · cases h
      · cases hEq
        exact ih hs hγ

/-- `projection.md:46`: the last-piece finite difference omits its tested interior spin. -/
private theorem lastC_omit (s : PTree n) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes s)
    (b : Bool) : lastC s (Function.update σ z b) z = lastC s σ z := by
  classical
  have hleaf : ∀ γ ∈ leaves s, Function.update σ z b γ = σ γ := by
    intro γ hγ
    apply Function.update_of_ne
    intro h
    subst γ
    exact not_leaf_of_mem_nodes hz hγ
  have hfree : lastFree s (Function.update σ z b) = lastFree s σ := by
    ext γ
    simp only [lastFree, Finset.mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    by_cases hl : γ ++ [i] ∈ leaves s
    · rw [hleaf _ hl]
    · simp [hl]
  have hspin (I : Finset (Pos n)) :
      lastSpin s (Function.update σ z b) I = lastSpin s σ I := by
    funext γ
    unfold lastSpin
    by_cases hl : γ ∈ leaves s
    · rw [if_pos hl, if_pos hl, hleaf γ hl]
    · simp [hl]
  have herase : ((nodes s).filter fun γ => Function.update σ z b γ = true).erase z =
      ((nodes s).filter fun γ => σ γ = true).erase z := by
    ext γ
    by_cases hγ : γ = z
    · simp [hγ]
    · simp [hγ]
  have hval : Bridge.val s (sp (Function.update σ z b)) = Bridge.val s (sp σ) := by
    apply val_congr
    intro γ hγ
    unfold sp
    rw [hleaf γ hγ]
  have hW : lastW s (Function.update σ z b) = lastW s σ := by
    funext I
    unfold lastW
    rw [hval, hspin]
  unfold lastC
  rw [hfree, hW]
  unfold poisC
  rw [herase]

private theorem fullV_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
    (hxy : ∀ s, s.length = h → x s = y s) : fullV h x = fullV h y := by
  induction h generalizing x y with
  | zero => simpa only [fullV] using hxy ([] : Pos n) rfl
  | succ h ih =>
    unfold fullV
    apply congrArg (fun q : Fin (n + 1) → 𝕜 => psiK (n := n) (𝕜 := 𝕜) q)
    funext i
    apply ih
    intro s hs
    exact hxy (i :: s) (by simp [hs])

private theorem hK_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (u u' : Pos n → Bool) (hu : ∀ γ, γ.length = h + 1 → u γ = u' γ) (k : Fin (n + 1)) :
    hK h t u k = hK h t u' k := by
  unfold hK
  have heq : fullV h (fun δ => bK (𝕜 := 𝕜) (u (k :: δ))) =
      fullV h (fun δ => bK (𝕜 := 𝕜) (u' (k :: δ))) := by
    apply fullV_congr_shell
    intro γ hγ
    rw [hu (k :: γ) (by simp [hγ])]
  rw [heq]

private theorem blkA_congr_shell {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    (τ τ' : Pos n → Bool) (hτ : ∀ s, s.length = h → τ s = τ' s) (s : Pos n) :
    blkA h t τ s = blkA h t τ' s := by
  induction h generalizing t τ τ' s with
  | zero => simp [blkA]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s =>
      have hbranch : ∀ γ, γ.length = h → τ (j :: γ) = τ' (j :: γ) := by
        intro γ hγ
        exact hτ (j :: γ) (by simp [hγ])
      have hu : ∀ γ, γ.length = h + 1 →
          Function.update τ (j :: s) true γ = Function.update τ' (j :: s) true γ := by
        intro γ hγ
        by_cases hks : γ = j :: s
        · simp [hks]
        · rw [Function.update_of_ne hks, Function.update_of_ne hks, hτ γ hγ]
      simp only [blkA, k2F, hK_congr_shell h t _ _ hτ,
        hK_congr_shell h t _ _ hu, ih _ _ _ hbranch]

private theorem bC_update (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T) (b : Bool) {r : Pos n}
    (hr : r <+: z) (hlen : z.length < r.length + L) :
    bC L T ov σu (Function.update σ z b) r (z.drop r.length) =
      bC L T ov σu σ r (z.drop r.length) := by
  have hpar := parS_update hr σu σ b
  have hupd := update_append hr σ b
  have htf : (fun γ => tf T (Function.update σ z b) ov (r ++ γ)) =
      (fun γ => tf T σ ov (r ++ γ)) := by rw [tf_update T σ z hz ov b]
  have hdrop : (z.drop r.length).length < L := by
    rw [List.length_drop]
    have hle := hr.length_le
    omega
  unfold bC
  rw [hpar]
  split_ifs with hp
  · rfl
  · rw [htf, hupd]
    apply blkC_omit_proof
    rw [mem_leaves_full]
    exact Nat.ne_of_lt hdrop

private theorem bA_update (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool)
    (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T) (b : Bool) {r : Pos n}
    (hr : r <+: z) (hlen : r.length + L ≤ z.length) :
    bA L T ov σu (Function.update σ z b) r ((z.take (r.length + L)).drop r.length) =
      bA L T ov σu σ r ((z.take (r.length + L)).drop r.length) := by
  have hpar := parS_update hr σu σ b
  have hupd := update_append hr σ b
  have htf : (fun γ => tf T (Function.update σ z b) ov (r ++ γ)) =
      (fun γ => tf T σ ov (r ++ γ)) := by rw [tf_update T σ z hz ov b]
  unfold bA
  rw [hpar]
  split_ifs with hp
  · rfl
  · rw [htf]
    by_cases heq : r.length + L = z.length
    · rw [List.take_of_length_le (by omega), hupd]
      apply blkA_omit
    · apply blkA_congr_shell
      intro γ hγ
      rw [Function.update_of_ne]
      intro h
      have hlength := congrArg List.length h
      simp only [List.length_append, hγ] at hlength
      omega

private theorem lC_update (T : PTree n) (σu : Bool) (σ : Pos n → Bool) (z : Pos n)
    (hz : z ∈ nodes T) (b : Bool) {r : Pos n} (hr : r <+: z) :
    lC T σu (Function.update σ z b) r (z.drop r.length) =
      lC T σu σ r (z.drop r.length) := by
  obtain ⟨t, rfl⟩ := hr
  simp only [List.drop_left]
  have hpar := parS_update (List.prefix_append r t) σu σ b
  have hupd := update_append (List.prefix_append r t) σ b
  unfold lC
  rw [hpar]
  split_ifs with hp
  · rfl
  · cases hs : sub T r with
    | none => rfl
    | some s =>
      rw [hupd]
      simpa using (lastC_omit s (fun δ => σ (r ++ δ)) t (mem_nodes_append_drop hs hz) b)

private theorem expC_update (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T)
    (b : Bool) (f : ℕ) (r : Pos n) :
    expC L T isReg ov σu (Function.update σ z b) f r z = expC L T isReg ov σu σ f r z := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    simp only [expC]
    split_ifs with hr hreg hlen hov
    · exact bC_update L T ov σu σ z hz b hr hlen
    · rfl
    · rw [bA_update L T ov σu σ z hz b hr (Nat.le_of_not_gt hlen), ih]
    · exact lC_update T σu σ z hz b hr
    · rfl

/-- `projection.md:50`: the route coefficient omits the spin at its residual site. -/
theorem k3C_omit_proof (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ : Pos n → Bool) (z : Pos n) (hz : z ∈ nodes T) (b : Bool) :
    k3C L T isReg ov σu (Function.update σ z b) z = k3C L T isReg ov σu σ z := by
  unfold k3C
  rw [if_pos hz, if_pos hz]
  exact expC_update L T isReg ov σu σ z hz b (z.length + 1) []

end CritFPTAS.SC.Proj.N
