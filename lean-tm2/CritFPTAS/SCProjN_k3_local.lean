import CritFPTAS.SCProjDefs

/-!
# SC-PROJECTION node proof: route locality (`SCProjNodes.lean:225`)
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
variable {n : ℕ}

private theorem val_eq {T : PTree n} {f g : Pos n → ℝ}
    (h : ∀ γ ∈ leaves T, f γ = g γ) : Bridge.val T f = Bridge.val T g := by
  induction T generalizing f g with
  | leaf => exact h [] (by simp [leaves])
  | node c ih =>
    unfold Bridge.val
    congr 1
    funext i
    apply ih
    intro γ hγ
    apply h (i :: γ)
    simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨i, γ, hγ, rfl⟩

private theorem mem_leaves_of_sub {T s : PTree n} {γ δ : Pos n}
    (hs : T.sub γ = some s) (hδ : δ ∈ leaves s) : γ ++ δ ∈ leaves T := by
  induction T generalizing γ s δ with
  | leaf =>
    cases γ with
    | nil =>
      rw [sub_nil] at hs
      cases hs
      simpa using hδ
    | cons i p => simp [sub] at hs
  | node c ih =>
    cases γ with
    | nil =>
      rw [sub_nil] at hs
      cases hs
      simpa using hδ
    | cons i p =>
      rw [sub_cons] at hs
      have h := ih i hs hδ
      simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨i, p ++ δ, h, by simp⟩

private theorem mem_leaves_cutAt {T : PTree n} {a δ : Pos n} (hδ : δ ∈ leaves (cutAt T a)) :
    δ = a ∨ δ ∈ leaves T := by
  induction T generalizing a δ with
  | leaf => cases a <;> simp_all [cutAt, leaves]
  | node c ih =>
    cases a with
    | nil =>
      simp [cutAt, leaves] at hδ
      subst δ
      exact Or.inl rfl
    | cons i p =>
      simp only [cutAt, leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hδ
      obtain ⟨j, δ', hδ', rfl⟩ := hδ
      by_cases hj : j = i
      · subst j
        rw [if_pos rfl] at hδ'
        rcases ih i hδ' with ha | hδ'
        · exact Or.inl (by simp [ha])
        · right
          simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨i, δ', hδ', rfl⟩
      · right
        simp only [if_neg hj] at hδ'
        simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨j, δ', hδ', rfl⟩

private theorem occ_eq {T : PTree n} {f g : Pos n → ℝ}
    (h : ∀ γ ∈ leaves T, f γ = g γ) : Bridge.occ T f = Bridge.occ T g := by
  funext γ
  unfold Bridge.occ
  split
  next s hs =>
    apply val_eq
    intro δ hδ
    exact h _ (mem_leaves_of_sub hs hδ)
  next => rfl

private theorem tv_eq {T : PTree n} {σ σ' : Pos n → Bool}
    (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) : tv T σ = tv T σ' := by
  unfold tv
  apply occ_eq
  intro γ hγ
  unfold sp
  rw [hpin γ hγ]

private theorem tvO_eq {T : PTree n} {σ σ' : Pos n → Bool}
    (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) (a : Pos n) (pa : ℝ) :
    tvO T σ a pa = tvO T σ' a pa := by
  unfold tvO
  apply occ_eq
  intro γ hγ
  rcases mem_leaves_cutAt hγ with rfl | hγ
  · simp
  · by_cases ha : γ = a <;> simp [ha, sp, hpin γ hγ]

private theorem tf_eq {T : PTree n} {σ σ' : Pos n → Bool}
    (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) (ov : Option (Pos n × ℝ)) :
    tf T σ ov = tf T σ' ov := by
  cases ov with
  | none => exact tv_eq hpin
  | some ap => exact tvO_eq hpin ap.1 ap.2

private theorem fullV_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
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

private theorem hK_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    {τ τ' : Pos n → Bool} (hτ : ∀ γ, γ.length = h + 1 → τ γ = τ' γ) (k : Fin (n + 1)) :
    hK h t τ k = hK h t τ' k := by
  unfold hK
  congr 2
  apply fullV_eq
  intro γ hγ
  rw [hτ (k :: γ) (by simp [hγ])]

private theorem blkA_eq {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜)
    {τ τ' : Pos n → Bool} (hτ : ∀ s, s.length = h → τ s = τ' s) (s : Pos n) :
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
      simp only [blkA, k2F, hK_eq h t hτ, hK_eq h t hu, ih _ hbranch]

private theorem blkC_eq (h : ℕ) (t : Pos n → ℝ) {σ σ' : Pos n → Bool}
    (hσ : ∀ γ, γ.length ≤ h → σ γ = σ' γ) (z : Pos n) :
    blkC (𝕜 := ℝ) h t σ z = blkC (𝕜 := ℝ) h t σ' z := by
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
  have hW : (fun I : hcΩ (tG n) (blkFree h σ') => blkW (𝕜 := ℝ) h t σ I.1) =
      (fun I => blkW (𝕜 := ℝ) h t σ' I.1) := by
    funext I
    unfold blkW
    rw [hspin]
    apply congrArg (fun x : ℝ => fullV h t - bK (blkSpin h σ' I.1 []) - x)
    apply Finset.sum_congr rfl
    intro s hs
    rw [blkA_eq h t (fun γ hγ => hl γ ((mem_leaves_full h γ).2 hγ)) s, hl s hs]
  rw [hW, hocc]

private theorem lastC_eq {s : PTree n} {σ σ' : Pos n → Bool}
    (hσ : ∀ γ ∈ nodes s ∪ leaves s, σ γ = σ' γ) (z : Pos n) :
    lastC s σ z = lastC s σ' z := by
  classical
  have hl : ∀ γ ∈ leaves s, σ γ = σ' γ := by
    intro γ hγ
    exact hσ γ (Finset.mem_union_right _ hγ)
  have hn : ∀ γ ∈ nodes s, σ γ = σ' γ := by
    intro γ hγ
    exact hσ γ (Finset.mem_union_left _ hγ)
  have hfree : lastFree s σ = lastFree s σ' := by
    ext γ
    simp only [lastFree, Finset.mem_filter]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro i
    by_cases hi : γ ++ [i] ∈ leaves s
    · rw [hl _ hi]
    · simp [hi]
  have hocc : (nodes s).filter (fun γ => σ γ = true) = (nodes s).filter (fun γ => σ' γ = true) := by
    ext γ
    by_cases hi : γ ∈ nodes s
    · simp [hi, hn γ hi]
    · simp [hi]
  have hspin (I : Finset (Pos n)) : lastSpin s σ I = lastSpin s σ' I := by
    funext γ
    unfold lastSpin
    by_cases hi : γ ∈ leaves s
    · simp [hi, hl γ hi]
    · simp [hi]
  have hval : Bridge.val s (sp σ) = Bridge.val s (sp σ') := by
    apply val_eq
    intro γ hγ
    unfold sp
    rw [hl γ hγ]
  unfold lastC
  rw [hfree]
  have hW : (fun I : hcΩ (tG n) (lastFree s σ') => (lastW s σ I.1 : ℝ)) =
      (fun I => (lastW s σ' I.1 : ℝ)) := by
    funext I
    unfold lastW
    rw [hval, hspin]
  rw [hW, hocc]

private theorem bA_eq (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool)
    {σ σ' : Pos n → Bool} (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) {r : Pos n}
    (hp : parS σu σ r = parS σu σ' r)
    (hσ : ∀ γ, γ.length = L → σ (r ++ γ) = σ' (r ++ γ)) (s : Pos n) :
    bA L T ov σu σ r s = bA L T ov σu σ' r s := by
  unfold bA
  rw [hp]
  split_ifs
  · rfl
  · rw [tf_eq hpin]
    apply blkA_eq
    intro γ hγ
    exact hσ γ hγ

private theorem bC_eq (L : ℕ) (T : PTree n) (ov : Option (Pos n × ℝ)) (σu : Bool)
    {σ σ' : Pos n → Bool} (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) {r : Pos n}
    (hp : parS σu σ r = parS σu σ' r)
    (hσ : ∀ γ, γ.length ≤ L → σ (r ++ γ) = σ' (r ++ γ)) (z : Pos n) :
    bC L T ov σu σ r z = bC L T ov σu σ' r z := by
  unfold bC
  rw [hp]
  split_ifs
  · rfl
  · rw [tf_eq hpin]
    apply blkC_eq
    intro γ hγ
    exact hσ γ hγ

private theorem lC_eq (T : PTree n) (σu : Bool) {σ σ' : Pos n → Bool} {r : Pos n}
    (hp : parS σu σ r = parS σu σ' r) {s : PTree n} (hs : T.sub r = some s)
    (hσ : ∀ γ ∈ nodes s ∪ leaves s, σ (r ++ γ) = σ' (r ++ γ)) (z : Pos n) :
    lC T σu σ r z = lC T σu σ' r z := by
  unfold lC
  rw [hp, hs]
  split_ifs
  · rfl
  · apply lastC_eq
    intro γ hγ
    exact hσ γ hγ

private theorem mem_blockPos_of_length_le {L : ℕ} {γ : Pos n} (hγ : γ.length ≤ L) :
    γ ∈ blockPos n L := by
  rw [blockPos, Finset.mem_union]
  by_cases h : γ.length = L
  · exact Or.inr ((mem_leaves_full L γ).2 h)
  · exact Or.inl ((mem_nodes_full L γ).2 (by omega))

private theorem dropLast_mem_expNb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (f : ℕ) {r z : Pos n} (hr : r <+: z) : r.dropLast ∈ expNb L T isReg (f + 1) r z := by
  simp [expNb, hr]

private theorem block_mem_expNb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (f : ℕ) {r z γ : Pos n} (hr : r <+: z) (hreg : isReg r = true) (hγ : γ ∈ blockPos n L) :
    r ++ γ ∈ expNb L T isReg (f + 1) r z := by
  simp only [expNb, if_pos hr, if_pos hreg, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
  exact Or.inr (Or.inl ⟨γ, hγ, rfl⟩)

private theorem rec_mem_expNb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (f : ℕ) {r z γ : Pos n} (hr : r <+: z) (hreg : isReg r = true)
    (hz : ¬ z.length < r.length + L)
    (hγ : γ ∈ expNb L T isReg f (z.take (r.length + L)) z) :
    γ ∈ expNb L T isReg (f + 1) r z := by
  simp only [expNb, if_pos hr, if_pos hreg, if_neg hz, Finset.mem_insert, Finset.mem_union]
  exact Or.inr (Or.inr hγ)

private theorem last_mem_expNb (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (f : ℕ) {r z γ : Pos n} (hr : r <+: z) (hreg : ¬ isReg r = true)
    {s : PTree n} (hs : T.sub r = some s) (hγ : γ ∈ nodes s ∪ leaves s) :
    r ++ γ ∈ expNb L T isReg (f + 1) r z := by
  simp only [expNb, if_pos hr, if_neg hreg, hs, Finset.mem_insert, Finset.mem_image]
  exact Or.inr ⟨γ, hγ, rfl⟩

private theorem expC_eq (L : ℕ) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) {σ σ' : Pos n → Bool}
    (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ) :
    ∀ (f : ℕ) (r z : Pos n), (∀ γ ∈ expNb L T isReg f r z, σ γ = σ' γ) →
      expC L T isReg ov σu σ f r z = expC L T isReg ov σu σ' f r z := by
  intro f
  induction f with
  | zero => intro r z hnb; rfl
  | succ f ih =>
    intro r z hnb
    by_cases hr : r <+: z
    · have hp : parS σu σ r = parS σu σ' r := by
        unfold parS
        split_ifs
        · rfl
        · exact hnb _ (dropLast_mem_expNb L T isReg f hr)
      by_cases hreg : isReg r = true
      · by_cases hz : z.length < r.length + L
        · simp only [expC, if_pos hr, if_pos hreg, if_pos hz]
          apply bC_eq L T ov σu hpin hp
          intro γ hγ
          apply hnb
          exact block_mem_expNb L T isReg f hr hreg (mem_blockPos_of_length_le hγ)
        · by_cases hov : ov.map Prod.fst = some (z.take (r.length + L))
          · simp [expC, hr, hreg, hz, hov]
          · simp only [expC, if_pos hr, if_pos hreg, if_neg hz, if_neg hov]
            apply congrArg₂ (· * ·)
            · apply bA_eq L T ov σu hpin hp
              intro γ hγ
              apply hnb
              exact block_mem_expNb L T isReg f hr hreg
                (mem_blockPos_of_length_le (le_of_eq hγ))
            · apply ih
              intro γ hγ
              apply hnb
              exact rec_mem_expNb L T isReg f hr hreg hz hγ
      · cases hs : T.sub r with
        | none => simp [expC, hr, hreg, lC, hp, hs]
        | some s =>
          simp only [expC, if_pos hr, if_neg hreg]
          apply lC_eq T σu hp hs
          intro γ hγ
          apply hnb
          exact last_mem_expNb L T isReg f hr hreg hs hγ
    · simp [expC, hr]

/-- `projection.md:50`: route coefficients depend only on pins and the declared route neighbourhood. -/
theorem k3_local_proof (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σu : Bool) (σ σ' : Pos n → Bool) (z : Pos n) (hpin : ∀ γ ∈ leaves T, σ γ = σ' γ)
    (hnb : ∀ γ ∈ k3Nb L T isReg z, σ γ = σ' γ) :
    k3C L T isReg ov σu σ z = k3C L T isReg ov σu σ' z := by
  unfold k3C
  split_ifs
  · apply expC_eq L T isReg ov σu hpin
    simpa [k3Nb] using hnb
  · rfl

end CritFPTAS.SC.Proj.N
