import CritFPTAS.SCProjDefs

/-!
# SC-PROJECTION node proofs: the encoding and easy nodes (`SCProjN_easy`)

Proves verbatim the frozen nodes `blk_occ_cfg`, `blkW_occ`, `blk_trD_bridge`, `blkA_omit`,
`k3C_occ_zero`, `prom_kills`, `k3Q_prod` of `SCProjNodes.lean` (namespace `CritFPTAS.SC.Proj.N`).
Imports only the sorry-free definition module `SCProjDefs`. Sorry-free.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N
open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson CritFPTAS.SC.Proj
variable {n : ℕ}

theorem blk_occ_cfg (h : ℕ) (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) :
    blkOcc h σ ∈ CritFPTAS.indepSets (tG n) (blkFree h σ) := by
  rw [mem_indepSets_iff]
  constructor
  · intro γ hγ
    simp only [blkOcc, Finset.mem_filter] at hγ
    simp only [blkFree, Finset.mem_filter]
    refine ⟨hγ.1, fun i ⟨_, hi⟩ => ?_⟩
    have := hσ.2 γ hγ.1 i hγ.2
    rw [this] at hi; exact Bool.false_ne_true hi
  · intro x hx y hy hxy
    simp only [blkOcc, Finset.mem_filter] at hx hy
    rcases hxy with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := hσ.2 x hx.1 i hx.2; rw [this] at hy; exact Bool.false_ne_true hy.2
    · have := hσ.2 y hy.1 i hy.2; rw [this] at hx; exact Bool.false_ne_true hx.2

theorem blkW_occ (h : ℕ) (t : Pos n → ℝ) (σ : Pos n → Bool) :
    blkW (𝕜 := ℝ) h t σ (blkOcc h σ) =
      (fullV (𝕜 := ℝ) h t - sp σ []) -
        ∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s * yT (t s) false σ s := by
  have hsp : ∀ γ : Pos n, γ.length ≤ h → blkSpin h σ (blkOcc h σ) γ = σ γ := by
    intro γ hγ
    unfold blkSpin
    by_cases hl : γ.length = h
    · rw [if_pos ((mem_leaves_full h γ).2 hl)]
    · rw [if_neg (fun hh => hl ((mem_leaves_full h γ).1 hh))]
      have hn : γ ∈ nodes (full h : PTree n) := (mem_nodes_full h γ).2 (by omega)
      simp only [blkOcc, Finset.mem_filter, hn, true_and]
      cases σ γ <;> rfl
  unfold blkW
  rw [hsp [] (Nat.zero_le _)]
  have hsum : ∑ s ∈ leaves (full h : PTree n),
      blkA (𝕜 := ℝ) h t σ s * (t s * (1 - bK (parS false (blkSpin h σ (blkOcc h σ)) s)) - bK (σ s)) =
      ∑ s ∈ leaves (full h : PTree n), blkA (𝕜 := ℝ) h t σ s * yT (t s) false σ s := by
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsl := (mem_leaves_full h s).1 hs
    have hpar : parS false (blkSpin h σ (blkOcc h σ)) s = parS false σ s := by
      unfold parS
      split_ifs with h0
      · rfl
      · exact hsp _ (by rw [List.length_dropLast]; omega)
    rw [hpar]
    simp [bK, yT, sp, bv]
  rw [hsum]
  simp [bK, sp, bv]

theorem blk_trD_bridge (h : ℕ) (σ : Pos n → Bool) (hσ : TFeas (full h) false σ) (c : Pos n → ℝ) :
    ∑ z ∈ blkFree h σ, hcD (tG n) (fun _ => lamc (n + 1)) z (blkOcc h σ) * c z =
      ∑ z ∈ nodes (full h : PTree n), trD false σ z * c z := by
  have hsub : blkFree h σ ⊆ nodes (full h : PTree n) := Finset.filter_subset _ _
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun z hz => ?_
    congr 1
    have hzn : z ∈ nodes (full h : PTree n) := hsub hz
    have hzl := (mem_nodes_full h z).1 hzn
    simp only [blkFree, Finset.mem_filter] at hz
    unfold hcD trD sp bv betaC parS
    -- the occupied-neighbour indicator
    have hocc : ∀ w : Pos n, w ∈ blkOcc h σ ↔ (w.length < h ∧ σ w = true) := by
      intro w; simp only [blkOcc, Finset.mem_filter, mem_nodes_full]
    have hzI : (z ∈ blkOcc h σ) ↔ σ z = true := by
      rw [hocc]; exact ⟨fun h' => h'.2, fun h' => ⟨hzl, h'⟩⟩
    have hA : (∀ w ∈ blkOcc h σ, ¬ (tG n).Adj z w) ↔
        ((z ≠ [] → σ z.dropLast = false) ∧ ∀ i : Fin (n + 1), σ (z ++ [i]) = false) := by
      constructor
      · intro hno
        refine ⟨fun hz0 => ?_, fun i => ?_⟩
        · cases hw : σ z.dropLast
          · rfl
          · exfalso
            apply hno z.dropLast ((hocc _).2 ⟨by rw [List.length_dropLast]; omega, hw⟩)
            right
            exact ⟨z.getLast hz0, (List.dropLast_append_getLast hz0).symm⟩
        · cases hw : σ (z ++ [i])
          · rfl
          · exfalso
            by_cases hl : (z ++ [i]).length < h
            · exact hno (z ++ [i]) ((hocc _).2 ⟨hl, hw⟩) (Or.inl ⟨i, rfl⟩)
            · have hleaf : z ++ [i] ∈ leaves (full h : PTree n) := by
                rw [mem_leaves_full]; simp at hl ⊢; omega
              exact hz.2 i ⟨hleaf, hw⟩
      · rintro ⟨hp, hc⟩ w hw hadj
        rw [hocc] at hw
        rcases hadj with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [hc i] at hw; exact Bool.false_ne_true hw.2
        · have := hp (by simp)
          rw [List.dropLast_concat] at this
          rw [this] at hw; exact Bool.false_ne_true hw.2
    have hprod : ∏ i : Fin (n + 1), (1 - (if σ (z ++ [i]) = true then (1 : ℝ) else 0)) =
        if ∀ i : Fin (n + 1), σ (z ++ [i]) = false then 1 else 0 := by
      split_ifs with hall
      · exact Finset.prod_eq_one fun i _ => by simp [hall i]
      · push_neg at hall
        obtain ⟨i, hi⟩ := hall
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp at hi; simp [hi])
    rw [hprod]
    have hpar' : (1 - (if (if z = [] then false else σ z.dropLast) = true then (1 : ℝ) else 0)) =
        if (z ≠ [] → σ z.dropLast = false) then 1 else 0 := by
      by_cases hz0 : z = []
      · simp [hz0]
      · cases hd : σ z.dropLast <;> simp [hz0, hd]
    rw [hpar']
    have hdec : (if ∀ w ∈ blkOcc h σ, ¬ (tG n).Adj z w then (1 : ℝ) else 0) =
        if ((z ≠ [] → σ z.dropLast = false) ∧ ∀ i : Fin (n + 1), σ (z ++ [i]) = false) then 1 else 0 :=
      if_congr hA rfl rfl
    rw [hdec]
    have hzI' : (if z ∈ blkOcc h σ then (1 : ℝ) else 0) = if σ z = true then 1 else 0 :=
      if_congr hzI rfl rfl
    rw [hzI']
    split_ifs <;> simp_all
  · intro z hzn hzf
    have hz' : ¬ ∀ i : Fin (n + 1), ¬ (z ++ [i] ∈ leaves (full h : PTree n) ∧ σ (z ++ [i]) = true) := by
      intro hh; exact hzf (Finset.mem_filter.2 ⟨hzn, hh⟩)
    push_neg at hz'
    obtain ⟨i, _, hi⟩ := hz'
    have hσz : σ z = false := by
      cases hc : σ z
      · rfl
      · have := hσ.2 z hzn i hc; rw [this] at hi; exact absurd hi (by simp)
    have hprod : ∏ j : Fin (n + 1), (1 - sp σ (z ++ [j])) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sp, bv, hi])
    unfold trD
    rw [hprod]
    simp [sp, bv, hσz]

theorem blkA_omit {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (t : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n)
    (b : Bool) : blkA h t (Function.update τ s b) s = blkA h t τ s := by
  induction h generalizing t τ s with
  | zero => simp [blkA]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s' =>
      simp only [blkA]
      have hch : (fun δ => Function.update τ (j :: s') b (j :: δ)) =
          Function.update (fun δ => τ (j :: δ)) s' b := by
        funext δ
        by_cases hδ : δ = s'
        · subst hδ; simp
        · rw [Function.update_of_ne (by simpa using hδ), Function.update_of_ne hδ]
      rw [hch, ih]
      congr 1
      unfold k2F
      have hk : ∀ k ∈ univ.filter (· < j), hK h t (Function.update τ (j :: s') b) k = hK h t τ k := by
        intro k hk
        have hkj : k ≠ j := ne_of_lt (Finset.mem_filter.1 hk).2
        unfold hK
        congr 3
        funext δ
        rw [Function.update_of_ne (by simp [hkj])]
      rw [Finset.prod_congr rfl hk, Function.update_idem]

theorem k3C_occ_zero (L : ℕ) (T : PTree n) (isReg : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (σ : Pos n → Bool) (z : Pos n) : k3C L T isReg ov true σ z = 0 := by
  unfold k3C
  split_ifs
  · simp only [expC, List.nil_prefix, if_true, List.length_nil, zero_add, List.drop_zero]
    have hb : ∀ γ, bC L T ov true σ [] γ = 0 := fun γ => by simp [bC, parS]
    have ha : ∀ γ, bA L T ov true σ [] γ = 0 := fun γ => by simp [bA, parS]
    have hl : ∀ γ, lC T true σ [] γ = 0 := fun γ => by simp [lC, parS]
    split_ifs <;> simp [hb, ha, hl]
  · rfl

theorem prom_kills (T : PTree n) (st : Pos n → Bool) (e : Pos n) (he : e ∈ leaves T)
    (hne : e ≠ []) (hst : st e = true) : e.dropLast ∉ nodes (promAt T st) := by
  induction T generalizing st e with
  | leaf => simp [leaves] at he; exact absurd he hne
  | node c ih =>
    simp only [leaves, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at he
    obtain ⟨i, e', he', rfl⟩ := he
    unfold promAt
    split_ifs with hcut
    · simp [nodes]
    · by_cases he'0 : e' = []
      · subst he'0
        exfalso; apply hcut
        refine ⟨i, ?_, hst⟩
        cases hci : c i with
        | leaf => rfl
        | node c' => rw [hci] at he'; simp [leaves] at he'
      · have hd : (i :: e').dropLast = i :: e'.dropLast := by
          cases e' with
          | nil => exact absurd rfl he'0
          | cons x xs => simp [List.dropLast]
        rw [hd]
        simp only [nodes, Finset.mem_insert, List.cons_ne_nil, false_or, Finset.mem_biUnion,
          Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, not_exists, not_and]
        intro j γ hγ hj hγe
        subst hj; subst hγe
        exact ih j (fun δ => st (j :: δ)) e' he' he'0 hst hγ

theorem k3Q_prod (L : ℕ) (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (a : Pos n) (m : ℕ)
    (hm : a.length = m * L) (hreg : ∀ k < m, isReg (a.take (k * L)) = true) :
    k3Q L T isReg ov σu σ a =
      ∏ k ∈ range m, bA L T ov σu σ (a.take (k * L)) ((a.take ((k + 1) * L)).drop (k * L)) := by
  have key : ∀ d j f : ℕ, j + d = m → d + 1 ≤ f →
      expQ L T isReg ov σu σ f (a.take (j * L)) a =
        ∏ k ∈ Finset.Ico j m, bA L T ov σu σ (a.take (k * L)) ((a.take ((k + 1) * L)).drop (k * L)) := by
    intro d
    induction d with
    | zero =>
      intro j f hj hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have : a.take (j * L) = a := List.take_of_length_le (by rw [hm, ← hj]; simp)
      rw [this]
      simp [expQ, ← hj]
    | succ d ih =>
      intro j f hj hf
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hjm : j < m := by omega
      have hlen : (a.take (j * L)).length = j * L := by
        rw [List.length_take, hm]; exact min_eq_left (Nat.mul_le_mul_right L hjm.le)
      have hne : a.take (j * L) ≠ a := by
        intro he
        have := congrArg List.length he
        rw [hlen, hm] at this
        have : j * L < m * L := Nat.mul_lt_mul_of_pos_right hjm (by omega)
        omega
      have hcond : a.take (j * L) <+: a ∧ isReg (a.take (j * L)) = true ∧
          (a.take (j * L)).length + L ≤ a.length := by
        refine ⟨List.take_prefix _ _, hreg j hjm, ?_⟩
        rw [hlen, hm]
        have : (j + 1) * L ≤ m * L := Nat.mul_le_mul_right L hjm
        nlinarith
      have hnext : a.take ((a.take (j * L)).length + L) = a.take ((j + 1) * L) := by
        rw [hlen]; congr 1; ring
      rw [expQ, if_neg hne, if_pos hcond, hnext, hlen, ih (j + 1) f' (by omega) (by omega),
        Finset.prod_eq_prod_Ico_succ_bot hjm]
  unfold k3Q
  have := key m 0 (a.length + 1) (by omega) (by rw [hm]; nlinarith)
  have h0 : a.take (0 * L) = [] := by simp
  rw [h0] at this
  rw [Finset.range_eq_Ico]
  exact this

end CritFPTAS.SC.Proj.N
