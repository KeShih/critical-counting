import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjLayout
import CritFPTAS.SCProjN_k4c_reach
import CritFPTAS.SCProjN_layout_k5_short
import CritFPTAS.SCProjN_shell_in_sand

/-!
# Node `k6_switch` (`SCProjNodes.lean:659`; `projection.md:83–91`)

Remaining hypothesis: `hfirst`, the frozen node `k6_first` (`SCProjNodes.lean:639`), applied to shifted actual trees.
-/

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

/-! ### `d^{-x}` arithmetic -/

private lemma k6s_d_ge_one (hd : 2 ≤ n + 1) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
  exact_mod_cast (by omega : 1 ≤ n + 1)

private lemma k6s_dpow_add (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  rw [neg_add, Real.rpow_add (by positivity)]

private lemma k6s_dpow_anti (hd : 2 ≤ n + 1) {x y : ℝ} (h : x ≤ y) : dpow n y ≤ dpow n x := by
  unfold dpow
  exact Real.rpow_le_rpow_of_exponent_le (k6s_d_ge_one hd) (by linarith)

private lemma k6s_dpow_pos (x : ℝ) : 0 < dpow n x := by
  unfold dpow; positivity

/-- `x d^{-εx}` is bounded for `ε > 0`. -/
private lemma k6s_poly (hd : 2 ≤ n + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → x * dpow n (ε * x) ≤ C := by
  have hd1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 1)
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos hd1
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  refine ⟨1 / (ε * Real.log ((n + 1 : ℕ) : ℝ)), by positivity, fun x hx => ?_⟩
  have hpos : 0 < ((n + 1 : ℕ) : ℝ) ^ (ε * x) := Real.rpow_pos_of_pos hd0 _
  have key : x * (ε * Real.log ((n + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (ε * x) := by
    rw [Real.rpow_def_of_pos hd0]
    have := Real.add_one_le_exp (Real.log ((n + 1 : ℕ) : ℝ) * (ε * x))
    nlinarith
  unfold dpow
  rw [Real.rpow_neg hd0.le, ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
  linarith

/-! ### Union lengths -/

private lemma k6s_routeE_card (z : Pos n) : (routeE z).card = z.length := by
  unfold routeE
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have h := congrArg List.length hij
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  simp only [List.length_take] at h
  omega

private lemma k6s_routeE_mono {p z : Pos n} (h : p <+: z) : routeE p ⊆ routeE z := by
  intro x hx
  unfold routeE at hx ⊢
  simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
  obtain ⟨k, hk, rfl⟩ := hx
  refine ⟨k, lt_of_lt_of_le hk h.length_le, ?_⟩
  rw [List.prefix_iff_eq_take.mp h, List.take_take, min_eq_left (by omega)]

private lemma k6s_unionLen_two (z a : Pos n) : unionLen [z, a] = (routeE z ∪ routeE a).card := by
  simp [unionLen]

private lemma k6s_unionLen_ge_left (z a : Pos n) : z.length ≤ unionLen [z, a] := by
  rw [k6s_unionLen_two, ← k6s_routeE_card z]
  exact Finset.card_le_card Finset.subset_union_left

private lemma k6s_unionLen_ge_right (z a : Pos n) : a.length ≤ unionLen [z, a] := by
  rw [k6s_unionLen_two, ← k6s_routeE_card a]
  exact Finset.card_le_card Finset.subset_union_right

private lemma k6s_unionLen_le {p z a : Pos n} (hz : p <+: z) (ha : p <+: a) :
    unionLen [z, a] + p.length ≤ z.length + a.length := by
  rw [k6s_unionLen_two]
  have h1 := Finset.card_union_add_card_inter (routeE z) (routeE a)
  have h2 : (routeE p).card ≤ (routeE z ∩ routeE a).card :=
    Finset.card_le_card (Finset.subset_inter (k6s_routeE_mono hz) (k6s_routeE_mono ha))
  rw [k6s_routeE_card] at h2
  rw [k6s_routeE_card, k6s_routeE_card] at h1
  omega

/-! ### Tree positions -/

private lemma k6s_sub_append_eq : ∀ (T : PTree n) (p q : Pos n),
    T.sub (p ++ q) = (T.sub p).bind (fun s => s.sub q)
  | T, [], q => by simp
  | leaf, _ :: _, q => by simp [PTree.sub]
  | node c, i :: p, q => by
      rw [List.cons_append, sub_cons, sub_cons]
      exact k6s_sub_append_eq (c i) p q

private lemma k6s_mem_nodes_iff : ∀ (T : PTree n) (γ : Pos n),
    γ ∈ nodes T ↔ ∃ c, T.sub γ = some (node c)
  | leaf, γ => by cases γ <;> simp [nodes, PTree.sub]
  | node c, [] => by simp [nodes]
  | node c, i :: γ => by
      rw [sub_cons, ← k6s_mem_nodes_iff (c i) γ]
      simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq]
      constructor
      · rintro ⟨j, x, hx, rfl, rfl⟩; exact hx
      · intro h; exact ⟨i, γ, h, rfl, rfl⟩

private lemma k6s_nodes_shift {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T') (γ : Pos n) :
    γ ∈ nodes T' ↔ r ++ γ ∈ nodes T := by
  rw [k6s_mem_nodes_iff, k6s_mem_nodes_iff, sub_append _ _ hr]

private lemma k6s_sub_of_prefix_node {T : PTree n} {r z : Pos n} (hz : z ∈ nodes T) (hr : r <+: z) :
    ∃ s, T.sub r = some s := by
  obtain ⟨c, hc⟩ := (k6s_mem_nodes_iff T z).1 hz
  obtain ⟨t, rfl⟩ := hr
  rw [k6s_sub_append_eq] at hc
  cases h : T.sub r with
  | none => rw [h] at hc; simp at hc
  | some s => exact ⟨s, rfl⟩

private lemma k6s_parent_node {T s : PTree n} {p : Pos n} {i : Fin (n + 1)}
    (h : T.sub (p ++ [i]) = some s) : p ∈ nodes T := by
  rw [k6s_mem_nodes_iff]
  rw [k6s_sub_append_eq] at h
  cases hp : T.sub p with
  | none => rw [hp] at h; simp at h
  | some t =>
      rw [hp] at h
      cases t with
      | leaf => simp [PTree.sub] at h
      | node c => exact ⟨c, rfl⟩

private lemma k6s_parS_shift (σu : Bool) (σ : Pos n → Bool) (r q : Pos n) :
    parS σu σ (r ++ q) = parS (parS σu σ r) (fun δ => σ (r ++ δ)) q := by
  by_cases hq : q = []
  · subst hq; simp [parS]
  · have hrq : r ++ q ≠ [] := by simp [hq]
    simp only [parS, if_neg hrq, if_neg hq, List.dropLast_append_of_ne_nil hq]

private lemma k6s_tfeas_shift {T T' : PTree n} {σu : Bool} {σ : Pos n → Bool} {r : Pos n}
    (hσ : TFeas T σu σ) (hr : T.sub r = some T') :
    TFeas T' (parS σu σ r) (fun δ => σ (r ++ δ)) := by
  refine ⟨fun hp => ?_, fun γ hγ i hγσ => ?_⟩
  · by_cases hr0 : r = []
    · subst hr0
      simp only [parS, if_true] at hp
      simpa using hσ.1 hp
    · simp only [parS, if_neg hr0] at hp
      have hdl := List.dropLast_append_getLast hr0
      have hpar : r.dropLast ∈ nodes T := by
        rw [← hdl] at hr
        exact k6s_parent_node hr
      have := hσ.2 _ hpar (r.getLast hr0) hp
      rw [hdl] at this
      simpa using this
  · have hmem := (k6s_nodes_shift hr γ).1 hγ
    have := hσ.2 _ hmem i hγσ
    simpa [List.append_assoc] using this

/-! ### Recalculated values off the ancestors of `a` (cf. `SCProjN_k5_chain.lean:73`) -/

private lemma k6s_occ_cutAt_incomp {T : PTree n} {base : Pos n → ℝ} {a r : Pos n} {pa : ℝ}
    (hra : ¬ r <+: a) (har : ¬ a <+: r) :
    Bridge.occ (cutAt T a) (fun δ => if δ = a then pa else base δ) r = Bridge.occ T base r := by
  induction T generalizing a r base with
  | leaf =>
      cases r with
      | nil => exact absurd List.nil_prefix hra
      | cons i r => cases a <;> rfl
  | node c ih =>
      cases r with
      | nil => exact absurd List.nil_prefix hra
      | cons i r =>
          cases a with
          | nil => exact absurd List.nil_prefix har
          | cons j a =>
              by_cases hij : i = j
              · subst j
                simpa only [cutAt, Bridge.occ, PTree.sub, if_pos, List.cons_append,
                  List.cons.injEq, true_and] using
                  ih i (a := a) (r := r) (base := fun δ => base (i :: δ))
                    (fun h => hra (List.cons_prefix_cons.2 ⟨rfl, h⟩))
                    (fun h => har (List.cons_prefix_cons.2 ⟨rfl, h⟩))
              · simp [cutAt, Bridge.occ, PTree.sub, hij]

private lemma k6s_tvO_incomp (T : PTree n) (σ : Pos n → Bool) {a r : Pos n} (pa : ℝ)
    (hra : ¬ r <+: a) (har : ¬ a <+: r) : tvO T σ a pa r = tv T σ r :=
  k6s_occ_cutAt_incomp hra har

/-- Two prefixes of one list are comparable. -/
private lemma k6s_comparable {x y z : Pos n} (hx : x <+: z) (hy : y <+: z) : x <+: y ∨ y <+: x := by
  rcases le_total x.length y.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le hx hy h)
  · exact Or.inr (List.prefix_of_prefix_length_le hy hx h)

private lemma k6s_incomp_append {r a : Pos n} (hra : ¬ r <+: a) (har : ¬ a <+: r) (γ : Pos n) :
    ¬ (r ++ γ) <+: a ∧ ¬ a <+: (r ++ γ) := by
  refine ⟨fun h => hra ((List.prefix_append r γ).trans h), fun h => ?_⟩
  rcases k6s_comparable h (List.prefix_append r γ) with h1 | h1
  · exact har h1
  · exact hra h1

/-! ### Block coefficients depend on the inputs only through the shell -/

private lemma k6s_fullV_congr {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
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

private lemma k6s_blkA_congr {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
    (hxy : ∀ s, s.length = h → x s = y s) (τ : Pos n → Bool) (s : Pos n) :
    blkA h x τ s = blkA h y τ s := by
  induction h generalizing x y τ s with
  | zero => simp [blkA]
  | succ h ih =>
    cases s with
    | nil => simp [blkA]
    | cons j s =>
      have hbr : ∀ k : Fin (n + 1), ∀ γ : Pos n, γ.length = h → x (k :: γ) = y (k :: γ) :=
        fun k γ hγ => hxy (k :: γ) (by simp [hγ])
      have hV1 : fullV (h + 1) x = fullV (h + 1) y := k6s_fullV_congr (h + 1) x y hxy
      have hVk : ∀ k : Fin (n + 1), fullV h (fun δ => x (k :: δ)) = fullV h (fun δ => y (k :: δ)) :=
        fun k => k6s_fullV_congr h _ _ (hbr k)
      have hH : ∀ (u : Pos n → Bool) (k : Fin (n + 1)), hK h x u k = hK h y u k := by
        intro u k; unfold hK; rw [hVk k]
      simp only [blkA, k2F, hV1, hVk, hH, ih (fun δ => x (j :: δ)) (fun δ => y (j :: δ)) (hbr j)]

private lemma k6s_blkC_congr (h : ℕ) (x y : Pos n → ℝ)
    (hxy : ∀ s, s.length = h → x s = y s) (σ : Pos n → Bool) (z : Pos n) :
    blkC (𝕜 := ℝ) h x σ z = blkC (𝕜 := ℝ) h y σ z := by
  have hW : (fun I : hcΩ (tG n) (blkFree h σ) => blkW (𝕜 := ℝ) h x σ I.1) =
      (fun I => blkW (𝕜 := ℝ) h y σ I.1) := by
    funext I
    unfold blkW
    rw [k6s_fullV_congr h x y hxy]
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    have hsl : s.length = h := (mem_leaves_full h s).1 hs
    rw [k6s_blkA_congr h x y hxy, hxy s hsl]
  unfold blkC
  rw [hW]

/-! ### The route coefficient: fuel, shifts, and the switch -/

private lemma k6s_expC_fuel {L : ℕ} (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σu : Bool) (σ : Pos n → Bool) (z : Pos n) :
    ∀ (f f' : ℕ) (r : Pos n), z.length + 1 ≤ r.length + f → z.length + 1 ≤ r.length + f' →
      expC L T isReg ov σu σ f r z = expC L T isReg ov σu σ f' r z := by
  intro f
  induction f with
  | zero =>
      intro f' r h _
      have hnp : ¬ r <+: z := fun hp => by have := hp.length_le; omega
      cases f' with
      | zero => rfl
      | succ f' => simp [expC, hnp]
  | succ f ih =>
      intro f' r h h'
      cases f' with
      | zero =>
          have hnp : ¬ r <+: z := fun hp => by have := hp.length_le; omega
          simp [expC, hnp]
      | succ f' =>
          simp only [expC]
          split_ifs with h1 h2 h3 h4
          · rfl
          · rfl
          · congr 1
            apply ih
            · rw [List.length_take]; omega
            · rw [List.length_take]; omega
          · rfl
          · rfl

private lemma k6s_tf_shift {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T')
    (σ : Pos n → Bool) (γ : Pos n) :
    tf T σ none (r ++ γ) = tf T' (fun δ => σ (r ++ δ)) none γ := by
  simp only [tf, tv]
  exact congrFun (Bridge.occ_shift (σ := sp σ) hr) γ

private lemma k6s_bA_shift {L : ℕ} {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T')
    (σu : Bool) (σ : Pos n → Bool) (q s : Pos n) :
    bA L T none σu σ (r ++ q) s = bA L T' none (parS σu σ r) (fun δ => σ (r ++ δ)) q s := by
  simp only [bA, k6s_parS_shift σu σ r q, List.append_assoc, k6s_tf_shift hr]

private lemma k6s_bC_shift {L : ℕ} {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T')
    (σu : Bool) (σ : Pos n → Bool) (q γ : Pos n) :
    bC L T none σu σ (r ++ q) γ = bC L T' none (parS σu σ r) (fun δ => σ (r ++ δ)) q γ := by
  simp only [bC, k6s_parS_shift σu σ r q, List.append_assoc, k6s_tf_shift hr]

private lemma k6s_lC_shift {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T')
    (σu : Bool) (σ : Pos n → Bool) (q γ : Pos n) :
    lC T σu σ (r ++ q) γ = lC T' (parS σu σ r) (fun δ => σ (r ++ δ)) q γ := by
  simp only [lC, k6s_parS_shift σu σ r q, sub_append _ _ hr, List.append_assoc]

private lemma k6s_expC_shift {L : ℕ} {T T' : PTree n} {r : Pos n} (hr : T.sub r = some T')
    (isReg isReg' : Pos n → Bool) (hreg : ∀ q, isReg' q = isReg (r ++ q)) (σu : Bool)
    (σ : Pos n → Bool) : ∀ (f : ℕ) (q z' : Pos n),
    expC L T isReg none σu σ f (r ++ q) (r ++ z') =
      expC L T' isReg' none (parS σu σ r) (fun δ => σ (r ++ δ)) f q z' := by
  intro f
  induction f with
  | zero => intro q z'; rfl
  | succ f ih =>
      intro q z'
      have e1 : (r ++ q).length = r.length + q.length := List.length_append
      have hd : (r ++ z').drop (r ++ q).length = z'.drop q.length := by
        rw [e1, List.drop_length_add_append]
      have ht : (r ++ z').take ((r ++ q).length + L) = r ++ z'.take (q.length + L) := by
        rw [e1, Nat.add_assoc, List.take_length_add_append]
      have hd2 : (r ++ z'.take (q.length + L)).drop (r ++ q).length =
          (z'.take (q.length + L)).drop q.length := by
        rw [e1, List.drop_length_add_append]
      have hl : (r ++ z').length < (r ++ q).length + L ↔ z'.length < q.length + L := by
        simp only [List.length_append]; omega
      simp only [expC, List.prefix_append_right_inj, hd, ht, hd2, hl, ← hreg,
        k6s_bA_shift hr, k6s_bC_shift hr, k6s_lC_shift hr, ih, Option.map_none, reduceCtorEq,
        ↓reduceIte]

/-- Off the ancestors of `a` the switched route coefficient is the unswitched one. -/
private lemma k6s_expC_ov_incomp {L : ℕ} (T : PTree n) (isReg : Pos n → Bool) (σu : Bool)
    (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) (z : Pos n) : ∀ (f : ℕ) (r : Pos n),
    ¬ r <+: a → ¬ a <+: r →
    expC L T isReg (some (a, pa)) σu σ f r z = expC L T isReg none σu σ f r z := by
  intro f
  induction f with
  | zero => intro r _ _; rfl
  | succ f ih =>
      intro r hra har
      have htf : (fun γ => tf T σ (some (a, pa)) (r ++ γ)) = (fun γ => tf T σ none (r ++ γ)) := by
        funext γ
        obtain ⟨h1, h2⟩ := k6s_incomp_append hra har γ
        exact k6s_tvO_incomp T σ pa h1 h2
      have hbA : ∀ s, bA L T (some (a, pa)) σu σ r s = bA L T none σu σ r s := by
        intro s; unfold bA; rw [htf]
      have hbC : ∀ γ, bC L T (some (a, pa)) σu σ r γ = bC L T none σu σ r γ := by
        intro γ; unfold bC; rw [htf]
      simp only [expC]
      by_cases hp : r <+: z
      · rw [if_pos hp, if_pos hp]
        by_cases hreg : isReg r = true
        · rw [if_pos hreg, if_pos hreg]
          by_cases hlt : z.length < r.length + L
          · rw [if_pos hlt, if_pos hlt, hbC]
          · rw [if_neg hlt, if_neg hlt]
            have hrr : r <+: z.take (r.length + L) := List.prefix_take_iff.2 ⟨hp, by omega⟩
            have hne : ¬ (Option.map Prod.fst (some (a, pa)) = some (z.take (r.length + L))) := by
              simp only [Option.map_some, Option.some.injEq]
              intro h; apply hra; rw [h]; exact hrr
            have hne' : ¬ (Option.map Prod.fst (none : Option (Pos n × ℝ)) =
                some (z.take (r.length + L))) := by simp
            rw [if_neg hne, if_neg hne', hbA, ih _ ?_ ?_]
            · intro h; exact hra (hrr.trans h)
            · intro h
              rcases k6s_comparable h hrr with h' | h'
              · exact har h'
              · exact hra h'
        · rw [if_neg hreg, if_neg hreg]
      · rw [if_neg hp, if_neg hp]

/-- Below the switch site the switched coefficient vanishes. -/
private lemma k6s_expC_ov_zero {L : ℕ} (hL : 1 ≤ L) (T : PTree n) (isReg : Pos n → Bool)
    (σu : Bool) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) (m : ℕ) (ha : a.length = m * L)
    (hreg : ∀ k < m, isReg (a.take (k * L)) = true) (z : Pos n) (haz : a <+: z) :
    ∀ (j k f : ℕ), k + j + 1 = m → j + 1 ≤ f →
      expC L T isReg (some (a, pa)) σu σ f (a.take (k * L)) z = 0 := by
  have hza : z.take a.length = a := (List.prefix_iff_eq_take.mp haz).symm
  have htk : ∀ i, i ≤ a.length → z.take i = a.take i := by
    intro i hi
    rw [← hza, List.take_take, min_eq_left hi]
  have hlenk : ∀ k, k ≤ m → (a.take (k * L)).length = k * L := by
    intro k hk
    rw [List.length_take, ha]
    exact min_eq_left (Nat.mul_le_mul_right L hk)
  have hzl : a.length ≤ z.length := haz.length_le
  intro j
  induction j with
  | zero =>
      intro k f hk hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hp : a.take (k * L) <+: z := (List.take_prefix _ _).trans haz
      have hkm : k * L + L = a.length := by rw [ha, ← hk]; ring
      have hnlt : ¬ z.length < k * L + L := by omega
      simp only [expC, hlenk k (by omega), if_pos hp, if_pos (hreg k (by omega))]
      rw [if_neg hnlt, hkm, hza]
      simp
  | succ j ih =>
      intro k f hk hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have hp : a.take (k * L) <+: z := (List.take_prefix _ _).trans haz
      have hkm : k * L + L = (k + 1) * L := by ring
      have hle : (k + 1) * L ≤ a.length := by rw [ha]; exact Nat.mul_le_mul_right L (by omega)
      have hlt2 : (k + 1) * L < a.length := by
        rw [ha]; exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have hnlt : ¬ z.length < (k + 1) * L := by omega
      have hne : ¬ (Option.map Prod.fst (some (a, pa)) = some (a.take ((k + 1) * L))) := by
        simp only [Option.map_some, Option.some.injEq]
        intro h
        have := congrArg List.length h
        rw [List.length_take] at this
        omega
      simp only [expC, hlenk k (by omega), if_pos hp, if_pos (hreg k (by omega)), if_neg hnlt,
        hkm, htk _ hle, if_neg hne, ih (k + 1) f (by omega) (by omega), mul_zero]

/-! ### Subtrees of the actual tree -/

private lemma k6s_promAt_sub : ∀ (r : Pos n) (T : PTree n) (st : Pos n → Bool) (s : PTree n),
    (promAt T st).sub r = some s →
      ∃ T', T.sub r = some T' ∧ s = promAt T' (fun δ => st (r ++ δ))
  | [], T, st, s, h => by
      rw [sub_nil] at h
      exact ⟨T, sub_nil T, by cases h; rfl⟩
  | i :: r, leaf, st, s, h => by simp [promAt, PTree.sub] at h
  | i :: r, node c, st, s, h => by
      unfold promAt at h
      split_ifs at h with hcut
      · simp [PTree.sub] at h
      · rw [sub_cons] at h
        obtain ⟨T', h1, h2⟩ := k6s_promAt_sub r (c i) (fun δ => st (i :: δ)) s h
        exact ⟨T', by rw [sub_cons]; exact h1, by rw [h2]; rfl⟩

private lemma k6s_shortAt_sub (b : ℕ) : ∀ (r : Pos n) (T T' : PTree n) (stp : Pos n → Bool),
    T.sub r = some T' → (∀ j < r.length, stp (r.take j) = false) →
    (shortAt b T stp).sub r = some (shortAt b T' (fun δ => stp (r ++ δ)))
  | [], T, T', stp, h, _ => by rw [sub_nil] at h ⊢; cases h; rfl
  | i :: r, leaf, T', stp, h, _ => by simp [PTree.sub] at h
  | i :: r, node c, T', stp, h, hst => by
      have h0 : stp [] = false := by simpa using hst 0 (by simp)
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte]
      rw [sub_cons]
      rw [sub_cons] at h
      exact k6s_shortAt_sub b r (c i) T' (fun δ => stp (i :: δ)) h (fun j hj => by
        simpa using hst (j + 1) (by simp; omega))

private lemma k6s_shortAt_false (b : ℕ) : ∀ T : PTree n, shortAt b T (fun _ => false) = T
  | leaf => rfl
  | node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact k6s_shortAt_false b (c i)

private lemma k6s_shortAt_stop (b : ℕ) (T : PTree n) (stp : Pos n → Bool) (h : stp [] = true) :
    shortAt b T stp = cap (b + 1) T := by
  cases T with
  | leaf => rfl
  | node c => simp [shortAt, h]

/-! ### The layout of `T⁰` restricts to the layout of a subtree below a regular chain -/

private lemma k6s_mem_pathsLen :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (k6s_mem_pathsLen k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (k6s_mem_pathsLen k p).mpr (by omega), rfl, rfl⟩

private lemma k6s_layoutAux_dvd (L b : ℕ) :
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
              rw [List.length_append, (k6s_mem_pathsLen L q).mp hq]
              exact dvd_add dvd_rfl (k6s_layoutAux_dvd L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma k6s_layoutAux_fuel {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (f f' : ℕ) (t : PTree n), t.mx ≤ f → t.mx ≤ f' →
      SC.Phi.Layout2.layoutAux L b f t = SC.Phi.Layout2.layoutAux L b f' t := by
  intro f
  induction f with
  | zero =>
      intro f' t h _
      have hmn : t.mn = 0 := by have := mn_le_mx t; omega
      cases f' with
      | zero => rfl
      | succ f' =>
          have hnr : ¬ (1 ≤ L ∧ L + b + 2 ≤ t.mn) := by omega
          have hnr' : ¬ (L + b + 2 ≤ t.mn) := by omega
          simp only [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hnr, if_neg hnr']
  | succ f ih =>
      intro f' t h h'
      cases f' with
      | zero =>
          have hmn : t.mn = 0 := by have := mn_le_mx t; omega
          have hnr : ¬ (1 ≤ L ∧ L + b + 2 ≤ t.mn) := by omega
          have hnr' : ¬ (L + b + 2 ≤ t.mn) := by omega
          simp only [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hnr, if_neg hnr']
      | succ f' =>
          simp only [SC.Phi.Layout2.layoutAux]
          split_ifs with hc
          · congr 1
            apply List.flatMap_congr
            intro p hp
            have hpl := (k6s_mem_pathsLen L p).1 hp
            cases hs : t.sub p with
            | none => rfl
            | some s =>
                have := length_add_mx_sub_le p hs
                simp only
                rw [ih f' s (by omega) (by omega)]
          · rfl

private lemma k6s_layoutAux_step {L b : ℕ} (hL : 1 ≤ L) {t s : PTree n} (ht : L + b + 2 ≤ t.mn)
    {p : Pos n} (hp : p.length = L) (hs : t.sub p = some s) (f : ℕ) (q : Pos n)
    (kd : PieceKind) :
    (p ++ q, kd) ∈ SC.Phi.Layout2.layoutAux L b (f + 1) t ↔
      (q, kd) ∈ SC.Phi.Layout2.layoutAux L b f s := by
  have hc : 1 ≤ L ∧ L + b + 2 ≤ t.mn := ⟨hL, ht⟩
  have hp0 : p ≠ [] := by intro h; rw [h] at hp; simp at hp; omega
  simp only [SC.Phi.Layout2.layoutAux, if_pos hc, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro (h | ⟨p', hp', hmem⟩)
    · simp only [Prod.mk.injEq, List.append_eq_nil_iff] at h
      exact absurd h.1.1 hp0
    · have hp'l := (k6s_mem_pathsLen L p').1 hp'
      cases hs' : t.sub p' with
      | none => rw [hs'] at hmem; simp at hmem
      | some s' =>
          rw [hs'] at hmem
          simp only [List.mem_map, Prod.mk.injEq] at hmem
          obtain ⟨⟨q', k'⟩, hq', heq, hk⟩ := hmem
          obtain ⟨h1, h2⟩ := List.append_inj heq (by rw [hp, hp'l])
          subst h1 h2 hk
          rw [hs] at hs'
          cases hs'
          exact hq'
  · intro h
    right
    refine ⟨p, (k6s_mem_pathsLen L p).2 hp, ?_⟩
    rw [hs]
    simp only [List.mem_map, Prod.mk.injEq]
    exact ⟨(q, kd), h, rfl, rfl⟩

private lemma k6s_layoutAux_chain {L b : ℕ} (hL : 1 ≤ L) : ∀ (k : ℕ) (t : PTree n) (r : Pos n)
    (tr : PTree n) (f : ℕ), r.length = (k + 1) * L →
    (∀ j ≤ k, ∃ s, t.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s) →
    t.sub r = some tr → t.mx ≤ f → ∀ (q : Pos n) (kd : PieceKind),
    ((r ++ q, kd) ∈ SC.Phi.Layout2.layoutAux L b f t ↔
      (q, kd) ∈ SC.Phi.Layout2.layoutAux L b (f - (k + 1)) tr) := by
  intro k
  induction k with
  | zero =>
      intro t r tr f hlen hreg hsub hf q kd
      obtain ⟨s0, hs0, hreg0⟩ := hreg 0 le_rfl
      simp only [zero_mul, List.take_zero, sub_nil, Option.some.injEq] at hs0
      subst hs0
      unfold PTree.IsRegular at hreg0
      have := mn_le_mx t
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      rw [k6s_layoutAux_step hL hreg0 (by simpa using hlen) hsub f q kd]
      simp
  | succ k ih =>
      intro t r tr f hlen hreg hsub hf q kd
      obtain ⟨s0, hs0, hreg0⟩ := hreg 0 (by omega)
      simp only [zero_mul, List.take_zero, sub_nil, Option.some.injEq] at hs0
      subst hs0
      unfold PTree.IsRegular at hreg0
      have := mn_le_mx t
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      obtain ⟨s1, hs1, -⟩ := hreg 1 (by omega)
      rw [one_mul] at hs1
      have hpl : (r.take L).length = L := by rw [List.length_take]; rw [hlen]; simp; nlinarith
      have hr : r = r.take L ++ r.drop L := (List.take_append_drop L r).symm
      have hr1 : (r.drop L).length = (k + 1) * L := by rw [List.length_drop, hlen]; ring_nf; omega
      have hsub1 : s1.sub (r.drop L) = some tr := by
        rw [← sub_append _ _ hs1, ← hr]; exact hsub
      have hmx1 : s1.mx ≤ f := by
        have := length_add_mx_sub_le _ hs1
        omega
      have hreg1 : ∀ j ≤ k, ∃ s, s1.sub ((r.drop L).take (j * L)) = some s ∧ PTree.IsRegular L b s := by
        intro j hj
        obtain ⟨s, hs, hsr⟩ := hreg (j + 1) (by omega)
        refine ⟨s, ?_, hsr⟩
        rw [← sub_append _ _ hs1]
        have : r.take ((j + 1) * L) = r.take L ++ (r.drop L).take (j * L) := by
          conv_lhs => rw [hr]
          rw [show (j + 1) * L = (r.take L).length + j * L by rw [hpl]; ring,
            List.take_length_add_append]
        rw [← this]; exact hs
      have key := ih s1 (r.drop L) tr f hr1 hreg1 hsub1 hmx1 q kd
      rw [show r ++ q = r.take L ++ (r.drop L ++ q) by rw [← List.append_assoc, ← hr],
        k6s_layoutAux_step hL hreg0 hpl hs1 f _ kd, key]
      have : f + 1 - (k + 1 + 1) = f - (k + 1) := by omega
      rw [this]

private lemma k6s_layoutT0_shift {L b : ℕ} (hL : 1 ≤ L) {k : ℕ} {t : PTree n} {r : Pos n}
    {tr : PTree n} (hlen : r.length = (k + 1) * L)
    (hreg : ∀ j ≤ k, ∃ s, t.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hsub : t.sub r = some tr) (q : Pos n) (kd : PieceKind) :
    (r ++ q, kd) ∈ SC.Phi.Layout2.layoutT0 L b t ↔ (q, kd) ∈ SC.Phi.Layout2.layoutT0 L b tr := by
  unfold SC.Phi.Layout2.layoutT0
  have h1 := length_add_mx_sub_le r hsub
  have h2 : k + 1 ≤ (k + 1) * L := Nat.le_mul_of_pos_right _ hL
  rw [k6s_layoutAux_chain hL k t r tr t.mx hlen hreg hsub le_rfl q kd,
    k6s_layoutAux_fuel hL (t.mx - (k + 1)) tr.mx tr (by omega) le_rfl]

private lemma k6s_layoutAux_last {L b : ℕ} {t : PTree n} (ht : t.mn < L + b + 2) (f : ℕ) :
    SC.Phi.Layout2.layoutAux L b f t = [([], PieceKind.last)] := by
  have h1 : ¬ (L + b + 2 ≤ t.mn) := by omega
  cases f with
  | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, h1]
  | succ f => simp [SC.Phi.Layout2.layoutAux, h1]

private lemma k6s_mem_inherit_regular (lay : List (Pos n × PieceKind)) (stp : Pos n → Bool)
    (x : Pos n) :
    (x, PieceKind.regular) ∈ SC.Phi.Layout2.inheritLayout lay stp ↔
      (x, PieceKind.regular) ∈ lay ∧ stp x = false ∧
        ∀ y ∈ lay, stp y.1 = true → y.1 <+: x → y.1 = x := by
  unfold SC.Phi.Layout2.inheritLayout
  constructor
  · intro h
    obtain ⟨q, hq, heq⟩ := List.mem_map.1 h
    obtain ⟨hql, hqf⟩ := List.mem_filter.1 hq
    by_cases hs : stp q.1 = true
    · rw [if_pos hs] at heq; simp at heq
    · rw [if_neg hs] at heq
      subst heq
      refine ⟨hql, by simpa using hs, fun y hy hys hyx => ?_⟩
      simp at hqf
      exact hqf y.1 y.2 (by simpa using hy) hys hyx
  · rintro ⟨hx, hs, hyall⟩
    refine List.mem_map.2 ⟨(x, PieceKind.regular), List.mem_filter.2 ⟨hx, ?_⟩, by simp [hs]⟩
    simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
    rintro y hy ⟨⟨hys, hyx⟩, hne⟩
    exact hne (hyall y hy hys hyx)

/-- Inherited regular roots below an unstopped regular chain shell site (`SCPhi2Filter.lean:202`). -/
private lemma k6s_isRegOf_shift {L b : ℕ} (hL : 1 ≤ L) {k : ℕ} {T0 : PTree n}
    {stopped : Pos n → Bool} {r : Pos n} {T0r : PTree n} (hlen : r.length = (k + 1) * L)
    (hreg : ∀ j ≤ k, ∃ s, T0.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hsub : T0.sub r = some T0r) (hpre : ∀ y, y <+: r → stopped y = false) (q : Pos n) :
    isRegOf L b T0 stopped (r ++ q) = isRegOf L b T0r (fun δ => stopped (r ++ δ)) q := by
  unfold isRegOf
  rw [decide_eq_decide, k6s_mem_inherit_regular, k6s_mem_inherit_regular,
    k6s_layoutT0_shift hL hlen hreg hsub q]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h y' hy' hys hyq
    have hmem : (r ++ y'.1, y'.2) ∈ SC.Phi.Layout2.layoutT0 L b T0 :=
      (k6s_layoutT0_shift hL hlen hreg hsub y'.1 y'.2).2 hy'
    have := h _ hmem hys ((List.prefix_append_right_inj r).2 hyq)
    exact List.append_cancel_left this
  · intro h y hy hys hyx
    rcases k6s_comparable hyx (List.prefix_append r q) with h1 | h1
    · rw [hpre _ h1] at hys; exact absurd hys (by simp)
    · obtain ⟨y₁, hy₁⟩ := h1
      have hmem : (y₁, y.2) ∈ SC.Phi.Layout2.layoutT0 L b T0r := by
        rw [← k6s_layoutT0_shift hL hlen hreg hsub y₁ y.2, hy₁]; exact hy
      rw [← hy₁] at hys hyx ⊢
      have := h (y₁, y.2) hmem hys ((List.prefix_append_right_inj r).1 hyx)
      simp only at this
      rw [this]

private lemma k6s_isRegOf_stopped {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool} {r : Pos n}
    (hr : stopped r = true) : isRegOf L b T0 stopped r = false := by
  unfold isRegOf
  rw [decide_eq_false_iff_not, k6s_mem_inherit_regular]
  rintro ⟨-, h, -⟩
  rw [hr] at h; exact absurd h (by simp)

private lemma k6s_isRegOf_cap {L b : ℕ} (t : PTree n) (q : Pos n) :
    isRegOf L b (cap (b + 1) t) (fun _ => false) q = false := by
  unfold isRegOf
  rw [decide_eq_false_iff_not, k6s_mem_inherit_regular]
  rintro ⟨h, -, -⟩
  have hmn : (cap (b + 1) t).mn < L + b + 2 := by rw [mn_cap]; omega
  unfold SC.Phi.Layout2.layoutT0 at h
  rw [k6s_layoutAux_last hmn] at h
  simp at h

private lemma k6s_stopOK_shift {L b : ℕ} (hL : 1 ≤ L) {k : ℕ} {T0 : PTree n}
    {stopped : Pos n → Bool} {r : Pos n} {T0r : PTree n} (hlen : r.length = (k + 1) * L)
    (hreg : ∀ j ≤ k, ∃ s, T0.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hsub : T0.sub r = some T0r) (hstop : StopOK L b T0 stopped) (hr : stopped r = false) :
    StopOK L b T0r (fun δ => stopped (r ++ δ)) := by
  intro q hq
  have h := hstop (r ++ q) hq
  have hmem : (q, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0r :=
    (k6s_layoutT0_shift hL hlen hreg hsub q _).1 h.2
  refine ⟨?_, hmem⟩
  have hdvd := k6s_layoutAux_dvd L b _ T0r q _ hmem
  have hq0 : q ≠ [] := by
    rintro rfl
    simp only [List.append_nil] at hq
    rw [hr] at hq; exact absurd hq (by simp)
  exact Nat.le_of_dvd (List.length_pos_iff.2 hq0) hdvd

/-! ### The switch case: chain, regular blocks, recalculated values (cf. `SCProjN_k5_chain.lean:13`) -/

private lemma k6s_caseC {L b Bbuf : ℕ} (hL : 1 ≤ L) {ω : ℝ} {g : ℕ} {T0 : PTree n}
    {J : ℕ → Fin (n + 1)} {stopped : Pos n → Bool}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) :
    ∃ m : ℕ, 1 ≤ m ∧ la L (lamK ω g Bbuf) = m * L ∧ k4a L Bbuf ω g J = K5.node J (m * L) ∧
      (∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s) ∧
      (∀ j < m, stopped (K5.node J (j * L)) = false) ∧
      (∀ j < m, isRegOf L b T0 stopped (K5.node J (j * L)) = true) := by
  let lA := la L (lamK ω g Bbuf)
  obtain ⟨m, hm, halen, hregs⟩ := k4c_reach_proof hL hc
  have hlAm : lA = m * L := by
    simpa only [lA, k4a, Phi.K4.chainPath, List.length_map, List.length_range] using halen
  have ha : k4a L Bbuf ω g J = K5.node J (m * L) := by
    change Phi.K4.chainPath J lA = K5.node J (m * L)
    rw [hlAm]
    rfl
  have hlA0 : lA ≠ 0 := by
    have h := Phi.K4.k4case2_pos (stopped := fun p => stopped p = true) (by rw [hc]; decide)
    simpa only [lA] using h
  have hbc : ¬((∃ k ≤ lA / L, Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ lA, Phi.K4.exitsAt T0 J j)) := by
    intro hb
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b := by
      simp [Phi.K4.k4case2, lA, hlA0, hb]
    rw [hc] at heq
    contradiction
  have hjm : ∀ j < m, j ≤ lA / L := by
    intro j hj
    rw [hlAm]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_right L hj.le)
  refine ⟨m, hm, hlAm, ha, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hnr : ¬Phi.K4.notRegAt L b T0 J j := fun h => hbc (Or.inl ⟨j, hjm j hj, h⟩)
    cases hs : T0.sub (Phi.K4.chainPath J (j * L)) with
    | none => simp [Phi.K4.notRegAt, hs] at hnr
    | some s =>
        refine ⟨s, hs, ?_⟩
        simp only [Phi.K4.notRegAt, hs, not_lt] at hnr
        exact hnr
  · apply Bool.eq_false_iff.mpr
    intro hst
    have hdc : ∃ k ≤ lA / L, stopped (Phi.K4.chainPath J (k * L)) = true := ⟨j, hjm j hj, hst⟩
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d := by
      simp [Phi.K4.k4case2, lA, hlA0, hbc, hdc]
    rw [hc] at heq
    contradiction
  · have := hregs j hj
    rwa [ha, Bridge.node_take J (Nat.mul_le_mul_right L hj.le)] at this

private lemma k6s_exists_node_of_tv_recur (hd : 2 ≤ n + 1) {T : PTree n} {σ : Pos n → Bool}
    {r : Pos n}
    (hq : tv T σ r = SCAng.fwdV (lamc (n + 1)) (fun i => tv T σ (r ++ [i]))) :
    ∃ c, T.sub r = some (node c) := by
  induction T generalizing r σ with
  | leaf =>
      have hp : 0 < SCAng.fwdV (lamc (n + 1)) (fun _ : Fin (n + 1) => (0 : ℝ)) := by
        unfold SCAng.fwdV
        simp only [sub_zero, Finset.prod_const_one, mul_one]
        have hl := lamc_pos hd
        positivity
      have hp1 : SCAng.fwdV (lamc (n + 1)) (fun _ : Fin (n + 1) => (0 : ℝ)) < 1 := by
        unfold SCAng.fwdV
        simp only [sub_zero, Finset.prod_const_one, mul_one]
        rw [div_lt_one (by linarith [lamc_pos hd])]
        linarith [lamc_pos hd]
      have hzero : (fun i => tv leaf σ (r ++ [i])) = (fun _ : Fin (n + 1) => (0 : ℝ)) := by
        funext i
        cases r <;> simp [tv, Bridge.occ, PTree.sub]
      rw [hzero] at hq
      cases r with
      | nil =>
          have hv : tv leaf σ [] = sp σ [] := rfl
          rw [hv] at hq
          cases hσ : σ [] <;> simp [sp, bv, hσ] at hq <;> linarith
      | cons i r =>
          have hv : tv leaf σ (i :: r) = 0 := by simp [tv, Bridge.occ, PTree.sub]
          rw [hv] at hq
          linarith
  | node c ih =>
      cases r with
      | nil => exact ⟨c, rfl⟩
      | cons i r =>
          apply ih i (σ := fun δ => σ (i :: δ))
          simpa only [tv, Bridge.occ, PTree.sub, sp, List.cons_append] using hq

private lemma k6s_sub_cutAt_node {T : PTree n} {r a : Pos n} {c : Fin (n + 1) → PTree n}
    (hr : T.sub r = some (node c)) (hne : r ≠ a) (har : ¬ a <+: r) :
    ∃ c', (cutAt T a).sub r = some (node c') := by
  induction T generalizing r a c with
  | leaf => cases r <;> simp [PTree.sub] at hr
  | node d ih =>
      cases r with
      | nil =>
          cases a with
          | nil => exact absurd rfl hne
          | cons j a =>
              exact ⟨fun i => if i = j then cutAt (d i) a else d i, by simp [cutAt]⟩
      | cons i r =>
          cases a with
          | nil => exact absurd List.nil_prefix har
          | cons j a =>
              rw [sub_cons] at hr
              by_cases hij : i = j
              · subst j
                simpa [cutAt, sub_cons] using
                  ih i hr (fun h => hne (by rw [h]))
                    (fun h => har (List.cons_prefix_cons.2 ⟨rfl, h⟩))
              · exact ⟨c, by simpa only [cutAt, sub_cons, if_neg hij] using hr⟩

private lemma k6s_sub_cutAt_self {T s : PTree n} {a : Pos n} (ha : T.sub a = some s) :
    (cutAt T a).sub a = some leaf := by
  induction T generalizing a s with
  | leaf => cases a <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
      cases a with
      | nil => rfl
      | cons i a =>
          rw [sub_cons] at ha
          simpa [cutAt, sub_cons] using ih i ha

/-- The recalculated values along the chain: recursion, agreement at the sides, `p` at the bottom. -/
private lemma k6s_hat_facts (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) {T : PTree n}
    {σ : Pos n → Bool} {J : ℕ → Fin (n + 1)} {N : ℕ}
    (hq : ∀ k < N, tv T σ (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tv T σ (K5.node J k ++ [i])))
    (hbot : SCAng.IsCritOccTree (n + 1) b (fun δ => tv T σ (K5.node J N ++ δ))) :
    (∀ k < N, tvO T σ (K5.node J N) (pN n) (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i]))) ∧
      (∀ k < N, ∀ i, i ≠ J k →
        tv T σ (K5.node J k ++ [i]) = tvO T σ (K5.node J N) (pN n) (K5.node J k ++ [i])) ∧
      tvO T σ (K5.node J N) (pN n) (K5.node J N) = 1 / ((n + 1 : ℕ) : ℝ) := by
  refine ⟨fun k hk => ?_, fun k hk i hi => ?_, ?_⟩
  · obtain ⟨c, hr⟩ := k6s_exists_node_of_tv_recur hd (hq k hk)
    have hne : K5.node J k ≠ K5.node J N := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [Bridge.node_length] at hlen
      omega
    have har : ¬K5.node J N <+: K5.node J k := by
      intro hp
      have hlen := hp.length_le
      simp only [Bridge.node_length] at hlen
      omega
    obtain ⟨c', hc'⟩ := k6s_sub_cutAt_node hr hne har
    simpa only [tvO] using (Bridge.occ_node (σ := fun δ =>
      if δ = K5.node J N then pN n else sp σ δ) hc')
  · have hra : ¬K5.node J k ++ [i] <+: K5.node J N := by
      intro hp
      have heq : K5.node J k ++ [i] = K5.node J (k + 1) := by
        rw [List.prefix_iff_eq_take.mp hp]
        simp only [List.length_append, Bridge.node_length, List.length_singleton]
        rw [Bridge.node_take J (by omega : k + 1 ≤ N)]
      rw [K5.node_succ] at heq
      have hsing : [i] = [J k] := List.append_cancel_left heq
      exact hi (by simpa using hsing)
    have har : ¬K5.node J N <+: K5.node J k ++ [i] := by
      intro hp
      have hlen := hp.length_le
      simp only [List.length_append, Bridge.node_length, List.length_singleton] at hlen
      have heqLen : N = k + 1 := by omega
      have heq : K5.node J N = K5.node J k ++ [i] :=
        hp.eq_of_length (by simp [Bridge.node_length, heqLen])
      rw [heqLen, K5.node_succ] at heq
      have hsing : [J k] = [i] := List.append_cancel_left heq
      exact hi (by simpa using hsing.symm)
    exact (k6s_tvO_incomp T σ (pN n) hra har).symm
  · have hbotrec : tv T σ (K5.node J N) =
        SCAng.fwdV (lamc (n + 1)) (fun i => tv T σ (K5.node J N ++ [i])) := by
      simpa using hbot.recur [] (by simp; omega)
    obtain ⟨c, hc⟩ := k6s_exists_node_of_tv_recur hd hbotrec
    have hcut := k6s_sub_cutAt_self hc
    unfold tvO Bridge.occ
    rw [hcut]
    simp [Bridge.val, pN]

private lemma k6s_node_shift (J : ℕ → Fin (n + 1)) (a i : ℕ) :
    K5.node J (a + i) = K5.node J a ++ K5.node (fun x => J (a + x)) i := by
  rw [Bridge.node_add]
  congr 1
  simp [K5.node, List.range'_eq_map_range, List.map_map, Function.comp_def]

/-- The chain bound started at depth `j` (`K5.k5_tree_chain_hat` on the shifted chain). -/
private lemma k6s_chain_diff {α' Cch : ℝ} {b : ℕ}
    (hchain : ∀ (l : ℕ) (J : ℕ → Fin (n + 1)) (q q' : List (Fin (n + 1)) → ℝ),
      (∀ k, k < l → q (K5.node J k) = SCAng.fwdV (lamc (n + 1)) (fun i => q (K5.node J k ++ [i]))) →
      (∀ k, k < l → q' (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => q' (K5.node J k ++ [i]))) →
      (∀ k, k < l → ∀ i, i ≠ J k →
        SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J k ++ [i] ++ δ))) →
      (∀ k, k < l → ∀ i, i ≠ J k → q (K5.node J k ++ [i]) = q' (K5.node J k ++ [i])) →
      SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J l ++ δ)) →
      q' (K5.node J l) = 1 / ((n + 1 : ℕ) : ℝ) →
      |q [] - q' []| ≤ Cch / Real.sqrt b * ((n + 1 : ℕ) : ℝ) ^ (-(α' * l)))
    (J : ℕ → Fin (n + 1)) (N : ℕ) (q q' : Pos n → ℝ)
    (hq : ∀ k < N, q (K5.node J k) = SCAng.fwdV (lamc (n + 1)) (fun i => q (K5.node J k ++ [i])))
    (hq' : ∀ k < N, q' (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => q' (K5.node J k ++ [i])))
    (hside : ∀ k < N, ∀ i, i ≠ J k →
      SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J k ++ [i] ++ δ)))
    (hagree : ∀ k < N, ∀ i, i ≠ J k → q (K5.node J k ++ [i]) = q' (K5.node J k ++ [i]))
    (hbot : SCAng.IsCritOccTree (n + 1) b (fun δ => q (K5.node J N ++ δ)))
    (hhat : q' (K5.node J N) = 1 / ((n + 1 : ℕ) : ℝ)) (j : ℕ) (hj : j ≤ N) :
    |q (K5.node J j) - q' (K5.node J j)| ≤ Cch / Real.sqrt b * dpow n (α' * ((N - j : ℕ) : ℝ)) := by
  set J' : ℕ → Fin (n + 1) := fun x => J (j + x) with hJ'
  have hsh : ∀ k, K5.node J (j + k) = K5.node J j ++ K5.node J' k := fun k => k6s_node_shift J j k
  have hNj : N = j + (N - j) := by omega
  have key := hchain (N - j) J' (fun δ => q (K5.node J j ++ δ)) (fun δ => q' (K5.node J j ++ δ))
    (fun k hk => by
      have := hq (j + k) (by omega)
      rw [hsh] at this
      simpa only [List.append_assoc] using this)
    (fun k hk => by
      have := hq' (j + k) (by omega)
      rw [hsh] at this
      simpa only [List.append_assoc] using this)
    (fun k hk i hi => by
      have := hside (j + k) (by omega) i hi
      rw [hsh] at this
      simpa only [List.append_assoc] using this)
    (fun k hk i hi => by
      have := hagree (j + k) (by omega) i hi
      rw [hsh] at this
      simpa only [List.append_assoc] using this)
    (by rw [hNj, hsh] at hbot; simpa only [List.append_assoc] using hbot)
    (by rw [hNj, hsh] at hhat; simpa only [List.append_assoc] using hhat)
  simpa only [List.append_nil, dpow] using key

/-- Unswitched chain values lie in `I_b` (`K5.route_mem`). -/
private lemma k6s_chain_sand (hd : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b) {T : PTree n}
    {σ : Pos n → Bool} {J : ℕ → Fin (n + 1)} {N : ℕ}
    (hq : ∀ k < N, tv T σ (K5.node J k) =
      SCAng.fwdV (lamc (n + 1)) (fun i => tv T σ (K5.node J k ++ [i])))
    (hside : ∀ k < N, ∀ i, i ≠ J k →
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv T σ (K5.node J k ++ [i] ++ δ)))
    (hbot : SCAng.IsCritOccTree (n + 1) b (fun δ => tv T σ (K5.node J N ++ δ))) :
    ∀ k ≤ N, tv T σ (K5.node J k) ∈ SCAng.sandI (n + 1) b := by
  have hupd : ∀ k, Function.update (fun i => tv T σ (K5.node J k ++ [i])) (J k)
      (tv T σ (K5.node J (k + 1))) = fun i => tv T σ (K5.node J k ++ [i]) := by
    intro k
    funext i
    by_cases hi : i = J k
    · subst hi; rw [Function.update_self, K5.node_succ]
    · rw [Function.update_of_ne hi]
  refine K5.route_mem hd hb N (fun k => tv T σ (K5.node J k))
    (fun k i => tv T σ (K5.node J k ++ [i])) J (fun k hk => ?_) (fun k hk i hi => ?_) ?_
  · show tv T σ (K5.node J k) = _
    rw [hupd k]; exact hq k hk
  · have := SCAng.sand_mem hd hb (hside k hk i hi)
    simpa using this
  · have := SCAng.sand_mem hd hb hbot
    simpa using this

/-! ### The unswitched tail below a chain shell site is a `K6First` coefficient -/

private lemma k6s_tail {L b : ℕ} (hL : 1 ≤ L) {α' C₁ : ℝ} (hF : K6First n α' L b C₁)
    {T0 : PTree n} (hbal : Balanced 4 T0) {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped)
    {st : Pos n → Bool} {σu : Bool} {σ : Pos n → Bool} (hσ : TFeas (actT b T0 stopped st) σu σ)
    {k : ℕ} {r : Pos n} (hlen : r.length = (k + 1) * L)
    (hreg : ∀ j ≤ k, ∃ s, T0.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hpre : ∀ y, y <+: r → y ≠ r → stopped y = false)
    {z : Pos n} (hz : z ∈ nodes (actT b T0 stopped st)) (hrz : r <+: z) (f : ℕ)
    (hf : z.length + 1 ≤ r.length + f) :
    |expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ f r z| ≤
      C₁ * dpow n (α' * ((z.length : ℝ) - r.length)) := by
  -- the subtree of `T⁰` at `r`
  obtain ⟨sk, hsk, hregk⟩ := hreg k le_rfl
  have hrk : r = r.take (k * L) ++ r.drop (k * L) := (List.take_append_drop _ r).symm
  have hdl : (r.drop (k * L)).length = L := by rw [List.length_drop, hlen]; ring_nf; omega
  obtain ⟨T0r, hT0r', -⟩ := sub_of_le_mn (t := sk) (r.drop (k * L))
    (by unfold PTree.IsRegular at hregk; omega)
  have hT0r : T0.sub r = some T0r := by rw [hrk, sub_append _ _ hsk]; exact hT0r'
  have hstrict : ∀ j < r.length, stopped (r.take j) = false := by
    intro j hj
    apply hpre _ (List.take_prefix _ _)
    intro h
    have := congrArg List.length h
    rw [List.length_take] at this
    omega
  have hshort := k6s_shortAt_sub b r T0 T0r stopped hT0r hstrict
  obtain ⟨Tr, hTr⟩ := k6s_sub_of_prefix_node hz hrz
  obtain ⟨T', hT', hTrT'⟩ := k6s_promAt_sub r _ st Tr hTr
  rw [hshort] at hT'
  cases hT'
  have hz' : r ++ z.drop r.length = z := List.prefix_iff_eq_append.1 hrz
  have hz'n : z.drop r.length ∈ nodes Tr := (k6s_nodes_shift hTr _).2 (by rw [hz']; exact hz)
  have hz'l : ((z.drop r.length).length : ℝ) = (z.length : ℝ) - r.length := by
    rw [List.length_drop, Nat.cast_sub hrz.length_le]
  have htf := k6s_tfeas_shift hσ hTr
  have hbalr : PTree.Balanced 4 T0r := PTree.Balanced.sub r hbal hT0r
  conv_lhs => rw [← hz']
  by_cases hsr : stopped r = true
  · -- a stopped shell site: a last piece, compared with the capped subtree
    have hcap : shortAt b T0r (fun δ => stopped (r ++ δ)) = cap (b + 1) T0r :=
      k6s_shortAt_stop b T0r _ (by simpa using hsr)
    rw [hcap] at hTrT'
    have hact : Tr = actT b (cap (b + 1) T0r) (fun _ => false) (fun δ => st (r ++ δ)) := by
      rw [hTrT']; unfold actT; rw [k6s_shortAt_false]
    have hK := hF (cap (b + 1) T0r) (cap_balanced (by norm_num) T0r (b + 1) hbalr)
      (fun _ => false) (fun q hq => by simp at hq) (fun δ => st (r ++ δ)) (parS σu σ r)
      (fun δ => σ (r ++ δ)) (by rw [← hact]; exact htf) (z.drop r.length)
    rw [← hact, hz'l] at hK
    refine le_of_eq_of_le ?_ hK
    congr 1
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by have := hrz.length_le; omega⟩
    have hreg0 : isRegOf L b T0 stopped r = false := k6s_isRegOf_stopped hsr
    unfold k3C
    rw [if_pos hz'n]
    simp only [expC, List.prefix_append, List.nil_prefix, ↓reduceIte, hreg0, Bool.false_eq_true,
      k6s_isRegOf_cap, List.length_nil, List.drop_zero, List.drop_left]
    have := k6s_lC_shift hTr σu σ [] (z.drop r.length)
    simpa only [List.append_nil] using this
  · have hsr' : stopped r = false := by simpa using hsr
    have hpre' : ∀ y, y <+: r → stopped y = false := by
      intro y hy
      by_cases hyr : y = r
      · rw [hyr]; exact hsr'
      · exact hpre y hy hyr
    have hact : Tr = actT b T0r (fun δ => stopped (r ++ δ)) (fun δ => st (r ++ δ)) := hTrT'
    have hsh := k6s_isRegOf_shift (stopped := stopped) hL hlen hreg hT0r hpre'
    have hK := hF T0r hbalr (fun δ => stopped (r ++ δ))
      (k6s_stopOK_shift hL hlen hreg hT0r hstop hsr') (fun δ => st (r ++ δ)) (parS σu σ r)
      (fun δ => σ (r ++ δ)) (by rw [← hact]; exact htf) (z.drop r.length)
    rw [← hact, hz'l] at hK
    refine le_of_eq_of_le ?_ hK
    congr 1
    unfold k3C
    rw [if_pos hz'n]
    have e1 := k6s_expC_shift (L := L) hTr (isRegOf L b T0 stopped)
      (isRegOf L b T0r (fun δ => stopped (r ++ δ))) (fun q => (hsh q).symm) σu σ f []
      (z.drop r.length)
    rw [List.append_nil] at e1
    rw [e1]
    apply k6s_expC_fuel hL
    · simp only [List.length_nil, List.length_drop]; have := hrz.length_le; omega
    · simp

/-! ### One chain block changes in one shell coordinate (`MixedBlock`) -/

private lemma k6s_sand_one (hd : 2 ≤ n + 1) :
    ∀ b : ℕ, 1 ≤ b → SCAng.sandI (n + 1) b ⊆ SCAng.sandI (n + 1) 1
  | 0, h => absurd h (by norm_num)
  | 1, _ => fun _ hx => hx
  | b + 2, _ => (SCAng.sand_nested hd (by omega : 1 ≤ b + 1)).trans (k6s_sand_one hd (b + 1) (by omega))

private lemma k6s_block_diff {L : ℕ} {M : ℝ}
    (hMb : ∀ (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ),
      (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) 1 ∧
        bump t s₁ δ₁ s ∈ SCAng.sandI (n + 1) 1 ∧ bump t s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1 ∧
        bump (bump t s₁ δ₁) s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1) →
      (∀ (τ : Pos n → Bool) (s : Pos n),
        |sd2 (fun x => blkA (𝕜 := ℝ) L x τ s) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |blkA (𝕜 := ℝ) L (bump t s₁ δ₁) τ s - blkA (𝕜 := ℝ) L t τ s| ≤ M * |δ₁|) ∧
      (∀ (σ : Pos n → Bool) (z : Pos n),
        |sd2 (fun x => blkC (𝕜 := ℝ) L x σ z) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |blkC (𝕜 := ℝ) L (bump t s₁ δ₁) σ z - blkC (𝕜 := ℝ) L t σ z| ≤ M * |δ₁|) ∧
      (|sd2 (fun x => fullV (𝕜 := ℝ) L x) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |fullV (𝕜 := ℝ) L (bump t s₁ δ₁) - fullV (𝕜 := ℝ) L t| ≤ M * |δ₁|))
    (hM0 : 0 ≤ M) {T : PTree n} {σu : Bool} {σ : Pos n → Bool} {ov : Option (Pos n × ℝ)}
    {r s₁ : Pos n}
    (hagree : ∀ γ : Pos n, γ.length = L → γ ≠ s₁ → tf T σ ov (r ++ γ) = tf T σ none (r ++ γ))
    (hsand : ∀ γ : Pos n, γ.length = L → tf T σ ov (r ++ γ) ∈ SCAng.sandI (n + 1) 1 ∧
      tf T σ none (r ++ γ) ∈ SCAng.sandI (n + 1) 1) :
    (∀ s, |bA L T ov σu σ r s - bA L T none σu σ r s| ≤
        M * |tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)|) ∧
    (∀ γ, |bC L T ov σu σ r γ - bC L T none σu σ r γ| ≤
        M * |tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)|) := by
  have hbump : ∀ γ : Pos n, bump (fun γ => tf T σ none (r ++ γ)) s₁
      (tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)) γ =
      if γ = s₁ then tf T σ ov (r ++ s₁) else tf T σ none (r ++ γ) := by
    intro γ
    simp only [bump, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · rw [h]; ring
    · ring
  have hsh : ∀ γ : Pos n, γ.length = L → (fun γ => tf T σ ov (r ++ γ)) γ =
      bump (fun γ => tf T σ none (r ++ γ)) s₁ (tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)) γ := by
    intro γ hγ
    rw [hbump]
    split_ifs with h
    · rw [h]
    · exact hagree γ hγ h
  have hb0 : ∀ t : Pos n → ℝ, bump t s₁ 0 = t := by intro t; simp [bump]
  have hcorner := hMb (fun γ => tf T σ none (r ++ γ)) s₁ s₁
    (tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)) 0 (fun s hs => by
      have hsl : s.length = L := (mem_leaves_full L s).1 hs
      rw [hb0, hb0]
      have h1 : bump (fun γ => tf T σ none (r ++ γ)) s₁
          (tf T σ ov (r ++ s₁) - tf T σ none (r ++ s₁)) s ∈ SCAng.sandI (n + 1) 1 := by
        rw [← hsh s hsl]; exact (hsand s hsl).1
      exact ⟨(hsand s hsl).2, h1, (hsand s hsl).2, h1⟩)
  obtain ⟨hA, hC, -⟩ := hcorner
  refine ⟨fun s => ?_, fun γ => ?_⟩
  · unfold bA
    split_ifs
    · simp only [sub_self, abs_zero]; positivity
    · rw [k6s_blkA_congr L _ _ hsh (fun γ => σ (r ++ γ)) s]
      exact (hA _ s).2
  · unfold bC
    split_ifs
    · simp only [sub_self, abs_zero]; positivity
    · rw [k6s_blkC_congr L _ _ hsh (fun γ' => σ (r ++ γ')) γ]
      exact (hC _ γ).2

/-! ### The induction down the chain -/

private lemma k6s_main {L : ℕ} (hL : 1 ≤ L) (hd : 2 ≤ n + 1) {T : PTree n}
    {isReg : Pos n → Bool} {σu : Bool} {σ : Pos n → Bool} {a : Pos n} {m : ℕ}
    (ha : a.length = m * L) (hregc : ∀ k < m, isReg (a.take (k * L)) = true)
    {α' M Cch C₁ : ℝ} (hα' : 0 ≤ α') (hM : 0 ≤ M) (hCch : 0 ≤ Cch) (hC₁ : 0 ≤ C₁)
    (HA : ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s| ≤ dpow n (α' * L))
    (HdA : ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s -
        bA L T none σu σ (a.take (k * L)) s| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L))))
    (HdC : ∀ k < m, ∀ γ, |bC L T (some (a, pN n)) σu σ (a.take (k * L)) γ -
        bC L T none σu σ (a.take (k * L)) γ| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L))))
    (Htail : ∀ k < m, ∀ r : Pos n, r.length = (k + 1) * L → a.take (k * L) <+: r →
        ∀ z ∈ nodes T, r <+: z → ∀ f, z.length + 1 ≤ r.length + f →
        |expC L T isReg none σu σ f r z| ≤ C₁ * dpow n (α' * ((z.length : ℝ) - r.length))) :
    ∀ (j k : ℕ), k + j + 1 = m → ∀ z ∈ nodes T, a.take (k * L) <+: z → ¬ a <+: z →
      ∀ f, z.length + 1 ≤ k * L + f →
      |expC L T isReg (some (a, pN n)) σu σ f (a.take (k * L)) z -
          expC L T isReg none σu σ f (a.take (k * L)) z| ≤
        M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L)) * ((j : ℝ) + 1) *
          dpow n (α' * ((unionLen [z, a] : ℝ) - k * L)) := by
  set P := dpow n (-(2 * α' * L)) with hPdef
  have hP0 : 0 ≤ P := (k6s_dpow_pos _).le
  have hlenk : ∀ k, k ≤ m → (a.take (k * L)).length = k * L := by
    intro k hk; rw [List.length_take, ha]; exact min_eq_left (Nat.mul_le_mul_right L hk)
  have hshift : ∀ x y : ℝ, y - 2 * L ≤ x → dpow n (α' * x) ≤ P * dpow n (α' * y) := by
    intro x y hxy
    rw [hPdef, ← k6s_dpow_add]
    apply k6s_dpow_anti hd
    nlinarith
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro k hkj z hz hcz haz f hf
  have hk : k < m := by omega
  have hck := hlenk k hk.le
  have hzl : k * L ≤ z.length := by have := hcz.length_le; rw [hck] at this; exact this
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hUz := k6s_unionLen_le hcz (List.take_prefix (k * L) a)
  rw [hck, ha] at hUz
  have hUzR : (unionLen [z, a] : ℝ) + k * L ≤ z.length + m * L := by exact_mod_cast hUz
  set DE := dpow n (α' * ((unionLen [z, a] : ℝ) - k * L)) with hDE
  have hDE0 : 0 ≤ DE := (k6s_dpow_pos _).le
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- the common final estimate for a single changed factor
  have hone : ∀ X : ℝ, X ≤ P * DE → M * (Cch * X) ≤
      M * Cch * (C₁ + 1) * P * ((j : ℝ) + 1) * DE := by
    intro X hX
    have h1 : M * (Cch * X) ≤ M * (Cch * (P * DE)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hCch) hM
    have h2 : (1 : ℝ) ≤ (C₁ + 1) * ((j : ℝ) + 1) := by nlinarith
    have h3 : 0 ≤ M * Cch * P * DE := by positivity
    nlinarith
  simp only [expC, if_pos hcz, if_pos (hregc k hk), hck]
  by_cases hlt : z.length < k * L + L
  · rw [if_pos hlt, if_pos hlt]
    refine (HdC k hk _).trans (hone _ (hshift _ _ ?_))
    have : (z.length : ℝ) < k * L + L := by exact_mod_cast hlt
    nlinarith
  · rw [if_neg hlt, if_neg hlt]
    have hr'len : (z.take (k * L + L)).length = (k + 1) * L := by
      rw [List.length_take]; rw [add_mul, one_mul]; omega
    have hr'z : z.take (k * L + L) <+: z := List.take_prefix _ _
    have hcr' : a.take (k * L) <+: z.take (k * L + L) :=
      List.prefix_take_iff.2 ⟨hcz, by rw [hck]; omega⟩
    have hr'a : z.take (k * L + L) ≠ a := fun h => haz (h ▸ hr'z)
    have hne : ¬ (Option.map Prod.fst (some (a, pN n)) = some (z.take (k * L + L))) := by
      simp only [Option.map_some, Option.some.injEq]
      intro h; exact hr'a h.symm
    have hne' : ¬ (Option.map Prod.fst (none : Option (Pos n × ℝ)) =
        some (z.take (k * L + L))) := by simp
    rw [if_neg hne, if_neg hne']
    have hft : z.length + 1 ≤ (z.take (k * L + L)).length + f := by rw [hr'len]; rw [add_mul, one_mul]; omega
    have htail := Htail k hk _ hr'len hcr' z hz hr'z f hft
    rw [hr'len] at htail
    push_cast at htail
    have hdA := HdA k hk ((z.take (k * L + L)).drop (k * L))
    have hzR : ((k : ℝ) + 1) * L ≤ z.length := by
      have : (k + 1) * L ≤ z.length := by rw [add_mul, one_mul]; omega
      exact_mod_cast this
    by_cases hcont : z.take (k * L + L) = a.take ((k + 1) * L)
    · -- the route of `z` continues along the chain
      have hk1 : k + 1 < m := by
        by_contra h
        have hkm : k + 1 = m := by omega
        apply hr'a
        rw [hcont, hkm, ← ha, List.take_length]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hcz1 : a.take ((k + 1) * L) <+: z := hcont ▸ hr'z
      have hIH := ih j' (by omega) (k + 1) (by omega) z hz hcz1 haz f
        (by rw [add_mul, one_mul]; omega)
      rw [← hcont] at hIH
      have hUz1 := k6s_unionLen_le hcz1 (List.take_prefix ((k + 1) * L) a)
      rw [hlenk (k + 1) hk1.le, ha] at hUz1
      have hUz1R : (unionLen [z, a] : ℝ) + (k + 1) * L ≤ z.length + m * L := by
        exact_mod_cast hUz1
      have hAh := HA k hk ((z.take (k * L + L)).drop (k * L))
      set Ah := bA L T (some (a, pN n)) σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))
      set A0 := bA L T none σu σ (a.take (k * L)) ((z.take (k * L + L)).drop (k * L))
      set E1 := expC L T isReg (some (a, pN n)) σu σ f (z.take (k * L + L)) z
      set E0 := expC L T isReg none σu σ f (z.take (k * L + L)) z
      have hsplit : Ah * E1 - A0 * E0 = (Ah - A0) * E0 + Ah * (E1 - E0) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      -- the first factor
      have hT1 : |Ah - A0| * |E0| ≤ M * Cch * C₁ * (P * DE) := by
        have hx := mul_le_mul hdA htail (abs_nonneg _)
          (mul_nonneg hM (mul_nonneg hCch (k6s_dpow_pos _).le))
        refine hx.trans ?_
        have hprod : dpow n (α' * (((m : ℝ) - (k + 1)) * L)) *
            dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L)) ≤ P * DE := by
          rw [← k6s_dpow_add, ← mul_add]
          apply hshift
          nlinarith
        calc M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L))) *
              (C₁ * dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L)))
            = M * Cch * C₁ * (dpow n (α' * (((m : ℝ) - (k + 1)) * L)) *
              dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L))) := by ring
          _ ≤ M * Cch * C₁ * (P * DE) := mul_le_mul_of_nonneg_left hprod (by positivity)
      -- the second factor
      have hT2 : |Ah| * |E1 - E0| ≤ M * Cch * (C₁ + 1) * P * ((j' : ℝ) + 1) * DE := by
        have hx := mul_le_mul hAh hIH (abs_nonneg _) (k6s_dpow_pos _).le
        refine hx.trans (le_of_eq ?_)
        have hdd : dpow n (α' * L) * dpow n (α' * ((unionLen [z, a] : ℝ) - ((k + 1 : ℕ) : ℝ) * L)) =
            DE := by
          rw [hDE, ← k6s_dpow_add]; push_cast; ring_nf
        calc dpow n (α' * L) * (M * Cch * (C₁ + 1) * P * ((j' : ℝ) + 1) *
              dpow n (α' * ((unionLen [z, a] : ℝ) - ((k + 1 : ℕ) : ℝ) * L)))
            = M * Cch * (C₁ + 1) * P * ((j' : ℝ) + 1) * (dpow n (α' * L) *
              dpow n (α' * ((unionLen [z, a] : ℝ) - ((k + 1 : ℕ) : ℝ) * L))) := by ring
          _ = M * Cch * (C₁ + 1) * P * ((j' : ℝ) + 1) * DE := by rw [hdd]
      have hfin : M * Cch * C₁ * (P * DE) + M * Cch * (C₁ + 1) * P * ((j' : ℝ) + 1) * DE ≤
          M * Cch * (C₁ + 1) * P * (((j' + 1 : ℕ) : ℝ) + 1) * DE := by
        have h0 : 0 ≤ M * Cch * P * DE := by positivity
        push_cast
        nlinarith
      linarith
    · -- the route of `z` leaves the chain in this block
      have hinc1 : ¬ z.take (k * L + L) <+: a := by
        intro h
        apply hcont
        rw [List.prefix_iff_eq_take.mp h, hr'len]
      have hinc2 : ¬ a <+: z.take (k * L + L) := fun h => haz (h.trans hr'z)
      rw [k6s_expC_ov_incomp T isReg σu σ a (pN n) z f _ hinc1 hinc2, ← sub_mul, abs_mul]
      have hx := mul_le_mul hdA htail (abs_nonneg _)
          (mul_nonneg hM (mul_nonneg hCch (k6s_dpow_pos _).le))
      refine hx.trans ?_
      have hprod : dpow n (α' * (((m : ℝ) - (k + 1)) * L)) *
          dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L)) ≤ P * DE := by
        rw [← k6s_dpow_add, ← mul_add]
        apply hshift
        nlinarith
      have h2 : (1 : ℝ) ≤ (C₁ + 1) * ((j : ℝ) + 1) := by nlinarith
      have h3 : 0 ≤ M * Cch * P * DE := by positivity
      calc M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L))) *
            (C₁ * dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L)))
          = M * Cch * C₁ * (dpow n (α' * (((m : ℝ) - (k + 1)) * L)) *
            dpow n (α' * ((z.length : ℝ) - ((k : ℝ) + 1) * L))) := by ring
        _ ≤ M * Cch * C₁ * (P * DE) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = C₁ * (M * Cch * P * DE) := by ring
        _ ≤ ((C₁ + 1) * ((j : ℝ) + 1)) * (M * Cch * P * DE) :=
            mul_le_mul_of_nonneg_right (by nlinarith) h3
        _ = M * Cch * (C₁ + 1) * P * ((j : ℝ) + 1) * DE := by ring

/-! ### Assembly -/

/-- Lemma T on the switched chain blocks (`shell_in_sand`). -/
private lemma k6s_HA {L b : ℕ} {α' : ℝ} {T : PTree n} {σu : Bool} {σ : Pos n → Bool}
    {a : Pos n} {m : ℕ} {J : ℕ → Fin (n + 1)}
    (hTT : ∀ (t : Pos n → ℝ), (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) b) →
      ∀ (τ : Pos n → Bool) (s : Pos n),
        |blkA (𝕜 := ℝ) L t τ s| ≤ ((n + 1 : ℕ) : ℝ) ^ (-(α' * (L : ℝ))))
    (htake : ∀ k ≤ m, a.take (k * L) = K5.node J (k * L))
    (hsis : ∀ k < m, ∀ s ∈ leaves (full L : PTree n),
      tf T σ (some (a, pN n)) (Phi.K4.chainPath J (k * L) ++ s) ∈ SCAng.sandI (n + 1) b) :
    ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s| ≤ dpow n (α' * L) := by
  intro k hk s
  unfold bA
  split_ifs
  · rw [abs_zero]; exact (k6s_dpow_pos _).le
  · have := hTT (fun γ => tf T σ (some (a, pN n)) (a.take (k * L) ++ γ))
      (fun s' hs' => by rw [htake k hk.le]; exact hsis k hk s' hs')
      (fun γ => σ (a.take (k * L) ++ γ)) s
    simpa only [dpow] using this

/-- One switched chain block differs from the unswitched one in its chain shell coordinate only. -/
private lemma k6s_HB (hd : 2 ≤ n + 1) {L b : ℕ} {α' M Cch : ℝ} (hb1 : 1 ≤ b) (hM0 : 0 ≤ M)
    (hCch : 0 ≤ Cch)
    (hMb : ∀ (t : Pos n → ℝ) (s₁ s₂ : Pos n) (δ₁ δ₂ : ℝ),
      (∀ s ∈ leaves (full L : PTree n), t s ∈ SCAng.sandI (n + 1) 1 ∧
        bump t s₁ δ₁ s ∈ SCAng.sandI (n + 1) 1 ∧ bump t s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1 ∧
        bump (bump t s₁ δ₁) s₂ δ₂ s ∈ SCAng.sandI (n + 1) 1) →
      (∀ (τ : Pos n → Bool) (s : Pos n),
        |sd2 (fun x => blkA (𝕜 := ℝ) L x τ s) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |blkA (𝕜 := ℝ) L (bump t s₁ δ₁) τ s - blkA (𝕜 := ℝ) L t τ s| ≤ M * |δ₁|) ∧
      (∀ (σ : Pos n → Bool) (z : Pos n),
        |sd2 (fun x => blkC (𝕜 := ℝ) L x σ z) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |blkC (𝕜 := ℝ) L (bump t s₁ δ₁) σ z - blkC (𝕜 := ℝ) L t σ z| ≤ M * |δ₁|) ∧
      (|sd2 (fun x => fullV (𝕜 := ℝ) L x) t s₁ s₂ δ₁ δ₂| ≤ M * |δ₁| * |δ₂| ∧
        |fullV (𝕜 := ℝ) L (bump t s₁ δ₁) - fullV (𝕜 := ℝ) L t| ≤ M * |δ₁|))
    {T : PTree n} {σu : Bool} {σ : Pos n → Bool} {a : Pos n} {m : ℕ} {J : ℕ → Fin (n + 1)}
    (ha : a = K5.node J (m * L))
    (hsis : ∀ k < m, ∀ s ∈ leaves (full L : PTree n),
      tf T σ (some (a, pN n)) (Phi.K4.chainPath J (k * L) ++ s) ∈ SCAng.sandI (n + 1) b)
    (hsandc : ∀ k ≤ m * L, tv T σ (K5.node J k) ∈ SCAng.sandI (n + 1) b)
    (hdiffc : ∀ j ≤ m * L, |tv T σ (K5.node J j) - tvO T σ a (pN n) (K5.node J j)| ≤
      Cch / Real.sqrt b * dpow n (α' * ((m * L - j : ℕ) : ℝ))) :
    ∀ k < m,
      (∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s -
          bA L T none σu σ (a.take (k * L)) s| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L)))) ∧
      (∀ γ, |bC L T (some (a, pN n)) σu σ (a.take (k * L)) γ -
          bC L T none σu σ (a.take (k * L)) γ| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L)))) := by
  have hal : a.length = m * L := by rw [ha, Bridge.node_length]
  have htake : ∀ k ≤ m, a.take (k * L) = K5.node J (k * L) := by
    intro k hk; rw [ha, Bridge.node_take J (Nat.mul_le_mul_right L hk)]
  intro k hk
  have hkL : k * L + L ≤ m * L := by
    have := Nat.mul_le_mul_right L (show k + 1 ≤ m by omega); rw [add_mul, one_mul] at this
    exact this
  have hs₁l : (K5.node (fun x => J (k * L + x)) L).length = L := Bridge.node_length _ _
  have hrs : a.take (k * L) ++ K5.node (fun x => J (k * L + x)) L = K5.node J (k * L + L) := by
    rw [htake k hk.le, ← k6s_node_shift]
  have hrs' : a.take (k * L + L) = a.take (k * L) ++ K5.node (fun x => J (k * L + x)) L := by
    rw [hrs, show k * L + L = (k + 1) * L by ring, htake (k + 1) (by omega)]
  have hrl : (a.take (k * L)).length = k * L := by
    rw [List.length_take, hal]; exact min_eq_left (Nat.mul_le_mul_right L hk.le)
  have hag : ∀ γ : Pos n, γ.length = L → γ ≠ K5.node (fun x => J (k * L + x)) L →
      tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) = tf T σ none (a.take (k * L) ++ γ) := by
    intro γ hγ hne
    have hlen : (a.take (k * L) ++ γ).length = k * L + L := by
      rw [List.length_append, hrl, hγ]
    have hra : ¬ (a.take (k * L) ++ γ) <+: a := by
      intro h
      have h1 := List.prefix_iff_eq_take.mp h
      rw [hlen, hrs'] at h1
      exact hne (List.append_cancel_left h1)
    have har : ¬ a <+: (a.take (k * L) ++ γ) := by
      intro h
      have hle := h.length_le
      rw [hlen, hal] at hle
      have heq : a = a.take (k * L) ++ γ := h.eq_of_length (by rw [hlen, hal]; omega)
      exact hra (heq ▸ List.prefix_refl _)
    exact k6s_tvO_incomp T σ (pN n) hra har
  have hsd : ∀ γ : Pos n, γ.length = L →
      tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) 1 ∧
        tf T σ none (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) 1 := by
    intro γ hγ
    have hh : tf T σ (some (a, pN n)) (a.take (k * L) ++ γ) ∈ SCAng.sandI (n + 1) b := by
      rw [htake k hk.le]; exact hsis k hk γ ((mem_leaves_full L γ).2 hγ)
    refine ⟨k6s_sand_one hd b hb1 hh, ?_⟩
    by_cases hγs : γ = K5.node (fun x => J (k * L + x)) L
    · rw [hγs, hrs]
      exact k6s_sand_one hd b hb1 (hsandc _ hkL)
    · rw [← hag γ hγ hγs]; exact k6s_sand_one hd b hb1 hh
  obtain ⟨hbA, hbC⟩ := k6s_block_diff hMb hM0 (σu := σu) hag hsd
  have hδ : |tf T σ (some (a, pN n)) (a.take (k * L) ++ K5.node (fun x => J (k * L + x)) L) -
      tf T σ none (a.take (k * L) ++ K5.node (fun x => J (k * L + x)) L)|
      ≤ Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L)) := by
    rw [hrs]
    have h1 := hdiffc (k * L + L) hkL
    rw [abs_sub_comm] at h1
    refine h1.trans ?_
    have hsq : 1 ≤ Real.sqrt b := by
      rw [Real.one_le_sqrt]; exact_mod_cast hb1
    have hcast : ((m * L - (k * L + L) : ℕ) : ℝ) = ((m : ℝ) - (k + 1)) * L := by
      rw [Nat.cast_sub hkL]; push_cast; ring
    rw [hcast]
    apply mul_le_mul_of_nonneg_right _ (k6s_dpow_pos _).le
    exact div_le_self hCch hsq
  exact ⟨fun s => (hbA s).trans (mul_le_mul_of_nonneg_left hδ hM0),
    fun γ => (hbC γ).trans (mul_le_mul_of_nonneg_left hδ hM0)⟩

/-- The unswitched tails below the chain shell sites are `K6First` coefficients. -/
private lemma k6s_Htail {L b : ℕ} (hL1 : 1 ≤ L) {α' C₁ : ℝ} (hF1 : K6First n α' L b C₁)
    {T0 : PTree n} (hbal : Balanced 4 T0) {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped)
    {st : Pos n → Bool} {σu : Bool} {σ : Pos n → Bool} (hσ : TFeas (actT b T0 stopped st) σu σ)
    {a : Pos n} {m : ℕ} {J : ℕ → Fin (n + 1)} (ha : a = K5.node J (m * L))
    (hregT0 : ∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ PTree.IsRegular L b s)
    (hns : ∀ j < m, stopped (K5.node J (j * L)) = false) :
    ∀ k < m, ∀ r : Pos n, r.length = (k + 1) * L → a.take (k * L) <+: r →
      ∀ z ∈ nodes (actT b T0 stopped st), r <+: z → ∀ f, z.length + 1 ≤ r.length + f →
      |expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) none σu σ f r z| ≤
        C₁ * dpow n (α' * ((z.length : ℝ) - r.length)) := by
  have hal : a.length = m * L := by rw [ha, Bridge.node_length]
  have htake : ∀ k ≤ m, a.take (k * L) = K5.node J (k * L) := by
    intro k hk; rw [ha, Bridge.node_take J (Nat.mul_le_mul_right L hk)]
  intro k hk r hrlen hcr z hz hrz f hf
  have hrt : ∀ j ≤ k, r.take (j * L) = K5.node J (j * L) := by
    intro j hj
    have hjk : j * L ≤ k * L := Nat.mul_le_mul_right L hj
    have h1 : a.take (k * L) = r.take ((a.take (k * L)).length) := List.prefix_iff_eq_take.mp hcr
    have hrl : (a.take (k * L)).length = k * L := by
      rw [List.length_take, hal]; exact min_eq_left (Nat.mul_le_mul_right L hk.le)
    rw [hrl] at h1
    have h2 : r.take (j * L) = (r.take (k * L)).take (j * L) := by
      rw [List.take_take, min_eq_left hjk]
    rw [h2, ← h1, List.take_take, min_eq_left hjk, htake j (by omega)]
  have hreg' : ∀ j ≤ k, ∃ s, T0.sub (r.take (j * L)) = some s ∧ PTree.IsRegular L b s := by
    intro j hj
    rw [hrt j hj]
    exact hregT0 j (by omega)
  have hpre : ∀ y, y <+: r → y ≠ r → stopped y = false := by
    intro y hy hyr
    by_contra hs
    have hs' : stopped y = true := by simpa using hs
    obtain ⟨-, hlay⟩ := hstop y hs'
    have hdvd : L ∣ y.length := k6s_layoutAux_dvd L b _ T0 y _ hlay
    obtain ⟨j, hj⟩ := hdvd
    have hylt : y.length < r.length := by
      rcases Nat.lt_or_ge y.length r.length with h | h
      · exact h
      · exact absurd (hy.eq_of_length_le h) hyr
    have hjk : j ≤ k := by
      rw [hrlen, hj] at hylt
      by_contra hjk
      have : (k + 1) * L ≤ L * j := by rw [mul_comm]; exact Nat.mul_le_mul_left L (by omega)
      omega
    have hyeq : y = K5.node J (j * L) := by
      rw [List.prefix_iff_eq_take.mp hy, hj, mul_comm, hrt j hjk]
    rw [hyeq, hns j (by omega)] at hs'
    exact absurd hs' (by simp)
  exact k6s_tail hL1 hF1 hbal hstop hσ hrlen hreg' hpre hz hrz f hf

/-- The final arithmetic: both bounds of `K6Switch` from the case analysis. -/
private lemma k6s_final (hd : 2 ≤ n + 1) {α αp α' A Cp C₁ K Kh zl U mm : ℝ}
    (hααp : α ≤ αp) (hαp0 : 0 ≤ αp) (hαpα' : αp < α') (hA0 : 0 ≤ A) (hCp : 0 ≤ Cp)
    (hC₁ : 0 ≤ C₁) (hzl : 0 ≤ zl) (hzU : zl ≤ U) (hmU : mm ≤ U)
    (hpoly : ∀ x : ℝ, 0 ≤ x → x * dpow n ((α' - αp) * x) ≤ Cp)
    (hK : |K| ≤ C₁ * dpow n (α' * zl))
    (hcase : (Kh = 0 ∧ U ≤ zl) ∨ |Kh - K| ≤ A * mm * dpow n (α' * U) ∨ Kh - K = 0) :
    |Kh| ≤ (C₁ + (A * Cp + C₁)) * dpow n (α * zl) ∧
      |Kh - K| ≤ (C₁ + (A * Cp + C₁)) * dpow n (α * U) := by
  have hU0 : 0 ≤ U := le_trans hzl hzU
  have hD := fun x => (k6s_dpow_pos (n := n) x).le
  have hαz : α * zl ≤ α' * zl := mul_le_mul_of_nonneg_right (by linarith) hzl
  have hKz : |K| ≤ C₁ * dpow n (α * zl) :=
    hK.trans (mul_le_mul_of_nonneg_left (k6s_dpow_anti hd hαz) hC₁)
  have hkey : |Kh - K| ≤ (A * Cp + C₁) * dpow n (α * U) ∧
      |Kh - K| ≤ (A * Cp + C₁) * dpow n (α * zl) := by
    rcases hcase with ⟨h0, hUz⟩ | hb | h0
    · rw [h0, zero_sub, abs_neg]
      have h1 : α * U ≤ α' * zl := by
        have e1 : α * U ≤ αp * U := mul_le_mul_of_nonneg_right hααp hU0
        have e2 : αp * U ≤ αp * zl := mul_le_mul_of_nonneg_left hUz hαp0
        have e3 : αp * zl ≤ α' * zl := mul_le_mul_of_nonneg_right hαpα'.le hzl
        linarith
      have hC : C₁ ≤ A * Cp + C₁ := by have := mul_nonneg hA0 hCp; linarith
      exact ⟨hK.trans (mul_le_mul hC (k6s_dpow_anti hd h1) (hD _) (by positivity)),
        hK.trans (mul_le_mul hC (k6s_dpow_anti hd hαz) (hD _) (by positivity))⟩
    · have hsplit : dpow n (α' * U) = dpow n ((α' - αp) * U) * dpow n (αp * U) := by
        rw [← k6s_dpow_add]; ring_nf
      have hp := hpoly U hU0
      have hbound : |Kh - K| ≤ A * Cp * dpow n (αp * U) := by
        refine hb.trans ?_
        rw [hsplit]
        calc A * mm * (dpow n ((α' - αp) * U) * dpow n (αp * U))
            ≤ A * U * (dpow n ((α' - αp) * U) * dpow n (αp * U)) := by
              apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmU hA0)
              exact mul_nonneg (hD _) (hD _)
          _ = A * (U * dpow n ((α' - αp) * U)) * dpow n (αp * U) := by ring
          _ ≤ A * Cp * dpow n (αp * U) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA0) (hD _)
      have hAC : A * Cp ≤ A * Cp + C₁ := by linarith
      have e1 : α * U ≤ αp * U := mul_le_mul_of_nonneg_right hααp hU0
      have e2 : α * zl ≤ αp * U := by
        have := mul_le_mul_of_nonneg_right hααp hzl
        have := mul_le_mul_of_nonneg_left hzU hαp0
        linarith
      exact ⟨hbound.trans (mul_le_mul hAC (k6s_dpow_anti hd e1) (hD _) (by positivity)),
        hbound.trans (mul_le_mul hAC (k6s_dpow_anti hd e2) (hD _) (by positivity))⟩
    · rw [h0, abs_zero]
      exact ⟨by have := hD (α * U); positivity, by have := hD (α * zl); positivity⟩
  refine ⟨?_, hkey.1.trans (mul_le_mul_of_nonneg_right (by linarith) (hD _))⟩
  have hsum : Kh = K + (Kh - K) := by ring
  rw [hsum]
  refine (abs_add_le _ _).trans ?_
  have h2 := hkey.2
  have h3 : (C₁ + (A * Cp + C₁)) * dpow n (α * zl) =
      C₁ * dpow n (α * zl) + (A * Cp + C₁) * dpow n (α * zl) := by ring
  rw [h3]
  exact add_le_add hKz h2

/-- The three cases of the comparison for one residual site. -/
private lemma k6s_cases {L : ℕ} (hL1 : 1 ≤ L) (hd : 2 ≤ n + 1) {T : PTree n}
    {isReg : Pos n → Bool} {σu : Bool} {σ : Pos n → Bool} {a : Pos n} {m : ℕ} (hm : 1 ≤ m)
    (hal : a.length = m * L) (hregc : ∀ k < m, isReg (a.take (k * L)) = true)
    {α' M Cch C₁ : ℝ} (hα' : 0 ≤ α') (hM : 0 ≤ M) (hCch : 0 ≤ Cch) (hC₁ : 0 ≤ C₁)
    (HA : ∀ k < m, ∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s| ≤ dpow n (α' * L))
    (HB : ∀ k < m,
      (∀ s, |bA L T (some (a, pN n)) σu σ (a.take (k * L)) s -
          bA L T none σu σ (a.take (k * L)) s| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L)))) ∧
      (∀ γ, |bC L T (some (a, pN n)) σu σ (a.take (k * L)) γ -
          bC L T none σu σ (a.take (k * L)) γ| ≤
        M * (Cch * dpow n (α' * (((m : ℝ) - (k + 1)) * L)))))
    (Htail : ∀ k < m, ∀ r : Pos n, r.length = (k + 1) * L → a.take (k * L) <+: r →
        ∀ z ∈ nodes T, r <+: z → ∀ f, z.length + 1 ≤ r.length + f →
        |expC L T isReg none σu σ f r z| ≤ C₁ * dpow n (α' * ((z.length : ℝ) - r.length)))
    (z : Pos n) :
    (k3C L T isReg (some (a, pN n)) σu σ z = 0 ∧ unionLen [z, a] ≤ z.length) ∨
      |k3C L T isReg (some (a, pN n)) σu σ z - k3C L T isReg none σu σ z| ≤
        M * Cch * (C₁ + 1) * dpow n (-(2 * α' * L)) * (m : ℝ) *
          dpow n (α' * (unionLen [z, a] : ℝ)) ∨
      k3C L T isReg (some (a, pN n)) σu σ z - k3C L T isReg none σu σ z = 0 := by
  by_cases hzn : z ∈ nodes T
  · by_cases haz : a <+: z
    · left
      have hmz : m - 1 + 1 ≤ z.length + 1 := by
        have h1 := haz.length_le
        rw [hal] at h1
        have h2 : m ≤ m * L := Nat.le_mul_of_pos_right m hL1
        omega
      have h0 := k6s_expC_ov_zero hL1 T isReg σu σ a (pN n) m hal hregc z haz (m - 1) 0
        (z.length + 1) (by omega) hmz
      simp only [zero_mul, List.take_zero] at h0
      refine ⟨by unfold k3C; rw [if_pos hzn]; exact h0, ?_⟩
      have := k6s_unionLen_le haz (List.prefix_refl a)
      omega
    · right; left
      have hmain := k6s_main hL1 hd hal hregc hα' hM hCch hC₁ HA
        (fun k hk => (HB k hk).1) (fun k hk => (HB k hk).2) Htail (m - 1) 0 (by omega) z hzn
        (by simp) haz (z.length + 1) (by simp)
      simp only [zero_mul, List.take_zero, Nat.cast_zero, sub_zero] at hmain
      have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by
        rw [Nat.cast_sub hm]; push_cast; ring
      rw [hm1] at hmain
      unfold k3C
      rw [if_pos hzn, if_pos hzn]
      exact hmain
  · right; right
    unfold k3C
    rw [if_neg hzn, if_neg hzn, sub_zero]

/-- **K6-SWITCH** (`SCProjNodes.lean:659`) from the earlier node `k6_first` (`SCProjNodes.lean:639`). -/
theorem k6_switch_proof
    (hfirst : ∀ (hd : 2 ≤ n + 1) (hT : LemmaTStmt n),
      ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
        ∃ C : ℝ, 0 ≤ C ∧ K6First n α L b C)
    (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) (hM : MixedBlock n) :
    ∀ α : ℝ, α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ K6Switch n α L b C := by
  intro α hα
  have hαp1 : max α 0 < 1 := max_lt hα (by norm_num)
  have hαp0 : 0 ≤ max α 0 := le_max_right α 0
  have hα'1 : (1 + max α 0) / 2 < 1 := by linarith
  have hα'0 : 0 < (1 + max α 0) / 2 := by linarith
  have hαpα' : max α 0 < (1 + max α 0) / 2 := by linarith
  obtain ⟨L₁, b₁, hL₁, hb₁, hF⟩ := hfirst hd hT _ hα'1
  obtain ⟨L₂, b₂, -, -, hTT⟩ := hT _ hα'1
  obtain ⟨Cch, hCch, bch, -, hchain⟩ := K5.k5_tree_chain_hat hd hα'1
  obtain ⟨Cp, hCp, hpoly⟩ := k6s_poly hd (sub_pos.2 hαpα')
  refine ⟨max L₁ L₂, max (max b₁ b₂) bch, le_trans hL₁ (le_max_left _ _),
    le_trans hb₁ (le_trans (le_max_left _ _) (le_max_left _ _)), fun L hL b hb => ?_⟩
  have hLL₁ : L₁ ≤ L := le_trans (le_max_left _ _) hL
  have hLL₂ : L₂ ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans hL₁ hLL₁
  have hbb₁ : b₁ ≤ b := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hb
  have hbb₂ : b₂ ≤ b := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hb
  have hbbch : bch ≤ b := le_trans (le_max_right _ _) hb
  have hb1 : 1 ≤ b := by omega
  obtain ⟨C₁, hC₁, hF1⟩ := hF L hLL₁ b hbb₁
  obtain ⟨M, hM0, hMb⟩ := hM L
  have hPpos := k6s_dpow_pos (n := n) (-(2 * ((1 + max α 0) / 2) * L))
  have hA0 : 0 ≤ M * Cch * (C₁ + 1) * dpow n (-(2 * ((1 + max α 0) / 2) * L)) := by positivity
  refine ⟨C₁ + (M * Cch * (C₁ + 1) * dpow n (-(2 * ((1 + max α 0) / 2) * L)) * Cp + C₁),
    by positivity, ?_⟩
  intro T0 hbal stopped hstop st σu σ hσ Bbuf ω g J hc z
  obtain ⟨m, hm, hla, ha, hregT0, hns, hregc⟩ := k6s_caseC hL1 hc
  obtain ⟨hq, hside, hbot⟩ := layout_k5_short_proof hd hL1 hm T0 stopped hstop st J hregT0 hns σ
  obtain ⟨hq', hagree, hhat⟩ := k6s_hat_facts hd hb1 hq hbot
  have hsandc := k6s_chain_sand hd hb1 hq hside hbot
  have hdiffc := k6s_chain_diff (hchain b hbbch) J (m * L) _ _ hq hq' hside hagree hbot hhat
  have hsis := shell_in_sand_proof hd hL1 hb1 hstop st hc σ
  rw [hla, Nat.mul_div_cancel _ (by omega : 0 < L)] at hsis
  rw [← ha] at hdiffc
  have hal : (k4a L Bbuf ω g J).length = m * L := by rw [ha, Bridge.node_length]
  have htake : ∀ k ≤ m, (k4a L Bbuf ω g J).take (k * L) = K5.node J (k * L) := by
    intro k hk; rw [ha, Bridge.node_take J (Nat.mul_le_mul_right L hk)]
  have hregc' : ∀ k < m, isRegOf L b T0 stopped ((k4a L Bbuf ω g J).take (k * L)) = true := by
    intro k hk; rw [htake k hk.le]; exact hregc k hk
  have HA := k6s_HA (σu := σu) (hTT L hLL₂ b hbb₂) htake hsis
  have HB := k6s_HB hd hb1 hM0 hCch hMb (σu := σu) ha hsis hsandc hdiffc
  have Htail := k6s_Htail hL1 hF1 hbal hstop hσ ha hregT0 hns
  have hcase := k6s_cases hL1 hd hm hal hregc' hα'0.le hM0 hCch hC₁ HA HB Htail z
  have hzU : (z.length : ℝ) ≤ unionLen [z, k4a L Bbuf ω g J] := by
    exact_mod_cast k6s_unionLen_ge_left z _
  have hmU : (m : ℝ) ≤ unionLen [z, k4a L Bbuf ω g J] := by
    have h1 := k6s_unionLen_ge_right z (k4a L Bbuf ω g J)
    rw [hal] at h1
    have h2 : m ≤ m * L := Nat.le_mul_of_pos_right m hL1
    exact_mod_cast le_trans h2 h1
  refine k6s_final hd (le_max_left α 0) hαp0 hαpα' hA0 hCp hC₁ (Nat.cast_nonneg _) hzU hmU hpoly
    (hF1 T0 hbal stopped hstop st σu σ hσ z) ?_
  rcases hcase with ⟨h0, hle⟩ | h | h
  · exact Or.inl ⟨h0, by exact_mod_cast hle⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

end CritFPTAS.SC.Proj.N
