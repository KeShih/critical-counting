import CritFPTAS.CompT11Defs
import CritFPTAS.snanFinal

/-!
# Proof of `K6-FIRST` (`SCProjNodes.lean:639`; source `proof/projection.md:83, 87–88`)

`|C_z| ≤ C d^{-α|z|}` on the actual tree: along the route every regular block contributes a transfer
`|A_s| ≤ d^{-α₊L}` (Lemma T, `hT`, at the shell probabilities, which lie in `I_b` because a regular
root keeps `L+b` complete levels after shortening and promotion), and the final coefficient (block
interior or last piece of depth `≤ 4(L+b+1)`) is a Poisson coefficient bounded by the uniform
Poisson constant (`hc_poissonConst_uniform`, `snanFinal.lean:164`).

Reused: `hc_poissonConst_uniform`, `norm_poissonSolve_le` (root); `Bridge.{prom_sub, occ_mem,
val_mem, fwdV_mem01, isCritOccTree_of_noPinBelow}`, `SCAng.sand_mem`, `PTree.{sub_of_le_mn,
sub_append, mn_le_prom, last_piece_le, Balanced.sub, mx_cap_le, length_add_mx_sub_le}`.
The tree/layout helpers below are copies (renamed `_k6`) of private lemmas of
`SCProjN_layout_pieces_ok.lean` and `SCShortN_z6_unswitched.lean` (private there, so not importable);
`Trunc` is new (grep `Trunc`, `sub_shortAt`, `mx_shortAt` in CritFPTAS: no public version).
-/

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

/-! ## `dpow` arithmetic -/

private lemma d_one_le_k6 (n : ℕ) : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.succ_pos n

private lemma dpow_nonneg_k6 (x : ℝ) : 0 ≤ dpow n x := by
  unfold dpow; positivity

private lemma dpow_anti_k6 {x y : ℝ} (h : x ≤ y) : dpow n y ≤ dpow n x :=
  Real.rpow_le_rpow_of_exponent_le (d_one_le_k6 n) (neg_le_neg h)

private lemma dpow_add_k6 (x y : ℝ) : dpow n (x + y) = dpow n x * dpow n y := by
  unfold dpow
  rw [neg_add, Real.rpow_add (by positivity)]

private lemma dpow_le_one_k6 {x : ℝ} (hx : 0 ≤ x) : dpow n x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (d_one_le_k6 n) (by linarith)

/-- `1 ≤ d^B d^{-αj}` for `α < 1`, `0 ≤ j ≤ B`. -/
private lemma one_le_absorb_k6 {α : ℝ} (hα : α < 1) {j B : ℝ} (hj : 0 ≤ j) (hjB : j ≤ B) :
    1 ≤ ((n + 1 : ℕ) : ℝ) ^ B * dpow n (α * j) := by
  unfold dpow
  rw [← Real.rpow_add (by positivity)]
  apply Real.one_le_rpow (d_one_le_k6 n)
  have : α * j ≤ j := by nlinarith [mul_nonneg (sub_nonneg.2 hα.le) hj]
  linarith

/-! ## Truncations of slot trees -/

/-- `s` is obtained from `t` by cutting subtrees into leaves. -/
private inductive Trunc : PTree n → PTree n → Prop
  | leaf (t : PTree n) : Trunc .leaf t
  | node (c c' : Fin (n + 1) → PTree n) : (∀ i, Trunc (c' i) (c i)) → Trunc (.node c') (.node c)

private lemma trunc_mx : ∀ {s t : PTree n}, Trunc s t → s.mx ≤ t.mx
  | _, _, Trunc.leaf _ => by simp
  | _, _, Trunc.node _ _ h => mx_node_mono (fun i => trunc_mx (h i))

private lemma trunc_sub : ∀ (p : Pos n) {s t s' : PTree n}, Trunc s t → s.sub p = some s' →
    ∃ t', t.sub p = some t' ∧ Trunc s' t'
  | [], s, t, s', h, hs => by
      rw [sub_nil] at hs; cases hs; exact ⟨t, sub_nil _, h⟩
  | _ :: _, _, _, _, Trunc.leaf _, hs => by simp [PTree.sub] at hs
  | i :: p, _, _, _, Trunc.node _ _ h, hs => by
      rw [sub_cons] at hs ⊢
      exact trunc_sub p (h i) hs

private lemma trunc_cap : ∀ (D : ℕ) (t : PTree n), Trunc (cap D t) t
  | 0, t => by rw [cap_zero]; exact Trunc.leaf t
  | _ + 1, .leaf => by rw [cap_leaf]; exact Trunc.leaf _
  | D + 1, .node c => by rw [cap_node]; exact Trunc.node c _ (fun i => trunc_cap D (c i))

private lemma trunc_shortAt (b : ℕ) : ∀ (t : PTree n) (st : Pos n → Bool), Trunc (shortAt b t st) t
  | .leaf, _ => Trunc.leaf _
  | .node c, st => by
      simp only [shortAt]
      split_ifs
      · exact trunc_cap (b + 1) (.node c)
      · exact Trunc.node c _ (fun i => trunc_shortAt b (c i) _)

private lemma trunc_promAt : ∀ (t : PTree n) (st : Pos n → Bool), Trunc (promAt t st) t
  | .leaf, _ => Trunc.leaf _
  | .node c, st => by
      simp only [promAt]
      split_ifs
      · exact Trunc.leaf _
      · exact Trunc.node c _ (fun i => trunc_promAt (c i) _)

/-! ## Tree helpers (copies of private lemmas, see the module docstring) -/

private lemma mem_nodes_iff_sub_k6 :
    ∀ (T : PTree n) (γ : Pos n), γ ∈ nodes T ↔ ∃ c, T.sub γ = some (.node c)
  | .leaf, γ => by cases γ <;> simp [nodes, PTree.sub]
  | .node c, [] => by simp [nodes]
  | .node c, i :: δ => by
      simp only [nodes, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image, List.cons.injEq, sub_cons]
      constructor
      · rintro ⟨j, δ', hδ', rfl, rfl⟩
        exact (mem_nodes_iff_sub_k6 (c j) δ').mp hδ'
      · intro h
        exact ⟨i, δ, (mem_nodes_iff_sub_k6 (c i) δ).mpr h, rfl, rfl⟩

private lemma length_lt_mx_of_mem_nodes_k6 {T : PTree n} {γ : Pos n} (h : γ ∈ nodes T) :
    γ.length < T.mx := by
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub_k6 T γ).mp h
  have h1 := length_add_mx_sub_le γ hc
  have h2 : 1 ≤ (PTree.node c).mx := by
    have := mn_le_mx (PTree.node c); have := one_le_mn_node c; omega
  omega

private lemma mem_nodes_drop_k6 {T s : PTree n} {r z : Pos n} (hz : z ∈ nodes T)
    (hs : T.sub r = some s) (hrz : r <+: z) : z.drop r.length ∈ nodes s := by
  obtain ⟨c, hc⟩ := (mem_nodes_iff_sub_k6 T z).1 hz
  obtain ⟨q, rfl⟩ := hrz
  rw [List.drop_left]
  rw [sub_append _ _ hs] at hc
  exact (mem_nodes_iff_sub_k6 s q).2 ⟨c, hc⟩

private lemma prom_promAt_k6 : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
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
      · exact Prom.node c _ (fun i => prom_promAt_k6 (c i) (fun δ => st (i :: δ)))

private lemma mn_shortAt_ge_k6 (b : ℕ) :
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
          have h2 := mn_shortAt_ge_k6 b (c i) (fun δ => st (i :: δ))
          omega
        have := le_mn_node hchild
        omega

private lemma mn_shortAt_of_no_stop_lt_k6 (b : ℕ) :
    ∀ (L : ℕ) (T : PTree n) (st : Pos n → Bool),
      (∀ p : Pos n, p.length < L → st p = false) →
      min T.mn (L + b + 1) ≤ (shortAt b T st).mn
  | 0, T, st, _ => by simpa using mn_shortAt_ge_k6 b T st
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
        have h2 := mn_shortAt_of_no_stop_lt_k6 b L (c i) (fun δ => st (i :: δ))
          (fun p hp => hno (i :: p) (by simp; omega))
        omega
      have := le_mn_node hchild
      omega

private lemma sub_shortAt_of_no_strict_stop_k6 (b : ℕ) :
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
      have ih := sub_shortAt_of_no_strict_stop_k6 b v' (c i) (fun δ => st (i :: δ)) hsub
        (fun u hu hne => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          (fun hEq => hne (List.cons.inj hEq).2))
      simpa only [List.cons_append] using ih

/-! ## The layout of `T⁰` (copies of private lemmas of `SCShortN_z6_unswitched.lean`) -/

private lemma mem_pathsLen_k6 :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k ↔ p.length = k
  | 0, p => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map]
      constructor
      · rintro ⟨i, q, hq, rfl⟩
        rw [List.length_cons, (mem_pathsLen_k6 k q).mp hq]
      · intro hp
        cases p with
        | nil => simp at hp
        | cons i q => exact ⟨i, q, (mem_pathsLen_k6 k q).mpr (by simpa using hp), rfl⟩

private lemma layoutAux_eq_unfold_k6 {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ f : ℕ, t.mx ≤ f →
      SC.Phi.Layout2.layoutAux L b f t =
        if L + b + 2 ≤ t.mn then
          ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
            match t.sub p with
            | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
            | none => []
        else [([], PieceKind.last)] := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm f htf
    by_cases hreg : L + b + 2 ≤ t.mn
    · rw [if_pos hreg]
      have hmx : 1 ≤ t.mx := by have := mn_le_mx t; omega
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      unfold SC.Phi.Layout2.layoutAux
      rw [if_pos ⟨hL, hreg⟩]
      congr 1
      refine List.flatMap_congr fun p hp => ?_
      have hplen : p.length = L := (mem_pathsLen_k6 L p).mp hp
      cases hs : t.sub p with
      | none => rfl
      | some s =>
          have hsmx : L + s.mx ≤ t.mx := by have := length_add_mx_sub_le p hs; omega
          have h1 := ih s.mx (by omega) s le_rfl f' (by omega)
          have h2 := ih s.mx (by omega) s le_rfl s.mx le_rfl
          have hEq : SC.Phi.Layout2.layoutAux L b f' s = SC.Phi.Layout2.layoutT0 L b s := by
            unfold SC.Phi.Layout2.layoutT0; rw [h1, ← h2]
          dsimp only
          rw [hEq]
    · rw [if_neg hreg]
      cases f with
      | zero => simp [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hreg]
      | succ f' => unfold SC.Phi.Layout2.layoutAux; rw [if_neg (fun h => hreg h.2)]

private lemma layoutT0_unfold_k6 {L b : ℕ} (hL : 1 ≤ L) (t : PTree n) :
    SC.Phi.Layout2.layoutT0 L b t =
      if L + b + 2 ≤ t.mn then
        ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
          match t.sub p with
          | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
          | none => []
      else [([], PieceKind.last)] :=
  layoutAux_eq_unfold_k6 hL t.mx t le_rfl t.mx le_rfl

private lemma mem_layoutT0_props_k6 {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {v : Pos n} {k : PieceKind},
      (v, k) ∈ SC.Phi.Layout2.layoutT0 L b t →
      L ∣ v.length ∧
      (∃ s, t.sub v = some s ∧ (k = PieceKind.regular ↔ L + b + 2 ≤ s.mn)) ∧
      (k = PieceKind.regular ∨ k = PieceKind.last) ∧
      (∀ j : ℕ, j * L < v.length →
        (v.take (j * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm v k hv
    rw [layoutT0_unfold_k6 hL] at hv
    split_ifs at hv with hreg
    · rcases List.mem_cons.mp hv with h0 | htail
      · simp only [Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        exact ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, Or.inl rfl, fun j hj => by simp at hj⟩
      · rw [List.mem_flatMap] at htail
        obtain ⟨p, hp, hmem⟩ := htail
        have hplen : p.length = L := (mem_pathsLen_k6 L p).mp hp
        cases hs : t.sub p with
        | none => rw [hs] at hmem; simp at hmem
        | some s =>
            rw [hs] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k'⟩, hq, rfl, rfl⟩ := hmem
            have hsmx : L + s.mx ≤ t.mx := by have := length_add_mx_sub_le p hs; omega
            obtain ⟨⟨c, hc⟩, ⟨sv, hsv, hkreg⟩, hkind, hanc⟩ := ih s.mx (by omega) s le_rfl hq
            refine ⟨⟨c + 1, ?_⟩, ⟨sv, ?_, hkreg⟩, hkind, ?_⟩
            · rw [List.length_append, hplen, hc]; ring
            · rw [sub_append p q hs]; exact hsv
            · intro j hj
              cases j with
              | zero =>
                  rw [Nat.zero_mul, List.take_zero, layoutT0_unfold_k6 hL, if_pos hreg]
                  exact List.mem_cons_self
              | succ j' =>
                  have hj' : j' * L < q.length := by
                    simp only [List.length_append, hplen, Nat.succ_mul] at hj
                    omega
                  have htake : (p ++ q).take ((j' + 1) * L) = p ++ q.take (j' * L) := by
                    have heq : (j' + 1) * L = p.length + j' * L := by rw [hplen]; ring
                    rw [heq, List.take_append, List.take_of_length_le (by omega),
                      Nat.add_sub_cancel_left]
                  rw [htake, layoutT0_unfold_k6 hL, if_pos hreg]
                  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
                  rw [hs]
                  exact List.mem_map.mpr ⟨(q.take (j' * L), .regular), hanc j' hj', rfl⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      exact ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, Or.inr rfl, fun j hj => by simp at hj⟩

private lemma layoutT0_child_mem_k6 {L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {r s : Pos n},
      (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t → s.length = L →
      ∃ k : PieceKind, (r ++ s, k) ∈ SC.Phi.Layout2.layoutT0 L b t := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm r s hr hsL
    rw [layoutT0_unfold_k6 hL] at hr
    split_ifs at hr with hreg
    · rcases List.mem_cons.mp hr with h0 | htail
      · simp only [Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, -⟩
        obtain ⟨sv, hsv, -⟩ := sub_of_le_mn (t := t) s (by omega)
        rw [List.nil_append]
        by_cases hsv_reg : L + b + 2 ≤ sv.mn
        · refine ⟨.regular, ?_⟩
          rw [layoutT0_unfold_k6 hL, if_pos hreg]
          refine List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨s, (mem_pathsLen_k6 L s).mpr hsL, ?_⟩)
          rw [hsv]
          refine List.mem_map.mpr ⟨([], .regular), ?_, by simp⟩
          rw [layoutT0_unfold_k6 hL, if_pos hsv_reg]; exact List.mem_cons_self
        · refine ⟨.last, ?_⟩
          rw [layoutT0_unfold_k6 hL, if_pos hreg]
          refine List.mem_cons_of_mem _
            (List.mem_flatMap.mpr ⟨s, (mem_pathsLen_k6 L s).mpr hsL, ?_⟩)
          rw [hsv]
          refine List.mem_map.mpr ⟨([], .last), ?_, by simp⟩
          rw [layoutT0_unfold_k6 hL, if_neg hsv_reg]; exact List.mem_singleton_self _
      · rw [List.mem_flatMap] at htail
        obtain ⟨p, hp, hmem⟩ := htail
        have hplen : p.length = L := (mem_pathsLen_k6 L p).mp hp
        cases hsub : t.sub p with
        | none => rw [hsub] at hmem; simp at hmem
        | some sp =>
            rw [hsub] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k'⟩, hq, rfl, rfl⟩ := hmem
            have hsmx : L + sp.mx ≤ t.mx := by have := length_add_mx_sub_le p hsub; omega
            obtain ⟨k, hk⟩ := ih sp.mx (by omega) sp le_rfl hq hsL
            refine ⟨k, ?_⟩
            rw [layoutT0_unfold_k6 hL, if_pos hreg, List.append_assoc]
            refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
            rw [hsub]
            exact List.mem_map.mpr ⟨(q ++ s, k), hk, rfl⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hr
      cases hr.2

/-! ## Regular roots of the inherited layout -/

/-- Copy of the private `isRegOf_spec_scproj` (`SCProjN_layout_pieces_ok.lean:178`). -/
private lemma isRegOf_spec_k6 {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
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

/-- Converse of `isRegOf_spec_k6` (definition of `inheritLayout`, `SCPhi2Filter.lean:202`). -/
private lemma isRegOf_of_k6 {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool} {r : Pos n}
    (hr : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0) (hrs : stopped r = false)
    (hns : ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false) :
    isRegOf L b T0 stopped r = true := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter]
  refine ⟨(r, PieceKind.regular), ⟨hr, ?_⟩, ?_⟩
  · simp only [Bool.not_eq_true', List.any_eq_false]
    intro q _ hq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
    rw [hns q.1 hq.1.2 hq.2] at hq
    exact Bool.false_ne_true hq.1.1
  · simp [hrs]

/-- (F1) regular roots keep `L+b` complete levels (`SCProjN_layout_pieces_ok.lean:207`, `Probe2LAYOUTTree.lean:578`). -/
private lemma reg_mn_k6 {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) {T0 : PTree n}
    {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) {r : Pos n}
    (hr : isRegOf L b T0 stopped r = true) :
    ∃ s₂, (actT b T0 stopped st).sub r = some s₂ ∧ L + b ≤ s₂.mn := by
  obtain ⟨hrmem, hrstop, hns⟩ := isRegOf_spec_k6 hstop hr
  obtain ⟨hrdvd, ⟨s, hs, hiff⟩, -, hanc⟩ := mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hrmem
  have hsmn : L + b + 2 ≤ s.mn := hiff.mp rfl
  have hsubshort : (shortAt b T0 stopped).sub r =
      some (shortAt b s (fun δ => stopped (r ++ δ))) :=
    sub_shortAt_of_no_strict_stop_k6 b r T0 stopped hs hns
  have hshortmn : L + b + 1 ≤ (shortAt b s (fun δ => stopped (r ++ δ))).mn := by
    have hno : ∀ p : Pos n, p.length < L → stopped (r ++ p) = false := by
      intro p hp
      cases hstp : stopped (r ++ p)
      · rfl
      · exfalso
        by_cases hp0 : p = []
        · subst p
          simp only [List.append_nil, hrstop, Bool.false_eq_true] at hstp
        · have hqdvd := (mem_layoutT0_props_k6 hL T0.mx T0 le_rfl (hstop (r ++ p) hstp).2).1
          rw [List.length_append] at hqdvd
          have hpdvd : L ∣ p.length := (Nat.dvd_add_right hrdvd).mp hqdvd
          have hppos : 0 < p.length := List.length_pos_of_ne_nil hp0
          have := Nat.le_of_dvd hppos hpdvd
          omega
    have h := mn_shortAt_of_no_stop_lt_k6 b L s (fun δ => stopped (r ++ δ)) hno
    omega
  have hprefix_T0 : ∀ k ≤ r.length,
      ∃ sw, T0.sub (r.take k) = some sw ∧ b + 2 ≤ sw.mn := by
    intro k hk
    set j := k / L
    have hjk : j * L ≤ k := Nat.div_mul_le_self k L
    have hmemj : (r.take (j * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
      rcases Nat.lt_or_ge (j * L) r.length with hlt | hge
      · exact hanc j hlt
      · rw [show j * L = r.length by omega, List.take_length]; exact hrmem
    obtain ⟨-, ⟨sr, hsr, hsriff⟩, -, -⟩ := mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hmemj
    have hsrmn : L + b + 2 ≤ sr.mn := hsriff.mp rfl
    set p := (r.take k).drop (j * L)
    have hplen : p.length ≤ L := by
      have hmod : k % L < L := Nat.mod_lt k (by omega)
      have hdm : L * j + k % L = k := Nat.div_add_mod k L
      simp only [p, List.length_drop, List.length_take, min_eq_left hk]
      have heq : k - j * L = k % L := (Nat.sub_eq_iff_eq_add hjk).2 (by
        simpa [Nat.add_comm, Nat.mul_comm] using hdm.symm)
      rw [heq]
      exact hmod.le
    obtain ⟨sw, hsw, hswmn⟩ := sub_of_le_mn (t := sr) p (by omega)
    have hconcat : r.take (j * L) ++ p = r.take k := by
      have htake_j : (r.take k).take (j * L) = r.take (j * L) := by
        rw [List.take_take, min_eq_left hjk]
      dsimp only [p]
      rw [← htake_j, List.take_append_drop]
    refine ⟨sw, ?_, by omega⟩
    rw [← hconcat, sub_append _ _ hsr]
    exact hsw
  have hprefix_short : ∀ k ≤ r.length, ∀ s',
      (shortAt b T0 stopped).sub (r.take k) = some s' → 2 ≤ s'.mn := by
    intro k hk s' hs'
    obtain ⟨sw, hsw, hswmn⟩ := hprefix_T0 k hk
    have hno : ∀ u : Pos n, u <+: r.take k → u ≠ r.take k → stopped u = false := by
      intro u hu hne
      apply hns u (hu.trans (List.take_prefix _ _))
      intro hur
      subst u
      apply hne
      have hlen := hu.length_le
      rw [List.length_take, min_eq_left hk] at hlen
      have hkr : k = r.length := by omega
      rw [hkr, List.take_length]
    have hsub := sub_shortAt_of_no_strict_stop_k6 b (r.take k) T0 stopped hsw hno
    rw [hsub] at hs'
    cases hs'
    have := mn_shortAt_ge_k6 b sw (fun δ => stopped (r.take k ++ δ))
    omega
  obtain ⟨s₂, hs₂, hp₂⟩ := Bridge.prom_sub r (prom_promAt_k6 (shortAt b T0 stopped) st)
    hsubshort (fun k hk s' hs' => hprefix_short k hk s' hs')
  refine ⟨s₂, hs₂, ?_⟩
  have := mn_le_prom hp₂
  omega

/-- (F2) a non-regular route root carries a piece of depth `≤ 4(L+b+1)` (`projection.md:19`, `shortening.md:13`). -/
private lemma nonreg_mx_k6 {K L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n} (hbal : Balanced (K + 1) T0)
    {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool) {r : Pos n}
    (hroot : r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 stopped r0 = true ∧ s0.length = L ∧
      r = r0 ++ s0)
    (hnr : isRegOf L b T0 stopped r = false) {s : PTree n}
    (hs : (actT b T0 stopped st).sub r = some s) : s.mx ≤ (K + 1) * (L + b + 1) := by
  have hBge : L + b + 1 ≤ (K + 1) * (L + b + 1) := Nat.le_mul_of_pos_left _ (by omega : 0 < K + 1)
  obtain ⟨s1, hs1, hts1⟩ := trunc_sub r (trunc_promAt (shortAt b T0 stopped) st) hs
  obtain ⟨s0, hs0, hts0⟩ := trunc_sub r (trunc_shortAt b T0 stopped) hs1
  have hmx1 := trunc_mx hts1
  have hmx0 := trunc_mx hts0
  have hns : ∀ u : Pos n, u <+: r → u ≠ r → stopped u = false := by
    intro u hu hne
    rcases hroot with rfl | ⟨r0, s0', hr0, hs0'L, rfl⟩
    · exact absurd (List.prefix_nil.mp hu) hne
    · obtain ⟨hr0mem, hr0stop, hr0ns⟩ := isRegOf_spec_k6 hstop hr0
      have hr0dvd := (mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hr0mem).1
      cases hsu : stopped u
      · rfl
      · exfalso
        have hudvd := (mem_layoutT0_props_k6 hL T0.mx T0 le_rfl (hstop u hsu).2).1
        have h1 := hu.length_le
        have h2 : u.length ≠ (r0 ++ s0').length := fun h => hne (hu.eq_of_length h)
        rw [List.length_append, hs0'L] at h1 h2
        have hule : u.length ≤ r0.length := by
          obtain ⟨a, ha⟩ := hudvd
          obtain ⟨c, hc⟩ := hr0dvd
          rw [ha, hc] at h1 h2 ⊢
          have hac : a < c + 1 := by
            by_contra hcon
            have : L * (c + 1) ≤ L * a := Nat.mul_le_mul_left L (by omega)
            rw [Nat.mul_add, Nat.mul_one] at this
            omega
          exact Nat.mul_le_mul_left L (by omega)
        have hur0 : u <+: r0 := List.prefix_of_prefix_length_le hu (List.prefix_append r0 s0') hule
        by_cases hu0 : u = r0
        · subst hu0; rw [hr0stop] at hsu; exact Bool.false_ne_true hsu
        · rw [hr0ns u hur0 hu0] at hsu; exact Bool.false_ne_true hsu
  by_cases hreg0 : L + b + 2 ≤ s0.mn
  · have hrmem : (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
      rcases hroot with rfl | ⟨r0, s0', hr0, hs0'L, rfl⟩
      · rw [sub_nil] at hs0
        cases hs0
        rw [layoutT0_unfold_k6 hL, if_pos hreg0]
        exact List.mem_cons_self
      · obtain ⟨hr0mem, -, -⟩ := isRegOf_spec_k6 hstop hr0
        obtain ⟨k, hk⟩ := layoutT0_child_mem_k6 hL T0.mx T0 le_rfl hr0mem hs0'L
        obtain ⟨-, ⟨s', hs', hiff⟩, -, -⟩ := mem_layoutT0_props_k6 hL T0.mx T0 le_rfl hk
        rw [hs0] at hs'
        cases hs'
        rw [← hiff.mpr hreg0]
        exact hk
    cases hrs : stopped r
    · exfalso
      have := isRegOf_of_k6 hrmem hrs hns
      rw [hnr] at this
      exact Bool.false_ne_true this
    · have hsub := sub_shortAt_of_no_strict_stop_k6 b r T0 stopped hs0 hns
      obtain rfl : s1 = shortAt b s0 (fun δ => stopped (r ++ δ)) :=
        Option.some.inj (hs1.symm.trans hsub)
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s0.mn)
      have hcap : shortAt b (PTree.node c) (fun δ => stopped (r ++ δ)) =
          cap (b + 1) (PTree.node c) := by
        simp [shortAt, hrs]
      have := mx_cap_le (PTree.node c) (b + 1)
      rw [hcap] at hmx1
      omega
  · have hnreg : ¬ PTree.IsRegular L b s0 := by unfold PTree.IsRegular; omega
    have := last_piece_le (hbal.sub r hs0) hnreg
    omega

/-! ## Coefficient bounds -/

private lemma sp_mem_k6 (σ : Pos n → Bool) (γ : Pos n) : 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  cases h : σ γ <;> simp [sp, bv, h]

private lemma psiK_real_k6 (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV_mem01_k6 (hd : 2 ≤ n + 1) : ∀ (h : ℕ) (x : Pos n → ℝ),
    (∀ γ, 0 ≤ x γ ∧ x γ ≤ 1) → 0 ≤ fullV (𝕜 := ℝ) h x ∧ fullV (𝕜 := ℝ) h x ≤ 1
  | 0, x, hx => by simpa [fullV] using hx []
  | h + 1, x, hx => by
      simp only [fullV, psiK_real_k6]
      exact Bridge.fwdV_mem01 (lamc_pos hd).le (fun i => fullV_mem01_k6 hd h _ (fun γ => hx _))

/-- `|gExt g J| ≤ ‖g‖` (`gExt` is a value of `g` or `0`). -/
private lemma abs_gExt_le_k6 {S : Finset (Pos n)} (g : hcΩ (tG n) S → ℝ) (J : Finset (Pos n)) :
    |gExt (tG n) g J| ≤ ‖g‖ := by
  unfold gExt
  split_ifs with hJ
  · exact norm_le_pi_norm g ⟨J, hJ⟩
  · simp

/-- Poisson coefficient bound `|c_z| ≤ 2C‖W‖` (`projection.md:44`, `SCAnPoisson.lean:352`). -/
private lemma abs_poisC_le_k6 {S : Finset (Pos n)} {C Wb : ℝ}
    (hC : poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S ≤ C)
    (hWb : 0 ≤ Wb) (W : hcΩ (tG n) S → ℝ) (hW : ∀ I, |W I| ≤ Wb) (I : Finset (Pos n))
    (z : Pos n) : |poisC W I z| ≤ 2 * (C * Wb) := by
  have hWn : ‖W‖ ≤ Wb := (pi_norm_le_iff_of_nonneg hWb).2 (fun I => by
    rw [Real.norm_eq_abs]; exact hW I)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) hC
  have hg : ‖poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S W‖ ≤
      C * Wb :=
    (norm_poissonSolve_le _ _ _ W).trans (mul_le_mul hC hWn (norm_nonneg _) hC0)
  unfold poisC
  calc _ ≤ |gExt (tG n) (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1)))
              (hcAgree (tG n) S) S W) (insert z (I.erase z))| +
            |gExt (tG n) (poissonSolve (hcWt (tG n) S (fun _ => lamc (n + 1)))
              (hcAgree (tG n) S) S W) (I.erase z)| := abs_sub _ _
    _ ≤ C * Wb + C * Wb :=
        add_le_add ((abs_gExt_le_k6 _ _).trans hg) ((abs_gExt_le_k6 _ _).trans hg)
    _ = 2 * (C * Wb) := by ring

/-- Bound on the block remainder `blkW` (`SCProjDefs.lean:223`). -/
private lemma abs_blkW_le_k6 (hd : 2 ≤ n + 1) {L : ℕ} {t : Pos n → ℝ}
    (ht : ∀ γ, 0 ≤ t γ ∧ t γ ≤ 1) {τ : Pos n → Bool}
    (hA : ∀ s, |blkA (𝕜 := ℝ) L t τ s| ≤ 1) (I : Finset (Pos n)) :
    |blkW (𝕜 := ℝ) L t τ I| ≤ 1 + ((leaves (full L : PTree n)).card : ℝ) := by
  have hb01 : ∀ x : Bool, 0 ≤ (bK (𝕜 := ℝ) x) ∧ (bK (𝕜 := ℝ) x) ≤ 1 := by
    intro x; cases x <;> simp [bK]
  have hF := fullV_mem01_k6 hd L t ht
  have h1 : |fullV (𝕜 := ℝ) L t - bK (𝕜 := ℝ) (blkSpin L τ I [])| ≤ 1 := by
    have := hb01 (blkSpin L τ I [])
    rw [abs_le]; constructor <;> linarith [hF.1, hF.2]
  have h2 : |∑ s ∈ leaves (full L : PTree n), blkA (𝕜 := ℝ) L t τ s *
      (t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L τ I) s)) - bK (𝕜 := ℝ) (τ s))| ≤
      ((leaves (full L : PTree n)).card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [abs_mul]
    have hy : |t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L τ I) s)) - bK (𝕜 := ℝ) (τ s)| ≤ 1 := by
      have hu := hb01 (parS false (blkSpin L τ I) s)
      have hv := hb01 (τ s)
      have hts := ht s
      have h3 : 0 ≤ t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L τ I) s)) :=
        mul_nonneg hts.1 (by linarith)
      have h4 : t s * (1 - bK (𝕜 := ℝ) (parS false (blkSpin L τ I) s)) ≤ 1 := by nlinarith
      rw [abs_le]; constructor <;> linarith
    calc |blkA (𝕜 := ℝ) L t τ s| * _ ≤ 1 * 1 := mul_le_mul (hA s) hy (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  unfold blkW
  calc _ ≤ _ + _ := abs_sub _ _
    _ ≤ 1 + ((leaves (full L : PTree n)).card : ℝ) := add_le_add h1 h2

/-- The last-piece remainder `t_v − σ_v` is bounded by one. -/
private lemma abs_lastW_le_k6 (hd : 2 ≤ n + 1) (s : PTree n) (pin : Pos n → Bool)
    (I : Finset (Pos n)) : |lastW s pin I| ≤ 1 := by
  unfold lastW
  have hv := Bridge.val_mem hd s (sp pin) (fun γ => sp_mem_k6 pin γ)
  have hbv : 0 ≤ bv (lastSpin s pin I []) ∧ bv (lastSpin s pin I []) ≤ 1 := by
    unfold bv; split_ifs <;> norm_num
  rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hbv.1, hbv.2]

/-! ## The route induction -/

/-- Route bound for `expC` by induction on the fuel (`projection.md:87–88`). -/
private lemma expC_le_k6 {L B : ℕ} (hLB : L ≤ B) {T : PTree n} {isReg : Pos n → Bool} {σu : Bool}
    {σ : Pos n → Bool} {z : Pos n} (hz : z ∈ nodes T) {α αp M : ℝ} (hα : α ≤ αp) (hα1 : α < 1)
    (hM : 0 ≤ M)
    (hA : ∀ r s, isReg r = true → |bA L T none σu σ r s| ≤ dpow n (αp * L))
    (hC : ∀ r γ, isReg r = true → |bC L T none σu σ r γ| ≤ M)
    (hlast : ∀ s : PTree n, s.mx ≤ B → ∀ (σ' : Pos n → Bool) (γ : Pos n), |lastC s σ' γ| ≤ M)
    (hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isReg r0 = true ∧ s0.length = L ∧ r = r0 ++ s0) →
      isReg r = false → ∀ s, T.sub r = some s → s.mx ≤ B) :
    ∀ (f : ℕ) (r : Pos n),
      (r = [] ∨ ∃ r0 s0 : Pos n, isReg r0 = true ∧ s0.length = L ∧ r = r0 ++ s0) →
      |expC L T isReg none σu σ f r z| ≤
        M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) * dpow n (α * ((z.length : ℝ) - r.length)) := by
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hRHS : ∀ x : ℝ, 0 ≤ M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) * dpow n x := fun x =>
    mul_nonneg (mul_nonneg hM (Real.rpow_nonneg hd0.le _)) (dpow_nonneg_k6 x)
  have habs : ∀ j : ℕ, j ≤ B → M ≤ M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) * dpow n (α * j) := by
    intro j hj
    have := one_le_absorb_k6 (n := n) hα1 (Nat.cast_nonneg j) (by exact_mod_cast hj : (j : ℝ) ≤ B)
    rw [mul_assoc]
    exact le_mul_of_one_le_right hM this
  intro f
  induction f with
  | zero => intro r _; simp only [expC, abs_zero]; exact hRHS _
  | succ f ih =>
    intro r hroot
    simp only [expC]
    by_cases hpre : r <+: z
    · rw [if_pos hpre]
      have hzr : r.length ≤ z.length := hpre.length_le
      have hcast : ((z.length : ℝ) - r.length) = ((z.length - r.length : ℕ) : ℝ) := by
        rw [Nat.cast_sub hzr]
      by_cases hreg : isReg r = true
      · rw [if_pos hreg]
        by_cases hlt : z.length < r.length + L
        · rw [if_pos hlt, hcast]
          exact (hC r _ hreg).trans (habs _ (by omega))
        · rw [if_neg hlt, if_neg (by simp)]
          have hr'len : (z.take (r.length + L)).length = r.length + L := by
            rw [List.length_take]; omega
          have hrr' : r <+: z.take (r.length + L) :=
            List.prefix_take_iff.mpr ⟨hpre, by omega⟩
          obtain ⟨s0, hs0⟩ := hrr'
          have hs0len : s0.length = L := by
            have := congrArg List.length hs0
            rw [List.length_append, hr'len] at this
            omega
          have hih := ih (z.take (r.length + L)) (Or.inr ⟨r, s0, hreg, hs0len, hs0.symm⟩)
          rw [abs_mul]
          calc _ ≤ dpow n (αp * L) * (M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) *
                dpow n (α * ((z.length : ℝ) - (z.take (r.length + L)).length))) :=
                mul_le_mul (hA r _ hreg) hih (abs_nonneg _) (dpow_nonneg_k6 _)
            _ ≤ dpow n (α * L) * (M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) *
                dpow n (α * ((z.length : ℝ) - (z.take (r.length + L)).length))) :=
                mul_le_mul_of_nonneg_right
                  (dpow_anti_k6 (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg L))) (hRHS _)
            _ = M * ((n + 1 : ℕ) : ℝ) ^ (B : ℝ) * dpow n (α * ((z.length : ℝ) - r.length)) := by
                rw [hr'len]
                push_cast
                rw [show α * ((z.length : ℝ) - r.length) =
                    α * L + α * ((z.length : ℝ) - (r.length + L)) by ring, dpow_add_k6]
                ring
      · rw [if_neg hreg]
        have hnr : isReg r = false := by simpa using hreg
        unfold lC
        split_ifs with hpar
        · rw [abs_zero]; exact hRHS _
        · split
          · rename_i s hsub
            have hmx := hdepth r hroot hnr s hsub
            have hzs : z.drop r.length ∈ nodes s := mem_nodes_drop_k6 hz hsub hpre
            have hlen := length_lt_mx_of_mem_nodes_k6 hzs
            rw [List.length_drop] at hlen
            rw [hcast]
            exact (hlast s hmx _ _).trans (habs _ (by omega))
          · rw [abs_zero]; exact hRHS _
    · rw [if_neg hpre, abs_zero]; exact hRHS _

/-- **Node K6-FIRST**, frozen statement `SCProjNodes.lean:639` (`projection.md:83, 87–88`). -/
theorem k6_first_bal (hd : 2 ≤ n + 1) (hT : LemmaTStmt n) :
    ∀ (K : ℕ) (α : ℝ), α < 1 → ∃ L₀ b₀ : ℕ, 1 ≤ L₀ ∧ 2 ≤ b₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ b : ℕ, b₀ ≤ b →
      ∃ C : ℝ, 0 ≤ C ∧ CompT11.K6FirstB n K α L b C := by
  intro K α hα
  have hαp1 : max α 0 < 1 := max_lt hα one_pos
  obtain ⟨L₀, b₀, hL₀, hb₀, hTb⟩ := hT (max α 0) hαp1
  refine ⟨L₀, max b₀ 2, hL₀, le_max_right _ _, fun L hL b hb => ?_⟩
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  have hb2 : 2 ≤ b := le_trans (le_max_right _ _) hb
  have hbb₀ : b₀ ≤ b := le_trans (le_max_left _ _) hb
  obtain ⟨CP, hCP0, hCP⟩ := hc_poissonConst_uniform (𝕜 := ℝ) ({lamc (n + 1)} : Finset ℝ)
    (nodes (full ((K + 1) * (L + b + 1)) : PTree n)).card
  have hWb : (0 : ℝ) ≤ 1 + ((leaves (full L : PTree n)).card : ℝ) := by positivity
  have hM : (0 : ℝ) ≤ 2 * (CP * (1 + ((leaves (full L : PTree n)).card : ℝ))) := by positivity
  refine ⟨2 * (CP * (1 + ((leaves (full L : PTree n)).card : ℝ))) *
    ((n + 1 : ℕ) : ℝ) ^ (((K + 1) * (L + b + 1) : ℕ) : ℝ), by positivity, ?_⟩
  intro T0 hbal0 stopped hstop st σu σ _ z
  have hbal : Balanced (K + 1) T0 := CompT11.balanced_mono_t11 (Nat.le_succ K) hbal0
  have hPC : ∀ S : Finset (Pos n), S ⊆ nodes (full ((K + 1) * (L + b + 1)) : PTree n) →
      poissonConst (𝕜 := ℝ) (hcWt (tG n) S (fun _ => lamc (n + 1))) (hcAgree (tG n) S) S ≤ CP :=
    fun S hS => hCP (Pos n) (tG n) S _ (Finset.card_le_card hS)
      (fun _ _ => Finset.mem_singleton_self _)
  have ht01 : ∀ r γ, 0 ≤ tf (actT b T0 stopped st) σ none (r ++ γ) ∧
      tf (actT b T0 stopped st) σ none (r ++ γ) ≤ 1 := fun r γ =>
    Bridge.occ_mem hd _ (fun γ' => sp_mem_k6 σ γ') _
  -- (F1) ⇒ the shell probabilities of a regular block lie in `I_b`
  have hsand : ∀ r, isRegOf L b T0 stopped r = true → ∀ s ∈ leaves (full L : PTree n),
      tf (actT b T0 stopped st) σ none (r ++ s) ∈ SCAng.sandI (n + 1) b := by
    intro r hr s hs
    have hsL : s.length = L := (mem_leaves_full L s).1 hs
    obtain ⟨s₂, hs₂, hmn⟩ := reg_mn_k6 hL1 hb2 hstop st hr
    obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := s₂) s (by omega)
    have hsub : (actT b T0 stopped st).sub (r ++ s) = some sv := by
      rw [sub_append _ _ hs₂]; exact hsv
    have hnb : NoPinBelow b sv := (noPinBelow_iff b sv).2 (by omega)
    have hcrit := Bridge.isCritOccTree_of_noPinBelow hd hnb
      (σ := fun δ => sp σ (r ++ s ++ δ)) (fun δ => sp_mem_k6 σ _)
    have hmem := SCAng.sand_mem hd (by omega : 1 ≤ b) hcrit
    simp only [tf, tv, Bridge.occ, hsub]
    simpa [Bridge.occ] using hmem
  -- Lemma T at the shell probabilities
  have hTA : ∀ r, isRegOf L b T0 stopped r = true → ∀ s,
      |blkA (𝕜 := ℝ) L (fun γ => tf (actT b T0 stopped st) σ none (r ++ γ))
        (fun γ => σ (r ++ γ)) s| ≤ dpow n (max α 0 * L) :=
    fun r hr s => hTb L hL b hbb₀ _ (hsand r hr) _ s
  have hA : ∀ r s, isRegOf L b T0 stopped r = true →
      |bA L (actT b T0 stopped st) none σu σ r s| ≤ dpow n (max α 0 * L) := by
    intro r s hr
    unfold bA
    split_ifs
    · rw [abs_zero]; exact dpow_nonneg_k6 _
    · exact hTA r hr s
  have hC : ∀ r γ, isRegOf L b T0 stopped r = true →
      |bC L (actT b T0 stopped st) none σu σ r γ| ≤
        2 * (CP * (1 + ((leaves (full L : PTree n)).card : ℝ))) := by
    intro r γ hr
    unfold bC
    split_ifs
    · rw [abs_zero]; exact hM
    · unfold blkC
      refine abs_poisC_le_k6 (hPC _ ?_) hWb _ (fun I => ?_) _ _
      · intro γ' hγ'
        have h1 := (Finset.mem_filter.1 hγ').1
        rw [mem_nodes_full] at h1 ⊢
        have := Nat.le_mul_of_pos_left (L + b + 1) (by omega : 0 < K + 1)
        omega
      · exact abs_blkW_le_k6 hd (fun γ' => ht01 r γ')
          (fun s => (hTA r hr s).trans (dpow_le_one_k6 (by positivity))) I.1
  have hlast : ∀ s : PTree n, s.mx ≤ (K + 1) * (L + b + 1) → ∀ (σ' : Pos n → Bool) (γ : Pos n),
      |lastC s σ' γ| ≤ 2 * (CP * (1 + ((leaves (full L : PTree n)).card : ℝ))) := by
    intro s hs σ' γ
    unfold lastC
    refine abs_poisC_le_k6 (hPC _ ?_) hWb _ (fun I => ?_) _ _
    · intro γ' hγ'
      have h1 := (Finset.mem_filter.1 hγ').1
      rw [mem_nodes_full]
      exact lt_of_lt_of_le (length_lt_mx_of_mem_nodes_k6 h1) hs
    · exact (abs_lastW_le_k6 hd s σ' I.1).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hdepth : ∀ r, (r = [] ∨ ∃ r0 s0 : Pos n, isRegOf L b T0 stopped r0 = true ∧
      s0.length = L ∧ r = r0 ++ s0) →
      isRegOf L b T0 stopped r = false → ∀ s, (actT b T0 stopped st).sub r = some s →
        s.mx ≤ (K + 1) * (L + b + 1) :=
    fun r hroot hnr s hs => nonreg_mx_k6 hL1 hbal hstop st hroot hnr hs
  unfold k3C
  split_ifs with hz
  · have h := expC_le_k6 (B := (K + 1) * (L + b + 1)) (le_trans (by omega : L ≤ L + b + 1) (Nat.le_mul_of_pos_left _ (by omega : 0 < K + 1))) hz (le_max_left α 0) hα hM hA hC hlast
      hdepth (z.length + 1) [] (Or.inl rfl)
    simpa only [List.length_nil, Nat.cast_zero, sub_zero] using h
  · rw [abs_zero]
    exact mul_nonneg (by positivity) (dpow_nonneg_k6 _)

end CritFPTAS.SC.Proj.N
