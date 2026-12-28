import CritFPTAS.SCShortDefs

/-!
# Proof of `z5_disk_ind` (`SCShortN_z5_disk_ind`, sorry-free)

Source: `proof/shortening.md:46–61` (R-10 / G6 S1, disk holomorphy and first estimate).
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## Section 1: Tree, `promAt`, `shortAt`, and `cutAt` helpers -/

private lemma prom_promAt {n : ℕ} : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
  | .leaf, _ => Prom.refl .leaf
  | .node c, st => by
      unfold promAt
      split_ifs with h
      · obtain ⟨i, hleaf, _⟩ := h
        have hci : c i = .leaf := by
          cases hc : c i with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        exact Prom.cut c i hci
      · exact Prom.node c _ (fun i => prom_promAt (c i) (fun δ => st (i :: δ)))

private lemma short_shortAt {n : ℕ} (b : ℕ) :
    ∀ (k : ℕ) (T : PTree n) (stopped : Pos n → Bool),
      (∀ p s, stopped p = true → T.sub p = some s → k ≤ p.length ∧ b + 1 ≤ s.mn) →
      Short b k T (shortAt b T stopped)
  | k, .leaf, _, _ => Short.refl k .leaf
  | k, .node c, stopped, h => by
      unfold shortAt
      split_ifs with hst
      · have h0 := h [] (.node c) hst (sub_nil _)
        have hk : k = 0 := by simp at h0; omega
        subst hk
        exact Short.stop (.node c) h0.2
      · cases k with
        | zero =>
            refine Short.node0 c _ (fun i => short_shortAt b 0 (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨Nat.zero_le _, this.2⟩
        | succ k' =>
            refine Short.nodeS k' c _ (fun i => short_shortAt b k' (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨by simp at this; omega, this.2⟩

private lemma shortAt_false {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n), shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact shortAt_false b (c i)

private lemma shortAt_sub {n : ℕ} (b : ℕ) :
    ∀ (p : Pos n) (T : PTree n) (stopped : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, stopped (p.take k) = false) →
      (shortAt b T stopped).sub p = some (shortAt b s (fun δ => stopped (p ++ δ)))
  | [], T, stopped, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub
      simp only [sub_nil, List.nil_append]
  | i :: p, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: p, .node c, stopped, s, hsub, hns => by
      have h0 : stopped [] = false := hns 0 (by simp)
      rw [sub_cons] at hsub
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
      have hns' : ∀ k < p.length, stopped (i :: p.take k) = false := by
        intro k hk
        have := hns (k + 1) (by simp; omega)
        simpa [List.take_succ_cons] using this
      have ih := shortAt_sub b p (c i) (fun δ => stopped (i :: δ)) s hsub hns'
      simpa [List.cons_append] using ih

private lemma promAt_sub {n : ℕ} :
    ∀ (p : Pos n) (T : PTree n) (st : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, ∀ s', T.sub (p.take k) = some s' → 2 ≤ s'.mn) →
      (promAt T st).sub p = some (promAt s (fun δ => st (p ++ δ)))
  | [], T, st, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub
      simp only [sub_nil, List.nil_append]
  | i :: p, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: p, .node c, st, s, hsub, hmn => by
      have h2 : 2 ≤ (PTree.node c).mn := hmn 0 (by simp) (.node c) (sub_nil _)
      have hno : ¬ ∃ j, isLeaf (c j) = true ∧ st [j] = true := by
        rintro ⟨j, hleaf, _⟩
        have hcj : c j = .leaf := by
          cases hc : c j with
          | leaf => rfl
          | node _ => simp [isLeaf, hc] at hleaf
        have := mn_node_le c j
        rw [hcj, mn_leaf] at this
        omega
      rw [sub_cons] at hsub
      simp only [promAt, hno, ↓reduceIte, sub_cons]
      have hmn' : ∀ k < p.length, ∀ s', (c i).sub (p.take k) = some s' → 2 ≤ s'.mn := by
        intro k hk s' hs'
        exact hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, sub_cons] using hs')
      have ih := promAt_sub p (c i) (fun δ => st (i :: δ)) s hsub hmn'
      simpa [List.cons_append] using ih

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (a : Pos n) (T s : PTree n), T.sub a = some s → (cutAt T a).sub a = some .leaf
  | [], _, _, _ => by simp [cutAt]
  | _ :: _, .leaf, _, hsub => by simp [PTree.sub] at hsub
  | i :: a, .node c, s, hsub => by
      rw [sub_cons] at hsub
      simp only [cutAt, sub_cons, ↓reduceIte]
      exact sub_cutAt_self a (c i) s hsub

private lemma sub_cutAt_prefix {n : ℕ} :
    ∀ (u p : Pos n) (T : PTree n),
      (cutAt T (u ++ p)).sub u = (T.sub u).map (fun s => cutAt s p)
  | [], p, T => by simp [sub_nil]
  | _ :: _, _, .leaf => by simp [cutAt, PTree.sub]
  | i :: u, p, .node c => by
      simp only [List.cons_append, cutAt, sub_cons, ↓reduceIte]
      exact sub_cutAt_prefix u p (c i)

private lemma sub_cutAt_incomp {n : ℕ} :
    ∀ (u a : Pos n) (T : PTree n),
      ¬ (u <+: a) → ¬ (a <+: u) → (cutAt T a).sub u = T.sub u
  | [], _, _, h1, _ => absurd (List.nil_prefix) h1
  | _ :: _, [], _, _, h2 => absurd (List.nil_prefix) h2
  | _ :: _, _ :: _, .leaf, _, _ => by simp [cutAt, PTree.sub]
  | i :: u, j :: a, .node c, h1, h2 => by
      simp only [cutAt, sub_cons]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        exact sub_cutAt_incomp u a (c i)
          (fun h => h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h => h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      · simp only [hij, ↓reduceIte]

private lemma mn_cutAt_ge {n : ℕ} :
    ∀ (p : Pos n) (T : PTree n) (k : ℕ), k ≤ T.mn → k ≤ p.length → k ≤ (cutAt T p).mn
  | [], _, k, _, hp => by simp at hp; omega
  | _ :: _, .leaf, k, hmn, _ => by simp at hmn; omega
  | i :: p, .node c, k, hmn, hp => by
      cases k with
      | zero => exact Nat.zero_le _
      | succ k' =>
          simp only [cutAt]
          have hstep : ∀ j : Fin (n + 1), k' ≤ (if j = i then cutAt (c j) p else c j).mn := by
            intro j
            have hcj : k' ≤ (c j).mn := by
              have := mn_node_le c j
              omega
            by_cases hj : j = i
            · subst hj
              simp only [↓reduceIte]
              exact mn_cutAt_ge p (c j) k' hcj (by simp at hp; omega)
            · simp only [hj, ↓reduceIte]
              exact hcj
          have := le_mn_node hstep
          omega

/-! ## Section 2: `layoutT0`, `regRootsT0`, and `isRegOf` helpers -/

private lemma mem_pathsLen {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k ↔ p.length = k
  | 0, p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton, List.length_eq_zero_iff]
  | k + 1, p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map]
      constructor
      · rintro ⟨i, q, hq, rfl⟩
        rw [List.length_cons, (mem_pathsLen k q).mp hq]
      · intro hp
        cases p with
        | nil => simp at hp
        | cons i q =>
            exact ⟨i, q, (mem_pathsLen k q).mpr (by simpa using hp), rfl⟩

private lemma layoutAux_eq_unfold {n L b : ℕ} (hL : 1 ≤ L) :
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
      have hmx : 1 ≤ t.mx := by
        have := mn_le_mx t; omega
      obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      unfold SC.Phi.Layout2.layoutAux
      rw [if_pos ⟨hL, hreg⟩]
      congr 1
      refine List.flatMap_congr fun p hp => ?_
      have hplen : p.length = L := (mem_pathsLen L p).mp hp
      cases hs : t.sub p with
      | none => rfl
      | some s =>
          have hsmx : L + s.mx ≤ t.mx := by
            have := length_add_mx_sub_le p hs; omega
          have h1 := ih s.mx (by omega) s le_rfl f' (by omega)
          have h2 := ih s.mx (by omega) s le_rfl s.mx le_rfl
          have hEq : SC.Phi.Layout2.layoutAux L b f' s = SC.Phi.Layout2.layoutT0 L b s := by
            unfold SC.Phi.Layout2.layoutT0
            rw [h1, ← h2]
          dsimp only
          rw [hEq]
    · rw [if_neg hreg]
      cases f with
      | zero =>
          simp only [SC.Phi.Layout2.layoutAux, SC.Phi.Layout2.blockKind, if_neg hreg]
      | succ f' =>
          unfold SC.Phi.Layout2.layoutAux
          rw [if_neg (fun h => hreg h.2)]

private lemma layoutT0_unfold {n L b : ℕ} (hL : 1 ≤ L) (t : PTree n) :
    SC.Phi.Layout2.layoutT0 L b t =
      if L + b + 2 ≤ t.mn then
        ([], PieceKind.regular) :: (SC.Phi.Layout2.pathsLen L).flatMap fun p =>
          match t.sub p with
          | some s => (SC.Phi.Layout2.layoutT0 L b s).map fun q => (p ++ q.1, q.2)
          | none => []
      else [([], PieceKind.last)] :=
  layoutAux_eq_unfold hL t.mx t le_rfl t.mx le_rfl

private lemma mem_regRootsT0_iff {n L b : ℕ} (T0 : PTree n) (v : Pos n) :
    v ∈ regRootsT0 L b T0 ↔ (v, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  simp only [regRootsT0, List.mem_toFinset, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨p, k⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro h; exact ⟨(v, .regular), ⟨h, rfl⟩, rfl⟩

private lemma mem_layoutT0_props {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {v : Pos n} {k : PieceKind},
      (v, k) ∈ SC.Phi.Layout2.layoutT0 L b t →
      L ∣ v.length ∧
      (∃ s, t.sub v = some s ∧ (k = PieceKind.regular ↔ L + b + 2 ≤ s.mn)) ∧
      (∀ j : ℕ, j * L < v.length →
        (v.take (j * L), PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b t) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm v k hv
    rw [layoutT0_unfold hL] at hv
    split_ifs at hv with hreg
    · rcases List.mem_cons.mp hv with h0 | htail
      · simp only [Prod.mk.injEq] at h0
        rcases h0 with ⟨rfl, rfl⟩
        refine ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, fun j hj => by simp at hj⟩
      · rw [List.mem_flatMap] at htail
        obtain ⟨p, hp, hmem⟩ := htail
        have hplen : p.length = L := (mem_pathsLen L p).mp hp
        cases hs : t.sub p with
        | none => rw [hs] at hmem; simp at hmem
        | some s =>
            rw [hs] at hmem
            simp only [List.mem_map, Prod.mk.injEq] at hmem
            obtain ⟨⟨q, k'⟩, hq, rfl, rfl⟩ := hmem
            have hsmx : L + s.mx ≤ t.mx := by
              have := length_add_mx_sub_le p hs; omega
            obtain ⟨⟨c, hc⟩, ⟨sv, hsv, hkreg⟩, hanc⟩ := ih s.mx (by omega) s le_rfl hq
            refine ⟨⟨c + 1, ?_⟩, ⟨sv, ?_, hkreg⟩, ?_⟩
            · rw [List.length_append, hplen, hc]; ring
            · rw [sub_append p q hs]; exact hsv
            · intro j hj
              cases j with
              | zero =>
                  rw [Nat.zero_mul, List.take_zero]
                  rw [layoutT0_unfold hL, if_pos hreg]
                  exact List.mem_cons_self
              | succ j' =>
                  have hj' : j' * L < q.length := by
                    simp only [List.length_append, hplen] at hj
                    have : (j' + 1) * L = L + j' * L := by ring
                    omega
                  have htake : (p ++ q).take ((j' + 1) * L) = p ++ q.take (j' * L) := by
                    have heq : (j' + 1) * L = p.length + j' * L := by rw [hplen]; ring
                    rw [heq, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
                      Nat.add_sub_cancel_left]
                  rw [htake, layoutT0_unfold hL, if_pos hreg]
                  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
                  rw [hs]
                  exact List.mem_map.mpr ⟨(q.take (j' * L), .regular), hanc j' hj', rfl⟩
    · simp only [List.mem_singleton, Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      refine ⟨⟨0, by simp⟩, ⟨t, sub_nil t, by simp [hreg]⟩, fun j hj => by simp at hj⟩

private lemma layoutT0_prefix_mn {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) {v : Pos n}
    {k : PieceKind} (hv : (v, k) ∈ SC.Phi.Layout2.layoutT0 L b T0) :
    ∀ j < v.length, ∃ s', T0.sub (v.take j) = some s' ∧ b + 2 ≤ s'.mn := by
  intro j hj
  obtain ⟨_, _, hanc⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hv
  set q := j / L
  have hqL : q * L < v.length := lt_of_le_of_lt (Nat.div_mul_le_self j L) hj
  have hregq := hanc q hqL
  obtain ⟨_, ⟨sq, hsq, hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hregq
  have hmnq : L + b + 2 ≤ sq.mn := hkreg.mp rfl
  set r := j % L
  have hrL : r < L := Nat.mod_lt j (by omega)
  have htake : v.take j = v.take (q * L) ++ (v.drop (q * L)).take r := by
    have hj_eq : j = q * L + r := by
      have := Nat.div_add_mod j L
      rw [mul_comm] at this
      exact this.symm
    conv_lhs => rw [hj_eq]
    rw [List.take_add]
  have hrlen : ((v.drop (q * L)).take r).length ≤ L := by
    rw [List.length_take]
    exact le_trans (min_le_left _ _) (le_of_lt hrL)
  obtain ⟨s', hs', hms'⟩ := sub_of_le_mn (t := sq) ((v.drop (q * L)).take r) (by omega)
  refine ⟨s', ?_, by omega⟩
  rw [htake, sub_append _ _ hsq]
  exact hs'

private lemma layoutT0_append_iff {n L b : ℕ} (hL : 1 ≤ L) :
    ∀ (m : ℕ) (t : PTree n), t.mx ≤ m → ∀ {v : Pos n}, v ∈ regRootsT0 L b t →
      ∀ {sv : PTree n}, t.sub v = some sv → ∀ (q : Pos n) (k : PieceKind),
        (v ++ q, k) ∈ SC.Phi.Layout2.layoutT0 L b t ↔ (q, k) ∈ SC.Phi.Layout2.layoutT0 L b sv := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t htm v hv sv hsub q k
    cases v with
    | nil =>
        rw [sub_nil] at hsub; cases hsub
        simp only [List.nil_append]
    | cons a v' =>
        have hv' := (mem_regRootsT0_iff t (a :: v')).mp hv
        rw [layoutT0_unfold hL] at hv'
        split_ifs at hv' with hreg
        · rcases List.mem_cons.mp hv' with h0 | htail
          · simp at h0
          · rw [List.mem_flatMap] at htail
            obtain ⟨p0, hp0, hmem0⟩ := htail
            have hp0len : p0.length = L := (mem_pathsLen L p0).mp hp0
            cases hs0 : t.sub p0 with
            | none => rw [hs0] at hmem0; simp at hmem0
            | some s0 =>
                rw [hs0] at hmem0
                simp only [List.mem_map, Prod.mk.injEq] at hmem0
                obtain ⟨⟨u, ku⟩, hu, hpu, hku⟩ := hmem0
                subst hku
                have hs0mx : L + s0.mx ≤ t.mx := by
                  have := length_add_mx_sub_le p0 hs0; omega
                have hsubu : s0.sub u = some sv := by
                  rw [← hpu, sub_append p0 u hs0] at hsub
                  exact hsub
                have hu_reg : u ∈ regRootsT0 L b s0 := (mem_regRootsT0_iff s0 u).mpr hu
                rw [← hpu, List.append_assoc, layoutT0_unfold hL, if_pos hreg]
                have hne_nil : p0 ++ (u ++ q) ≠ [] := by
                  intro hnil
                  have := congrArg List.length hnil
                  simp [hp0len] at this; omega
                simp only [List.mem_cons, Prod.mk.injEq, hne_nil, false_and, false_or,
                  List.mem_flatMap]
                constructor
                · rintro ⟨p, hp, hmp⟩
                  have hplen : p.length = L := (mem_pathsLen L p).mp hp
                  cases hs : t.sub p with
                  | none => rw [hs] at hmp; simp at hmp
                  | some s =>
                      rw [hs] at hmp
                      simp only [List.mem_map, Prod.mk.injEq] at hmp
                      obtain ⟨⟨r', kr'⟩, hr', hpr, hkr⟩ := hmp
                      dsimp only at hpr hkr
                      subst kr'
                      have hpeq : p = p0 := by
                        have h1 := congrArg (List.take L) hpr
                        have hL1 : (p ++ r').take L = p := by
                          rw [List.take_append_of_le_length (by omega), ← hplen, List.take_length]
                        have hL2 : (p0 ++ (u ++ q)).take L = p0 := by
                          rw [List.take_append_of_le_length (by omega), ← hp0len, List.take_length]
                        exact hL1.symm.trans (h1.trans hL2)
                      subst p
                      rw [hs0] at hs; cases hs
                      have hreq : r' = u ++ q := List.append_cancel_left hpr
                      subst hreq
                      exact (ih s0.mx (by omega) s0 le_rfl hu_reg hsubu q k).mp hr'
                · intro hqk
                  have huq := (ih s0.mx (by omega) s0 le_rfl hu_reg hsubu q k).mpr hqk
                  refine ⟨p0, hp0, ?_⟩
                  rw [hs0]
                  exact List.mem_map.mpr ⟨(u ++ q, k), huq, rfl⟩
        · simp at hv'

private lemma isRegOf_iff_reached_lt {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ) (v : Pos n) :
    isRegOf L b T0 (stoppedFn L b T0 W θ) v = true ↔
      v ∈ regRootsT0 L b T0 ∧ isReached L b T0 W θ v ∧ W v < θ v := by
  classical
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  set lay := SC.Phi.Layout2.layoutT0 L b T0
  have hst_iff : ∀ u, stopped u = true ↔ u ∈ S := fun u => by
    simp [stopped, stoppedFn, S]
  unfold isRegOf SC.Phi.Layout2.inheritLayout
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
  constructor
  · rintro ⟨⟨p, k⟩, ⟨hmem, hfilt⟩, hmap⟩
    have hns_p : stopped p = false := by
      cases hsp : stopped p
      · rfl
      · rw [hsp] at hmap; simp at hmap
    rw [hns_p] at hmap
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmap
    rcases hmap with ⟨hpv, rfl⟩
    subst p
    have hvreg : v ∈ regRootsT0 L b T0 := (mem_regRootsT0_iff T0 v).mpr hmem
    have hreach : isReached L b T0 W θ v := by
      refine ⟨hvreg, ?_⟩
      -- Show no strict ancestor regular root has θ u ≤ W u by strong induction on u.length
      suffices hall : ∀ m : ℕ, ∀ u ∈ regRootsT0 L b T0, u.length = m → u <+: v → u ≠ v → W u < θ u from
        fun u hu hpre hne => hall u.length u hu rfl hpre hne
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro u hu hulen hpre hne
        by_contra hge
        push Not at hge
        have hureach : isReached L b T0 W θ u := by
          refine ⟨hu, fun u' hu' hpre' hne' => ?_⟩
          have hlt : u'.length < u.length := by
            have hle := hpre'.length_le
            rcases lt_or_eq_of_le hle with h | heq
            · exact h
            · exfalso
              obtain ⟨t, ht⟩ := hpre'
              have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht; simp at this; omega)
              exact hne' (by simpa [ht0] using ht)
          exact ih u'.length (by omega) u' hu' rfl (hpre'.trans hpre) (fun heq => by
            subst heq
            have := hpre.length_le; omega)
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hureach, hge⟩
        have hstu : stopped u = true := (hst_iff u).mpr huS
        have hume : (u, PieceKind.regular) ∈ lay := (mem_regRootsT0_iff T0 u).mp hu
        exact hfilt (u, PieceKind.regular) hume ⟨hstu, hpre⟩ hne
    have hWlt : W v < θ v := by
      by_contra hge
      push Not at hge
      have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hvreg, hreach, hge⟩
      have := (hst_iff v).mpr hvS
      rw [hns_p] at this
      exact Bool.false_ne_true this
    exact ⟨hvreg, hreach, hWlt⟩
  · rintro ⟨hvreg, hreach, hWlt⟩
    have hvmem : (v, PieceKind.regular) ∈ lay := (mem_regRootsT0_iff T0 v).mp hvreg
    have hns_v : stopped v = false := by
      cases hsv : stopped v
      · rfl
      · have hvS : v ∈ S := (hst_iff v).mp hsv
        have hge : θ v ≤ W v := (Finset.mem_filter.mp hvS).2.2
        linarith
    refine ⟨(v, .regular), ⟨hvmem, ?_⟩, ?_⟩
    · intro r _ hr hne
      have hrS : r.1 ∈ S := (hst_iff r.1).mp hr.1
      have hrreg : r.1 ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hrS).1
      have hrge : θ r.1 ≤ W r.1 := (Finset.mem_filter.mp hrS).2.2
      have hrlt : W r.1 < θ r.1 := hreach.2 r.1 hrreg hr.2 hne
      linarith
    · simp [hns_v]

/-! ## Section 3: `fullV`, `Bridge.occ`, `tf`, `sandI`, and `z4f` helpers -/

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (f g : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → f s = g s) → fullV h f = fullV h g
  | 0, f, g, hfg => hfg [] rfl
  | h + 1, f, g, hfg => by
      simp only [fullV]
      congr 1
      funext i
      exact fullV_congr h (fun δ => f (i :: δ)) (fun δ => g (i :: δ))
        (fun δ hδ => hfg (i :: δ) (by simp [hδ]))

private lemma fullV_occ_eq {n : ℕ} :
    ∀ (h : ℕ) (T : PTree n) (g : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      Bridge.occ T g v = fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T g (v ++ δ))
  | 0, T, g, v, _, _, _ => by simp [fullV]
  | h + 1, T, g, v, s, hsub, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ s.mn)
      rw [Bridge.occ_node hsub]
      simp only [fullV]
      change SCAng.fwdV (lamc (n + 1)) (fun i => Bridge.occ T g (v ++ [i])) =
        SCAng.fwdV (lamc (n + 1)) (fun i => fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T g (v ++ i :: δ)))
      congr 1
      funext i
      have hsubi : T.sub (v ++ [i]) = some (c i) := by
        rw [sub_append v [i] hsub, sub_cons, sub_nil]
      have hmni : h ≤ (c i).mn := by
        have := mn_node_le c i; omega
      have ih := fullV_occ_eq h T g (v ++ [i]) (c i) hsubi hmni
      simpa [List.append_assoc] using ih

private lemma sp_mem01 {n : ℕ} (σs : Pos n → Bool) (γ : Pos n) :
    0 ≤ sp σs γ ∧ sp σs γ ≤ 1 := by
  cases h : σs γ <;> simp [sp, bv, h]

private lemma pN_mem01 {n : ℕ} (hn : 2 ≤ n + 1) :
    0 ≤ pN n ∧ pN n ≤ 1 := by
  unfold pN
  have hd : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith

private lemma val_cutAt_mem_sandI {n : ℕ} (hn : 2 ≤ n + 1) :
    ∀ (m : ℕ) (s : PTree n), m + 1 ≤ s.mn → ∀ (p : Pos n) (g : Pos n → ℝ),
      (∀ γ, 0 ≤ g γ ∧ g γ ≤ 1) →
      Bridge.val (cutAt s p) (fun δ => if δ = p then pN n else g δ) ∈ SCAng.sandI (n + 1) (m + 1)
  | m, s, hmn, [], g, _ => by
      simp only [cutAt, Bridge.val, ↓reduceIte]
      exact SCAng.sand_fixed hn (Nat.succ_pos m)
  | 0, s, hmn, i :: p, g, hg => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ s.mn)
      simp only [cutAt, Bridge.val]
      have hch : ∀ j : Fin (n + 1),
          Bridge.val (if j = i then cutAt (c j) p else c j)
            (fun δ => if j :: δ = i :: p then pN n else g (j :: δ)) ∈ Set.uIcc (0 : ℝ) 1 := by
        intro j
        rw [Set.uIcc_of_le zero_le_one]
        refine Bridge.val_mem hn _ _ (fun δ => ?_)
        split_ifs
        · exact pN_mem01 hn
        · exact hg _
      have hm := SCAng.fwdV_mem_uIcc hn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hch
      rw [SCAng.fwd_one hn] at hm
      rw [SCAng.sandI_one]
      exact hm
  | m + 1, s, hmn, i :: p, g, hg => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ s.mn)
      simp only [cutAt, Bridge.val]
      have hch : ∀ j : Fin (n + 1),
          Bridge.val (if j = i then cutAt (c j) p else c j)
            (fun δ => if j :: δ = i :: p then pN n else g (j :: δ)) ∈
          Set.uIcc ((SCAng.fwd (n + 1))^[m + 1] 0) ((SCAng.fwd (n + 1))^[m] 0) := by
        intro j
        have hcj : m + 1 ≤ (c j).mn := by
          have := mn_node_le c j; omega
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, List.cons.injEq, true_and]
          have := val_cutAt_mem_sandI hn m (c j) hcj p (fun δ => g (j :: δ)) (fun δ => hg _)
          rwa [SCAng.sandI_succ] at this
        · simp only [hj, ↓reduceIte, List.cons.injEq, false_and]
          have hocc : Bridge.val (c j) (fun δ => g (j :: δ)) =
              Bridge.occ (c j) (fun δ => g (j :: δ)) [] := by simp [Bridge.occ]
          rw [hocc]
          have hcot := Bridge.isCritOccTree_of_noPinBelow hn
            ((noPinBelow_iff (m + 1) (c j)).mpr hcj) (σ := fun δ => g (j :: δ)) (fun δ => hg (j :: δ))
          have := SCAng.sand_mem hn (Nat.succ_pos m) hcot
          rwa [SCAng.sandI_succ] at this
      have hm := SCAng.fwdV_mem_uIcc hn (SCAng.iter_mem hn (m + 1)) (SCAng.iter_mem hn m) hch
      rw [SCAng.iter_succ' (m + 1), SCAng.iter_succ' m] at hm
      rw [SCAng.sandI_succ]
      exact hm

private lemma tf_mem_sandI {n : ℕ} (hn : 2 ≤ n + 1) {b : ℕ} (hb : 1 ≤ b)
    (T : PTree n) (σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (u : Pos n) (hnb : NotBelowOv ov u) (s : PTree n) (hsub : T.sub u = some s) (hmn : b ≤ s.mn) :
    tf T σs ov u ∈ SCAng.sandI (n + 1) b := by
  cases ov with
  | none =>
      dsimp only [tf, tv]
      have hshift := congrFun (Bridge.occ_shift (σ := sp σs) hsub) []
      simp only [List.append_nil] at hshift
      rw [hshift]
      exact SCAng.sand_mem hn hb
        (Bridge.isCritOccTree_of_noPinBelow hn ((noPinBelow_iff b s).mpr hmn)
          (fun γ => sp_mem01 σs _))
  | some ap =>
      rcases ap with ⟨a, pa⟩
      have hpa' : pa = pN n := hpa a pa rfl
      subst hpa'
      dsimp only [tf, tvO]
      by_cases hua : u <+: a
      · obtain ⟨p, rfl⟩ := hua
        have hcut : (cutAt T (u ++ p)).sub u = some (cutAt s p) := by
          rw [sub_cutAt_prefix, hsub]; rfl
        dsimp only [Bridge.occ]
        rw [hcut]
        have heq : (fun δ => if u ++ δ = u ++ p then pN n else sp σs (u ++ δ)) =
            (fun δ => if δ = p then pN n else sp σs (u ++ δ)) := by
          funext δ; simp
        rw [heq]
        obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
        exact val_cutAt_mem_sandI hn m s hmn p (fun δ => sp σs (u ++ δ)) (fun _ => sp_mem01 σs _)
      · have hau : ¬ (a <+: u) := by
          intro h
          have hne : a ≠ u := fun heq => hua (heq ▸ List.prefix_rfl)
          exact hnb a (pN n) rfl ⟨h, hne⟩
        have hcut : (cutAt T a).sub u = some s := by
          rw [sub_cutAt_incomp u a T hua hau, hsub]
        have hshift := congrFun (Bridge.occ_shift (σ := fun δ => if δ = a then pN n else sp σs δ)
          hcut) []
        simp only [List.append_nil] at hshift
        rw [hshift]
        refine SCAng.sand_mem hn hb
          (Bridge.isCritOccTree_of_noPinBelow hn ((noPinBelow_iff b s).mpr hmn) (fun δ => ?_))
        split_ifs
        · exact pN_mem01 hn
        · exact sp_mem01 σs _

private lemma tf_eq_of_sub_eq {n : ℕ} (T₁ T₂ : PTree n) (σs : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (u : Pos n) (hnb : NotBelowOv ov u)
    (hsub : T₁.sub u = T₂.sub u) :
    tf T₁ σs ov u = tf T₂ σs ov u := by
  cases ov with
  | none =>
      simp only [tf, tv, Bridge.occ, hsub]
  | some ap =>
      rcases ap with ⟨a, pa⟩
      simp only [tf, tvO, Bridge.occ]
      by_cases hua : u <+: a
      · obtain ⟨p, rfl⟩ := hua
        rw [sub_cutAt_prefix, sub_cutAt_prefix, hsub]
      · have hau : ¬ (a <+: u) := by
          intro h
          exact hnb a pa rfl ⟨h, fun heq => hua (heq ▸ List.prefix_rfl)⟩
        rw [sub_cutAt_incomp u a T₁ hua hau, sub_cutAt_incomp u a T₂ hua hau, hsub]

private lemma tf_ov_self {n : ℕ} (T : PTree n) (σs : Pos n → Bool) (a : Pos n) (pa : ℝ)
    (s : PTree n) (hsub : T.sub a = some s) :
    tf T σs (some (a, pa)) a = pa := by
  dsimp only [tf, tvO, Bridge.occ]
  rw [sub_cutAt_self a T s hsub]
  simp [Bridge.val]

private lemma sandI_diam {d h : ℕ} {x y : ℝ} (hx : x ∈ SCAng.sandI d h) (hy : y ∈ SCAng.sandI d h) :
    |x - y| ≤ |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| := by
  have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hy hx)
  rwa [abs_sub_comm ((SCAng.fwd d)^[h - 1] 0)] at this

private lemma z4fAux_fuel_indep {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (hreg_sub : ∀ v, isRegOf L b T0 stopped v = true → v ∈ regRootsT0 L b T0) :
    ∀ (m : ℕ) (v : Pos n), T0.mx - v.length ≤ m →
      ∀ f₁ f₂ : ℕ, 1 ≤ f₁ → 1 ≤ f₂ → T0.mx + 1 ≤ v.length + f₁ → T0.mx + 1 ≤ v.length + f₂ →
        z4fAux L b T0 stopped st ov σs w f₁ v = z4fAux L b T0 stopped st ov σs w f₂ v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hvm f₁ f₂ hf₁ hf₂ hv₁ hv₂
    obtain ⟨f₁', rfl⟩ : ∃ f, f₁ = f + 1 := ⟨f₁ - 1, by omega⟩
    obtain ⟨f₂', rfl⟩ : ∃ f, f₂ = f + 1 := ⟨f₂ - 1, by omega⟩
    have step : ∀ (hvreg : isRegOf L b T0 stopped v = true),
        fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w f₁' (v ++ s)) =
          fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w f₂' (v ++ s)) := by
      intro hvreg
      have hv0 := (mem_regRootsT0_iff T0 v).mp (hreg_sub v hvreg)
      obtain ⟨_, ⟨sv, hsv, hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hv0
      have hmn : L + b + 2 ≤ sv.mn := hkreg.mp rfl
      have hmx : v.length + sv.mx ≤ T0.mx := length_add_mx_sub_le v hsv
      have hmnmx : sv.mn ≤ sv.mx := mn_le_mx sv
      have hf₁' : 1 ≤ f₁' := by omega
      have hf₂' : 1 ≤ f₂' := by omega
      refine fullV_congr L _ _ (fun s hs => ?_)
      have hlen : (v ++ s).length = v.length + L := by simp [hs]
      exact ih (T0.mx - (v ++ s).length) (by omega) (v ++ s) le_rfl f₁' f₂' hf₁' hf₂'
        (by omega) (by omega)
    cases ov with
    | none =>
        simp only [z4fAux]
        split_ifs with hreg
        · rw [step hreg]
        · rfl
    | some ap =>
        rcases ap with ⟨a, pa⟩
        simp only [z4fAux]
        split_ifs with hva hreg
        · rfl
        · rw [step hreg]
        · rfl

private lemma z4f_reg_eq {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (hreg_sub : ∀ v, isRegOf L b T0 stopped v = true → v ∈ regRootsT0 L b T0)
    (v : Pos n) (hvreg : isRegOf L b T0 stopped v = true)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σs w v =
      (tf (promAt T0 st) σs ov v : ℂ) +
        w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1))) -
          (tf (promAt T0 st) σs ov v : ℂ)) := by
  have hv0 := (mem_regRootsT0_iff T0 v).mp (hreg_sub v hvreg)
  obtain ⟨_, ⟨sv, hsv, hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hv0
  have hmn : L + b + 2 ≤ sv.mn := hkreg.mp rfl
  have hmx : v.length + sv.mx ≤ T0.mx := length_add_mx_sub_le v hsv
  have hmnmx : sv.mn ≤ sv.mx := mn_le_mx sv
  have hfull : fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s)) =
      fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => z4f L b T0 stopped st ov σs w (v ++ s.1))) := by
    refine fullV_congr L _ _ (fun s hs => ?_)
    simp only [extV, hs, ↓reduceDIte]
    have hlen : (v ++ s).length = v.length + L := by simp [hs]
    exact z4fAux_fuel_indep hL T0 stopped st ov σs w hreg_sub T0.mx (v ++ s) (Nat.sub_le _ _)
      T0.mx (T0.mx + 1) (by omega) (by omega) (by omega) (by omega)
  cases ov with
  | none =>
      conv_lhs => unfold z4f
      simp only [z4fAux, hvreg, ↓reduceIte, hfull]
  | some ap =>
      rcases ap with ⟨a, pa⟩
      have hva : v ≠ a := hne a pa rfl
      conv_lhs => unfold z4f
      simp only [z4fAux, hva, ↓reduceIte, hvreg, hfull]

private lemma z4f_nonreg_eq {n L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (v : Pos n) (hvreg : isRegOf L b T0 stopped v = false)
    (hne : ∀ a pa, ov = some (a, pa) → v ≠ a) :
    z4f L b T0 stopped st ov σs w v = (tf (actT b T0 stopped st) σs ov v : ℂ) := by
  cases ov with
  | none =>
      unfold z4f
      simp [z4fAux, hvreg]
  | some ap =>
      rcases ap with ⟨a, pa⟩
      have hva : v ≠ a := hne a pa rfl
      unfold z4f
      simp [z4fAux, hva, hvreg]

private lemma z4f_ov_eq {n L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (a : Pos n) (pa : ℝ) (σs : Pos n → Bool) (w : ℂ) :
    z4f L b T0 stopped st (some (a, pa)) σs w a = (pa : ℂ) := by
  unfold z4f
  simp [z4fAux]

/-! ## Section 4: Main theorem `z5_disk_ind_proof` -/

/-- Proof of node `z5_disk_ind` (`proof/shortening.md:46–61`). -/
theorem z5_disk_ind_proof (n : ℕ) : Z3Stmt n → PsiDerivNeutStmt n → Z5DiskStmt n := by
  classical
  intro hZ3 hPsi hn hK1 hK1r _hP lam σ hσ hσ1 hσlam hlam1
  have hlam : 0 < lam := by linarith
  have hd_ge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hd_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd_gt1 : (1 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  obtain ⟨L₀, hL₀, hPsiL⟩ := hPsi hn hK1 σ hσ
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans hL₀ hL
  obtain ⟨r, hr, _, hDiff, hLip⟩ := hPsiL L hL 1 zero_lt_one
  obtain ⟨Cw, hCw, hwidth⟩ := SCAng.sand_width hn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((6 * Cw / r) ^ 2)
  refine ⟨r, hr, max 2 (N₀ + 1), le_max_left _ _, fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans (le_max_left _ _) hb
  have hb1 : 1 ≤ b := by omega
  set Ib : ℝ := |(SCAng.fwd (n + 1))^[b] 0 - (SCAng.fwd (n + 1))^[b - 1] 0|
  have hIb_nn : 0 ≤ Ib := abs_nonneg _
  have hIb_small : 3 * Ib < r / 2 := by
    have hbN : (N₀ : ℝ) < (b : ℝ) := by
      have : N₀ + 1 ≤ b := le_trans (le_max_right _ _) hb
      have : N₀ < b := by omega
      exact_mod_cast this
    have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hsqpos : 0 < Real.sqrt (b : ℝ) := Real.sqrt_pos.mpr hbpos
    have h1 : (6 * Cw / r) ^ 2 < (b : ℝ) := lt_trans hN₀ hbN
    have h2 : 6 * Cw / r < Real.sqrt (b : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 6 * Cw / r)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have h3 : Cw / Real.sqrt (b : ℝ) < r / 6 := by
      rw [div_lt_iff₀ hsqpos]
      rw [div_lt_iff₀ hr] at h2
      linarith
    have hw := hwidth b hb1
    linarith
  set τ : ℝ := ((n + 1 : ℕ) : ℝ) ^ ((σ / 8) * (L : ℝ)) - 1
  have hτ_pos : 0 < τ := by
    have hexp : 0 < (σ / 8) * (L : ℝ) := by
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      positivity
    have h1 := Real.one_lt_rpow hd_gt1 hexp
    dsimp [τ]; linarith
  have hτ_eq : (1 + τ) * dpow n ((1 - σ / 8) * (L : ℝ)) = dpow n ((1 - σ / 4) * (L : ℝ)) := by
    dsimp [τ, dpow]
    rw [add_sub_cancel, ← Real.rpow_add hd_pos]
    congr 1; ring
  refine ⟨τ, hτ_pos, ?_⟩
  intro T0 _hbal Ostar mult isWit θ hθ hmult
  dsimp only
  set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
  set stopped := stoppedFn L b T0 W θ
  set S := stopSet L b T0 W θ
  intro st σs ov hov
  -- Extract Z3 facts once
  have hZ3' := hZ3 (Blast L b) L b lam hlam hlam1 hn T0 Ostar mult isWit θ hθ hmult
  obtain ⟨hS_anti, _, hS_one, hS_unstop, _⟩ := hZ3'
  -- Helper: `isRegOf = true → v ∈ regRootsT0`
  have hreg_sub : ∀ v, isRegOf L b T0 stopped v = true → v ∈ regRootsT0 L b T0 :=
    fun v hv => ((isRegOf_iff_reached_lt T0 W θ v).mp hv).1
  -- Helper: `OvOK` implies `pa = pN n` and `L ∣ a.length`
  have hpa_eq : ∀ a pa, ov = some (a, pa) → pa = pN n := fun a pa h => (hov a pa h).1
  have ha_div : ∀ a pa, ov = some (a, pa) → L ∣ a.length := by
    intro a pa h
    obtain ⟨m, _, hlen, _⟩ := (hov a pa h).2
    exact ⟨m, by rw [hlen, mul_comm]⟩
  -- Helper: `NotBelowOv` descends across a length-L shell step from a regular root
  have hnb_shell : ∀ v ∈ regRootsT0 L b T0, NotBelowOv ov v →
      (∀ a pa, ov = some (a, pa) → v ≠ a) →
      ∀ s : Pos n, s.length = L → NotBelowOv ov (v ++ s) := by
    intro v hv hnb hne s hs a pa hov' ⟨hapre, hane⟩
    have hvd : L ∣ v.length :=
      (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
    have had : L ∣ a.length := ha_div a pa hov'
    obtain ⟨mv, hmv⟩ := hvd
    obtain ⟨ma, hma⟩ := had
    have halt : a.length < (v ++ s).length := by
      have hle := hapre.length_le
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨t, ht⟩ := hapre
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; rw [List.length_append] at this; omega)
        exact hane (by simpa [ht0] using ht)
    have hale : a.length ≤ v.length := by
      rw [List.length_append, hs] at halt
      rw [hmv, hma] at halt ⊢
      have : ma < mv + 1 := by
        by_contra h
        push Not at h
        have : L * (mv + 1) ≤ L * ma := Nat.mul_le_mul_left L h
        linarith
      exact Nat.mul_le_mul_left L (by omega)
    have hapre_v : a <+: v := by
      rw [List.prefix_iff_eq_take] at hapre ⊢
      have h1 := congrArg (List.take a.length) (by
        calc (v ++ s).take v.length = v := by rw [List.take_left]
          _ = v := rfl)
      rw [List.take_take, min_eq_left hale] at h1
      rw [← h1]
      exact hapre
    by_cases heq : a = v
    · exact hne a pa hov' heq.symm
    · exact hnb a pa hov' ⟨hapre_v, heq⟩
  -- Helper: `promAt T0 st` subtree at any `v ∈ regRootsT0` has `mn ≥ L + b + 1`
  have hprom_reg : ∀ v ∈ regRootsT0 L b T0,
      ∃ sv sp, T0.sub v = some sv ∧ L + b + 2 ≤ sv.mn ∧
        (promAt T0 st).sub v = some sp ∧ sp = promAt sv (fun δ => st (v ++ δ)) ∧
        L + b + 1 ≤ sp.mn := by
    intro v hv
    have hv0 := (mem_regRootsT0_iff T0 v).mp hv
    obtain ⟨_, ⟨sv, hsv, hkreg⟩, _⟩ := mem_layoutT0_props hL1 T0.mx T0 le_rfl hv0
    have hmn : L + b + 2 ≤ sv.mn := hkreg.mp rfl
    have hpre := layoutT0_prefix_mn hL1 T0 hv0
    have hsp := promAt_sub v T0 st sv hsv (fun k hk s' hs' => by
      obtain ⟨s'', hs'', hm''⟩ := hpre k hk
      rw [hs''] at hs'; cases hs'; omega)
    have hpmn : L + b + 1 ≤ (promAt sv (fun δ => st (v ++ δ))).mn := by
      have := mn_le_prom (prom_promAt sv (fun δ => st (v ++ δ)))
      omega
    exact ⟨sv, _, hsv, hmn, hsp, rfl, hpmn⟩
  -- Helper: `promAt T0 st` subtree at `v ++ s` (`s.length = L`, `v ∈ regRootsT0`) has `mn ≥ b + 1`
  have hprom_shell : ∀ v ∈ regRootsT0 L b T0, ∀ s : Pos n, s.length = L →
      ∃ su sp, T0.sub (v ++ s) = some su ∧ b + 2 ≤ su.mn ∧
        (promAt T0 st).sub (v ++ s) = some sp ∧ sp = promAt su (fun δ => st ((v ++ s) ++ δ)) ∧
        b + 1 ≤ sp.mn := by
    intro v hv s hs
    obtain ⟨sv, spv, hsv, hmnv, hspv, rfl, hpmnv⟩ := hprom_reg v hv
    obtain ⟨su, hsu, hmsu⟩ := sub_of_le_mn (t := sv) s (by omega)
    have hsub_u : T0.sub (v ++ s) = some su := by rw [sub_append v s hsv]; exact hsu
    have hv0 := (mem_regRootsT0_iff T0 v).mp hv
    have hpre_v := layoutT0_prefix_mn hL1 T0 hv0
    have hsp_u := promAt_sub (v ++ s) T0 st su hsub_u (fun k hk s' hs' => by
      by_cases hkv : k < v.length
      · rw [List.take_append_of_le_length (le_of_lt hkv)] at hs'
        obtain ⟨s'', hs'', hm''⟩ := hpre_v k hkv
        rw [hs''] at hs'; cases hs'; omega
      · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
          rw [List.take_append, List.take_of_length_le (by omega)]
        rw [htake, sub_append v _ hsv] at hs'
        have hlen : (s.take (k - v.length)).length ≤ L := by
          rw [List.length_take]; exact le_trans (min_le_right _ _) (le_of_eq hs)
        obtain ⟨s'', hs'', hm''⟩ := sub_of_le_mn (t := sv) (s.take (k - v.length)) (by omega)
        rw [hs''] at hs'; cases hs'; omega)
    have hpmnu : b + 1 ≤ (promAt su (fun δ => st ((v ++ s) ++ δ))).mn := by
      have := mn_le_prom (prom_promAt su (fun δ => st ((v ++ s) ++ δ)))
      omega
    exact ⟨su, _, hsub_u, by omega, hsp_u, rfl, hpmnu⟩
  -- Helper: `f0 v = fullV (𝕜 := ℂ) L (extV (fun s => f0 (v ++ s)))` at unstopped reached `v ≠ a`
  have hf0_rec : ∀ v ∈ regRootsT0 L b T0, NotBelowOv ov v →
      (∀ a pa, ov = some (a, pa) → v ≠ a) →
      (tf (promAt T0 st) σs ov v : ℂ) =
        fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))) := by
    intro v hv hnb hne
    obtain ⟨_, spv, _, _, hsp, _, hpmn⟩ := hprom_reg v hv
    have hext : fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L =>
        (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ))) =
        fullV (𝕜 := ℂ) L (fun s => (tf (promAt T0 st) σs ov (v ++ s) : ℂ)) :=
      fullV_congr L _ _ (fun s hs => by simp only [extV, hs, ↓reduceDIte])
    rw [hext, (hK1r L (fun s => tf (promAt T0 st) σs ov (v ++ s))).1]
    congr 1
    cases ov with
    | none =>
        exact fullV_occ_eq L (promAt T0 st) (sp σs) v spv hsp (by omega)
    | some ap =>
        rcases ap with ⟨a, pa⟩
        dsimp only [tf, tvO]
        by_cases hva : v <+: a
        · obtain ⟨p, rfl⟩ := hva
          have hp_ne : p ≠ [] := fun hp0 => hne (v ++ p) pa rfl (by simp [hp0])
          have hvd : L ∣ v.length :=
            (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
          have had : L ∣ (v ++ p).length := ha_div (v ++ p) pa rfl
          have hpd : L ∣ p.length := by
            rw [List.length_append] at had
            exact (Nat.dvd_add_right hvd).mp had
          obtain ⟨m, hm⟩ := hpd
          have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            rw [hm0, mul_zero] at hm
            exact hp_ne (List.eq_nil_of_length_eq_zero hm)
          have hpL : L ≤ p.length := by rw [hm]; exact Nat.le_mul_of_pos_right L hm1
          have hcut : (cutAt (promAt T0 st) (v ++ p)).sub v = some (cutAt spv p) := by
            rw [sub_cutAt_prefix, hsp]; rfl
          have hcut_mn : L ≤ (cutAt spv p).mn := mn_cutAt_ge p spv L (by omega) hpL
          exact fullV_occ_eq L (cutAt (promAt T0 st) (v ++ p)) _ v (cutAt spv p) hcut hcut_mn
        · have hav : ¬ (a <+: v) := fun h => hnb a pa rfl ⟨h, fun heq => hva (heq ▸ List.prefix_rfl)⟩
          have hcut : (cutAt (promAt T0 st) a).sub v = some spv := by
            rw [sub_cutAt_incomp v a (promAt T0 st) hva hav, hsp]
          exact fullV_occ_eq L (cutAt (promAt T0 st) a) _ v spv hcut (by omega)
  -- Helper: `isReached` descends to a shell child `v ++ s ∈ regRootsT0` when `W v < θ v`
  have hreach_shell : ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → W v < θ v →
      ∀ s : Pos n, s.length = L → v ++ s ∈ regRootsT0 L b T0 →
        isReached L b T0 W θ (v ++ s) := by
    intro v hv hreach hWlt s hs hu
    refine ⟨hu, fun u' hu' hpre hne => ?_⟩
    have hvd : L ∣ v.length :=
      (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
    have hu'd : L ∣ u'.length :=
      (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 u').mp hu')).1
    obtain ⟨mv, hmv⟩ := hvd
    obtain ⟨mu, hmu⟩ := hu'd
    have hlt : u'.length < (v ++ s).length := by
      have hle := hpre.length_le
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · exfalso
        obtain ⟨t, ht⟩ := hpre
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; rw [List.length_append] at this; omega)
        exact hne (by simpa [ht0] using ht)
    have hle_v : u'.length ≤ v.length := by
      rw [List.length_append, hs] at hlt
      rw [hmv, hmu] at hlt ⊢
      have : mu < mv + 1 := by
        by_contra h; push Not at h
        have := Nat.mul_le_mul_left L h; linarith
      exact Nat.mul_le_mul_left L (by omega)
    have hpre_v : u' <+: v := by
      rw [List.prefix_iff_eq_take] at hpre ⊢
      have h1 : (v ++ s).take u'.length = v.take u'.length :=
        List.take_append_of_le_length hle_v
      rw [← h1]; exact hpre
    by_cases heq : u' = v
    · subst heq; exact hWlt
    · exact hreach.2 u' hu' hpre_v heq
  -- Helper: `shortAt` subtree at a reached regular root `v` (all strict prefixes have `stopped = false`,
  -- and every strict prefix has `mn ≥ 2` in `shortAt b T0 stopped`)
  have hshort_prefixes : ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v →
      (∀ k < v.length, stopped (v.take k) = false) ∧
      (∀ k < v.length, ∀ s', (shortAt b T0 stopped).sub (v.take k) = some s' → 2 ≤ s'.mn) := by
    intro v hv hreach
    have hns : ∀ k < v.length, stopped (v.take k) = false := by
      intro k hk
      cases hst : stopped (v.take k)
      · rfl
      · exfalso
        have hS : v.take k ∈ S := by simpa [stopped, stoppedFn, S] using hst
        have hreg := (Finset.mem_filter.mp hS).1
        have hge := (Finset.mem_filter.mp hS).2.2
        have hne : v.take k ≠ v := fun heq => by
          have := congrArg List.length heq
          rw [List.length_take, min_eq_left (le_of_lt hk)] at this; omega
        have hlt := hreach.2 (v.take k) hreg (List.take_prefix k v) hne
        linarith
    refine ⟨hns, fun k hk s' hs' => ?_⟩
    have hv0 := (mem_regRootsT0_iff T0 v).mp hv
    obtain ⟨_, _, hanc⟩ := mem_layoutT0_props hL1 T0.mx T0 le_rfl hv0
    set q := k / L
    have hqL : q * L < v.length := lt_of_le_of_lt (Nat.div_mul_le_self k L) hk
    have hregq : v.take (q * L) ∈ regRootsT0 L b T0 :=
      (mem_regRootsT0_iff T0 _).mpr (hanc q hqL)
    obtain ⟨_, ⟨sq, hsq, hkreg⟩, _⟩ := mem_layoutT0_props hL1 T0.mx T0 le_rfl (hanc q hqL)
    have hmnq : L + b + 2 ≤ sq.mn := hkreg.mp rfl
    have hns_q : ∀ j < (v.take (q * L)).length, stopped ((v.take (q * L)).take j) = false := by
      intro j hj
      rw [List.length_take, min_eq_left (le_of_lt hqL)] at hj
      rw [List.take_take, min_eq_left (le_of_lt hj)]
      exact hns j (by omega)
    have hsh_q := shortAt_sub b (v.take (q * L)) T0 stopped sq hsq hns_q
    have hSh : Short b L sq (shortAt b sq (fun δ => stopped (v.take (q * L) ++ δ))) := by
      refine short_shortAt b L sq (fun δ => stopped (v.take (q * L) ++ δ)) ?_
      intro p sp hstp hsubp
      have hpS : v.take (q * L) ++ p ∈ S := by simpa [stopped, stoppedFn, S] using hstp
      have hp_reg : v.take (q * L) ++ p ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hpS).1
      have hp_ne : p ≠ [] := by
        intro hp0; subst hp0
        rw [List.append_nil] at hstp
        have := hns (q * L) hqL
        rw [this] at hstp; exact Bool.false_ne_true hstp
      have hqd : L ∣ (v.take (q * L)).length := by
        rw [List.length_take, min_eq_left (le_of_lt hqL)]; exact ⟨q, by ring⟩
      have hpd0 : L ∣ (v.take (q * L) ++ p).length :=
        (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)).1
      rw [List.length_append] at hpd0
      obtain ⟨m, hm⟩ := (Nat.dvd_add_right hqd).mp hpd0
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; exact hp_ne (List.eq_nil_of_length_eq_zero hm)
      have hpL : L ≤ p.length := by rw [hm]; exact Nat.le_mul_of_pos_right L hm1
      obtain ⟨_, ⟨sp', hsp', hkreg'⟩, _⟩ :=
        mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)
      rw [sub_append _ _ hsq, hsubp] at hsp'
      cases hsp'
      have hmn' : L + b + 2 ≤ sp.mn := hkreg'.mp rfl
      exact ⟨hpL, by omega⟩
    have hmn_shq : L + b + 1 ≤ (shortAt b sq (fun δ => stopped (v.take (q * L) ++ δ))).mn := by
      have := mn_short hSh; omega
    set r0 := k % L
    have hr0L : r0 < L := Nat.mod_lt k (by omega)
    have htake : v.take k = v.take (q * L) ++ (v.drop (q * L)).take r0 := by
      have hk_eq : k = q * L + r0 := by
        have := Nat.div_add_mod k L; rw [mul_comm] at this; exact this.symm
      conv_lhs => rw [hk_eq]
      rw [List.take_add]
    rw [htake, sub_append _ _ hsh_q] at hs'
    have := mn_sub_le ((v.drop (q * L)).take r0) hs'
    have hr0len : ((v.drop (q * L)).take r0).length ≤ r0 := by
      rw [List.length_take]; exact min_le_left _ _
    omega
  -- Helper: at a stopped reached regular root `v ∈ S`, `actT` has subtree with `mn ≥ b`
  have hact_stopped : ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → θ v ≤ W v →
      ∃ sa, (actT b T0 stopped st).sub v = some sa ∧ b ≤ sa.mn := by
    intro v hv hreach hge
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hreach, hge⟩
    have hstv : stopped v = true := by simpa [stopped, stoppedFn, S] using hvS
    obtain ⟨sv, _, hsv, hmnv, _, _, _⟩ := hprom_reg v hv
    obtain ⟨hns, hmn_pre⟩ := hshort_prefixes v hv hreach
    have hshv := shortAt_sub b v T0 stopped sv hsv hns
    have hsv_node : ∃ c, sv = .node c := mn_pos_iff.mp (by omega)
    obtain ⟨c, hc⟩ := hsv_node
    have hcap_eq : shortAt b sv (fun δ => stopped (v ++ δ)) = cap (b + 1) sv := by
      rw [hc]
      simp only [shortAt, List.append_nil, hstv, ↓reduceIte]
    rw [hcap_eq] at hshv
    have hact_sub := promAt_sub v (shortAt b T0 stopped) st (cap (b + 1) sv) hshv hmn_pre
    have hmn_cap : (cap (b + 1) sv).mn = b + 1 := (stopped_piece (by omega)).1
    have hmn_act : b ≤ (promAt (cap (b + 1) sv) (fun δ => st (v ++ δ))).mn := by
      have := mn_le_prom (prom_promAt (cap (b + 1) sv) (fun δ => st (v ++ δ)))
      omega
    exact ⟨_, hact_sub, hmn_act⟩
  -- Helper: at a non-regular shell child `u = v ++ s ∉ regRootsT0` of an unstopped reached `v`,
  -- `(actT b T0 stopped st).sub u = (promAt T0 st).sub u`
  have hact_eq_prom_nonreg : ∀ v ∈ regRootsT0 L b T0, isReached L b T0 W θ v → W v < θ v →
      ∀ s : Pos n, s.length = L → v ++ s ∉ regRootsT0 L b T0 →
        (actT b T0 stopped st).sub (v ++ s) = (promAt T0 st).sub (v ++ s) := by
    intro v hv hreach hWlt s hs hu_not
    obtain ⟨sv, _, hsv, hmnv, _, _, _⟩ := hprom_reg v hv
    obtain ⟨su, spu, hsub_u, hmnsu, hprom_u, rfl, _⟩ := hprom_shell v hv s hs
    have hsu : sv.sub s = some su := by rw [sub_append v s hsv] at hsub_u; exact hsub_u
    -- No strict prefix of `v ++ s` is stopped
    obtain ⟨hns_v, hmn_prev⟩ := hshort_prefixes v hv hreach
    have hns_u : ∀ k < (v ++ s).length, stopped ((v ++ s).take k) = false := by
      intro k hk
      cases hst : stopped ((v ++ s).take k)
      · rfl
      · exfalso
        have hkS : (v ++ s).take k ∈ S := by simpa [stopped, stoppedFn, S] using hst
        have hkreg : (v ++ s).take k ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hkS).1
        have hkge : θ ((v ++ s).take k) ≤ W ((v ++ s).take k) := (Finset.mem_filter.mp hkS).2.2
        have hvd : L ∣ v.length :=
          (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
        have hkd : L ∣ ((v ++ s).take k).length :=
          (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hkreg)).1
        rw [List.length_take, min_eq_left (le_of_lt hk)] at hkd
        obtain ⟨mv, hmv⟩ := hvd
        obtain ⟨mk, hmk⟩ := hkd
        have hkv : k ≤ v.length := by
          rw [List.length_append, hs] at hk
          rw [hmv, hmk] at hk ⊢
          have : mk < mv + 1 := by
            by_contra h; push Not at h
            have := Nat.mul_le_mul_left L h; linarith
          exact Nat.mul_le_mul_left L (by omega)
        rw [List.take_append_of_le_length hkv] at hkreg hkge
        by_cases hkeq : k = v.length
        · subst hkeq
          rw [List.take_length] at hkge; linarith
        · have hne : v.take k ≠ v := fun heq => by
            have := congrArg List.length heq
            rw [List.length_take, min_eq_left hkv] at this; omega
          have hlt := hreach.2 (v.take k) hkreg (List.take_prefix k v) hne
          linarith
    -- No descendant of `v ++ s` is stopped (since `v ++ s ∉ regRootsT0`)
    have hns_below : ∀ δ : Pos n, stopped ((v ++ s) ++ δ) = false := by
      intro δ
      cases hst : stopped ((v ++ s) ++ δ)
      · rfl
      · exfalso
        have hSδ : (v ++ s) ++ δ ∈ S := by simpa [stopped, stoppedFn, S] using hst
        have hregδ : (v ++ s) ++ δ ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hSδ).1
        have h1 := (layoutT0_append_iff hL1 T0.mx T0 le_rfl hv hsv (s ++ δ) .regular).mp
          (by simpa [List.append_assoc] using (mem_regRootsT0_iff T0 _).mp hregδ)
        rw [layoutT0_unfold hL1, if_pos hmnv] at h1
        have hne_nil : s ++ δ ≠ [] := by
          intro h; have := congrArg List.length h; simp [hs] at this; omega
        simp only [List.mem_cons, Prod.mk.injEq, hne_nil, false_and, false_or,
          List.mem_flatMap] at h1
        obtain ⟨p, hp, hmp⟩ := h1
        have hplen : p.length = L := (mem_pathsLen L p).mp hp
        cases hsp : sv.sub p with
        | none => rw [hsp] at hmp; simp at hmp
        | some s' =>
            rw [hsp] at hmp
            simp only [List.mem_map, Prod.mk.injEq] at hmp
            obtain ⟨⟨q', k'⟩, hq', hpq, hk'⟩ := hmp
            subst hk'
            have hpeq : p = s := by
              have htake := congrArg (List.take L) hpq
              have hL1 : (p ++ q').take L = p := by
                rw [List.take_append_of_le_length (by omega), ← hplen, List.take_length]
              have hL2 : (s ++ δ).take L = s := by
                rw [List.take_append_of_le_length (by omega), ← hs, List.take_length]
              exact hL1.symm.trans (htake.trans hL2)
            subst p
            rw [hsu] at hsp; cases hsp
            -- `q'` is a regular root in `su`, so `L + b + 2 ≤ su.mn`!
            have hsu_reg : L + b + 2 ≤ su.mn := by
              by_contra hnot
              rw [layoutT0_unfold hL1, if_neg hnot] at hq'
              simp at hq'
            -- Hence `v ++ s ∈ regRootsT0 L b T0`!
            have hu_in : v ++ s ∈ regRootsT0 L b T0 := by
              rw [mem_regRootsT0_iff, layoutT0_append_iff hL1 T0.mx T0 le_rfl hv hsv s .regular,
                layoutT0_unfold hL1, if_pos hmnv]
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s, (mem_pathsLen L s).mpr hs, ?_⟩)
              rw [hsu]
              refine List.mem_map.mpr ⟨([], .regular), ?_, by simp⟩
              rw [layoutT0_unfold hL1, if_pos hsu_reg]
              exact List.mem_cons_self
            exact hu_not hu_in
    -- Therefore `(shortAt b T0 stopped).sub (v ++ s) = some su`
    have hsh_u : (shortAt b T0 stopped).sub (v ++ s) = some su := by
      rw [shortAt_sub b (v ++ s) T0 stopped su hsub_u hns_u]
      have hfn : (fun δ => stopped ((v ++ s) ++ δ)) = fun _ => false := funext hns_below
      rw [hfn, shortAt_false]
    -- Every strict prefix of `v ++ s` has `mn ≥ 2` in `shortAt b T0 stopped`
    have hsh_v := shortAt_sub b v T0 stopped sv hsv hns_v
    have hSh_v : Short b L sv (shortAt b sv (fun δ => stopped (v ++ δ))) := by
      refine short_shortAt b L sv (fun δ => stopped (v ++ δ)) ?_
      intro p sp hstp hsubp
      have hpS : v ++ p ∈ S := by simpa [stopped, stoppedFn, S] using hstp
      have hp_reg : v ++ p ∈ regRootsT0 L b T0 := (Finset.mem_filter.mp hpS).1
      have hp_ne : p ≠ [] := by
        intro hp0; subst hp0
        rw [List.append_nil] at hpS
        have := (Finset.mem_filter.mp hpS).2.2; linarith
      have hvd : L ∣ v.length :=
        (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
      have hpd0 : L ∣ (v ++ p).length :=
        (mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)).1
      rw [List.length_append] at hpd0
      obtain ⟨m, hm⟩ := (Nat.dvd_add_right hvd).mp hpd0
      have hm1 : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm; exact hp_ne (List.eq_nil_of_length_eq_zero hm)
      have hpL : L ≤ p.length := by rw [hm]; exact Nat.le_mul_of_pos_right L hm1
      obtain ⟨_, ⟨sp', hsp', hkreg'⟩, _⟩ :=
        mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hp_reg)
      rw [sub_append _ _ hsv, hsubp] at hsp'; cases hsp'
      have hmn' : L + b + 2 ≤ sp.mn := hkreg'.mp rfl
      exact ⟨hpL, by omega⟩
    have hmn_shv : L + b + 1 ≤ (shortAt b sv (fun δ => stopped (v ++ δ))).mn := by
      have := mn_short hSh_v; omega
    have hmn_pre_u : ∀ k < (v ++ s).length, ∀ s',
        (shortAt b T0 stopped).sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
      intro k hk s' hs'
      by_cases hkv : k < v.length
      · rw [List.take_append_of_le_length (le_of_lt hkv)] at hs'
        exact hmn_prev k hkv s' hs'
      · rw [List.take_append, List.take_of_length_le (by omega), sub_append v _ hsh_v] at hs'
        have := mn_sub_le (s.take (k - v.length)) hs'
        have hlen : (s.take (k - v.length)).length ≤ L := by
          rw [List.length_take]; exact le_trans (min_le_right _ _) (le_of_eq hs)
        omega
    rw [actT, promAt_sub (v ++ s) (shortAt b T0 stopped) st su hsh_u hmn_pre_u, hprom_u]
  -- Helper: `(Z3)` sum at exponent `1 - σ / 4` is `≤ 2` for any reached regular root `u`
  have hz3_le2 : ∀ u ∈ regRootsT0 L b T0, isReached L b T0 W θ u →
      ∑ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤ 2 := by
    intro u hu hreach
    have hterm_le : ∀ y ∈ S.filter (fun y => u <+: y),
        dpow n ((1 - σ / 4) * ((y.length - u.length : ℕ) : ℝ)) ≤
          ((n + 1 : ℕ) : ℝ) ^ (-(1 - lam) * ((y.length - u.length : ℕ) : ℝ)) := by
      intro y _
      unfold dpow
      refine Real.rpow_le_rpow_of_exponent_le (le_of_lt hd_gt1) ?_
      have hnn : (0 : ℝ) ≤ ((y.length - u.length : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum_le := Finset.sum_le_sum hterm_le
    by_cases hlt : W u < θ u
    · exact hsum_le.trans (hS_unstop u hu hlt)
    · push Not at hlt
      have huS : u ∈ S := Finset.mem_filter.mpr ⟨hu, hreach, hlt⟩
      exact hsum_le.trans (by rw [hS_one u huS]; norm_num)
  -- Core simultaneous induction for `‖w‖ ≤ 1 + τ`
  have hmain : ∀ w : ℂ, ‖w‖ ≤ 1 + τ →
      ∀ m : ℕ, ∀ v ∈ regRootsT0 L b T0, T0.mx - v.length ≤ m →
        isReached L b T0 W θ v → NotBelowOv ov v →
        (‖z4f L b T0 stopped st ov σs w v - (tf (promAt T0 st) σs ov v : ℂ)‖ ≤
          Ib * ∑ y ∈ S.filter (fun y => v <+: y),
            dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ))) ∧
        (W v < θ v → (∀ a pa, ov = some (a, pa) → v ≠ a) →
          ∀ s ∈ leaves (full L : PTree n),
            ‖z4f L b T0 stopped st ov σs w (v ++ s) - ((pN n : ℝ) : ℂ)‖ < r / 2) := by
    intro w hw m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hv hvm hreach hnb
      -- First prove the shell bound (part 2) and shell difference bound (assuming `W v < θ v`, `v ≠ a`)
      have hshell_all : W v < θ v → (∀ a pa, ov = some (a, pa) → v ≠ a) →
          (∀ s ∈ leaves (full L : PTree n),
            ‖z4f L b T0 stopped st ov σs w (v ++ s) - ((pN n : ℝ) : ℂ)‖ < r / 2 ∧
            ‖(tf (promAt T0 st) σs ov (v ++ s) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2 ∧
            ‖z4f L b T0 stopped st ov σs w (v ++ s) - (tf (promAt T0 st) σs ov (v ++ s) : ℂ)‖ ≤
              Ib * ∑ y ∈ S.filter (fun y => (v ++ s) <+: y),
                dpow n ((1 - σ / 4) * ((y.length - (v ++ s).length : ℕ) : ℝ))) := by
        intro hWlt hne s hs
        have hslen : s.length = L := (mem_leaves_full L s).mp hs
        have hnb_u : NotBelowOv ov (v ++ s) := hnb_shell v hv hnb hne s hslen
        obtain ⟨_, spu, _, _, hprom_u, _, hpmnu⟩ := hprom_shell v hv s hslen
        have hf0_sand : tf (promAt T0 st) σs ov (v ++ s) ∈ SCAng.sandI (n + 1) b :=
          tf_mem_sandI hn hb1 (promAt T0 st) σs ov hpa_eq (v ++ s) hnb_u spu hprom_u (by omega)
        have hf0_dist : ‖(tf (promAt T0 st) σs ov (v ++ s) : ℂ) - ((pN n : ℝ) : ℂ)‖ ≤ Ib := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          exact sandI_diam hf0_sand (SCAng.sand_fixed hn hb1)
        have hf0_lt : ‖(tf (promAt T0 st) σs ov (v ++ s) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2 := by
          linarith
        by_cases hu : v ++ s ∈ regRootsT0 L b T0
        · have hreach_u := hreach_shell v hv hreach hWlt s hslen hu
          obtain ⟨_, ⟨su, hsu, _⟩, _⟩ :=
            mem_layoutT0_props hL1 T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 _).mp hu)
          have humx : (v ++ s).length ≤ T0.mx := by
            have := length_add_mx_sub_le (v ++ s) hsu; omega
          have hlt_m : T0.mx - (v ++ s).length < m := by
            rw [List.length_append, hslen] at humx ⊢; omega
          have hdiff_u := (ih (T0.mx - (v ++ s).length) hlt_m (v ++ s) hu le_rfl hreach_u hnb_u).1
          have hsum2 := hz3_le2 (v ++ s) hu hreach_u
          have hdiff_2Ib : ‖z4f L b T0 stopped st ov σs w (v ++ s) -
              (tf (promAt T0 st) σs ov (v ++ s) : ℂ)‖ ≤ 2 * Ib :=
            hdiff_u.trans (by nlinarith)
          have hball_u : ‖z4f L b T0 stopped st ov σs w (v ++ s) - ((pN n : ℝ) : ℂ)‖ < r / 2 := by
            have htri : ‖z4f L b T0 stopped st ov σs w (v ++ s) - ((pN n : ℝ) : ℂ)‖ ≤
                ‖z4f L b T0 stopped st ov σs w (v ++ s) - (tf (promAt T0 st) σs ov (v ++ s) : ℂ)‖ +
                ‖(tf (promAt T0 st) σs ov (v ++ s) : ℂ) - ((pN n : ℝ) : ℂ)‖ := by
              simpa using norm_sub_le_norm_sub_add_norm_sub
                (z4f L b T0 stopped st ov σs w (v ++ s))
                (tf (promAt T0 st) σs ov (v ++ s) : ℂ) ((pN n : ℝ) : ℂ)
            linarith
          exact ⟨hball_u, hf0_lt, hdiff_u⟩
        · -- `v ++ s ∉ regRootsT0`: `z4f w (v ++ s) = f0 (v ++ s)`
          have hnotreg : isRegOf L b T0 stopped (v ++ s) = false := by
            cases h : isRegOf L b T0 stopped (v ++ s)
            · rfl
            · exact absurd (hreg_sub _ h) hu
          have hEq : z4f L b T0 stopped st ov σs w (v ++ s) =
              (tf (promAt T0 st) σs ov (v ++ s) : ℂ) := by
            by_cases hova : ∃ a pa, ov = some (a, pa) ∧ v ++ s = a
            · obtain ⟨a, pa, hov', hva⟩ := hova
              rw [hov', ← hva, z4f_ov_eq, tf_ov_self (promAt T0 st) σs (v ++ s) pa spu hprom_u]
            · push Not at hova
              rw [z4f_nonreg_eq T0 stopped st ov σs w (v ++ s) hnotreg hova]
              congr 1
              exact tf_eq_of_sub_eq _ _ σs ov (v ++ s) hnb_u
                (hact_eq_prom_nonreg v hv hreach hWlt s hslen hu)
          rw [hEq]
          refine ⟨hf0_lt, hf0_lt, ?_⟩
          rw [sub_self, norm_zero]
          exact mul_nonneg hIb_nn (Finset.sum_nonneg fun _ _ => by unfold dpow; positivity)
      -- Now assemble the conjunction `(1) ∧ (2)`
      refine ⟨?_, fun hWlt hne s hs => (hshell_all hWlt hne s hs).1⟩
      -- Case 1: `v` is the override site `a`
      by_cases hova : ∃ a pa, ov = some (a, pa) ∧ v = a
      · obtain ⟨a, pa, hov', hva⟩ := hova
        subst hva
        obtain ⟨_, sp, _, _, hsp, _, _⟩ := hprom_reg v hv
        rw [hov', z4f_ov_eq, tf_ov_self (promAt T0 st) σs v pa sp hsp, sub_self, norm_zero]
        exact mul_nonneg hIb_nn (Finset.sum_nonneg fun _ _ => by unfold dpow; positivity)
      push Not at hova
      -- Case 2: `v` is stopped (`θ v ≤ W v`) vs unstopped (`W v < θ v`)
      by_cases hWlt : W v < θ v
      · -- Unstopped reached regular root: use recursion + Lipschitz bound + disjointness
        have hvreg : isRegOf L b T0 stopped v = true :=
          (isRegOf_iff_reached_lt T0 W θ v).mpr ⟨hv, hreach, hWlt⟩
        have hsh := hshell_all hWlt hova
        set xw : ShellIx n L → ℂ := fun s => z4f L b T0 stopped st ov σs w (v ++ s.1)
        set x0 : ShellIx n L → ℂ := fun s => (tf (promAt T0 st) σs ov (v ++ s.1) : ℂ)
        have hxw_ball : xw ∈ Metric.ball (neut n L) r := by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
          intro s
          have hs_leaf : s.1 ∈ leaves (full L : PTree n) := (mem_leaves_full L s.1).mpr s.2
          exact lt_trans (hsh s.1 hs_leaf).1 (by linarith)
        have hx0_ball : x0 ∈ Metric.ball (neut n L) r := by
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
          intro s
          have hs_leaf : s.1 ∈ leaves (full L : PTree n) := (mem_leaves_full L s.1).mpr s.2
          exact lt_trans (hsh s.1 hs_leaf).2.1 (by linarith)
        have hrec := z4f_reg_eq hL1 T0 stopped st ov σs w hreg_sub v hvreg hova
        have hf0 := hf0_rec v hv hnb hova
        have hdiff_eq : z4f L b T0 stopped st ov σs w v - (tf (promAt T0 st) σs ov v : ℂ) =
            w * (fullV (𝕜 := ℂ) L (extV xw) - fullV (𝕜 := ℂ) L (extV x0)) := by
          rw [hrec, add_sub_cancel_left, ← hf0]
        -- Pairwise disjointness and subset of `S.filter (v ++ s.1 <+: ·)`
        let F : ShellIx n L → Finset (Pos n) := fun s => S.filter (fun y => (v ++ s.1) <+: y)
        have hdisj : ((Finset.univ : Finset (ShellIx n L)) : Set (ShellIx n L)).PairwiseDisjoint F := by
          intro s₁ _ s₂ _ hne
          dsimp [Function.onFun, F]
          rw [Finset.disjoint_left]
          intro y hy₁ hy₂
          have hp₁ : v ++ s₁.1 <+: y := (Finset.mem_filter.mp hy₁).2
          have hp₂ : v ++ s₂.1 <+: y := (Finset.mem_filter.mp hy₂).2
          rw [List.prefix_iff_eq_take] at hp₁ hp₂
          have hlen₁ : (v ++ s₁.1).length = v.length + L := by simp [s₁.2]
          have hlen₂ : (v ++ s₂.1).length = v.length + L := by simp [s₂.2]
          have heq : v ++ s₁.1 = v ++ s₂.1 := by rw [hp₁, hp₂, hlen₁, hlen₂]
          exact hne (Subtype.ext (List.append_cancel_left heq))
        have hsub_biU : (Finset.univ.biUnion F) ⊆ S.filter (fun y => v <+: y) := by
          intro y hy
          obtain ⟨s, _, hys⟩ := Finset.mem_biUnion.mp hy
          obtain ⟨hyS, hpre⟩ := Finset.mem_filter.mp hys
          exact Finset.mem_filter.mpr ⟨hyS, (List.prefix_append v s.1).trans hpre⟩
        have hsum_step :
            dpow n ((1 - σ / 4) * (L : ℝ)) * ∑ s : ShellIx n L, ‖xw s - x0 s‖ ≤
              Ib * ∑ y ∈ S.filter (fun y => v <+: y),
                dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) := by
          calc dpow n ((1 - σ / 4) * (L : ℝ)) * ∑ s : ShellIx n L, ‖xw s - x0 s‖
              ≤ dpow n ((1 - σ / 4) * (L : ℝ)) * ∑ s : ShellIx n L,
                  Ib * ∑ y ∈ F s,
                    dpow n ((1 - σ / 4) * ((y.length - (v ++ s.1).length : ℕ) : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_)
                  (by unfold dpow; positivity)
                exact (hsh s.1 ((mem_leaves_full L s.1).mpr s.2)).2.2
            _ = Ib * ∑ s : ShellIx n L, ∑ y ∈ F s,
                  dpow n ((1 - σ / 4) * (L : ℝ)) *
                    dpow n ((1 - σ / 4) * ((y.length - (v ++ s.1).length : ℕ) : ℝ)) := by
                rw [← Finset.mul_sum, mul_left_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun s _ => ?_
                rw [Finset.mul_sum]
            _ = Ib * ∑ s : ShellIx n L, ∑ y ∈ F s,
                  dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) := by
                congr 1
                refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y hy => ?_
                have hpre : v ++ s.1 <+: y := (Finset.mem_filter.mp hy).2
                have hlen : (v ++ s.1).length = v.length + L := by simp [s.2]
                have hyle : v.length + L ≤ y.length := by rw [← hlen]; exact hpre.length_le
                unfold dpow
                rw [← Real.rpow_add hd_pos]
                congr 1
                have hnat : L + (y.length - (v ++ s.1).length) = y.length - v.length := by omega
                have hcast : (L : ℝ) + ((y.length - (v ++ s.1).length : ℕ) : ℝ) =
                    ((y.length - v.length : ℕ) : ℝ) := by exact_mod_cast hnat
                nlinarith
            _ = Ib * ∑ y ∈ Finset.univ.biUnion F,
                  dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) := by
                rw [Finset.sum_biUnion hdisj]
            _ ≤ Ib * ∑ y ∈ S.filter (fun y => v <+: y),
                  dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum_of_subset_of_nonneg hsub_biU
                    fun _ _ _ => by unfold dpow; positivity) hIb_nn
        calc ‖z4f L b T0 stopped st ov σs w v - (tf (promAt T0 st) σs ov v : ℂ)‖
            = ‖w‖ * ‖fullV (𝕜 := ℂ) L (extV xw) - fullV (𝕜 := ℂ) L (extV x0)‖ := by
              rw [hdiff_eq, norm_mul]
          _ ≤ (1 + τ) * (dpow n ((1 - σ / 8) * (L : ℝ)) * ∑ s : ShellIx n L, ‖xw s - x0 s‖) :=
              mul_le_mul hw (hLip xw hxw_ball x0 hx0_ball) (norm_nonneg _) (by linarith)
          _ = dpow n ((1 - σ / 4) * (L : ℝ)) * ∑ s : ShellIx n L, ‖xw s - x0 s‖ := by
              rw [← mul_assoc, hτ_eq]
          _ ≤ Ib * ∑ y ∈ S.filter (fun y => v <+: y),
                dpow n ((1 - σ / 4) * ((y.length - v.length : ℕ) : ℝ)) := hsum_step
      · -- Stopped reached regular root (`θ v ≤ W v`)
        push Not at hWlt
        have hvS : v ∈ S := Finset.mem_filter.mpr ⟨hv, hreach, hWlt⟩
        have hnotreg : isRegOf L b T0 stopped v = false := by
          cases h : isRegOf L b T0 stopped v
          · rfl
          · have := ((isRegOf_iff_reached_lt T0 W θ v).mp h).2.2; linarith
        rw [z4f_nonreg_eq T0 stopped st ov σs w v hnotreg hova,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        obtain ⟨sa, hsa, hmn_sa⟩ := hact_stopped v hv hreach hWlt
        obtain ⟨_, sp, _, _, hsp, _, hmn_sp⟩ := hprom_reg v hv
        have hact_sand : tf (actT b T0 stopped st) σs ov v ∈ SCAng.sandI (n + 1) b :=
          tf_mem_sandI hn hb1 (actT b T0 stopped st) σs ov hpa_eq v hnb sa hsa hmn_sa
        have hprom_sand : tf (promAt T0 st) σs ov v ∈ SCAng.sandI (n + 1) b :=
          tf_mem_sandI hn hb1 (promAt T0 st) σs ov hpa_eq v hnb sp hsp (by omega)
        have hfilt : S.filter (fun y => v <+: y) = {v} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hyS, hvy⟩
            by_contra hne
            exact hS_anti v hvS y hyS (Ne.symm hne) hvy
          · rintro rfl
            exact ⟨hvS, List.prefix_rfl⟩
        rw [hfilt, Finset.sum_singleton, Nat.sub_self, Nat.cast_zero, mul_zero]
        have hdp0 : dpow n 0 = 1 := by simp [dpow]
        rw [hdp0, mul_one]
        exact sandI_diam hact_sand hprom_sand
  -- Now prove holomorphy on `Metric.ball 0 (1 + τ)` by strong induction on `T0.mx - v.length`
  have hholo : ∀ m : ℕ, ∀ v : Pos n, T0.mx - v.length ≤ m → NotBelowOv ov v →
      DifferentiableOn ℂ (fun w => z4f L b T0 stopped st ov σs w v) (Metric.ball 0 (1 + τ)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro v hvm hnb
      by_cases hova : ∃ a pa, ov = some (a, pa) ∧ v = a
      · obtain ⟨a, pa, hov', hva⟩ := hova
        subst hva
        have hconst : (fun w => z4f L b T0 stopped st ov σs w v) = fun _ => (pa : ℂ) := by
          funext w; rw [hov', z4f_ov_eq]
        rw [hconst]
        exact differentiableOn_const _
      push Not at hova
      cases hvreg : isRegOf L b T0 stopped v
      · have hconst : (fun w => z4f L b T0 stopped st ov σs w v) =
            fun _ => (tf (actT b T0 stopped st) σs ov v : ℂ) := by
          funext w; exact z4f_nonreg_eq T0 stopped st ov σs w v hvreg hova
        rw [hconst]
        exact differentiableOn_const _
      · obtain ⟨hv0, hreach, hWlt⟩ := (isRegOf_iff_reached_lt T0 W θ v).mp hvreg
        obtain ⟨sv, _, hsv, hmnv, _, _, _⟩ := hprom_reg v hv0
        have hmxv : v.length + sv.mx ≤ T0.mx := length_add_mx_sub_le v hsv
        have hmnmx : sv.mn ≤ sv.mx := mn_le_mx sv
        have heq_fn : (fun w => z4f L b T0 stopped st ov σs w v) =
            fun w => (tf (promAt T0 st) σs ov v : ℂ) +
              w * (fullV (𝕜 := ℂ) L (extV (fun s : ShellIx n L =>
                z4f L b T0 stopped st ov σs w (v ++ s.1))) -
                (tf (promAt T0 st) σs ov v : ℂ)) := by
          funext w
          exact z4f_reg_eq hL1 T0 stopped st ov σs w hreg_sub v hvreg hova
        rw [heq_fn]
        set Φ : ℂ → (ShellIx n L → ℂ) := fun w s => z4f L b T0 stopped st ov σs w (v ++ s.1)
        have hΦ_diff : DifferentiableOn ℂ Φ (Metric.ball 0 (1 + τ)) := by
          rw [differentiableOn_pi]
          intro s
          have hlen : (v ++ s.1).length = v.length + L := by simp [s.2]
          have hlt : T0.mx - (v ++ s.1).length < m := by omega
          exact ih (T0.mx - (v ++ s.1).length) hlt (v ++ s.1) le_rfl
            (hnb_shell v hv0 hnb hova s.1 s.2)
        have hΦ_maps : Set.MapsTo Φ (Metric.ball 0 (1 + τ)) (Metric.ball (neut n L) r) := by
          intro w hw
          have hw_le : ‖w‖ ≤ 1 + τ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
          rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
          intro s
          have hs_leaf : s.1 ∈ leaves (full L : PTree n) := (mem_leaves_full L s.1).mpr s.2
          have hlt := (hmain w hw_le T0.mx v hv0 (Nat.sub_le _ _) hreach hnb).2 hWlt hova s.1 hs_leaf
          exact lt_trans hlt (by linarith)
        have hcomp : DifferentiableOn ℂ (fun w => fullV (𝕜 := ℂ) L (extV (Φ w)))
            (Metric.ball 0 (1 + τ)) :=
          hDiff.comp hΦ_diff hΦ_maps
        exact (differentiableOn_const _).add
          (differentiableOn_id.mul (hcomp.sub (differentiableOn_const _)))
  -- Final assembly
  refine ⟨fun v hnb => hholo T0.mx v (Nat.sub_le _ _) hnb, fun w hw => ⟨?_, ?_⟩⟩
  · intro v hv hreach hnb
    exact (hmain w hw T0.mx v hv (Nat.sub_le _ _) hreach hnb).1
  · intro v hv hreach hWlt hnb hne s hs
    exact (hmain w hw T0.mx v hv (Nat.sub_le _ _) hreach hnb).2 hWlt hne s hs

end CritFPTAS.SCShort
