import CritFPTAS.SCShortDefs

/-!
# Proof of `s4_contour_expand` (`SCShortN_s4_contour_expand`, sorry-free)

Source: `proof/shortening.md:134–138`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## Section 1: Tree, layout, `tf`, `z4f`, and `contourBaseVal` helpers -/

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
  | _ :: _, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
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
  | _ :: _, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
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

private lemma sub_cutAt_prefix {n : ℕ} :
    ∀ (u p : Pos n) (T : PTree n),
      (cutAt T (u ++ p)).sub u = (T.sub u).map (fun s => cutAt s p)
  | [], _, _ => by simp [sub_nil]
  | _ :: _, _, .leaf => by simp [cutAt, PTree.sub]
  | i :: u, p, .node c => by
      simp only [List.cons_append, cutAt, sub_cons, ↓reduceIte]
      exact sub_cutAt_prefix u p (c i)

private lemma sub_cutAt_incomp {n : ℕ} :
    ∀ (u a : Pos n) (T : PTree n),
      ¬ (u <+: a) → ¬ (a <+: u) → (cutAt T a).sub u = T.sub u
  | [], _, _, h1, _ => absurd List.nil_prefix h1
  | _ :: _, [], _, _, h2 => absurd List.nil_prefix h2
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
                  rw [Nat.zero_mul, List.take_zero, layoutT0_unfold hL, if_pos hreg]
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

private lemma isRegOf_props {n L b : ℕ} (T0 : PTree n) (stopped : Pos n → Bool)
    (hSR : StopRootsOK L b T0 stopped) {v : Pos n} (hv : isRegOf L b T0 stopped v = true) :
    v ∈ regRootsT0 L b T0 ∧ stopped v = false ∧
      ∀ r : Pos n, r <+: v → r ≠ v → stopped r = false := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at hv
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
    List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and] at hv
  rcases hv with ⟨⟨p, k⟩, ⟨hmem, hfilt⟩, hmap⟩
  have hns : stopped p = false := by
    cases hsp : stopped p
    · rfl
    · rw [hsp] at hmap; simp at hmap
  rw [hns] at hmap
  simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hmap
  rcases hmap with ⟨rfl, rfl⟩
  refine ⟨(mem_regRootsT0_iff T0 p).mpr hmem, hns, fun r hpre hne => ?_⟩
  cases hsr : stopped r
  · rfl
  · exfalso
    exact hfilt (r, .regular) (hSR r hsr) ⟨hsr, hpre⟩ hne

private lemma stopRootsOK_stoppedFn {n L b : ℕ} (T0 : PTree n) (W θ : Pos n → ℝ) :
    StopRootsOK L b T0 (stoppedFn L b T0 W θ) := by
  classical
  intro r hr
  simp only [stoppedFn, decide_eq_true_eq, stopSet, Finset.mem_filter] at hr
  exact (mem_regRootsT0_iff T0 r).mp hr.1

private lemma prefix_of_div_length {n L : ℕ} (hL : 1 ≤ L) {v s a : Pos n}
    (hvd : L ∣ v.length) (had : L ∣ a.length) (hs : s.length = L)
    (hapre : a <+: v ++ s) (hane : a ≠ v ++ s) : a <+: v := by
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
  rw [List.prefix_iff_eq_take] at hapre ⊢
  have h1 : ((v ++ s).take v.length).take a.length = v.take a.length := by
    rw [List.take_left]
  rw [List.take_take, min_eq_left hale] at h1
  rw [← h1]
  exact hapre

private lemma notBelowOv_shell {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (ov : Option (Pos n × ℝ)) (hov : ∀ a pa, ov = some (a, pa) → L ∣ a.length)
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) (hnb : NotBelowOv ov v)
    (hne : ov.map Prod.fst ≠ some v) {s : Pos n} (hs : s.length = L) :
    NotBelowOv ov (v ++ s) := by
  intro a pa hov' ⟨hapre, hane⟩
  have hvd : L ∣ v.length :=
    (mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hv)).1
  have had : L ∣ a.length := hov a pa hov'
  have hapre_v : a <+: v := prefix_of_div_length hL hvd had hs hapre hane
  by_cases heq : a = v
  · subst heq
    exact hne (by simp [hov'])
  · exact hnb a pa hov' ⟨hapre_v, heq⟩

private lemma shell_stopped_props {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped : Pos n → Bool) (hSR : StopRootsOK L b T0 stopped)
    {v : Pos n} (hv : isRegOf L b T0 stopped v = true) {s : Pos n} (hs : s.length = L) :
    let u := v ++ s
    (∀ k < u.length, stopped (u.take k) = false) ∧
    (u ∈ regRootsT0 L b T0 → isRegOf L b T0 stopped u = false → stopped u = true) ∧
    (u ∉ regRootsT0 L b T0 → ∀ δ : Pos n, stopped (u ++ δ) = false) := by
  intro u
  obtain ⟨hvreg, hnsv, hancv⟩ := isRegOf_props T0 stopped hSR hv
  have hvd : L ∣ v.length :=
    (mem_layoutT0_props hL T0.mx T0 le_rfl ((mem_regRootsT0_iff T0 v).mp hvreg)).1
  have hpre_u : ∀ k < u.length, stopped (u.take k) = false := by
    intro k hk
    cases hsk : stopped (u.take k)
    · rfl
    · exfalso
      have hkreg := hSR (u.take k) hsk
      have hkd : L ∣ (u.take k).length :=
        (mem_layoutT0_props hL T0.mx T0 le_rfl hkreg).1
      have hne : u.take k ≠ u := fun heq => by
        have := congrArg List.length heq
        rw [List.length_take, min_eq_left (le_of_lt hk)] at this
        omega
      have hpre : u.take k <+: v :=
        prefix_of_div_length hL hvd hkd hs (List.take_prefix k u) hne
      by_cases heqv : u.take k = v
      · rw [heqv] at hsk; rw [hnsv] at hsk; exact Bool.false_ne_true hsk
      · have := hancv (u.take k) hpre heqv
        rw [this] at hsk; exact Bool.false_ne_true hsk
  refine ⟨hpre_u, ?_, ?_⟩
  · intro hureg hnotreg
    cases hsu : stopped u
    · exfalso
      have hreg_u : isRegOf L b T0 stopped u = true := by
        unfold isRegOf SC.Phi.Layout2.inheritLayout
        simp only [decide_eq_true_eq, List.mem_map, List.mem_filter, Bool.not_eq_true',
          List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq, not_and]
        refine ⟨(u, .regular), ⟨(mem_regRootsT0_iff T0 u).mp hureg, ?_⟩, ?_⟩
        · intro r _ hr hne
          have hlt : r.1.length < u.length := by
            have hle := hr.2.length_le
            rcases lt_or_eq_of_le hle with h | heq
            · exact h
            · exfalso
              obtain ⟨t, ht⟩ := hr.2
              have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
                have := congrArg List.length ht; rw [List.length_append] at this; omega)
              exact hne (by simpa [ht0] using ht)
          have hr_eq : r.1 = u.take r.1.length := List.prefix_iff_eq_take.mp hr.2
          have hfalse := hpre_u r.1.length hlt
          rw [← hr_eq] at hfalse
          rw [hfalse] at hr; exact Bool.false_ne_true hr.1
        · simp [hsu]
      rw [hreg_u] at hnotreg
      exact Bool.noConfusion hnotreg
    · rfl
  · intro hunot δ
    cases hsd : stopped (u ++ δ)
    · rfl
    · exfalso
      have hregd := hSR (u ++ δ) hsd
      cases δ with
      | nil =>
          simp only [List.append_nil] at hregd
          exact hunot ((mem_regRootsT0_iff T0 u).mpr hregd)
      | cons a δ' =>
          obtain ⟨mv, hmv⟩ := hvd
          have hulen : u.length = (mv + 1) * L := by
            simp only [u, List.length_append, hmv, hs]; ring
          have hlt : (mv + 1) * L < (u ++ a :: δ').length := by
            rw [List.length_append, ← hulen, List.length_cons]; omega
          have hanc := (mem_layoutT0_props hL T0.mx T0 le_rfl hregd).2.2 (mv + 1) hlt
          have htake : (u ++ a :: δ').take ((mv + 1) * L) = u := by
            rw [← hulen, List.take_left]
          rw [htake] at hanc
          exact hunot ((mem_regRootsT0_iff T0 u).mpr hanc)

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

private lemma tf_mem01 {n : ℕ} (hn : 2 ≤ n + 1) (T : PTree n) (σs : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n) (v : Pos n) :
    0 ≤ tf T σs ov v ∧ tf T σs ov v ≤ 1 := by
  cases ov with
  | none =>
      exact Bridge.occ_mem hn T (sp_mem01 σs) v
  | some ap =>
      rcases ap with ⟨a, pa⟩
      have hpa' : pa = pN n := hpa a pa rfl
      subst hpa'
      dsimp only [tf, tvO]
      refine Bridge.occ_mem hn (cutAt T a) (fun δ => ?_) v
      split_ifs
      · exact pN_mem01 hn
      · exact sp_mem01 σs δ

private lemma val_cutAt_mem_sandI {n : ℕ} (hn : 2 ≤ n + 1) :
    ∀ (m : ℕ) (s : PTree n), m + 1 ≤ s.mn → ∀ (p : Pos n) (g : Pos n → ℝ),
      (∀ γ, 0 ≤ g γ ∧ g γ ≤ 1) →
      Bridge.val (cutAt s p) (fun δ => if δ = p then pN n else g δ) ∈ SCAng.sandI (n + 1) (m + 1)
  | m, _, _, [], _, _ => by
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
            ((noPinBelow_iff (m + 1) (c j)).mpr hcj) (σ := fun δ => g (j :: δ))
            (fun δ => hg (j :: δ))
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
          exact hnb a (pN n) rfl ⟨h, fun heq => hua (heq ▸ List.prefix_rfl)⟩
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
      refine fullV_congr L _ _ (fun s hs => ?_)
      have hlen : (v ++ s).length = v.length + L := by simp [hs]
      exact ih (T0.mx - (v ++ s).length) (by omega) (v ++ s) le_rfl f₁' f₂' (by omega) (by omega)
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

private lemma z4f_reg_eq_psiBlock {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (w : ℂ)
    (hreg_sub : ∀ v, isRegOf L b T0 stopped v = true → v ∈ regRootsT0 L b T0)
    (v : Pos n) (hvreg : isRegOf L b T0 stopped v = true)
    (hne : ov.map Prod.fst ≠ some v) :
    z4f L b T0 stopped st ov σs w v =
      (tf (promAt T0 st) σs ov v : ℂ) +
        w * (psiBlock n L (fun j => z4f L b T0 stopped st ov σs w (v ++ ((shellEquiv n L).symm j).1)) -
          (tf (promAt T0 st) σs ov v : ℂ)) := by
  have hv0 := (mem_regRootsT0_iff T0 v).mp (hreg_sub v hvreg)
  obtain ⟨_, ⟨sv, hsv, hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hv0
  have hmn : L + b + 2 ≤ sv.mn := hkreg.mp rfl
  have hmx : v.length + sv.mx ≤ T0.mx := length_add_mx_sub_le v hsv
  have hmnmx : sv.mn ≤ sv.mx := mn_le_mx sv
  have hfull : fullV (𝕜 := ℂ) L (fun s => z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s)) =
      psiBlock n L (fun j => z4f L b T0 stopped st ov σs w (v ++ ((shellEquiv n L).symm j).1)) := by
    unfold psiBlock
    refine fullV_congr L _ _ (fun s hs => ?_)
    have hsymm : ((shellEquiv n L).symm ((shellEquiv n L) (⟨s, hs⟩ : ShellIx n L))).1 = s :=
      congrArg Subtype.val ((shellEquiv n L).symm_apply_apply (⟨s, hs⟩ : ShellIx n L))
    simp only [extV, hs, ↓reduceDIte]
    change z4fAux L b T0 stopped st ov σs w T0.mx (v ++ s) =
      z4f L b T0 stopped st ov σs w
        (v ++ ((shellEquiv n L).symm ((shellEquiv n L) (⟨s, hs⟩ : ShellIx n L))).1)
    rw [hsymm]
    dsimp only [z4f]
    have hlen : (v ++ s).length = v.length + L := by simp [hs]
    exact z4fAux_fuel_indep hL T0 stopped st ov σs w hreg_sub T0.mx (v ++ s) (Nat.sub_le _ _)
      T0.mx (T0.mx + 1) (by omega) (by omega) (by omega) (by omega)
  cases ov with
  | none =>
      conv_lhs => unfold z4f
      simp only [z4fAux, hvreg, ↓reduceIte, hfull]
  | some ap =>
      rcases ap with ⟨a, pa⟩
      have hva : v ≠ a := fun h => hne (by simp [h])
      conv_lhs => unfold z4f
      simp only [z4fAux, hva, ↓reduceIte, hvreg, hfull]

private lemma z4f_const_of_not_reg {n L b : ℕ} (T0 : PTree n)
    (stopped st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (v : Pos n)
    (h : ¬ (isRegOf L b T0 stopped v = true ∧ ov.map Prod.fst ≠ some v)) :
    ∃ c : ℂ, ∀ w : ℂ, z4f L b T0 stopped st ov σs w v = c := by
  cases ov with
  | none =>
      have hnr : isRegOf L b T0 stopped v = false := by
        cases hr : isRegOf L b T0 stopped v
        · rfl
        · exfalso; exact h ⟨hr, by simp⟩
      exact ⟨(tf (actT b T0 stopped st) σs none v : ℂ), fun w => by
        unfold z4f; simp [z4fAux, hnr]⟩
  | some ap =>
      rcases ap with ⟨a, pa⟩
      by_cases hva : v = a
      · subst hva
        exact ⟨(pa : ℂ), fun w => by unfold z4f; simp [z4fAux]⟩
      · have hnr : isRegOf L b T0 stopped v = false := by
          cases hr : isRegOf L b T0 stopped v
          · rfl
          · exfalso; exact h ⟨hr, by simp [Ne.symm hva]⟩
        exact ⟨(tf (actT b T0 stopped st) σs (some (a, pa)) v : ℂ), fun w => by
          unfold z4f; simp [z4fAux, hva, hnr]⟩

private lemma shell_prefix_mn_T0 {n L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n)
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) {s : Pos n} (hs : s.length = L) :
    (∃ su, T0.sub (v ++ s) = some su ∧ b + 2 ≤ su.mn) ∧
    ∀ k < (v ++ s).length, ∀ s', T0.sub ((v ++ s).take k) = some s' → b + 2 ≤ s'.mn := by
  have hv0 := (mem_regRootsT0_iff T0 v).mp hv
  obtain ⟨_, ⟨sv, hsv, hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl hv0
  have hmnv : L + b + 2 ≤ sv.mn := hkreg.mp rfl
  have hpre_v := layoutT0_prefix_mn hL T0 hv0
  obtain ⟨su, hsu, hmsu⟩ := sub_of_le_mn (t := sv) s (by omega)
  refine ⟨⟨su, by rw [sub_append v s hsv]; exact hsu, by omega⟩, ?_⟩
  intro k hk s' hs'
  by_cases hkv : k < v.length
  · rw [List.take_append_of_le_length (le_of_lt hkv)] at hs'
    obtain ⟨s'', hs'', hm''⟩ := hpre_v k hkv
    rw [hs''] at hs'; cases hs'; exact hm''
  · have htake : (v ++ s).take k = v ++ s.take (k - v.length) := by
      rw [List.take_append, List.take_of_length_le (by omega)]
    rw [htake, sub_append v _ hsv] at hs'
    have hlen : (s.take (k - v.length)).length ≤ L := by
      rw [List.length_take]; exact le_trans (min_le_right _ _) (le_of_eq hs)
    obtain ⟨s'', hs'', hm''⟩ := sub_of_le_mn (t := sv) (s.take (k - v.length)) (by omega)
    rw [hs''] at hs'; cases hs'; omega

private lemma actT_sub_at_shell {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b) (T0 : PTree n)
    (stopped st : Pos n → Bool)
    (hSR : ∀ p s, stopped p = true → T0.sub p = some s → b + 1 ≤ s.mn)
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) {s : Pos n} (hs : s.length = L)
    (hpre_ns : ∀ k < (v ++ s).length, stopped ((v ++ s).take k) = false) :
    ∃ su, T0.sub (v ++ s) = some su ∧ b + 2 ≤ su.mn ∧
      (actT b T0 stopped st).sub (v ++ s) =
        some (promAt (shortAt b su (fun δ => stopped ((v ++ s) ++ δ)))
          (fun δ => st ((v ++ s) ++ δ))) := by
  obtain ⟨⟨su, hsu, hmsu⟩, hpre_mn⟩ := shell_prefix_mn_T0 hL T0 hv hs
  have hsh_sub : (shortAt b T0 stopped).sub (v ++ s) =
      some (shortAt b su (fun δ => stopped ((v ++ s) ++ δ))) :=
    shortAt_sub b (v ++ s) T0 stopped su hsu hpre_ns
  have hsh_pre_mn : ∀ k < (v ++ s).length, ∀ s',
      (shortAt b T0 stopped).sub ((v ++ s).take k) = some s' → 2 ≤ s'.mn := by
    intro k hk s' hs'
    have hpre_k : ∀ j < ((v ++ s).take k).length, stopped (((v ++ s).take k).take j) = false := by
      intro j hj
      rw [List.length_take, min_eq_left (le_of_lt hk)] at hj
      rw [List.take_take, min_eq_left (le_of_lt hj)]
      exact hpre_ns j (lt_trans hj hk)
    obtain ⟨s0, hs0, hmn0⟩ : ∃ s0, T0.sub ((v ++ s).take k) = some s0 ∧ b + 2 ≤ s0.mn := by
      have hlen_le : ((v ++ s).take k).length ≤ (v ++ s).length := by simp
      -- Get s0 from hsu
      have htk : T0.sub ((v ++ s).take k) ≠ none := by
        intro hnone
        have hdrop : v ++ s = (v ++ s).take k ++ (v ++ s).drop k := (List.take_append_drop k _).symm
        have : T0.sub ((v ++ s).take k ++ (v ++ s).drop k) = none := by
          cases hsub0 : T0.sub ((v ++ s).take k) with
          | none =>
              clear hnone
              have aux : ∀ (p q : Pos n) (T : PTree n), T.sub p = none → T.sub (p ++ q) = none := by
                intro p
                induction p with
                | nil => intro q T h; simp at h
                | cons a p ih =>
                    intro q T h
                    cases T with
                    | leaf => rfl
                    | node c => exact ih q (c a) h
              exact aux _ _ T0 hsub0
          | some _ => rw [hnone] at hsub0; cases hsub0
        rw [← hdrop, hsu] at this
        simp at this
      cases hs0 : T0.sub ((v ++ s).take k) with
      | none => exact absurd hs0 htk
      | some s0 => exact ⟨s0, rfl, hpre_mn k hk s0 hs0⟩
    have hsh_k := shortAt_sub b ((v ++ s).take k) T0 stopped s0 hs0 hpre_k
    rw [hsh_k] at hs'
    cases hs'
    have hSh : Short b 0 s0 (shortAt b s0 (fun δ => stopped ((v ++ s).take k ++ δ))) := by
      refine short_shortAt b 0 s0 _ (fun p sp hp hsp => ⟨Nat.zero_le _, ?_⟩)
      exact hSR _ sp hp (by rw [sub_append _ _ hs0]; exact hsp)
    have := mn_short hSh
    omega
  refine ⟨su, hsu, hmsu, ?_⟩
  unfold actT
  exact promAt_sub (v ++ s) (shortAt b T0 stopped) st _ hsh_sub hsh_pre_mn

private lemma contourBaseVal_mem_ball {n L b : ℕ} (hn : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    {r : ℝ} (hr : 0 < r)
    (hsand : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2)
    (T0 : PTree n) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → pa = pN n ∧ L ∣ a.length)
    {v : Pos n} (hv : v ∈ regRootsT0 L b T0) (hnb : NotBelowOv ov v)
    (hne : ov.map Prod.fst ≠ some v) (mask : Finset (Fin ((n + 1) ^ L))) :
    contourBaseVal L b T0 st ov σs v mask ∈
      Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) (r / 2) := by
  rw [Metric.mem_ball, dist_pi_lt_iff (by positivity : 0 < r / 2)]
  intro j
  rw [dist_eq_norm]
  set s := ((shellEquiv n L).symm j).1
  have hs : s.length = L := ((shellEquiv n L).symm j).2
  set u := v ++ s
  have hnb_u : NotBelowOv ov u :=
    notBelowOv_shell hL T0 ov (fun a pa h => (hov a pa h).2) hv hnb hne hs
  have hpa : ∀ a pa, ov = some (a, pa) → pa = pN n := fun a pa h => (hov a pa h).1
  have hprom_bound : ‖(tf (promAt T0 st) σs ov u : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2 := by
    obtain ⟨⟨su, hsu, hmsu⟩, hpre_mn⟩ := shell_prefix_mn_T0 hL T0 hv hs
    have hsp := promAt_sub u T0 st su hsu (fun k hk s' hs' => by have := hpre_mn k hk s' hs'; omega)
    have hpmn : b ≤ (promAt su (fun δ => st (u ++ δ))).mn := by
      have := mn_le_prom (prom_promAt su (fun δ => st (u ++ δ)))
      omega
    exact hsand _ (tf_mem_sandI hn (by omega) (promAt T0 st) σs ov hpa u hnb_u _ hsp hpmn)
  have hstop_bound : ‖(tf (actT b T0 (fun p => decide (p = u)) st) σs ov u : ℂ) -
      ((pN n : ℝ) : ℂ)‖ < r / 2 := by
    have hSR_u : ∀ p sp, decide (p = u) = true → T0.sub p = some sp → b + 1 ≤ sp.mn := by
      intro p sp hp hsp
      simp only [decide_eq_true_eq] at hp
      subst hp
      obtain ⟨⟨su, hsu, hmsu⟩, _⟩ := shell_prefix_mn_T0 hL T0 hv hs
      rw [hsu] at hsp; cases hsp; omega
    have hpre_ns : ∀ k < u.length, decide (u.take k = u) = false := by
      intro k hk
      simp only [decide_eq_false_iff_not]
      intro heq
      have := congrArg List.length heq
      rw [List.length_take, min_eq_left (le_of_lt hk)] at this
      omega
    obtain ⟨su, _, hmsu, hact_sub⟩ := actT_sub_at_shell hL hb T0 _ st hSR_u hv hs hpre_ns
    obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ su.mn)
    have hsh_eq : shortAt b (.node c) (fun δ => decide (u ++ δ = u)) = cap (b + 1) (.node c) := by
      simp [shortAt]
    rw [hsh_eq] at hact_sub
    have hmn_act : b ≤ (promAt (cap (b + 1) (.node c)) (fun δ => st (u ++ δ))).mn := by
      have h1 : (cap (b + 1) (.node c)).mn = b + 1 := (stopped_piece (by omega)).1
      have h2 := mn_le_prom (prom_promAt (cap (b + 1) (.node c)) (fun δ => st (u ++ δ)))
      omega
    exact hsand _ (tf_mem_sandI hn (by omega) _ σs ov hpa u hnb_u _ hact_sub hmn_act)
  cases ov with
  | none =>
      unfold contourBaseVal
      dsimp only
      split_ifs
      · exact hprom_bound
      · exact hstop_bound
  | some ap =>
      rcases ap with ⟨a, pa⟩
      unfold contourBaseVal
      dsimp only
      split_ifs with hua
      · rw [hpa a pa rfl, sub_self, norm_zero]
        positivity
      · exact hprom_bound
      · exact hstop_bound

private def actualMask {n : ℕ} (L b : ℕ) (T0 : PTree n) (stopped : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (v : Pos n) : Finset (Fin ((n + 1) ^ L)) := by
  classical
  exact Finset.univ.filter fun j : Fin ((n + 1) ^ L) =>
    let u := v ++ ((shellEquiv n L).symm j).1
    isRegOf L b T0 stopped u = true ∧ ov.map Prod.fst ≠ some u

private lemma mem_actualMask {n L b : ℕ} (T0 : PTree n) (stopped : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (v : Pos n) (j : Fin ((n + 1) ^ L)) :
    j ∈ actualMask L b T0 stopped ov v ↔
      isRegOf L b T0 stopped (v ++ ((shellEquiv n L).symm j).1) = true ∧
        ov.map Prod.fst ≠ some (v ++ ((shellEquiv n L).symm j).1) := by
  classical
  simp [actualMask]

private lemma z4f_shell_eq_contourBaseVal {n L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (T0 : PTree n) (stopped st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hSR : StopRootsOK L b T0 stopped)
    (hov : ∀ a pa, ov = some (a, pa) → L ∣ a.length)
    {v : Pos n} (hv : isRegOf L b T0 stopped v = true) (hnb : NotBelowOv ov v)
    (hne : ov.map Prod.fst ≠ some v) :
    let mask := actualMask L b T0 stopped ov v
    (∀ j : Fin ((n + 1) ^ L),
      z4f L b T0 stopped st ov σs 0 (v ++ ((shellEquiv n L).symm j).1) =
        contourBaseVal L b T0 st ov σs v mask j) ∧
    (∀ j : Fin ((n + 1) ^ L), j ∉ mask → ∀ w : ℂ,
      z4f L b T0 stopped st ov σs w (v ++ ((shellEquiv n L).symm j).1) =
        contourBaseVal L b T0 st ov σs v mask j) := by
  intro mask
  have hreg_sub : ∀ p, isRegOf L b T0 stopped p = true → p ∈ regRootsT0 L b T0 :=
    fun p hp => (isRegOf_props T0 stopped hSR hp).1
  have hvreg : v ∈ regRootsT0 L b T0 := hreg_sub v hv
  have hSR_mn : ∀ p sp, stopped p = true → T0.sub p = some sp → b + 1 ≤ sp.mn := by
    intro p sp hp hsp
    obtain ⟨_, ⟨sp', hsp', hkreg⟩, _⟩ := mem_layoutT0_props hL T0.mx T0 le_rfl (hSR p hp)
    rw [hsp'] at hsp; cases hsp
    have := hkreg.mp rfl
    omega
  have hnotmem : ∀ j : Fin ((n + 1) ^ L), j ∉ mask → ∀ w : ℂ,
      z4f L b T0 stopped st ov σs w (v ++ ((shellEquiv n L).symm j).1) =
        contourBaseVal L b T0 st ov σs v mask j := by
    intro j hj w
    set s := ((shellEquiv n L).symm j).1
    have hs : s.length = L := ((shellEquiv n L).symm j).2
    set u := v ++ s
    have hnb_u : NotBelowOv ov u := notBelowOv_shell hL T0 ov hov hvreg hnb hne hs
    obtain ⟨hpre_ns, hstop_if, hns_below⟩ := shell_stopped_props hL T0 stopped hSR hv hs
    have hnot : ¬ (isRegOf L b T0 stopped u = true ∧ ov.map Prod.fst ≠ some u) := by
      rwa [mem_actualMask] at hj
    have hnonreg_tf : isRegOf L b T0 stopped u = false → ov.map Prod.fst ≠ some u →
        (tf (actT b T0 stopped st) σs ov u : ℂ) =
          if j ∈ mask ∨ u ∉ regRootsT0 L b T0 then (tf (promAt T0 st) σs ov u : ℂ)
          else (tf (actT b T0 (fun p => decide (p = u)) st) σs ov u : ℂ) := by
      intro hureg_f _
      by_cases hureg0 : u ∈ regRootsT0 L b T0
      · rw [if_neg (by push Not; exact ⟨hj, hureg0⟩)]
        congr 1
        have hstu : stopped u = true := hstop_if hureg0 hureg_f
        have hSR_u : ∀ p sp, decide (p = u) = true → T0.sub p = some sp → b + 1 ≤ sp.mn := by
          intro p sp hp hsp
          simp only [decide_eq_true_eq] at hp; subst hp
          obtain ⟨⟨su, hsu, hmsu⟩, _⟩ := shell_prefix_mn_T0 hL T0 hvreg hs
          rw [hsu] at hsp; cases hsp; omega
        have hpre_ns_u : ∀ k < u.length, decide (u.take k = u) = false := by
          intro k hk
          simp only [decide_eq_false_iff_not]
          intro heq
          have := congrArg List.length heq
          rw [List.length_take, min_eq_left (le_of_lt hk)] at this
          omega
        obtain ⟨su, hsu, hmsu, hsub1⟩ := actT_sub_at_shell hL hb T0 stopped st hSR_mn hvreg hs hpre_ns
        obtain ⟨su', hsu', _, hsub2⟩ := actT_sub_at_shell hL hb T0 _ st hSR_u hvreg hs hpre_ns_u
        rw [hsu] at hsu'; cases hsu'
        obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ su.mn)
        have h1 : shortAt b (.node c) (fun δ => stopped (u ++ δ)) = cap (b + 1) (.node c) := by
          simp [shortAt, hstu]
        have h2 : shortAt b (.node c) (fun δ => decide (u ++ δ = u)) = cap (b + 1) (.node c) := by
          simp [shortAt]
        rw [h1] at hsub1; rw [h2] at hsub2
        exact tf_eq_of_sub_eq _ _ σs ov u hnb_u (hsub1.trans hsub2.symm)
      · rw [if_pos (Or.inr hureg0)]
        congr 1
        obtain ⟨su, hsu, _, hsub1⟩ := actT_sub_at_shell hL hb T0 stopped st hSR_mn hvreg hs hpre_ns
        have hsh_eq : shortAt b su (fun δ => stopped (u ++ δ)) = su := by
          have : (fun δ => stopped (u ++ δ)) = fun _ => false := funext (hns_below hureg0)
          rw [this, shortAt_false]
        rw [hsh_eq] at hsub1
        obtain ⟨⟨su', hsu', _⟩, hpre_mn⟩ := shell_prefix_mn_T0 hL T0 hvreg hs
        rw [hsu] at hsu'; cases hsu'
        have hsub2 := promAt_sub u T0 st su hsu
          (fun k hk s' hs' => by have := hpre_mn k hk s' hs'; omega)
        exact tf_eq_of_sub_eq _ _ σs ov u hnb_u (hsub1.trans hsub2.symm)
    cases ov with
    | none =>
        unfold contourBaseVal; dsimp only
        have hureg_f : isRegOf L b T0 stopped u = false := by
          cases hr : isRegOf L b T0 stopped u
          · rfl
          · exfalso; exact hnot ⟨hr, by simp⟩
        have hz : z4f L b T0 stopped st none σs w u = (tf (actT b T0 stopped st) σs none u : ℂ) := by
          unfold z4f; simp [z4fAux, hureg_f]
        rw [hz]
        exact hnonreg_tf hureg_f (by simp)
    | some ap =>
        rcases ap with ⟨a, pa⟩
        unfold contourBaseVal; dsimp only
        by_cases hua : u = a
        · rw [if_pos hua]
          subst hua
          unfold z4f; simp [z4fAux]
        · rw [if_neg hua]
          have hureg_f : isRegOf L b T0 stopped u = false := by
            cases hr : isRegOf L b T0 stopped u
            · rfl
            · exfalso; exact hnot ⟨hr, by simp [Ne.symm hua]⟩
          have hz : z4f L b T0 stopped st (some (a, pa)) σs w u =
              (tf (actT b T0 stopped st) σs (some (a, pa)) u : ℂ) := by
            unfold z4f; simp [z4fAux, hua, hureg_f]
          rw [hz]
          exact hnonreg_tf hureg_f (by simp [Ne.symm hua])
  refine ⟨fun j => ?_, hnotmem⟩
  by_cases hj : j ∈ mask
  · have hmem := (mem_actualMask T0 stopped ov v j).mp hj
    rw [z4f_reg_eq_psiBlock hL T0 stopped st ov σs 0 hreg_sub _ hmem.1 hmem.2, zero_mul, add_zero]
    unfold contourBaseVal
    cases ov with
    | none => simp [hj]
    | some ap =>
        rcases ap with ⟨a, pa⟩
        have hua : v ++ ((shellEquiv n L).symm j).1 ≠ a := fun h => hmem.2 (by simp [h])
        simp [hua, hj]
  · exact hnotmem j hj 0

/-! ## Section 2: `TContour` structural, test-count, and norm-bound lemmas -/

private lemma TContour.order_pos {N : ℕ} (c : TContour N) : 1 ≤ c.order := by
  cases c with
  | reg _ cs => simp only [TContour.order]; omega

private lemma TContour.orderList_eq_sum_map {N : ℕ} :
    ∀ cs : List (Fin N × TContour N),
      TContour.orderList cs = (cs.map (fun p => p.2.order)).sum
  | [] => rfl
  | (_, c) :: tl => by
      simp only [TContour.orderList, List.map_cons, List.sum_cons,
        TContour.orderList_eq_sum_map tl]

private lemma TContour.orderList_eq_zero_iff {N : ℕ} :
    ∀ cs : List (Fin N × TContour N), TContour.orderList cs = 0 ↔ cs = []
  | [] => by simp [TContour.orderList]
  | (_, c) :: tl => by
      simp only [TContour.orderList, reduceCtorEq, iff_false]
      have := TContour.order_pos c
      omega

private lemma TContour.wellFormedList_iff_get {N : ℕ} (mask : Finset (Fin N)) :
    ∀ cs : List (Fin N × TContour N),
      TContour.wellFormedList mask cs ↔
        ∀ a : Fin cs.length, (cs.get a).1 ∈ mask ∧ (cs.get a).2.wellFormed
  | [] => by simp [TContour.wellFormedList]
  | (j, c) :: tl => by
      simp only [TContour.wellFormedList, TContour.wellFormedList_iff_get mask tl]
      constructor
      · rintro ⟨hj, hc, htl⟩ a
        refine Fin.cases ?_ (fun a' => htl a') a
        exact ⟨hj, hc⟩
      · intro h
        exact ⟨(h 0).1, (h 0).2, fun a' => h a'.succ⟩

private lemma TContour.consistentList_iff_get {n L b : ℕ} (T0 : PTree n)
    (stopped : Pos n → Bool) (ov : Option (Pos n × ℝ)) (v : Pos n) :
    ∀ cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)),
      TContour.consistentList L b T0 stopped ov v cs ↔
        ∀ a : Fin cs.length,
          (cs.get a).2.consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (cs.get a).1).1)
  | [] => by simp [TContour.consistentList]
  | (j, c) :: tl => by
      simp only [TContour.consistentList, TContour.consistentList_iff_get T0 stopped ov v tl]
      constructor
      · rintro ⟨hc, htl⟩ a
        refine Fin.cases hc (fun a' => htl a') a
      · intro h
        exact ⟨h 0, fun a' => h a'.succ⟩

private lemma TContour.valList_eq_prod_get {n L b : ℕ} (T0 : PTree n)
    (st : Pos n → Bool) (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (v : Pos n) :
    ∀ cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)),
      TContour.valList L b T0 st ov σs v cs =
        ∏ a : Fin cs.length,
          (cs.get a).2.val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (cs.get a).1).1)
  | [] => by simp [TContour.valList]
  | (j, c) :: tl => by
      simp only [TContour.valList, TContour.valList_eq_prod_get T0 st ov σs v tl,
        List.length_cons, Fin.prod_univ_succ]
      rfl

private lemma TContour.val_of_ne_nil {n L b : ℕ} (T0 : PTree n) (st : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (σs : Pos n → Bool) (v : Pos n)
    (mask : Finset (Fin ((n + 1) ^ L))) (cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L)))
    (hne : cs ≠ []) :
    (TContour.reg mask cs).val L b T0 st ov σs v =
      SCAn.MVHol.mvTaylor (psiBlock n L) (contourBaseVal L b T0 st ov σs v mask) cs.length
        (fun a => Pi.single (cs.get a).1 (1 : ℂ)) *
      TContour.valList L b T0 st ov σs v cs := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons hd tl => rfl

mutual
private lemma TContour.consistent_imp_admT0 {n L b : ℕ} (T0 : PTree n) (stopped : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hSR : StopRootsOK L b T0 stopped) :
    ∀ (v : Pos n) (c : TContour ((n + 1) ^ L)),
      c.consistent L b T0 stopped ov v → c.admT0 L b T0 ov v
  | v, .reg _ cs, h => by
      rcases h with ⟨hreg, hne, _, hcs⟩
      exact ⟨(isRegOf_props T0 stopped hSR hreg).1, hne,
        TContour.consistentList_imp_admT0List T0 stopped ov hSR v cs hcs⟩

private lemma TContour.consistentList_imp_admT0List {n L b : ℕ} (T0 : PTree n)
    (stopped : Pos n → Bool) (ov : Option (Pos n × ℝ)) (hSR : StopRootsOK L b T0 stopped) :
    ∀ (v : Pos n) (cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L))),
      TContour.consistentList L b T0 stopped ov v cs → TContour.admT0List L b T0 ov v cs
  | _, [], _ => trivial
  | v, (j, c) :: tl, ⟨hc, htl⟩ =>
      ⟨TContour.consistent_imp_admT0 T0 stopped ov hSR _ c hc,
        TContour.consistentList_imp_admT0List T0 stopped ov hSR v tl htl⟩
end

mutual
private lemma TContour.reqPass_union_reqFail_card_le {n : ℕ} (L b : ℕ) (T0 : PTree n)
    (ov : Option (Pos n × ℝ)) :
    ∀ (v : Pos n) (c : TContour ((n + 1) ^ L)),
      (c.reqPass L b T0 ov v ∪ c.reqFail L b T0 ov v).card ≤ ((n + 1) ^ L) * c.nodeCount
  | v, .reg mask cs => by
      simp only [TContour.reqPass, TContour.reqFail, TContour.nodeCount]
      set f : Fin ((n + 1) ^ L) → Pos n := fun j => v ++ ((shellEquiv n L).symm j).1
      set P : Pos n → Prop := fun u => u ∈ regRootsT0 L b T0 ∧ ov.map Prod.fst ≠ some u
      have hsub : ((mask.image f).filter P ∪ TContour.reqPassList L b T0 ov v cs) ∪
          (((univ \ mask).image f).filter P ∪ TContour.reqFailList L b T0 ov v cs) ⊆
          (univ.image f) ∪
            (TContour.reqPassList L b T0 ov v cs ∪ TContour.reqFailList L b T0 ov v cs) := by
        intro u hu
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
          true_and] at hu ⊢
        rcases hu with (⟨⟨j, _, rfl⟩, _⟩ | h1) | (⟨⟨j, _, rfl⟩, _⟩ | h2)
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr (Or.inl h1)
        · exact Or.inl ⟨j, rfl⟩
        · exact Or.inr (Or.inr h2)
      have hloc : (univ.image f).card ≤ (n + 1) ^ L := by
        calc (univ.image f).card ≤ (univ : Finset (Fin ((n + 1) ^ L))).card := Finset.card_image_le
          _ = (n + 1) ^ L := by simp
      have hih := TContour.reqPassList_union_reqFailList_card_le L b T0 ov v cs
      calc (((mask.image f).filter P ∪ TContour.reqPassList L b T0 ov v cs) ∪
            (((univ \ mask).image f).filter P ∪ TContour.reqFailList L b T0 ov v cs)).card
          ≤ ((univ.image f) ∪
              (TContour.reqPassList L b T0 ov v cs ∪ TContour.reqFailList L b T0 ov v cs)).card :=
            Finset.card_le_card hsub
        _ ≤ (univ.image f).card +
              (TContour.reqPassList L b T0 ov v cs ∪ TContour.reqFailList L b T0 ov v cs).card :=
            Finset.card_union_le _ _
        _ ≤ (n + 1) ^ L + (n + 1) ^ L * TContour.nodeCountList cs := Nat.add_le_add hloc hih
        _ = (n + 1) ^ L * (1 + TContour.nodeCountList cs) := by ring

private lemma TContour.reqPassList_union_reqFailList_card_le {n : ℕ} (L b : ℕ) (T0 : PTree n)
    (ov : Option (Pos n × ℝ)) :
    ∀ (v : Pos n) (cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L))),
      (TContour.reqPassList L b T0 ov v cs ∪ TContour.reqFailList L b T0 ov v cs).card ≤
        ((n + 1) ^ L) * TContour.nodeCountList cs
  | _, [] => by simp [TContour.reqPassList, TContour.reqFailList, TContour.nodeCountList]
  | v, (j, c) :: tl => by
      simp only [TContour.reqPassList, TContour.reqFailList, TContour.nodeCountList]
      have hsub : (c.reqPass L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∪
            TContour.reqPassList L b T0 ov v tl) ∪
          (c.reqFail L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∪
            TContour.reqFailList L b T0 ov v tl) ⊆
          (c.reqPass L b T0 ov (v ++ ((shellEquiv n L).symm j).1) ∪
            c.reqFail L b T0 ov (v ++ ((shellEquiv n L).symm j).1)) ∪
          (TContour.reqPassList L b T0 ov v tl ∪ TContour.reqFailList L b T0 ov v tl) := by
        intro u hu
        simp only [Finset.mem_union] at hu ⊢
        tauto
      have h1 := TContour.reqPass_union_reqFail_card_le L b T0 ov (v ++ ((shellEquiv n L).symm j).1) c
      have h2 := TContour.reqPassList_union_reqFailList_card_le L b T0 ov v tl
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (n + 1) ^ L * c.nodeCount + (n + 1) ^ L * TContour.nodeCountList tl :=
            Nat.add_le_add h1 h2
        _ = (n + 1) ^ L * (c.nodeCount + TContour.nodeCountList tl) := by ring
end

/-! ## Section 3: Analyticity, power-series, and `psiBlock` helpers -/

private def shellPermCLM (n L : ℕ) : (Fin ((n + 1) ^ L) → ℂ) →L[ℂ] (ShellIx n L → ℂ) :=
  ContinuousLinearMap.pi fun s => ContinuousLinearMap.proj (R := ℂ) (shellEquiv n L s)

private lemma psiBlock_diff_bound {n L : ℕ} {r M : ℝ} (hr : 0 < r)
    (hDiff : DifferentiableOn ℂ (fun x : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV x))
      (Metric.ball (neut n L) r))
    (hBd : ∀ x ∈ Metric.ball (neut n L) r,
      ‖iteratedFDeriv ℂ 0 (fun y : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV y)) x‖ ≤ M) :
    DifferentiableOn ℂ (psiBlock n L)
      (Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r) ∧
    ∀ x ∈ Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r,
      ‖psiBlock n L x‖ ≤ M := by
  have hmaps : Set.MapsTo (shellPermCLM n L)
      (Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r)
      (Metric.ball (neut n L) r) := by
    intro x hx
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx ⊢
    intro s
    exact hx (shellEquiv n L s)
  have heq : psiBlock n L = (fun y : ShellIx n L → ℂ => fullV (𝕜 := ℂ) L (extV y)) ∘
      (shellPermCLM n L) := rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rw [heq]
    exact hDiff.comp (shellPermCLM n L).differentiable.differentiableOn hmaps
  · have h0 := hBd (shellPermCLM n L x) (hmaps hx)
    rw [norm_iteratedFDeriv_zero] at h0
    exact h0

private lemma hasFPowerSeriesAt_of_diff_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt f p 0 := by
  let r : NNReal := ⟨R / 2, by positivity⟩
  have hr : (0 : NNReal) < r := by
    change (0 : ℝ) < R / 2; positivity
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R :=
    Metric.closedBall_subset_ball (by change R / 2 < R; linarith)
  exact ⟨_, ((hf.mono hsub).hasFPowerSeriesOnBall hr).hasFPowerSeriesAt⟩

private lemma taylor_coeff_eq_series {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : HasFPowerSeriesAt f p 0) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m f 0 = p m (fun _ => 1) := by
  obtain ⟨r, hr⟩ := hf
  have hfac := hr.factorial_smul 1 m
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  have hne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [nsmul_eq_mul] at hfac
  rw [← hfac, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private lemma iteratedDeriv_id_mul_zero {h : ℂ → ℂ} {m : ℕ}
    (hh : ContDiffAt ℂ (m + 1) h 0) :
    (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) (fun w => w * h w) 0 =
      ((m.factorial : ℂ)⁻¹) * iteratedDeriv m h 0 := by
  have hid : ContDiffAt ℂ (m + 1) (fun w : ℂ => w) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hh]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ↓reduceIte, mul_one,
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    field_simp
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h1
    exfalso
    exact h1 (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos m)))

private lemma iteratedDeriv_sub_const_of_pos {h : ℂ → ℂ} {m : ℕ} (hm : 1 ≤ m)
    (hh : ContDiffAt ℂ m h 0) (c : ℂ) :
    iteratedDeriv m (fun w => h w - c) 0 = iteratedDeriv m h 0 := by
  rw [iteratedDeriv_fun_sub hh contDiffAt_const, iteratedDeriv_const]
  simp [show m ≠ 0 by omega]

private lemma mvTaylor_congr_len {N : ℕ} (g : (Fin N → ℂ) → ℂ) (base : Fin N → ℂ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (v₁ : Fin m₁ → Fin N → ℂ) (v₂ : Fin m₂ → Fin N → ℂ)
    (hv : ∀ a : Fin m₁, v₁ a = v₂ (a.cast h)) :
    SCAn.MVHol.mvTaylor g base m₁ v₁ = SCAn.MVHol.mvTaylor g base m₂ v₂ := by
  subst h
  congr 1
  funext a
  exact hv a

private lemma cmm_apply_sum_single {N ℓ : ℕ}
    (F : ContinuousMultilinearMap ℂ (fun _ : Fin ℓ => Fin N → ℂ) ℂ)
    (mask : Finset (Fin N)) (c : Fin ℓ → Fin N → ℂ) :
    F (fun a => ∑ j ∈ mask, c a j • Pi.single j (1 : ℂ)) =
      ∑ J ∈ Fintype.piFinset (fun _ : Fin ℓ => mask),
        F (fun a => Pi.single (J a) (1 : ℂ)) * ∏ a : Fin ℓ, c a (J a) := by
  let g : Fin ℓ → Fin N → (Fin N → ℂ) := fun a j => c a j • Pi.single j (1 : ℂ)
  have hmap : F.toMultilinearMap (fun a => ∑ j ∈ mask, g a j) =
      ∑ J ∈ Fintype.piFinset (fun _ : Fin ℓ => mask), F.toMultilinearMap (fun a => g a (J a)) :=
    MultilinearMap.map_sum_finset F.toMultilinearMap g (fun _ => mask)
  change F.toMultilinearMap (fun a => ∑ j ∈ mask, g a j) = _
  rw [hmap]
  refine Finset.sum_congr rfl fun J _ => ?_
  change F (fun a => c a (J a) • Pi.single (J a) (1 : ℂ)) = _
  rw [F.map_smul_univ, smul_eq_mul, mul_comm]

/-! ## Section 4: Contour value norm bound and exact Taylor expansion -/

mutual
private lemma TContour.val_norm_bound {n L b : ℕ} (hn : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hDiff : DifferentiableOn ℂ (psiBlock n L)
      (Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r))
    (hBd : ∀ x ∈ Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r,
      ‖psiBlock n L x‖ ≤ M)
    (hsand : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2)
    (T0 : PTree n) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → pa = pN n ∧ L ∣ a.length) :
    ∀ (v : Pos n) (c : TContour ((n + 1) ^ L)),
      NotBelowOv ov v → c.admT0 L b T0 ov v →
      max 1 (6 / r) * ‖c.val L b T0 st ov σs v‖ ≤
        (max 1 (M + 1) * max 1 (6 / r)) ^ c.order
  | v, .reg mask [], hnb, hadm => by
      rcases hadm with ⟨hvreg, hne, _⟩
      set A := max 1 (M + 1)
      set R := max 1 (6 / r)
      have hA1 : 1 ≤ A := le_max_left _ _
      have hAM : M + 1 ≤ A := le_max_right _ _
      have hR1 : 1 ≤ R := le_max_left _ _
      have hbase := contourBaseVal_mem_ball hn hL hb hr hsand T0 st σs ov hov hvreg hnb hne mask
      have hbase_r : contourBaseVal L b T0 st ov σs v mask ∈
          Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r :=
        Metric.ball_subset_ball (by linarith) hbase
      have hpsi : ‖psiBlock n L (contourBaseVal L b T0 st ov σs v mask)‖ ≤ M := hBd _ hbase_r
      have htf01 := tf_mem01 hn (promAt T0 st) σs ov (fun a pa h => (hov a pa h).1) v
      have htf : ‖(tf (promAt T0 st) σs ov v : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htf01.1]
        exact htf01.2
      have hval : ‖(TContour.reg mask []).val L b T0 st ov σs v‖ ≤ M + 1 := by
        dsimp only [TContour.val]
        calc ‖psiBlock n L (contourBaseVal L b T0 st ov σs v mask) -
              (tf (promAt T0 st) σs ov v : ℂ)‖
            ≤ ‖psiBlock n L (contourBaseVal L b T0 st ov σs v mask)‖ +
              ‖(tf (promAt T0 st) σs ov v : ℂ)‖ := norm_sub_le _ _
          _ ≤ M + 1 := add_le_add hpsi htf
      simp only [TContour.order, TContour.orderList, add_zero, pow_one]
      calc R * ‖(TContour.reg mask []).val L b T0 st ov σs v‖
          ≤ R * (M + 1) := mul_le_mul_of_nonneg_left hval (by linarith)
        _ ≤ R * A := mul_le_mul_of_nonneg_left hAM (by linarith)
        _ = A * R := mul_comm _ _
  | v, .reg mask (hd :: tl), hnb, hadm => by
      rcases hadm with ⟨hvreg, hne, hadm_cs⟩
      set cs := hd :: tl
      set A := max 1 (M + 1)
      set R := max 1 (6 / r)
      have hA1 : 1 ≤ A := le_max_left _ _
      have hAM : M ≤ A := le_trans (by linarith) (le_max_right 1 (M + 1))
      have hR1 : 1 ≤ R := le_max_left _ _
      have hR6 : 6 / r ≤ R := le_max_right _ _
      set base := contourBaseVal L b T0 st ov σs v mask
      have hbase := contourBaseVal_mem_ball hn hL hb hr hsand T0 st σs ov hov hvreg hnb hne mask
      have hsub_ball : Metric.ball base (r / 2) ⊆
          Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r := by
        intro z hz
        rw [Metric.mem_ball] at hz hbase ⊢
        have := dist_triangle z base (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ))
        linarith
      have htay := (SCAn.MVHol.mvhol_taylor (by positivity : 0 < r / 2)
        (hDiff.mono hsub_ball) (fun z hz => hBd z (hsub_ball hz))).1 cs.length
      have h3div : 3 / (r / 2) = 6 / r := by field_simp; ring
      rw [h3div] at htay
      have hop : ‖SCAn.MVHol.mvTaylor (psiBlock n L) base cs.length
          (fun a => Pi.single (cs.get a).1 (1 : ℂ))‖ ≤ A * R ^ cs.length := by
        have h1 := (SCAn.MVHol.mvTaylor (psiBlock n L) base cs.length).le_opNorm
          (fun a => Pi.single (cs.get a).1 (1 : ℂ))
        have hprod1 : ∏ a : Fin cs.length, ‖(Pi.single (cs.get a).1 (1 : ℂ) : Fin ((n + 1) ^ L) → ℂ)‖ = 1 := by
          refine Finset.prod_eq_one fun a _ => ?_
          rw [Pi.norm_single, norm_one]
        rw [hprod1, mul_one] at h1
        calc _ ≤ M * (6 / r) ^ cs.length := le_trans h1 htay
          _ ≤ A * R ^ cs.length :=
            mul_le_mul hAM (pow_le_pow_left₀ (by positivity) hR6 _) (by positivity) (by linarith)
      have hih := TContour.valList_norm_bound hn hL hb hr hM hDiff hBd hsand T0 st σs ov hov
        v hvreg hnb hne cs hadm_cs
      have hval_eq : (TContour.reg mask cs).val L b T0 st ov σs v =
          SCAn.MVHol.mvTaylor (psiBlock n L) base cs.length
            (fun a => Pi.single (cs.get a).1 (1 : ℂ)) *
          TContour.valList L b T0 st ov σs v cs := rfl
      rw [hval_eq, norm_mul]
      simp only [TContour.order]
      calc R * (‖SCAn.MVHol.mvTaylor (psiBlock n L) base cs.length
              (fun a => Pi.single (cs.get a).1 (1 : ℂ))‖ *
            ‖TContour.valList L b T0 st ov σs v cs‖)
          ≤ R * ((A * R ^ cs.length) * ‖TContour.valList L b T0 st ov σs v cs‖) := by
            gcongr
        _ = (A * R) * (R ^ cs.length * ‖TContour.valList L b T0 st ov σs v cs‖) := by ring
        _ ≤ (A * R) * (A * R) ^ TContour.orderList cs :=
            mul_le_mul_of_nonneg_left hih (by positivity)
        _ = (A * R) ^ (1 + TContour.orderList cs) := by rw [pow_add, pow_one]

private lemma TContour.valList_norm_bound {n L b : ℕ} (hn : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hDiff : DifferentiableOn ℂ (psiBlock n L)
      (Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r))
    (hBd : ∀ x ∈ Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r,
      ‖psiBlock n L x‖ ≤ M)
    (hsand : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2)
    (T0 : PTree n) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : ∀ a pa, ov = some (a, pa) → pa = pN n ∧ L ∣ a.length) :
    ∀ (v : Pos n), v ∈ regRootsT0 L b T0 → NotBelowOv ov v → ov.map Prod.fst ≠ some v →
      ∀ (cs : List (Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L))),
        TContour.admT0List L b T0 ov v cs →
        (max 1 (6 / r)) ^ cs.length * ‖TContour.valList L b T0 st ov σs v cs‖ ≤
          (max 1 (M + 1) * max 1 (6 / r)) ^ TContour.orderList cs
  | _, _, _, _, [], _ => by
      simp [TContour.valList, TContour.orderList]
  | v, hvreg, hnb, hne, (j, c) :: tl, ⟨hc, htl⟩ => by
      set A := max 1 (M + 1)
      set R := max 1 (6 / r)
      have hnb_u : NotBelowOv ov (v ++ ((shellEquiv n L).symm j).1) :=
        notBelowOv_shell hL T0 ov (fun a pa h => (hov a pa h).2) hvreg hnb hne
          ((shellEquiv n L).symm j).2
      have h1 := TContour.val_norm_bound hn hL hb hr hM hDiff hBd hsand T0 st σs ov hov
        (v ++ ((shellEquiv n L).symm j).1) c hnb_u hc
      have h2 := TContour.valList_norm_bound hn hL hb hr hM hDiff hBd hsand T0 st σs ov hov
        v hvreg hnb hne tl htl
      simp only [List.length_cons, TContour.valList, TContour.orderList, norm_mul, pow_succ',
        pow_add]
      calc R * R ^ tl.length * (‖c.val L b T0 st ov σs (v ++ ((shellEquiv n L).symm j).1)‖ *
              ‖TContour.valList L b T0 st ov σs v tl‖)
          = (R * ‖c.val L b T0 st ov σs (v ++ ((shellEquiv n L).symm j).1)‖) *
              (R ^ tl.length * ‖TContour.valList L b T0 st ov σs v tl‖) := by ring
        _ ≤ (A * R) ^ c.order * (A * R) ^ TContour.orderList tl :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
end

open Classical in
private lemma s4_taylor_coeff_eq {n L b : ℕ} (hn : 2 ≤ n + 1) (hL : 1 ≤ L) (hb : 2 ≤ b)
    {r M τ : ℝ} (hr : 0 < r) (hτ : 0 < τ)
    (hDiffPsi : DifferentiableOn ℂ (psiBlock n L)
      (Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r))
    (hBdPsi : ∀ x ∈ Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r,
      ‖psiBlock n L x‖ ≤ M)
    (hsand : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r / 2)
    (T0 : PTree n) (stopped st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hSR : StopRootsOK L b T0 stopped)
    (hov : ∀ a pa, ov = some (a, pa) → pa = pN n ∧ L ∣ a.length)
    (hDiffZ4 : ∀ v : Pos n, NotBelowOv ov v →
      DifferentiableOn ℂ (fun w => z4f L b T0 stopped st ov σs w v) (Metric.ball 0 (1 + τ)))
    (Ifn : ℕ → Finset (TContour ((n + 1) ^ L)))
    (hImem : ∀ k, 1 ≤ k → ∀ c, c ∈ Ifn k ↔ c.wellFormed ∧ c.order = k) :
    ∀ k : ℕ, 1 ≤ k → ∀ v : Pos n, NotBelowOv ov v →
      ((k.factorial : ℂ)⁻¹) *
        iteratedDeriv k (fun w => z4f L b T0 stopped st ov σs w v -
          (tf (promAt T0 st) σs ov v : ℂ)) 0 =
      ∑ c ∈ (Ifn k).filter (fun c => c.admT0 L b T0 ov v),
        if c.consistent L b T0 stopped ov v then c.val L b T0 st ov σs v else 0 := by
  classical
  have hreg_sub : ∀ p, isRegOf L b T0 stopped p = true → p ∈ regRootsT0 L b T0 :=
    fun p hp => (isRegOf_props T0 stopped hSR hp).1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk v hnb
    -- Handle non-regular / overridden `v`
    by_cases hact : isRegOf L b T0 stopped v = true ∧ ov.map Prod.fst ≠ some v
    · rcases hact with ⟨hvreg, hne⟩
      have hvreg0 : v ∈ regRootsT0 L b T0 := hreg_sub v hvreg
      set mask := actualMask L b T0 stopped ov v
      set base := contourBaseVal L b T0 st ov σs v mask
      set f0v : ℂ := (tf (promAt T0 st) σs ov v : ℂ)
      set X : ℂ → (Fin ((n + 1) ^ L) → ℂ) :=
        fun w j => z4f L b T0 stopped st ov σs w (v ++ ((shellEquiv n L).symm j).1)
      have hnb_j : ∀ j : Fin ((n + 1) ^ L), NotBelowOv ov (v ++ ((shellEquiv n L).symm j).1) :=
        fun j => notBelowOv_shell hL T0 ov (fun a pa h => (hov a pa h).2) hvreg0 hnb hne
          ((shellEquiv n L).symm j).2
      obtain ⟨hX0_pt, hX_const⟩ :=
        z4f_shell_eq_contourBaseVal hL hb T0 stopped st σs ov hSR
          (fun a pa h => (hov a pa h).2) hvreg hnb hne
      have hX0 : X 0 = base := funext hX0_pt
      -- Power series for each coordinate of `X` at `0`, combined via `HasFPowerSeriesAt.pi`
      have hser_j : ∀ j : Fin ((n + 1) ^ L),
          ∃ pj : FormalMultilinearSeries ℂ ℂ ℂ, HasFPowerSeriesAt (fun w => X w j) pj 0 :=
        fun j => hasFPowerSeriesAt_of_diff_ball (by linarith : 0 < 1 + τ)
          (hDiffZ4 _ (hnb_j j))
      choose pX hpX using hser_j
      have hXser : HasFPowerSeriesAt X (FormalMultilinearSeries.pi pX) 0 :=
        HasFPowerSeriesAt.pi hpX
      -- Power series for `psiBlock n L` at `base = X 0`
      have hbase_mem := contourBaseVal_mem_ball hn hL hb hr hsand T0 st σs ov hov hvreg0 hnb hne mask
      have hsub_ball : Metric.ball base (r / 2) ⊆
          Metric.ball (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ)) r := by
        intro z hz
        rw [Metric.mem_ball] at hz hbase_mem ⊢
        have := dist_triangle z base (fun _ : Fin ((n + 1) ^ L) => ((pN n : ℝ) : ℂ))
        linarith
      have hPsiSer : HasFPowerSeriesAt (psiBlock n L) (SCAn.MVHol.mvTaylor (psiBlock n L) base) (X 0) := by
        rw [hX0]
        exact (SCAn.MVHol.mvhol_hasFPowerSeriesOnBall (by positivity : 0 < r / 2)
          (hDiffPsi.mono hsub_ball) (fun z hz => hBdPsi z (hsub_ball hz))).hasFPowerSeriesAt
      have hCompSer : HasFPowerSeriesAt (psiBlock n L ∘ X)
          ((SCAn.MVHol.mvTaylor (psiBlock n L) base).comp (FormalMultilinearSeries.pi pX)) 0 :=
        hPsiSer.comp hXser
      have hCompCD : ContDiffAt ℂ ⊤ (psiBlock n L ∘ X) 0 := hCompSer.analyticAt.contDiffAt
      -- Rewrite LHS as `w * (psiBlock (X w) - f0v)`
      have hfun_eq : (fun w => z4f L b T0 stopped st ov σs w v - f0v) =
          (fun w => w * (psiBlock n L (X w) - f0v)) := by
        funext w
        rw [z4f_reg_eq_psiBlock hL T0 stopped st ov σs w hreg_sub v hvreg hne]
        ring
      rw [hfun_eq]
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hsubCD : ContDiffAt ℂ (m + 1) (fun w => psiBlock n L (X w) - f0v) 0 :=
        (hCompCD.of_le le_top).sub contDiffAt_const
      rw [iteratedDeriv_id_mul_zero hsubCD]
      -- Simplify RHS filter: `consistent` implies `admT0` and forces root mask = `mask`
      have hrhs_filt :
          ∑ c ∈ (Ifn (m + 1)).filter (fun c => c.admT0 L b T0 ov v),
            (if c.consistent L b T0 stopped ov v then c.val L b T0 st ov σs v else 0) =
          ∑ c ∈ (Ifn (m + 1)).filter (fun c => match c with | .reg m' _ => m' = mask),
            if c.consistent L b T0 stopped ov v then c.val L b T0 st ov σs v else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext c
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hcI, _⟩, hcon⟩
          refine ⟨⟨hcI, ?_⟩, hcon⟩
          cases c with
          | reg m' cs =>
              ext j
              have hj := hcon.2.2.1 j
              dsimp only at hj
              rw [hj, mem_actualMask]
        · rintro ⟨⟨hcI, _⟩, hcon⟩
          exact ⟨⟨hcI, TContour.consistent_imp_admT0 T0 stopped ov hSR v c hcon⟩, hcon⟩
      rw [hrhs_filt]
      cases m with
      | zero =>
          -- Case `k = 1`: single contour `.reg mask []`
          simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hX0]
          set c0 : TContour ((n + 1) ^ L) := TContour.reg mask []
          have hc0_mem : c0 ∈ (Ifn 1).filter (fun c => match c with | .reg m' _ => m' = mask) := by
            rw [Finset.mem_filter]
            exact ⟨(hImem 1 le_rfl c0).mpr ⟨trivial, rfl⟩, rfl⟩
          have hc0_con : c0.consistent L b T0 stopped ov v :=
            ⟨hvreg, hne, fun j => mem_actualMask T0 stopped ov v j, trivial⟩
          rw [Finset.sum_eq_single c0]
          · rw [if_pos hc0_con]; rfl
          · intro c hc hne_c
            exfalso
            rw [Finset.mem_filter] at hc
            cases c with
            | reg m' cs =>
                dsimp only at hc
                rcases hc with ⟨hcI, rfl⟩
                have hord : (TContour.reg mask cs).order = 1 := ((hImem 1 le_rfl _).mp hcI).2
                simp only [TContour.order] at hord
                have hcs0 : cs = [] := (TContour.orderList_eq_zero_iff cs).mp (by omega)
                subst hcs0
                exact hne_c rfl
          · intro hnot; exact absurd hc0_mem hnot
      | succ m' =>
          -- Case `k = m' + 2` (`m = m' + 1 ≥ 1`)
          set m := m' + 1
          have hm_pos : 1 ≤ m := Nat.succ_pos m'
          have hCompCD_m : ContDiffAt ℂ m (fun w => psiBlock n L (X w)) 0 := hCompCD.of_le le_top
          rw [iteratedDeriv_sub_const_of_pos hm_pos hCompCD_m f0v]
          change ((m.factorial : ℂ)⁻¹) * iteratedDeriv m (psiBlock n L ∘ X) 0 = _
          rw [taylor_coeff_eq_series hCompSer m]
          -- Express `(FormalMultilinearSeries.pi pX) r (fun _ => 1)` for `1 ≤ r`
          have hpX_pos : ∀ r : ℕ, 1 ≤ r →
              (FormalMultilinearSeries.pi pX) r (fun _ => 1) =
                ∑ j ∈ mask,
                  (((r.factorial : ℂ)⁻¹) *
                    iteratedDeriv r (fun w => z4f L b T0 stopped st ov σs w
                      (v ++ ((shellEquiv n L).symm j).1) -
                      (tf (promAt T0 st) σs ov (v ++ ((shellEquiv n L).symm j).1) : ℂ)) 0) •
                  Pi.single j (1 : ℂ) := by
            intro r hr1
            funext i
            simp only [FormalMultilinearSeries.pi, ContinuousMultilinearMap.pi_apply,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq]
            rw [← taylor_coeff_eq_series (hpX i) r]
            by_cases hi : i ∈ mask
            · rw [if_pos hi]
              have hCD_i : ContDiffAt ℂ r (fun w => X w i) 0 :=
                (hpX i).analyticAt.contDiffAt.of_le le_top
              rw [iteratedDeriv_sub_const_of_pos hr1 hCD_i]
            · rw [if_neg hi]
              have hconst : (fun w => X w i) = fun _ => contourBaseVal L b T0 st ov σs v mask i :=
                funext (hX_const i hi)
              rw [hconst, iteratedDeriv_const, if_neg (by omega), mul_zero]
          -- Expand `((mvTaylor ...).comp (pi pX)) m (fun _ => 1)`
          simp only [FormalMultilinearSeries.comp, _root_.sum_apply,
            FormalMultilinearSeries.compAlongComposition_apply]
          have hcomp_term : ∀ comp : Composition m,
              SCAn.MVHol.mvTaylor (psiBlock n L) base comp.length
                ((FormalMultilinearSeries.pi pX).applyComposition comp (fun _ => 1)) =
              ∑ J ∈ Fintype.piFinset (fun _ : Fin comp.length => mask),
                ∑ C ∈ Fintype.piFinset (fun a : Fin comp.length => Ifn (comp.blocksFun a)),
                  if ∀ a : Fin comp.length,
                      (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1) then
                    SCAn.MVHol.mvTaylor (psiBlock n L) base comp.length
                      (fun a => Pi.single (J a) (1 : ℂ)) *
                    ∏ a : Fin comp.length,
                      (C a).val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (J a)).1)
                  else 0 := by
            intro comp
            have happ : (FormalMultilinearSeries.pi pX).applyComposition comp (fun _ => 1) =
                fun a => ∑ j ∈ mask,
                  (((comp.blocksFun a).factorial : ℂ)⁻¹ *
                    iteratedDeriv (comp.blocksFun a) (fun w => z4f L b T0 stopped st ov σs w
                      (v ++ ((shellEquiv n L).symm j).1) -
                      (tf (promAt T0 st) σs ov (v ++ ((shellEquiv n L).symm j).1) : ℂ)) 0) •
                  Pi.single j (1 : ℂ) := by
              funext a
              exact hpX_pos (comp.blocksFun a) (comp.one_le_blocksFun a)
            rw [happ, cmm_apply_sum_single]
            refine Finset.sum_congr rfl fun J hJ => ?_
            have hprod_ih :
                ∏ a : Fin comp.length,
                  (((comp.blocksFun a).factorial : ℂ)⁻¹ *
                    iteratedDeriv (comp.blocksFun a) (fun w => z4f L b T0 stopped st ov σs w
                      (v ++ ((shellEquiv n L).symm (J a)).1) -
                      (tf (promAt T0 st) σs ov (v ++ ((shellEquiv n L).symm (J a)).1) : ℂ)) 0) =
                ∑ C ∈ Fintype.piFinset (fun a : Fin comp.length => Ifn (comp.blocksFun a)),
                  if ∀ a : Fin comp.length,
                      (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1) then
                    ∏ a : Fin comp.length,
                      (C a).val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (J a)).1)
                  else 0 := by
              have hfac : ∀ a : Fin comp.length,
                  (((comp.blocksFun a).factorial : ℂ)⁻¹ *
                    iteratedDeriv (comp.blocksFun a) (fun w => z4f L b T0 stopped st ov σs w
                      (v ++ ((shellEquiv n L).symm (J a)).1) -
                      (tf (promAt T0 st) σs ov (v ++ ((shellEquiv n L).symm (J a)).1) : ℂ)) 0) =
                  ∑ c ∈ Ifn (comp.blocksFun a),
                    if c.consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1) then
                      c.val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (J a)).1)
                    else 0 := by
                intro a
                have hlt : comp.blocksFun a < m + 1 := Nat.lt_succ_of_le (comp.blocksFun_le a)
                rw [ih (comp.blocksFun a) hlt (comp.one_le_blocksFun a) _ (hnb_j (J a))]
                rw [← Finset.sum_filter, ← Finset.sum_filter]
                refine Finset.sum_congr ?_ (fun _ _ => rfl)
                ext c
                simp only [Finset.mem_filter]
                exact ⟨fun ⟨⟨hcI, _⟩, hcon⟩ => ⟨hcI, hcon⟩,
                  fun ⟨hcI, hcon⟩ =>
                    ⟨⟨hcI, TContour.consistent_imp_admT0 T0 stopped ov hSR _ c hcon⟩, hcon⟩⟩
              simp_rw [hfac]
              rw [Finset.prod_univ_sum]
              refine Finset.sum_congr rfl fun C _ => ?_
              by_cases hall : ∀ a : Fin comp.length,
                  (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1)
              · rw [if_pos hall]
                exact Finset.prod_congr rfl fun a _ => if_pos (hall a)
              · rw [if_neg hall]
                push Not at hall
                obtain ⟨a0, ha0⟩ := hall
                exact Finset.prod_eq_zero (Finset.mem_univ a0) (if_neg ha0)
            rw [hprod_ih, Finset.mul_sum]
            refine Finset.sum_congr rfl fun C _ => ?_
            split_ifs <;> simp
          simp_rw [hcomp_term]
          -- Collapse the nested sum into a single sigma Finset and biject with the RHS
          let S_lhs : Finset (Σ comp : Composition m,
              (Fin comp.length → Fin ((n + 1) ^ L)) ×
              (Fin comp.length → TContour ((n + 1) ^ L))) :=
            (Finset.univ : Finset (Composition m)).sigma fun comp =>
              (Fintype.piFinset (fun _ : Fin comp.length => mask)) ×ˢ
                (Fintype.piFinset (fun a : Fin comp.length => Ifn (comp.blocksFun a)))
          have hlhs_sigma :
              (∑ comp : Composition m,
                ∑ J ∈ Fintype.piFinset (fun _ : Fin comp.length => mask),
                  ∑ C ∈ Fintype.piFinset (fun a : Fin comp.length => Ifn (comp.blocksFun a)),
                    if ∀ a : Fin comp.length,
                        (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1) then
                      SCAn.MVHol.mvTaylor (psiBlock n L) base comp.length
                        (fun a => Pi.single (J a) (1 : ℂ)) *
                      ∏ a : Fin comp.length,
                        (C a).val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (J a)).1)
                    else 0) =
              ∑ x ∈ S_lhs,
                if ∀ a : Fin x.1.length,
                    (x.2.2 a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (x.2.1 a)).1) then
                  SCAn.MVHol.mvTaylor (psiBlock n L) base x.1.length
                    (fun a => Pi.single (x.2.1 a) (1 : ℂ)) *
                  ∏ a : Fin x.1.length,
                    (x.2.2 a).val L b T0 st ov σs (v ++ ((shellEquiv n L).symm (x.2.1 a)).1)
                else 0 := by
            simp only [S_lhs, Finset.sum_sigma, Finset.sum_product]
          rw [hlhs_sigma]
          refine Finset.sum_bij
            (fun x _ => TContour.reg mask (List.ofFn fun a : Fin x.1.length => (x.2.1 a, x.2.2 a)))
            ?_ ?_ ?_ ?_
          · -- Maps into RHS filter
            intro x hx
            rcases x with ⟨comp, J, C⟩
            simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
              Fintype.mem_piFinset] at hx
            rcases hx with ⟨hJ, hC⟩
            set cs := List.ofFn fun a : Fin comp.length => (J a, C a)
            rw [Finset.mem_filter]
            refine ⟨(hImem (m + 1) (by omega) _).mpr ⟨?_, ?_⟩, rfl⟩
            · dsimp only [TContour.wellFormed]
              rw [TContour.wellFormedList_iff_get]
              intro a
              have hget : cs.get a = (J (a.cast (List.length_ofFn)), C (a.cast (List.length_ofFn))) := by
                simp [cs]; exact ⟨rfl, rfl⟩
              rw [hget]
              exact ⟨hJ _, ((hImem _ (comp.one_le_blocksFun _) _).mp (hC _)).1⟩
            · simp only [TContour.order, TContour.orderList_eq_sum_map]
              have hmap : cs.map (fun p => p.2.order) = comp.blocks := by
                have : cs.map (fun p => p.2.order) = List.ofFn comp.blocksFun := by
                  simp only [cs, List.map_ofFn]
                  congr 1
                  funext a
                  exact ((hImem _ (comp.one_le_blocksFun a) _).mp (hC a)).2
                rw [this, comp.ofFn_blocksFun]
              rw [hmap, comp.blocks_sum, add_comm]
          · -- Injective
            intro x₁ hx₁ x₂ hx₂ hEq
            rcases x₁ with ⟨comp₁, J₁, C₁⟩
            rcases x₂ with ⟨comp₂, J₂, C₂⟩
            simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
              Fintype.mem_piFinset] at hx₁ hx₂
            simp only [TContour.reg.injEq, true_and] at hEq
            have hcomp : comp₁ = comp₂ := by
              ext1
              have h1 := congrArg (List.map fun p : Fin ((n + 1) ^ L) × TContour ((n + 1) ^ L) => p.2.order) hEq
              have hm1 : (List.ofFn fun a : Fin comp₁.length => (J₁ a, C₁ a)).map (fun p => p.2.order) =
                  comp₁.blocks := by
                simp only [List.map_ofFn, Function.comp_def]
                have : (fun a : Fin comp₁.length => (C₁ a).order) = comp₁.blocksFun :=
                  funext fun a => ((hImem _ (comp₁.one_le_blocksFun a) _).mp (hx₁.2 a)).2
                rw [this, comp₁.ofFn_blocksFun]
              have hm2 : (List.ofFn fun a : Fin comp₂.length => (J₂ a, C₂ a)).map (fun p => p.2.order) =
                  comp₂.blocks := by
                simp only [List.map_ofFn, Function.comp_def]
                have : (fun a : Fin comp₂.length => (C₂ a).order) = comp₂.blocksFun :=
                  funext fun a => ((hImem _ (comp₂.one_le_blocksFun a) _).mp (hx₂.2 a)).2
                rw [this, comp₂.ofFn_blocksFun]
              rw [hm1, hm2] at h1
              exact h1
            subst hcomp
            have hfun := List.ofFn_injective hEq
            have hJ : J₁ = J₂ := funext fun a => congrArg Prod.fst (congrFun hfun a)
            have hC : C₁ = C₂ := funext fun a => congrArg Prod.snd (congrFun hfun a)
            subst hJ; subst hC; rfl
          · -- Surjective
            intro c hc
            rw [Finset.mem_filter] at hc
            cases c with
            | reg m' cs =>
                dsimp only at hc
                rcases hc with ⟨hcI, rfl⟩
                obtain ⟨hwf, hord⟩ := (hImem (m + 1) (by omega) _).mp hcI
                have hord_cs : TContour.orderList cs = m := by
                  simp only [TContour.order] at hord; omega
                let comp : Composition m :=
                  { blocks := cs.map (fun p => p.2.order)
                    blocks_pos := by
                      intro i hi
                      rw [List.mem_map] at hi
                      rcases hi with ⟨p, _, rfl⟩
                      exact TContour.order_pos p.2
                    blocks_sum := by
                      rw [← TContour.orderList_eq_sum_map, hord_cs] }
                have hlen_eq : comp.length = cs.length := List.length_map _
                let J : Fin comp.length → Fin ((n + 1) ^ L) :=
                  fun a => (cs.get (a.cast hlen_eq)).1
                let C : Fin comp.length → TContour ((n + 1) ^ L) :=
                  fun a => (cs.get (a.cast hlen_eq)).2
                have hwf_get := (TContour.wellFormedList_iff_get mask cs).mp hwf
                refine ⟨⟨comp, J, C⟩, ?_, ?_⟩
                · simp only [S_lhs, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
                    Fintype.mem_piFinset]
                  refine ⟨fun a => (hwf_get (a.cast hlen_eq)).1, fun a => ?_⟩
                  rw [hImem _ (comp.one_le_blocksFun a)]
                  refine ⟨(hwf_get (a.cast hlen_eq)).2, ?_⟩
                  simp [comp, Composition.blocksFun, C]
                · congr 1
                  refine List.ext_get (by simp [hlen_eq]) (fun i h1 h2 => ?_)
                  simp [J, C]
          · -- Summands equal
            intro x _
            rcases x with ⟨comp, J, C⟩
            set cs := List.ofFn fun a : Fin comp.length => (J a, C a)
            have hlen : cs.length = comp.length := List.length_ofFn
            have hne_cs : cs ≠ [] := by
              intro hnil
              have h0 : comp.length = 0 := by rw [← hlen, hnil]; rfl
              have hpos := comp.length_pos_of_pos hm_pos
              omega
            have hcon_iff :
                (TContour.reg mask cs).consistent L b T0 stopped ov v ↔
                  ∀ a : Fin comp.length,
                    (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1) := by
              simp only [TContour.consistent, TContour.consistentList_iff_get]
              constructor
              · rintro ⟨_, _, _, hcs⟩ a
                have h1 := hcs (a.cast hlen.symm)
                simpa [cs] using h1
              · intro h
                refine ⟨hvreg, hne, fun j => mem_actualMask T0 stopped ov v j, fun a => ?_⟩
                simpa [cs] using h ⟨a.1, hlen ▸ a.2⟩
            by_cases hall : ∀ a : Fin comp.length,
                (C a).consistent L b T0 stopped ov (v ++ ((shellEquiv n L).symm (J a)).1)
            · rw [if_pos hall, if_pos (hcon_iff.mpr hall)]
              rw [TContour.val_of_ne_nil T0 st ov σs v mask cs hne_cs,
                TContour.valList_eq_prod_get]
              congr 1
              · exact mvTaylor_congr_len (psiBlock n L) base hlen.symm _ _ (fun a => by simp [cs])
              · refine Finset.prod_bij (fun a _ => a.cast hlen.symm)
                  (fun _ _ => Finset.mem_univ _)
                  (fun a₁ _ a₂ _ h => by simpa [Fin.ext_iff] using h)
                  (fun b _ => ⟨b.cast hlen, Finset.mem_univ _, by ext; simp⟩)
                  (fun a _ => by simp [cs])
            · rw [if_neg hall, if_neg (fun hc => hall (hcon_iff.mp hc))]
    · -- Non-regular or overridden `v`: both sides are `0`
      obtain ⟨c_const, hconst⟩ := z4f_const_of_not_reg T0 stopped st ov σs v hact
      have hfun : (fun w => z4f L b T0 stopped st ov σs w v - (tf (promAt T0 st) σs ov v : ℂ)) =
          fun _ => c_const - (tf (promAt T0 st) σs ov v : ℂ) := funext fun w => by rw [hconst w]
      rw [hfun, iteratedDeriv_const, if_neg (by omega), mul_zero]
      symm
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [if_neg]
      intro hcon
      cases c with
      | reg _ _ => exact hact ⟨hcon.1, hcon.2.1⟩

/-! ## Section 5: Main theorem `s4_contour_expand_proof` -/

/-- Proof of node `s4_contour_expand` (`proof/shortening.md:134–138`). -/
theorem s4_contour_expand_proof (n : ℕ) :
    Z5DiskStmt n → S4ContourCountStmt → S4TaylorStmt n := by
  classical
  intro hZ5 hCount hn hK1 hK1r hP lam σ hσ hσ1 hσlam hlam1
  obtain ⟨L₀_z5, hL₀_z5, hZ5L⟩ := hZ5 hn hK1 hK1r hP lam σ hσ hσ1 hσlam hlam1
  obtain ⟨L₀_k1, hL₀_k1, hK1L⟩ := hK1 0 zero_lt_one
  refine ⟨max L₀_z5 L₀_k1, le_trans hL₀_z5 (le_max_left _ _), fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_trans hL₀_z5 (le_max_left _ _)) hL
  obtain ⟨_r_z5, _, b₀_z5, hb₀_z5, hZ5b⟩ := hZ5L L (le_trans (le_max_left _ _) hL)
  obtain ⟨r_k1, M, hr_k1, hM, _, _, ⟨hDiffFull, hBdFull⟩, b₀_k1, _, hsand_k1⟩ :=
    hK1L L (le_trans (le_max_right _ _) hL)
  obtain ⟨hDiffPsi, hBdPsi⟩ := psiBlock_diff_bound hr_k1 hDiffFull (fun x hx => hBdFull 0 (by omega) x hx)
  refine ⟨max b₀_z5 b₀_k1, le_trans hb₀_z5 (le_max_left _ _), fun b hb => ?_⟩
  have hb2 : 2 ≤ b := le_trans (le_trans hb₀_z5 (le_max_left _ _)) hb
  have hsand : ∀ y ∈ SCAng.sandI (n + 1) b, ‖((y : ℝ) : ℂ) - ((pN n : ℝ) : ℂ)‖ < r_k1 / 2 :=
    hsand_k1 b (le_trans (le_max_right _ _) hb)
  obtain ⟨τ, hτ, hZ5_all⟩ := hZ5b b (le_trans (le_max_left _ _) hb)
  set N := (n + 1) ^ L
  have hN1 : 1 ≤ N := Nat.one_le_pow L (n + 1) (by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  set A := max 1 (M + 1)
  set R := max 1 (6 / r_k1)
  have hA1 : 1 ≤ A := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_left _ _
  set C : ℝ := 4 * (2 : ℝ) ^ N * (N : ℝ) * A * R
  have h4N : (1 : ℝ) ≤ 4 * (2 : ℝ) ^ N * (N : ℝ) := by
    have h2N : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    nlinarith
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hAR : (1 : ℝ) ≤ A * R := one_le_mul_of_one_le_of_one_le hA1 hR1
    nlinarith
  -- Choose canonical family `Ifn k` from `hCount` for all `k ≥ 1`
  let Ifn : ℕ → Finset (TContour N) := fun k =>
    if hk : 1 ≤ k then (hCount N k hN1 hk).choose else ∅
  have hImem : ∀ k, 1 ≤ k → ∀ c, c ∈ Ifn k ↔ c.wellFormed ∧ c.order = k := by
    intro k hk
    simp only [Ifn, hk, ↓reduceDIte]
    exact (hCount N k hN1 hk).choose_spec.1
  have hIcnt : ∀ k, 1 ≤ k → ∀ c ∈ Ifn k, c.nodeCount = k ∧ c.testCount = N * k := by
    intro k hk
    simp only [Ifn, hk, ↓reduceDIte]
    exact (hCount N k hN1 hk).choose_spec.2.1
  have hIcard : ∀ k, 1 ≤ k → ((Ifn k).card : ℝ) ≤ (4 * (2 : ℝ) ^ N * (N : ℝ)) ^ k := by
    intro k hk
    simp only [Ifn, hk, ↓reduceDIte]
    exact (hCount N k hN1 hk).choose_spec.2.2
  have hCexp : ∀ k : ℕ, C ^ k ≤ Real.exp (C * (k : ℝ)) := by
    intro k
    have h1 : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
    calc C ^ k ≤ (Real.exp C) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp ((k : ℝ) * C) := (Real.exp_natCast_mul k C).symm
      _ = Real.exp (C * (k : ℝ)) := by ring_nf
  refine ⟨C, hC1, fun k hk => ?_⟩
  refine ⟨Ifn k, hImem k hk, hIcnt k hk, ?_, ?_⟩
  · -- Cardinality bound `(Ifn k).card ≤ exp (C * k)`
    have hleC : 4 * (2 : ℝ) ^ N * (N : ℝ) ≤ C := by
      dsimp [C]
      have hAR : (1 : ℝ) ≤ A * R := one_le_mul_of_one_le_of_one_le hA1 hR1
      nlinarith
    exact le_trans (hIcard k hk) (le_trans (pow_le_pow_left₀ (by positivity) hleC k) (hCexp k))
  · intro T0 hbal Ostar mult isWit θ hθ hmult
    dsimp only
    set W := z1W (n + 1) (Blast L b) lam T0 Ostar mult isWit
    set stopped := stoppedFn L b T0 W θ
    intro st σs ov hov v hnb
    have hSR : StopRootsOK L b T0 stopped := stopRootsOK_stoppedFn T0 W θ
    have hov_props : ∀ a pa, ov = some (a, pa) → pa = pN n ∧ L ∣ a.length := by
      intro a pa h
      obtain ⟨hpa, m, _, hlen, _⟩ := hov a pa h
      exact ⟨hpa, ⟨m, by rw [hlen, mul_comm]⟩⟩
    have hDiffZ4 : ∀ u : Pos n, NotBelowOv ov u →
        DifferentiableOn ℂ (fun w => z4f L b T0 stopped st ov σs w u) (Metric.ball 0 (1 + τ)) :=
      (hZ5_all T0 hbal Ostar mult isWit θ hθ hmult st σs ov hov).1
    refine ⟨?_, ?_, ?_⟩
    · -- Test count bound `(reqPass ∪ reqFail).card ≤ N * k`
      intro c hc
      have hnc : c.nodeCount = k := (hIcnt k hk c hc).1
      rw [← hnc]
      exact TContour.reqPass_union_reqFail_card_le L b T0 ov v c
    · -- Exact Taylor coefficient contour expansion
      exact s4_taylor_coeff_eq hn hL1 hb2 hr_k1 hτ hDiffPsi hBdPsi hsand T0 stopped st σs ov
        hSR hov_props hDiffZ4 Ifn hImem k hk v hnb
    · -- Total absolute weight bound `≤ exp (C * k)`
      have hterm : ∀ c ∈ (Ifn k).filter (fun c => c.admT0 L b T0 ov v),
          ‖c.val L b T0 st ov σs v‖ ≤ (A * R) ^ k := by
        intro c hc
        rw [Finset.mem_filter] at hc
        have hord : c.order = k := ((hImem k hk c).mp hc.1).2
        have hbd := TContour.val_norm_bound hn hL1 hb2 hr_k1 hM hDiffPsi hBdPsi hsand
          T0 st σs ov hov_props v c hnb hc.2
        rw [hord] at hbd
        calc ‖c.val L b T0 st ov σs v‖
            ≤ R * ‖c.val L b T0 st ov σs v‖ := le_mul_of_one_le_left (norm_nonneg _) hR1
          _ ≤ (A * R) ^ k := hbd
      calc ∑ c ∈ (Ifn k).filter (fun c => c.admT0 L b T0 ov v), ‖c.val L b T0 st ov σs v‖
          ≤ ∑ _c ∈ (Ifn k).filter (fun c => c.admT0 L b T0 ov v), (A * R) ^ k :=
            Finset.sum_le_sum hterm
        _ = (((Ifn k).filter (fun c => c.admT0 L b T0 ov v)).card : ℝ) * (A * R) ^ k := by
            simp
        _ ≤ ((Ifn k).card : ℝ) * (A * R) ^ k := by
            gcongr
            exact Finset.filter_subset _ _
        _ ≤ (4 * (2 : ℝ) ^ N * (N : ℝ)) ^ k * (A * R) ^ k :=
            mul_le_mul_of_nonneg_right (hIcard k hk) (by positivity)
        _ = C ^ k := by
            rw [← mul_pow]
            dsimp [C]
            ring_nf
        _ ≤ Real.exp (C * (k : ℝ)) := hCexp k

end CritFPTAS.SCShort
