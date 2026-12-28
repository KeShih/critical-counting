import CritFPTAS.SCShortDefs

/-!
# Proof of `z4_eq_one` (`SCShortN_z4_eq_one`, sorry-free)

Source: `proof/shortening.md:40–44`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open Finset
open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

/-! ## Layout divisibility and `PiecesOK` from `StopRootsOK` -/

private lemma mem_pathsLen_length {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen k → p.length = k
  | 0, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton] at hp
      subst hp; rfl
  | k + 1, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨i, _, q, hq, rfl⟩
      simp [mem_pathsLen_length k q hq]

private lemma layoutAux_dvd_length {n : ℕ} (L b : ℕ) :
    ∀ (f : ℕ) (t : PTree n) (r : Pos n) (k : PieceKind),
      (r, k) ∈ SC.Phi.Layout2.layoutAux L b f t → L ∣ r.length
  | 0, t, r, k, hr => by
      simp only [SC.Phi.Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hr
      rw [hr.1]; simp
  | f + 1, t, r, k, hr => by
      unfold SC.Phi.Layout2.layoutAux at hr
      split_ifs at hr with hreg
      · simp only [List.mem_cons, Prod.mk.injEq, List.mem_flatMap] at hr
        rcases hr with ⟨rfl, _⟩ | ⟨p, hp, hsub⟩
        · simp
        · cases ht : t.sub p with
          | none => simp [ht] at hsub
          | some s =>
              simp only [ht, List.mem_map, Prod.mk.injEq] at hsub
              rcases hsub with ⟨⟨q, kq⟩, hq, rfl, _⟩
              rw [List.length_append, mem_pathsLen_length L p hp]
              exact dvd_add dvd_rfl (layoutAux_dvd_length L b f s q kq hq)
      · simp only [List.mem_singleton, Prod.mk.injEq] at hr
        rw [hr.1]; simp

private lemma isRegOf_mem_layoutT0 {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {r : Pos n} (h : isRegOf L b T0 stopped r = true) :
    (r, PieceKind.regular) ∈ SC.Phi.Layout2.layoutT0 L b T0 := by
  unfold isRegOf SC.Phi.Layout2.inheritLayout at h
  simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at h
  rcases h with ⟨q, ⟨hq, _⟩, hmap⟩
  split_ifs at hmap with hsq
  · simp at hmap
  · rw [← hmap]; exact hq

private lemma isRegOf_dvd_length {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {r : Pos n} (h : isRegOf L b T0 stopped r = true) : L ∣ r.length :=
  layoutAux_dvd_length L b T0.mx T0 r PieceKind.regular (isRegOf_mem_layoutT0 h)

private lemma isRegOf_false_of_stopped_nil {n : ℕ} {L b : ℕ} {T0 : PTree n}
    {stopped : Pos n → Bool} (hStop : StopRootsOK L b T0 stopped) (hs0 : stopped [] = true)
    (r : Pos n) : isRegOf L b T0 stopped r = false := by
  cases h : isRegOf L b T0 stopped r with
  | false => rfl
  | true =>
      exfalso
      unfold isRegOf SC.Phi.Layout2.inheritLayout at h
      simp only [decide_eq_true_eq, List.mem_map, List.mem_filter] at h
      rcases h with ⟨q, ⟨hq, hfilt⟩, hmap⟩
      split_ifs at hmap with hsq
      · simp at hmap
      · subst hmap
        have hnil_mem : (([], PieceKind.regular) : Pos n × PieceKind) ∈
            SC.Phi.Layout2.layoutT0 L b T0 := hStop [] hs0
        simp only [Bool.not_eq_true', List.any_eq_false] at hfilt
        have hbad := hfilt ([], PieceKind.regular) hnil_mem
        simp [hs0] at hbad
        subst hbad
        exact hsq hs0

private lemma piecesOK_of_stopRootsOK {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) (hb : 2 ≤ b)
    (hPieces : IfLayoutPiecesOK n) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hStop : StopRootsOK L b T0 stopped) :
    PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped) := by
  cases hs0 : stopped [] with
  | true =>
      intro r hr
      rw [isRegOf_false_of_stopped_nil hStop hs0 r] at hr
      exact absurd hr (by decide)
  | false =>
      have hStopOK : StopOK L b T0 stopped := by
        intro r hr
        have hmem := hStop r hr
        refine ⟨?_, hmem⟩
        have hne : r ≠ [] := by
          intro hnil; subst hnil; rw [hs0] at hr; exact Bool.false_ne_true hr
        have hdvd := layoutAux_dvd_length L b T0.mx T0 r PieceKind.regular hmem
        have hpos : 0 < r.length := List.length_pos_of_ne_nil hne
        exact Nat.le_of_dvd hpos hdvd
      exact hPieces hL hb T0 stopped hStopOK st

/-! ## `cutAt` subtree properties and `fullV` / `Bridge.occ` identities -/

private lemma le_mn_cutAt {n : ℕ} :
    ∀ (t : PTree n) (d : Pos n), min t.mn d.length ≤ (cutAt t d).mn
  | _, [] => by simp [cutAt]
  | leaf, _ :: _ => by simp [cutAt]
  | node c, i :: p => by
      simp only [cutAt, List.length_cons]
      have h1 : 1 ≤ (node c).mn := one_le_mn_node c
      have hch : ∀ j : Fin (n + 1),
          min (node c).mn (p.length + 1) - 1 ≤ (if j = i then cutAt (c j) p else c j).mn := by
        intro j
        have hle := mn_node_le c j
        split_ifs with hj
        · subst hj
          have ih := le_mn_cutAt (c j) p
          omega
        · omega
      have := le_mn_node hch
      omega

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (t : PTree n) (a : Pos n) (s : PTree n), t.sub a = some s → (cutAt t a).sub a = some leaf
  | _, [], _, _ => by simp [cutAt]
  | leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | node c, i :: p, s, h => by
      simp only [PTree.sub] at h
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_self (c i) p s h

private lemma sub_cutAt_prefix {n : ℕ} :
    ∀ (t : PTree n) (v d : Pos n) (s : PTree n),
      t.sub v = some s → (cutAt t (v ++ d)).sub v = some (cutAt s d)
  | t, [], d, s, h => by
      simp only [PTree.sub, Option.some.injEq] at h
      subst h; simp
  | leaf, _ :: _, _, _, h => by simp [PTree.sub] at h
  | node c, i :: v', d, s, h => by
      simp only [PTree.sub] at h
      simp only [List.cons_append, cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_prefix (c i) v' d s h

private lemma sub_cutAt_incomp {n : ℕ} :
    ∀ (v : Pos n) (t : PTree n) (a : Pos n),
      ¬ (a <+: v) → ¬ (v <+: a) → (cutAt t a).sub v = t.sub v
  | [], _, a, _, hva => absurd (List.nil_prefix) hva
  | i :: v', t, [], hav, _ => absurd (List.nil_prefix) hav
  | i :: v', leaf, j :: a', _, _ => by simp [cutAt, PTree.sub]
  | i :: v', node c, j :: a', hav, hva => by
      simp only [cutAt, PTree.sub]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte]
        refine sub_cutAt_incomp v' (c i) a' ?_ ?_
        · intro h; exact hav (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · intro h; exact hva (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · simp [hij]

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → x s = y s) → fullV h x = fullV h y
  | 0, x, y, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1; funext i
      exact fullV_congr h _ _ fun s hs => hxy (i :: s) (by simp [hs])

private lemma blkA_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜) (τ : Pos n → Bool) (s : Pos n),
      (∀ γ : Pos n, γ.length = h → x γ = y γ) → blkA h x τ s = blkA h y τ s
  | 0, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, [], _ => rfl
  | h + 1, x, y, τ, j :: s', hxy => by
      simp only [blkA]
      have hfull : fullV (h + 1) x = fullV (h + 1) y := fullV_congr (h + 1) x y hxy
      have hsub : ∀ k : Fin (n + 1),
          fullV h (fun δ => x (k :: δ)) = fullV h (fun δ => y (k :: δ)) := fun k =>
        fullV_congr h _ _ fun δ hδ => hxy (k :: δ) (by simp [hδ])
      have hhK : ∀ (τ' : Pos n → Bool) (k : Fin (n + 1)), hK h x τ' k = hK h y τ' k := by
        intro τ' k; simp only [hK, hsub k]
      have hk2 : k2F h x τ j (j :: s') = k2F h y τ j (j :: s') := by
        simp only [k2F, hfull, hsub j]
        have hp1 : ∏ k ∈ univ.filter (· < j), hK h x τ k =
            ∏ k ∈ univ.filter (· < j), hK h y τ k :=
          Finset.prod_congr rfl fun k _ => hhK τ k
        have hp2 : ∏ k : Fin (n + 1), hK h x (Function.update τ (j :: s') true) k =
            ∏ k : Fin (n + 1), hK h y (Function.update τ (j :: s') true) k :=
          Finset.prod_congr rfl fun k _ => hhK _ k
        rw [hp1, hp2]
      rw [hk2, blkA_congr h _ _ _ s' (fun δ hδ => hxy (j :: δ) (by simp [hδ]))]

private lemma blkC_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (h : ℕ) (x y : Pos n → 𝕜)
    (σ : Pos n → Bool) (z : Pos n) (hxy : ∀ γ : Pos n, γ.length = h → x γ = y γ) :
    blkC h x σ z = blkC h y σ z := by
  have hW : (fun I : SCAn.Poisson.hcΩ (tG n) (blkFree h σ) => blkW h x σ I.1) =
      (fun I => blkW h y σ I.1) := by
    funext I
    simp only [blkW, fullV_congr h x y hxy]
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    have hsl := (mem_leaves_full h s).mp hs
    rw [blkA_congr h x y σ s hxy, hxy s hsl]
  simp only [blkC, hW]

private lemma fullV_occ {n : ℕ} :
    ∀ (h : ℕ) (T : PTree n) (σ : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T σ (v ++ δ)) = Bridge.occ T σ v
  | 0, T, σ, v, _, _, _ => by simp [fullV]
  | h + 1, T, σ, v, s, hsv, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.mp (by omega : 1 ≤ s.mn)
      simp only [fullV]
      have hch : ∀ i : Fin (n + 1),
          fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T σ (v ++ i :: δ)) =
            Bridge.occ T σ (v ++ [i]) := by
        intro i
        have hsub : T.sub (v ++ [i]) = some (c i) := by
          rw [sub_append _ _ hsv, sub_cons, sub_nil]
        have hmni : h ≤ (c i).mn := by
          have := mn_node_le c i; omega
        have heq : (fun δ => Bridge.occ T σ (v ++ i :: δ)) =
            (fun δ => Bridge.occ T σ ((v ++ [i]) ++ δ)) := by
          funext δ; rw [List.append_assoc, List.singleton_append]
        rw [heq]
        exact fullV_occ h T σ (v ++ [i]) (c i) hsub hmni
      simp_rw [hch]
      rw [Bridge.occ_node hsv]
      simp [psiK, SCAng.fwdV]

/-! ## Override prefix invariants and `(Z4)` evaluation at `w = 1` -/

private lemma notBelowOv_append_shell {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped : Pos n → Bool} {ov : Option (Pos n × ℝ)} (hov : OvOK L b T0 stopped ov)
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true)
    (hnotpre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: v))
    {s : Pos n} (hs : s.length = L) : NotBelowOv ov (v ++ s) := by
  intro a pa hova ⟨hapre, hane⟩
  obtain ⟨_, ⟨m, _, halen, _⟩⟩ := hov a pa hova
  obtain ⟨k, hvlen⟩ := isRegOf_dvd_length hreg
  have halt : a.length < v.length + L := by
    have hle := hapre.length_le
    rw [List.length_append, hs] at hle
    by_contra hge
    have heq_len : a.length = (v ++ s).length := by rw [List.length_append, hs]; omega
    have heq : a = v ++ s := by
      have := List.prefix_iff_eq_take.mp hapre
      rw [heq_len, List.take_length] at this
      exact this
    exact hane heq
  by_cases hle : a.length ≤ v.length
  · apply hnotpre a pa hova
    have htake := List.prefix_iff_eq_take.mp hapre
    rw [List.take_append_of_le_length hle] at htake
    rw [htake]
    exact List.take_prefix _ _
  · have hlt1 : k < m := by nlinarith
    have hlt2 : m < k + 1 := by nlinarith
    omega

private lemma sub_some_of_reach {n : ℕ} {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    (hP : PiecesOK L T isReg) {a : Pos n} (hR : Reach L isReg a) :
    ∃ sa, T.sub a = some sa := by
  rcases hR with ⟨m, hm1, halen, hreg⟩
  have hr : isReg (a.take ((m - 1) * L)) = true := hreg (m - 1) (by omega)
  obtain ⟨sr, hsr, hmn⟩ := hP _ hr
  have hdlen : (a.drop ((m - 1) * L)).length ≤ sr.mn := by
    rw [List.length_drop, halen]
    have : m * L - (m - 1) * L = L := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp [Nat.add_mul]
    omega
  obtain ⟨sa, hsa, _⟩ := sub_of_le_mn (t := sr) (a.drop ((m - 1) * L)) hdlen
  refine ⟨sa, ?_⟩
  rw [← List.take_append_drop ((m - 1) * L) a, sub_append _ _ hsr, hsa]

private lemma z4fAux_eq_one {n : ℕ} (hK1r : IfK1OfReal n)
    {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hP : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (σ : Pos n → Bool) (ov : Option (Pos n × ℝ)) (hov : OvOK L b T0 stopped ov) :
    ∀ (fuel : ℕ) (v : Pos n), NotBelowOv ov v →
      z4fAux L b T0 stopped st ov σ 1 fuel v = (tf (actT b T0 stopped st) σ ov v : ℂ)
  | 0, _, _ => rfl
  | fuel + 1, v, hnb => by
      set T := actT b T0 stopped st
      set isReg := isRegOf L b T0 stopped
      cases ov with
      | none =>
          simp only [z4fAux, one_mul, add_sub_cancel]
          split_ifs with hreg
          · have hih : ∀ s : Pos n, s.length = L →
                z4fAux L b T0 stopped st none σ 1 fuel (v ++ s) = (tf T σ none (v ++ s) : ℂ) :=
              fun s _ => z4fAux_eq_one hK1r hL T0 stopped st hP σ none hov fuel (v ++ s)
                (fun _ _ h => nomatch h)
            rw [fullV_congr L _ _ hih, (hK1r L _).1]
            obtain ⟨sv, hsv, hmn⟩ := hP v hreg
            congr 1
            exact fullV_occ L T (sp σ) v sv hsv (by omega)
          · rfl
      | some p =>
          rcases p with ⟨a, pa⟩
          obtain ⟨_, hReach⟩ := hov a pa rfl
          simp only [z4fAux, one_mul, add_sub_cancel]
          split_ifs with hva hreg
          · subst hva
            obtain ⟨sa, hsa⟩ := sub_some_of_reach hP hReach
            have hcut : (cutAt T v).sub v = some leaf := sub_cutAt_self T v sa hsa
            simp [tf, tvO, Bridge.occ, hcut, Bridge.val]
          · have hnotpre : ∀ a' pa', some (a, pa) = some (a', pa') → ¬ (a' <+: v) := by
              intro a' pa' heq hpre
              cases heq
              exact hnb a pa rfl ⟨hpre, Ne.symm hva⟩
            have hih : ∀ s : Pos n, s.length = L →
                z4fAux L b T0 stopped st (some (a, pa)) σ 1 fuel (v ++ s) =
                  (tf T σ (some (a, pa)) (v ++ s) : ℂ) := fun s hs =>
              z4fAux_eq_one hK1r hL T0 stopped st hP σ (some (a, pa)) hov fuel (v ++ s)
                (notBelowOv_append_shell hL hov hreg hnotpre hs)
            rw [fullV_congr L _ _ hih, (hK1r L _).1]
            obtain ⟨sv, hsv, hmn⟩ := hP v hreg
            have hcut_sub : ∃ sv', (cutAt T a).sub v = some sv' ∧ L ≤ sv'.mn := by
              by_cases hva_pre : v <+: a
              · rcases hva_pre with ⟨d, rfl⟩
                have hdne : d ≠ [] := by
                  intro hd0; subst hd0; exact hva (by simp)
                obtain ⟨k, hvlen⟩ := isRegOf_dvd_length hreg
                rcases hReach with ⟨m, _, halen, _⟩
                have hdlen : L ≤ d.length := by
                  rw [List.length_append] at halen
                  have hdpos : 0 < d.length := List.length_pos_of_ne_nil hdne
                  have hdvd : L ∣ d.length := by
                    have hsum : L ∣ (v.length + d.length) := ⟨m, by rw [halen, mul_comm]⟩
                    exact (Nat.dvd_add_right ⟨k, hvlen⟩).mp hsum
                  exact Nat.le_of_dvd hdpos hdvd
                refine ⟨cutAt sv d, sub_cutAt_prefix T v d sv hsv, ?_⟩
                have := le_mn_cutAt sv d
                omega
              · refine ⟨sv, ?_, by omega⟩
                rw [sub_cutAt_incomp v T a (hnotpre a pa rfl) hva_pre, hsv]
            obtain ⟨sv', hsv', hmn'⟩ := hcut_sub
            congr 1
            exact fullV_occ L (cutAt T a) (fun δ => if δ = a then pa else sp σ δ) v sv' hsv' hmn'
          · rfl

private lemma z4bA_eq_one {n : ℕ} (hK1r : IfK1OfReal n)
    {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hP : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (σu : Bool) (σ : Pos n → Bool) (ov : Option (Pos n × ℝ)) (hov : OvOK L b T0 stopped ov)
    {r : Pos n} (hreg : isRegOf L b T0 stopped r = true)
    (hnotpre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: r)) (s : Pos n) :
    z4bA L b T0 stopped st ov σu σ 1 r s = (bA L (actT b T0 stopped st) ov σu σ r s : ℂ) := by
  unfold z4bA bA
  split_ifs
  · simp
  · have hsh : ∀ γ : Pos n, γ.length = L →
        z4f L b T0 stopped st ov σ 1 (r ++ γ) = (tf (actT b T0 stopped st) σ ov (r ++ γ) : ℂ) :=
      fun γ hγ => z4fAux_eq_one hK1r hL T0 stopped st hP σ ov hov (T0.mx + 1) (r ++ γ)
        (notBelowOv_append_shell hL hov hreg hnotpre hγ)
    rw [blkA_congr L _ _ _ s hsh, (hK1r L _).2.1]

private lemma z4bC_eq_one {n : ℕ} (hK1r : IfK1OfReal n)
    {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hP : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (σu : Bool) (σ : Pos n → Bool) (ov : Option (Pos n × ℝ)) (hov : OvOK L b T0 stopped ov)
    {r : Pos n} (hreg : isRegOf L b T0 stopped r = true)
    (hnotpre : ∀ a pa, ov = some (a, pa) → ¬ (a <+: r)) (γ : Pos n) :
    z4bC L b T0 stopped st ov σu σ 1 r γ = (bC L (actT b T0 stopped st) ov σu σ r γ : ℂ) := by
  unfold z4bC bC
  split_ifs
  · simp
  · have hsh : ∀ γ' : Pos n, γ'.length = L →
        z4f L b T0 stopped st ov σ 1 (r ++ γ') = (tf (actT b T0 stopped st) σ ov (r ++ γ') : ℂ) :=
      fun γ' hγ' => z4fAux_eq_one hK1r hL T0 stopped st hP σ ov hov (T0.mx + 1) (r ++ γ')
        (notBelowOv_append_shell hL hov hreg hnotpre hγ')
    rw [blkC_congr L _ _ _ γ hsh, (hK1r L _).2.2]

private lemma z4expC_eq_one {n : ℕ} (hK1r : IfK1OfReal n)
    {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hP : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (σu : Bool) (σ : Pos n → Bool) (ov : Option (Pos n × ℝ)) (hov : OvOK L b T0 stopped ov) :
    ∀ (f : ℕ) (r z : Pos n), (∀ a pa, ov = some (a, pa) → ¬ (a <+: r)) →
      z4expC L b T0 stopped st ov σu σ 1 f r z =
        (expC L (actT b T0 stopped st) (isRegOf L b T0 stopped) ov σu σ f r z : ℂ)
  | 0, _, _, _ => by simp [z4expC, expC]
  | f + 1, r, z, hnotpre => by
      simp only [z4expC, expC]
      split_ifs with hrz hreg hlt hov_eq
      · exact z4bC_eq_one hK1r hL T0 stopped st hP σu σ ov hov hreg hnotpre _
      · simp
      · set r' := z.take (r.length + L)
        have hr'_eq : r' = r ++ r'.drop r.length := by
          have h1 := (List.take_append_drop r.length r').symm
          have h2 : r'.take r.length = r := by
            rw [List.take_take, min_eq_left (Nat.le_add_right _ _)]
            exact (List.prefix_iff_eq_take.mp hrz).symm
          rw [h2] at h1
          exact h1
        have hdlen : (r'.drop r.length).length = L := by
          simp only [r', List.length_drop, List.length_take]
          omega
        have hnb' : NotBelowOv ov r' := by
          rw [hr'_eq]
          exact notBelowOv_append_shell hL hov hreg hnotpre hdlen
        have hnotpre' : ∀ a pa, ov = some (a, pa) → ¬ (a <+: r') := by
          intro a pa hova hapre
          have hne : a ≠ r' := by
            intro heq; apply hov_eq; simp [hova, heq]
          exact hnb' a pa hova ⟨hapre, hne⟩
        rw [z4bA_eq_one hK1r hL T0 stopped st hP σu σ ov hov hreg hnotpre,
          z4expC_eq_one hK1r hL T0 stopped st hP σu σ ov hov f r' z hnotpre',
          Complex.ofReal_mul]
      · rfl
      · simp

private lemma z4expQ_eq_one {n : ℕ} (hK1r : IfK1OfReal n)
    {L b : ℕ} (hL : 1 ≤ L) (T0 : PTree n) (stopped st : Pos n → Bool)
    (hP : PiecesOK L (actT b T0 stopped st) (isRegOf L b T0 stopped))
    (σu : Bool) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ)
    (hov : OvOK L b T0 stopped (some (a, pa))) :
    ∀ (f : ℕ) (r : Pos n),
      z4expQ L b T0 stopped st (some (a, pa)) σu σ 1 f r a =
        (expQ L (actT b T0 stopped st) (isRegOf L b T0 stopped) (some (a, pa)) σu σ f r a : ℂ)
  | 0, _ => by simp [z4expQ, expQ]
  | f + 1, r => by
      simp only [z4expQ, expQ]
      split_ifs with hra hcond
      · simp
      · have hnotpre : ∀ a' pa', some (a, pa) = some (a', pa') → ¬ (a' <+: r) := by
          intro a' pa' heq hapre
          cases heq
          have heq_len : r.length = a.length := le_antisymm hcond.1.length_le hapre.length_le
          have : r = a := by
            have := List.prefix_iff_eq_take.mp hcond.1
            rw [heq_len, List.take_length] at this
            exact this
          exact hra this
        rw [z4bA_eq_one hK1r hL T0 stopped st hP σu σ (some (a, pa)) hov hcond.2.1 hnotpre,
          z4expQ_eq_one hK1r hL T0 stopped st hP σu σ a pa hov f (a.take (r.length + L)),
          Complex.ofReal_mul]
      · simp

private lemma ovOK_not_prefix_nil {n : ℕ} {L b : ℕ} (hL : 1 ≤ L) {T0 : PTree n}
    {stopped : Pos n → Bool} {ov : Option (Pos n × ℝ)} (hov : OvOK L b T0 stopped ov) :
    ∀ a pa, ov = some (a, pa) → ¬ (a <+: ([] : Pos n)) := by
  intro a pa hova hnil
  obtain ⟨_, ⟨m, hm1, halen, _⟩⟩ := hov a pa hova
  have hle := hnil.length_le
  simp only [List.length_nil] at hle
  have : 1 ≤ m * L := Nat.mul_pos hm1 hL
  omega

/-- Proof of node `z4_eq_one` (`proof/shortening.md:40–44`). -/
theorem z4_eq_one_proof (n : ℕ) : Z4AtOneStmt n := by
  intro _ hK1r hPieces hK4c L b Bbuf ω g T0 stopped st J σu σ hL hb hStop
  have hP := piecesOK_of_stopRootsOK hL hb hPieces T0 stopped st hStop
  have hf : ∀ (ov : Option (Pos n × ℝ)), OvOK L b T0 stopped ov →
      ∀ v, NotBelowOv ov v →
        z4f L b T0 stopped st ov σ 1 v = (tf (actT b T0 stopped st) σ ov v : ℂ) :=
    fun ov hov v hnb => z4fAux_eq_one hK1r hL T0 stopped st hP σ ov hov (T0.mx + 1) v hnb
  have hC : ∀ (ov : Option (Pos n × ℝ)), OvOK L b T0 stopped ov → ∀ z,
      z4C L b T0 stopped st ov σu σ 1 z =
        (k3C L (actT b T0 stopped st) (isRegOf L b T0 stopped) ov σu σ z : ℂ) := by
    intro ov hov z
    unfold z4C k3C
    split_ifs
    · exact z4expC_eq_one hK1r hL T0 stopped st hP σu σ ov hov (z.length + 1) [] z
        (ovOK_not_prefix_nil hL hov)
    · simp
  refine ⟨hf, hC, ?_⟩
  unfold z4U k4U
  cases hc : SC.Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) with
  | a =>
      have h0 := hf none (fun _ _ h => nomatch h) [] (fun _ _ h => nomatch h)
      simp only [h0, tf, yT, parS, ↓reduceIte]
      push_cast; rfl
  | b => simp
  | d => simp
  | c =>
      set a := k4a L Bbuf ω g J
      have hReach : Reach L (isRegOf L b T0 stopped) a := hK4c hL hc
      have hov : OvOK L b T0 stopped (some (a, pN n)) := by
        intro a' pa' heq; cases heq; exact ⟨rfl, hReach⟩
      have hnb0 : NotBelowOv (some (a, pN n)) [] := fun a' pa' heq ⟨hpre, _⟩ =>
        ovOK_not_prefix_nil hL hov a' pa' heq hpre
      have hf0 := hf none (fun _ _ h => nomatch h) [] (fun _ _ h => nomatch h)
      have hfa := hf (some (a, pN n)) hov [] hnb0
      have hQ : z4Q L b T0 stopped st (some (a, pN n)) σu σ 1 a =
          (k3Q L (actT b T0 stopped st) (isRegOf L b T0 stopped) (some (a, pN n)) σu σ a : ℂ) :=
        z4expQ_eq_one hK1r hL T0 stopped st hP σu σ a (pN n) hov (a.length + 1) []
      simp only [hf0, hfa, hQ, tf]
      push_cast; rfl

end CritFPTAS.SCShort
