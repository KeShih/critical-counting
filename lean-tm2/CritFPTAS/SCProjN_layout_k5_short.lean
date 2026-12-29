import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjLayout

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj CritFPTAS.SCAng

variable {n : ℕ}

private lemma mem_pathsLen_k5s :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen_k5s k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen_k5s k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length_k5s (L b : ℕ) :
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
              rw [List.length_append, (mem_pathsLen_k5s L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length_k5s L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma layoutAux_regular_sub_mn_k5s {L b : ℕ} (hL : 1 ≤ L) :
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
          have hrlen : r.length = L := (mem_pathsLen_k5s L r).mp hr
          cases hsr : t.sub r with
          | none => rw [hsr] at hmem; simp at hmem
          | some sr =>
              rw [hsr] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q, pk'⟩, hq, rfl, rfl⟩
              have hsrmx : sr.mx ≤ f := by
                have := length_add_mx_sub_le r hsr
                omega
              obtain ⟨s, hs, hsmn⟩ := layoutAux_regular_sub_mn_k5s hL f sr hsrmx q hq
              exact ⟨s, by rw [sub_append r q hsr]; exact hs, hsmn⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        exact PieceKind.noConfusion hp.2

private lemma prom_promAt_k5s : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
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
      · exact Prom.node c _ (fun i => prom_promAt_k5s (c i) (fun δ => st (i :: δ)))

private lemma mn_shortAt_ge_k5s (b : ℕ) :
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
          have h2 := mn_shortAt_ge_k5s b (c i) (fun δ => st (i :: δ))
          omega
        have := le_mn_node hchild
        omega

private lemma mn_shortAt_of_root_false_k5s (b : ℕ) :
    ∀ (T : PTree n) (st : Pos n → Bool), st [] = false →
      min T.mn (b + 2) ≤ (shortAt b T st).mn
  | .leaf, _, _ => by simp [shortAt]
  | .node c, st, hst => by
      simp only [shortAt, hst, Bool.false_eq_true, ↓reduceIte]
      set k := min (node c).mn (b + 2)
      have hpos : 1 ≤ (node c).mn := one_le_mn_node c
      have hk : 1 ≤ k := by omega
      have hchild : ∀ i : Fin (n + 1), k - 1 ≤ (shortAt b (c i) (fun δ => st (i :: δ))).mn := by
        intro i
        have h1 := mn_node_le c i
        have h2 := mn_shortAt_ge_k5s b (c i) (fun δ => st (i :: δ))
        omega
      have := le_mn_node hchild
      omega

private lemma shortAt_sub_k5s (b : ℕ) :
    ∀ (p : Pos n) (T : PTree n) (stopped : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, stopped (p.take k) = false) →
      (shortAt b T stopped).sub p = some (shortAt b s (fun δ => stopped (p ++ δ)))
  | [], T, stopped, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp only [sub_nil, List.nil_append]
  | _ :: _, .leaf, _, _, hsub, _ => by simp [PTree.sub] at hsub
  | i :: p, .node c, stopped, s, hsub, hns => by
      have h0 : stopped [] = false := hns 0 (by simp)
      rw [sub_cons] at hsub
      simp only [shortAt, h0, Bool.false_eq_true, ↓reduceIte, sub_cons]
      have hns' : ∀ k < p.length, stopped (i :: p.take k) = false := fun k hk => by
        simpa [List.take_succ_cons] using hns (k + 1) (by simp; omega)
      simpa [List.cons_append] using shortAt_sub_k5s b p (c i) (fun δ => stopped (i :: δ)) s hsub hns'

private lemma short_shortAt_k5s (b : ℕ) :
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
            refine Short.node0 c _ (fun i => short_shortAt_k5s b 0 (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨Nat.zero_le _, this.2⟩
        | succ k' =>
            refine Short.nodeS k' c _
              (fun i => short_shortAt_k5s b k' (c i) (fun δ => stopped (i :: δ)) ?_)
            intro p s hp hsub
            have := h (i :: p) s hp (by simpa [sub_cons] using hsub)
            exact ⟨by simp at this; omega, this.2⟩

private lemma promAt_sub_k5s :
    ∀ (p : Pos n) (T : PTree n) (st : Pos n → Bool) (s : PTree n),
      T.sub p = some s →
      (∀ k < p.length, ∀ s', T.sub (p.take k) = some s' → 2 ≤ s'.mn) →
      (promAt T st).sub p = some (promAt s (fun δ => st (p ++ δ)))
  | [], T, st, s, hsub, _ => by
      rw [sub_nil] at hsub; cases hsub; simp only [sub_nil, List.nil_append]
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
        rw [hcj, mn_leaf] at this; omega
      rw [sub_cons] at hsub
      simp only [promAt, hno, ↓reduceIte, sub_cons]
      have hmn' : ∀ k < p.length, ∀ s', (c i).sub (p.take k) = some s' → 2 ≤ s'.mn :=
        fun k hk s' hs' =>
          hmn (k + 1) (by simp; omega) s' (by simpa [List.take_succ_cons, sub_cons] using hs')
      simpa [List.cons_append] using promAt_sub_k5s p (c i) (fun δ => st (i :: δ)) s hsub hmn'

/-- Post-shortening K5 layout bridge (`SCProjNodes.lean:367`, `proof/shortening.md:13`). -/
theorem layout_k5_short_proof (hd : 2 ≤ n + 1) {L b m : ℕ} (hL : 1 ≤ L) (hm : 0 < m) (T0 : PTree n)
    (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    (J : ℕ → Fin (n + 1))
    (hreg : ∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ IsRegular L b s)
    (hns : ∀ j < m, stopped (K5.node J (j * L)) = false) (σ : Pos n → Bool) :
    (∀ k < m * L, tv (actT b T0 stopped st) σ (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i => tv (actT b T0 stopped st) σ (K5.node J k ++ [i]))) ∧
      (∀ k < m * L, ∀ i, i ≠ J k →
        SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J k ++ [i] ++ δ))) ∧
      SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J (m * L) ++ δ)) := by
  obtain ⟨hchain, hside⟩ := Bridge.chain_margin hL J hreg
  have hsp01 : ∀ γ, 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
    intro γ
    unfold sp bv
    split_ifs <;> norm_num
  have hns_take : ∀ k ≤ m * L, ∀ l < k, stopped ((K5.node J k).take l) = false := by
    intro k hk l hl
    cases hs : stopped ((K5.node J k).take l) with
    | false => rfl
    | true =>
        exfalso
        have hmem := (hstop _ hs).2
        have hdvd := layoutAux_dvd_length_k5s L b T0.mx T0 ((K5.node J k).take l) .regular hmem
        have htake_len : ((K5.node J k).take l).length = l := by
          rw [List.length_take, min_eq_left]
          rw [Bridge.node_length]
          omega
        rw [htake_len] at hdvd
        obtain ⟨j, hj⟩ := hdvd
        have hjlen : l = j * L := by rw [hj, Nat.mul_comm]
        have hjm : j < m := by
          by_contra hnot
          have hmj : m ≤ j := by omega
          have hmul := Nat.mul_le_mul_right L hmj
          omega
        have heq : (K5.node J k).take l = K5.node J (j * L) := by
          calc
            (K5.node J k).take l = K5.node J l := Bridge.node_take J (by omega)
            _ = K5.node J (j * L) := by rw [hjlen]
        rw [heq, hns j hjm] at hs
        contradiction
  have hns_self : ∀ k < m * L, stopped (K5.node J k) = false := by
    intro k hk
    have h := hns_take (k + 1) (by omega) k (by omega)
    rw [Bridge.node_take J (Nat.le_succ k)] at h
    exact h
  have hpre_short_chain : ∀ k < m * L, ∀ l ≤ k, ∀ s',
      (shortAt b T0 stopped).sub ((K5.node J k).take l) = some s' → 2 ≤ s'.mn := by
    intro k hk l hl s' hs'
    rw [Bridge.node_take J hl] at hs'
    obtain ⟨s, hs, hms⟩ := hchain l (by omega) hm
    have hnsl : ∀ a < (K5.node J l).length, stopped ((K5.node J l).take a) = false := by
      intro a ha
      rw [Bridge.node_length] at ha
      exact hns_take l (by omega) a ha
    have hshort := shortAt_sub_k5s b (K5.node J l) T0 stopped s hs hnsl
    rw [hshort] at hs'
    cases hs'
    have hmshort := mn_shortAt_of_root_false_k5s b s
      (fun δ => stopped (K5.node J l ++ δ)) (by simpa using hns_self l (by omega))
    omega
  have hpre_short_bottom : ∀ l < m * L, ∀ s',
      (shortAt b T0 stopped).sub ((K5.node J (m * L)).take l) = some s' → 2 ≤ s'.mn := by
    intro l hl s' hs'
    rw [Bridge.node_take J hl.le] at hs'
    apply hpre_short_chain l hl l le_rfl s'
    rwa [Bridge.node_take J (le_refl l)]
  have hns_side : ∀ k < m * L, ∀ i, ∀ l < (K5.node J k ++ [i]).length,
      stopped ((K5.node J k ++ [i]).take l) = false := by
    intro k hk i l hl
    have hlk : l ≤ k := by
      simp only [List.length_append, Bridge.node_length, List.length_singleton] at hl
      omega
    rw [List.take_append_of_le_length (by rw [Bridge.node_length]; exact hlk),
      Bridge.node_take J hlk, ← Bridge.node_take J (show l ≤ k + 1 by omega)]
    exact hns_take (k + 1) (by omega) l (by omega)
  have hpre_short_side : ∀ k < m * L, ∀ i, ∀ l < (K5.node J k ++ [i]).length, ∀ s',
      (shortAt b T0 stopped).sub ((K5.node J k ++ [i]).take l) = some s' → 2 ≤ s'.mn := by
    intro k hk i l hl s' hs'
    have hlk : l ≤ k := by
      simp only [List.length_append, Bridge.node_length, List.length_singleton] at hl
      omega
    rw [List.take_append_of_le_length (by rw [Bridge.node_length]; exact hlk)] at hs'
    exact hpre_short_chain k hk l hlk s' hs'
  have hblock : ∀ j < m, ∃ sj s₁ s₂,
      T0.sub (K5.node J (j * L)) = some sj ∧ IsRegular L b sj ∧
      (shortAt b T0 stopped).sub (K5.node J (j * L)) = some s₁ ∧
      (actT b T0 stopped st).sub (K5.node J (j * L)) = some s₂ ∧
      Short b L sj s₁ ∧ Prom s₁ s₂ := by
    intro j hj
    obtain ⟨sj, hsj, hregj⟩ := hreg j hj
    have hjL : j * L < m * L := (Nat.mul_lt_mul_right (by omega : 0 < L)).mpr hj
    have hs₁ := shortAt_sub_k5s b (K5.node J (j * L)) T0 stopped sj hsj (by
      intro a ha
      rw [Bridge.node_length] at ha
      exact hns_take (j * L) hjL.le a ha)
    have hshort : Short b L sj (shortAt b sj (fun δ => stopped (K5.node J (j * L) ++ δ))) := by
      apply short_shortAt_k5s
      intro p sp' hp hsubp
      obtain ⟨hlen, hmem⟩ := hstop (K5.node J (j * L) ++ p) hp
      obtain ⟨sp'', hsp'', hmn''⟩ :=
        layoutAux_regular_sub_mn_k5s hL T0.mx T0 le_rfl (K5.node J (j * L) ++ p) hmem
      have hsubfull : T0.sub (K5.node J (j * L) ++ p) = some sp' := by
        rw [sub_append _ _ hsj]
        exact hsubp
      rw [hsubfull] at hsp''
      cases hsp''
      have hrdvd : L ∣ (K5.node J (j * L)).length := by
        rw [Bridge.node_length]
        exact ⟨j, by rw [Nat.mul_comm]⟩
      have hpdvd : L ∣ p.length := by
        apply (Nat.dvd_add_right hrdvd).mp
        rw [← List.length_append]
        exact layoutAux_dvd_length_k5s L b T0.mx T0 (K5.node J (j * L) ++ p) .regular hmem
      have hp0 : p ≠ [] := by
        intro hp0
        subst p
        simp only [List.append_nil] at hp
        rw [hns j hj] at hp
        contradiction
      exact ⟨Nat.le_of_dvd (List.length_pos_of_ne_nil hp0) hpdvd, by omega⟩
    have hs₂ : (promAt (shortAt b T0 stopped) st).sub (K5.node J (j * L)) =
        some (promAt (shortAt b sj (fun δ => stopped (K5.node J (j * L) ++ δ)))
          (fun δ => st (K5.node J (j * L) ++ δ))) :=
      promAt_sub_k5s (K5.node J (j * L)) (shortAt b T0 stopped) st _ hs₁
        (fun l hl s' hs' => hpre_short_chain (j * L) hjL l (by rw [Bridge.node_length] at hl; omega) s' hs')
    exact ⟨sj, _, _, hsj, hregj, hs₁, hs₂, hshort, prom_promAt_k5s _ _⟩
  have hdecomp : ∀ k < m * L, ∃ j, j < m ∧ ∃ rest,
      K5.node J (j * L) ++ rest = K5.node J k ∧ rest.length < L := by
    intro k hk
    let j := k / L
    let rest := (K5.node J k).drop (j * L)
    have hjk : j * L ≤ k := Nat.div_mul_le_self k L
    have hj : j < m := by
      dsimp [j]
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hk
    have hcat : K5.node J (j * L) ++ rest = K5.node J k := by
      dsimp [rest]
      rw [← Bridge.node_take J hjk, List.take_append_drop]
    have hrlen : rest.length = k - j * L := by simp [rest, Bridge.node_length]
    have hdiv : j * L + k % L = k := by
      dsimp [j]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod k L
    exact ⟨j, hj, rest, hcat, by rw [hrlen]; have := Nat.mod_lt k (by omega : 0 < L); omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨j, hj, rest, hcat, hrlen⟩ := hdecomp k hk
    obtain ⟨sj, s₁, s₂, hsj, hregj, hs₁, hs₂, hshort, hprom⟩ := hblock j hj
    obtain ⟨s, hs, hms⟩ := hchain k hk.le hm
    have hnsk : ∀ a < (K5.node J k).length, stopped ((K5.node J k).take a) = false := by
      intro a ha
      rw [Bridge.node_length] at ha
      exact hns_take k hk.le a ha
    have hshortsub := shortAt_sub_k5s b (K5.node J k) T0 stopped s hs hnsk
    let sk := promAt (shortAt b s (fun δ => stopped (K5.node J k ++ δ)))
      (fun δ => st (K5.node J k ++ δ))
    have hsk : (promAt (shortAt b T0 stopped) st).sub (K5.node J k) = some sk :=
      promAt_sub_k5s (K5.node J k) (shortAt b T0 stopped) st _ hshortsub
        (fun l hl s' hs' => hpre_short_chain k hk l (by rw [Bridge.node_length] at hl; omega) s' hs')
    have hlocal : s₂.sub rest = some sk := by
      have hsk' : (actT b T0 stopped st).sub (K5.node J (j * L) ++ rest) = some sk := by
        rw [hcat]
        exact hsk
      rw [sub_append _ _ hs₂] at hsk'
      exact hsk'
    have hmnb := regular_after_short_prom hregj hshort hprom
    have hmnrest := mn_sub_le rest hlocal
    have hmnpos : 1 ≤ sk.mn := by omega
    obtain ⟨c, hc⟩ := mn_pos_iff.1 hmnpos
    rw [hc] at hsk
    exact Bridge.occ_node hsk
  · intro k hk i hi
    obtain ⟨j, hj, rest, hcat, hrlen⟩ := hdecomp k hk
    obtain ⟨sj, s₁, s₂, hsj, hregj, hs₁, hs₂, hshort, hprom⟩ := hblock j hj
    obtain ⟨s, hs, hms⟩ := hside k hk i
    have hshortsub := shortAt_sub_k5s b (K5.node J k ++ [i]) T0 stopped s hs (hns_side k hk i)
    let sk := promAt (shortAt b s (fun δ => stopped ((K5.node J k ++ [i]) ++ δ)))
      (fun δ => st ((K5.node J k ++ [i]) ++ δ))
    have hsk : (promAt (shortAt b T0 stopped) st).sub (K5.node J k ++ [i]) = some sk :=
      promAt_sub_k5s (K5.node J k ++ [i]) (shortAt b T0 stopped) st _ hshortsub
        (hpre_short_side k hk i)
    let restI := rest ++ [i]
    have hcatI : K5.node J (j * L) ++ restI = K5.node J k ++ [i] := by
      dsimp [restI]
      rw [← List.append_assoc, hcat]
    have hlenI : restI.length ≤ L := by
      simp only [restI, List.length_append, List.length_singleton]
      omega
    have hlocal : s₂.sub restI = some sk := by
      have hsk' : (actT b T0 stopped st).sub (K5.node J (j * L) ++ restI) = some sk := by
        rw [hcatI]
        exact hsk
      rw [sub_append _ _ hs₂] at hsk'
      exact hsk'
    have hcrit := (Layout.post_short_side hd hregj hshort hprom restI hlenI hlocal
      (σ := fun δ => sp σ ((K5.node J k ++ [i]) ++ δ)) (fun γ => hsp01 _)).2
    change IsCritOccTree (n + 1) b
      (fun δ => Bridge.occ (promAt (shortAt b T0 stopped) st) (sp σ) ((K5.node J k ++ [i]) ++ δ))
    rw [Bridge.occ_shift hsk]
    exact hcrit
  · let j := m - 1
    let rest := (K5.node J (m * L)).drop (j * L)
    have hj : j < m := by dsimp [j]; omega
    have hjm : j * L ≤ m * L := Nat.mul_le_mul_right L (by dsimp [j]; omega)
    have hcat : K5.node J (j * L) ++ rest = K5.node J (m * L) := by
      dsimp [rest]
      rw [← Bridge.node_take J hjm, List.take_append_drop]
    have hrlen : rest.length = L := by
      simp only [rest, List.length_drop, Bridge.node_length]
      have hm' : m = j + 1 := by dsimp [j]; omega
      rw [hm']
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    obtain ⟨sj, s₁, s₂, hsj, hregj, hs₁, hs₂, hshort, hprom⟩ := hblock j hj
    obtain ⟨s, hs, hms⟩ := hchain (m * L) le_rfl hm
    have hnsbottom : ∀ a < (K5.node J (m * L)).length,
        stopped ((K5.node J (m * L)).take a) = false := by
      intro a ha
      rw [Bridge.node_length] at ha
      exact hns_take (m * L) le_rfl a ha
    have hshortsub := shortAt_sub_k5s b (K5.node J (m * L)) T0 stopped s hs hnsbottom
    let sk := promAt (shortAt b s (fun δ => stopped (K5.node J (m * L) ++ δ)))
      (fun δ => st (K5.node J (m * L) ++ δ))
    have hsk : (promAt (shortAt b T0 stopped) st).sub (K5.node J (m * L)) = some sk :=
      promAt_sub_k5s (K5.node J (m * L)) (shortAt b T0 stopped) st _ hshortsub
        (fun l hl s' hs' => hpre_short_bottom l (by rw [Bridge.node_length] at hl; omega) s' hs')
    have hlocal : s₂.sub rest = some sk := by
      have hsk' : (actT b T0 stopped st).sub (K5.node J (j * L) ++ rest) = some sk := by
        rw [hcat]
        exact hsk
      rw [sub_append _ _ hs₂] at hsk'
      exact hsk'
    have hcrit := (Layout.post_short_side hd hregj hshort hprom rest hrlen.le hlocal
      (σ := fun δ => sp σ (K5.node J (m * L) ++ δ)) (fun γ => hsp01 _)).2
    change IsCritOccTree (n + 1) b
      (fun δ => Bridge.occ (promAt (shortAt b T0 stopped) st) (sp σ) (K5.node J (m * L) ++ δ))
    rw [Bridge.occ_shift hsk]
    exact hcrit

end CritFPTAS.SC.Proj.N
