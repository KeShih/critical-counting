import CritFPTAS.SCShortDefs

/-!
# Proof of `z4_no_stop` (`SCShortN_z4_no_stop`, sorry-free)

Source: `proof/shortening.md:40, 161`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCShort

open CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree
open CritFPTAS.SC.Proj

private lemma shortAt_false {n : ℕ} (b : ℕ) :
    ∀ (T : PTree n), shortAt b T (fun _ => false) = T
  | .leaf => rfl
  | .node c => by
      simp only [shortAt, Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext i
      exact shortAt_false b (c i)

private lemma pathsLen_length {n : ℕ} :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k → p.length = k
  | 0, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_singleton] at hp
      simp [hp]
  | k + 1, p, hp => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨i, -, q, hq, rfl⟩
      simp [pathsLen_length k q hq]

private lemma layoutAux_dvd_length {n : ℕ} (L b : ℕ) :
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
          | none =>
              rw [hsq] at hmem
              simp at hmem
          | some s =>
              rw [hsq] at hmem
              simp only [List.mem_map, Prod.mk.injEq] at hmem
              rcases hmem with ⟨⟨q', k'⟩, hq', rfl, rfl⟩
              rw [List.length_append, pathsLen_length L q hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma isRegOf_dvd_length {n : ℕ} {L b : ℕ} {T0 : PTree n} {stopped : Pos n → Bool}
    {v : Pos n} (hreg : isRegOf L b T0 stopped v = true) : L ∣ v.length := by
  unfold isRegOf at hreg
  have hmem := of_decide_eq_true hreg
  simp only [SC.Phi.Layout2.inheritLayout, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨⟨p, pk⟩, ⟨hp, -⟩, hEq⟩
  split_ifs at hEq
  · simp only [Prod.mk.injEq] at hEq
    cases hEq.2
  · simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact layoutAux_dvd_length L b T0.mx T0 p PieceKind.regular hp

private lemma fullV_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    ∀ (h : ℕ) (x y : Pos n → 𝕜),
      (∀ s : Pos n, s.length = h → x s = y s) → fullV (𝕜 := 𝕜) h x = fullV (𝕜 := 𝕜) h y
  | 0, x, y, hxy => hxy [] rfl
  | h + 1, x, y, hxy => by
      simp only [fullV]
      congr 1
      funext i
      exact fullV_congr h _ _ (fun δ hδ => hxy (i :: δ) (by simp [hδ]))

private lemma psiK_real {n : ℕ} (q : Fin (n + 1) → ℝ) :
    psiK (n := n) (𝕜 := ℝ) q = SCAng.fwdV (lamc (n + 1)) q := by
  simp [psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id]

private lemma fullV_occ {n : ℕ} :
    ∀ (h : ℕ) (T : PTree n) (σ : Pos n → ℝ) (v : Pos n) (s : PTree n),
      T.sub v = some s → h ≤ s.mn →
      fullV (𝕜 := ℝ) h (fun δ => Bridge.occ T σ (v ++ δ)) = Bridge.occ T σ v
  | 0, T, σ, v, _, _, _ => by simp [fullV]
  | h + 1, T, σ, v, s, hsub, hmn => by
      obtain ⟨c, rfl⟩ := mn_pos_iff.1 (by omega : 1 ≤ s.mn)
      rw [Bridge.occ_node hsub]
      simp only [fullV, psiK_real]
      congr 1
      funext i
      have hsubi : T.sub (v ++ [i]) = some (c i) := by
        rw [sub_append _ _ hsub, sub_cons, sub_nil]
      have hmni : h ≤ (c i).mn := by
        have := mn_node_le c i
        omega
      have ih := fullV_occ h T σ (v ++ [i]) (c i) hsubi hmni
      simpa only [List.append_assoc, List.singleton_append] using ih

private lemma sub_cutAt_self {n : ℕ} :
    ∀ (T : PTree n) (a : Pos n) (s : PTree n),
      T.sub a = some s → (cutAt T a).sub a = some .leaf
  | _, [], _, _ => by simp [cutAt]
  | .leaf, _ :: _, _, h => by simp [PTree.sub] at h
  | .node c, i :: p, s, h => by
      simp only [cutAt, PTree.sub, ↓reduceIte]
      exact sub_cutAt_self (c i) p s h

private lemma mn_cutAt_ge {n : ℕ} :
    ∀ (T : PTree n) (p : Pos n) (k : ℕ),
      k ≤ T.mn → k ≤ p.length → k ≤ (cutAt T p).mn
  | _, [], k, _, hp => by simp at hp; omega
  | .leaf, _ :: _, k, hmn, _ => by simp at hmn; omega
  | .node c, i :: q, 0, _, _ => Nat.zero_le _
  | .node c, i :: q, k + 1, hmn, hp => by
      simp only [cutAt]
      have hstep : ∀ j : Fin (n + 1), k ≤ (if j = i then cutAt (c j) q else c j).mn := by
        intro j
        have hcj : k ≤ (c j).mn := by
          have := mn_node_le c j
          omega
        split_ifs with hji
        · exact mn_cutAt_ge (c j) q k hcj (by simp at hp; omega)
        · exact hcj
      have := le_mn_node hstep
      omega

private lemma sub_cutAt_of_not_prefix {n : ℕ} :
    ∀ (T : PTree n) (a v : Pos n) {s : PTree n},
      ¬ (a <+: v) → T.sub v = some s →
      (cutAt T a).sub v = some s ∨
        ∃ p : Pos n, a = v ++ p ∧ (cutAt T a).sub v = some (cutAt s p)
  | T, a, [], s, _, hsub => by
      rw [sub_nil] at hsub
      cases hsub
      exact Or.inr ⟨a, rfl, sub_nil _⟩
  | .leaf, _, _ :: _, _, _, hsub => by simp [PTree.sub] at hsub
  | .node c, [], i :: v', _, hnp, _ => False.elim (hnp (List.nil_prefix))
  | .node c, j :: a', i :: v', s, hnp, hsub => by
      simp only [cutAt, PTree.sub] at hsub ⊢
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hnp' : ¬ (a' <+: v') := fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases sub_cutAt_of_not_prefix (c i) a' v' hnp' hsub with h | ⟨p, rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, rfl, h⟩
      · rw [if_neg hij]
        exact Or.inl hsub

private lemma tvO_self {n : ℕ} {L : ℕ} {T : PTree n} {isReg : Pos n → Bool}
    {σs : Pos n → Bool} {a : Pos n} {pa : ℝ}
    (hPieces : PiecesOK L T isReg) (hReach : Reach L isReg a) :
    tvO T σs a pa a = pa := by
  rcases hReach with ⟨m, hm, halen, hreg⟩
  have hkm : m - 1 < m := by omega
  obtain ⟨sr, hsr, hmn⟩ := hPieces (a.take ((m - 1) * L)) (hreg (m - 1) hkm)
  set p := a.drop ((m - 1) * L)
  have hplen : p.length = L := by
    have hmul : (m - 1) * L + L = m * L := by
      cases m with
      | zero => omega
      | succ m' => simp [Nat.succ_mul]
    simp only [p, List.length_drop, halen]
    omega
  obtain ⟨sa, hsa, -⟩ := sub_of_le_mn (t := sr) p (by omega)
  have hsuba : T.sub a = some sa := by
    have haeq : a.take ((m - 1) * L) ++ p = a := List.take_append_drop _ _
    rw [← haeq, sub_append _ _ hsr]
    exact hsa
  have hcut := sub_cutAt_self T a sa hsuba
  unfold tvO Bridge.occ
  rw [hcut]
  simp [Bridge.val]

private lemma notBelowOv_append_shell {n : ℕ} {L : ℕ} {a v s : Pos n} {pa : ℝ}
    (hL : 1 ≤ L) (hnb : NotBelowOv (some (a, pa)) v) (hva : v ≠ a)
    (hLv : L ∣ v.length) (hLa : L ∣ a.length) (hs : s.length = L) :
    NotBelowOv (some (a, pa)) (v ++ s) := by
  intro a' pa' hEq ⟨hpref, hne⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl⟩
  rcases hpref with ⟨t, ht⟩
  have htne : t ≠ [] := by
    intro ht0
    subst ht0
    simp at ht
    exact hne ht
  have halt : a.length < v.length + L := by
    have htpos : 0 < t.length := List.length_pos_of_ne_nil htne
    have hlen : a.length + t.length = v.length + L := by
      have := congrArg List.length ht
      simp [hs] at this
      exact this
    omega
  rcases hLv with ⟨kv, hkv⟩
  rcases hLa with ⟨ka, hka⟩
  have hle : a.length ≤ v.length := by
    have hlt' : ka < kv + 1 := by
      have : L * ka < L * (kv + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      exact Nat.lt_of_mul_lt_mul_left this
    have hk : ka ≤ kv := by omega
    rw [hka, hkv]
    exact Nat.mul_le_mul_left L hk
  have hav : a <+: v := by
    have htake : a = v.take a.length := by
      calc a = (a ++ t).take a.length := by simp
        _ = (v ++ s).take a.length := by rw [ht]
        _ = v.take a.length := List.take_append_of_le_length hle
    rw [htake]
    exact List.take_prefix _ _
  exact hnb a pa rfl ⟨hav, hva.symm⟩

private lemma z4fAux_no_stop {n : ℕ} (hK1r : IfK1OfReal n) {L b : ℕ} (hL : 1 ≤ L)
    (T0 : PTree n) (st σs : Pos n → Bool) (ov : Option (Pos n × ℝ))
    (hov : OvOK L b T0 (fun _ => false) ov)
    (hPieces : PiecesOK L (promAt T0 st) (isRegOf L b T0 (fun _ => false)))
    (w : ℂ) :
    ∀ (fuel : ℕ) (v : Pos n), NotBelowOv ov v →
      z4fAux L b T0 (fun _ => false) st ov σs w fuel v = (tf (promAt T0 st) σs ov v : ℂ)
  | 0, v, _ => by
      simp [z4fAux, actT, shortAt_false]
  | fuel + 1, v, hnb => by
      have hact : actT b T0 (fun _ => false) st = promAt T0 st := by
        simp [actT, shortAt_false]
      cases ov with
      | none =>
          simp only [z4fAux, hact]
          by_cases hreg : isRegOf L b T0 (fun _ => false) v = true
          · rw [if_pos hreg]
            have hstep :
                fullV (𝕜 := ℂ) L
                  (fun s => z4fAux L b T0 (fun _ => false) st none σs w fuel (v ++ s)) =
                (tf (promAt T0 st) σs none v : ℂ) := by
              have hfun :
                  (fun s => z4fAux L b T0 (fun _ => false) st none σs w fuel (v ++ s)) =
                  (fun s => (tf (promAt T0 st) σs none (v ++ s) : ℂ)) := by
                funext s
                exact z4fAux_no_stop hK1r hL T0 st σs none hov hPieces w fuel (v ++ s)
                  (fun _ _ h => by cases h)
              rw [hfun, (hK1r L _).1]
              obtain ⟨s₀, hs₀, hmn⟩ := hPieces v hreg
              exact congrArg (fun r : ℝ => (r : ℂ))
                (fullV_occ L (promAt T0 st) (sp σs) v s₀ hs₀ (by omega))
            rw [hstep]
            ring
          · rw [if_neg hreg]
      | some x =>
          rcases x with ⟨a, pa⟩
          obtain ⟨_, hReach⟩ := hov a pa rfl
          simp only [z4fAux, hact]
          by_cases hva : v = a
          · rw [if_pos hva]
            subst hva
            exact (congrArg (fun r : ℝ => (r : ℂ)) (tvO_self hPieces hReach)).symm
          · rw [if_neg hva]
            by_cases hreg : isRegOf L b T0 (fun _ => false) v = true
            · rw [if_pos hreg]
              have hLv : L ∣ v.length := isRegOf_dvd_length hreg
              have hLa : L ∣ a.length := by
                rcases hReach with ⟨m, _, hm, _⟩
                exact ⟨m, by rw [hm, mul_comm]⟩
              have hcongr :
                  fullV (𝕜 := ℂ) L
                    (fun s => z4fAux L b T0 (fun _ => false) st (some (a, pa)) σs w fuel (v ++ s)) =
                  fullV (𝕜 := ℂ) L
                    (fun s => (tf (promAt T0 st) σs (some (a, pa)) (v ++ s) : ℂ)) := by
                refine fullV_congr L _ _ (fun s hs => ?_)
                exact z4fAux_no_stop hK1r hL T0 st σs (some (a, pa)) hov hPieces w fuel (v ++ s)
                  (notBelowOv_append_shell hL hnb hva hLv hLa hs)
              have hnp : ¬ (a <+: v) := fun hp => hnb a pa rfl ⟨hp, fun h => hva h.symm⟩
              obtain ⟨s₀, hs₀, hmn₀⟩ := hPieces v hreg
              have hcutSub : ∃ s', (cutAt (promAt T0 st) a).sub v = some s' ∧ L ≤ s'.mn := by
                rcases sub_cutAt_of_not_prefix (promAt T0 st) a v hnp hs₀ with h | ⟨p, ha, h⟩
                · exact ⟨s₀, h, by omega⟩
                · have hpne : p ≠ [] := by
                    intro hp0
                    subst hp0
                    simp at ha
                    exact hva ha.symm
                  have hLp : L ∣ p.length := by
                    have hlen : a.length = v.length + p.length := by
                      rw [ha, List.length_append]
                    exact (Nat.dvd_add_right hLv).mp (by rwa [← hlen])
                  have hLple : L ≤ p.length :=
                    Nat.le_of_dvd (List.length_pos_of_ne_nil hpne) hLp
                  exact ⟨cutAt s₀ p, h, mn_cutAt_ge s₀ p L (by omega) hLple⟩
              rcases hcutSub with ⟨s', hs', hmns'⟩
              have hstep :
                  fullV (𝕜 := ℂ) L
                    (fun s => z4fAux L b T0 (fun _ => false) st (some (a, pa)) σs w fuel (v ++ s)) =
                  (tf (promAt T0 st) σs (some (a, pa)) v : ℂ) := by
                rw [hcongr, (hK1r L _).1]
                exact congrArg (fun r : ℝ => (r : ℂ))
                  (fullV_occ L (cutAt (promAt T0 st) a)
                    (fun δ => if δ = a then pa else sp σs δ) v s' hs' hmns')
              rw [hstep]
              ring
            · rw [if_neg hreg]

/-- Proof of node `z4_no_stop` (`proof/shortening.md:40, 161`). -/
theorem z4_no_stop_proof (n : ℕ) : Z4NoStopStmt n := by
  intro _ hK1r hLayout L b T0 st σs ov hL hb hov w v hnb
  have hStop : StopOK L b T0 (fun _ => false) := by
    intro r hr
    simp at hr
  have hPieces : PiecesOK L (promAt T0 st) (isRegOf L b T0 (fun _ => false)) := by
    simpa [actT, shortAt_false] using hLayout hL hb T0 (fun _ => false) hStop st
  exact z4fAux_no_stop hK1r hL T0 st σs ov hov hPieces w (T0.mx + 1) v hnb

end CritFPTAS.SCShort
