import CritFPTAS.SCProjDefs
import CritFPTAS.SCProjLayout

/-!
Proof of `SHELL-SAND` (`SCProjNodes.lean:396`), using the regular-shell and sandwich APIs.
-/

noncomputable section
namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

private lemma mem_pathsLen_sand :
    ∀ (k : ℕ) (p : Pos n), p ∈ SC.Phi.Layout2.pathsLen (n := n) k ↔ p.length = k
  | 0, [] => by simp [SC.Phi.Layout2.pathsLen]
  | 0, _ :: _ => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, [] => by simp [SC.Phi.Layout2.pathsLen]
  | k + 1, i :: p => by
      simp only [SC.Phi.Layout2.pathsLen, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro ⟨j, q, hq, rfl, rfl⟩
        have := (mem_pathsLen_sand k q).mp hq
        omega
      · intro hl
        exact ⟨i, p, (mem_pathsLen_sand k p).mpr (by omega), rfl, rfl⟩

private lemma layoutAux_dvd_length_sand (L b : ℕ) :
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
              rw [List.length_append, (mem_pathsLen_sand L q).mp hq]
              exact dvd_add dvd_rfl (layoutAux_dvd_length_sand L b f s q' k' hq')
      · simp only [List.mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, -⟩
        exact dvd_zero L

private lemma chainPath_take_sand (J : ℕ → Fin (n + 1)) {k l : ℕ} (h : k ≤ l) :
    (SC.Phi.K4.chainPath J l).take k = SC.Phi.K4.chainPath J k := by
  simp only [SC.Phi.K4.chainPath]
  rw [← List.map_take, List.take_range, min_eq_left h]

private lemma eq_chainPath_of_prefix_sand {L : ℕ} (hL : 1 ≤ L) {r : Pos n}
    {J : ℕ → Fin (n + 1)} {k : ℕ} (hd : L ∣ r.length)
    (hr : r <+: SC.Phi.K4.chainPath J (k * L)) :
    ∃ j ≤ k, r = SC.Phi.K4.chainPath J (j * L) := by
  obtain ⟨j, hj⟩ := hd
  have hlen := hr.length_le
  have hlen' : j * L ≤ k * L := by
    simp only [SC.Phi.K4.chainPath, List.length_map, List.length_range] at hlen
    rw [hj, Nat.mul_comm L j] at hlen
    exact hlen
  have hjk : j ≤ k := le_of_mul_le_mul_right hlen' (by omega)
  refine ⟨j, hjk, ?_⟩
  rw [List.prefix_iff_eq_take.mp hr, hj, Nat.mul_comm L j]
  exact chainPath_take_sand J (Nat.mul_le_mul_right L hjk)

private lemma sub_shortAt_of_no_strict_stop_sand (b : ℕ) :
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
      have ih := sub_shortAt_of_no_strict_stop_sand b v' (c i) (fun δ => st (i :: δ)) hsub
        (fun u hu hne => hno (i :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)
          (fun hEq => hne (List.cons.inj hEq).2))
      simpa only [List.cons_append] using ih

private lemma mn_shortAt_ge_sand (b : ℕ) :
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
          have h2 := mn_shortAt_ge_sand b (c i) (fun δ => st (i :: δ))
          omega
        have := le_mn_node hchild
        omega

private lemma mn_shortAt_of_no_stop_lt_sand (b : ℕ) :
    ∀ (L : ℕ) (T : PTree n) (st : Pos n → Bool),
      (∀ p : Pos n, p.length < L → st p = false) →
      min T.mn (L + b + 1) ≤ (shortAt b T st).mn
  | 0, T, st, _ => by simpa using mn_shortAt_ge_sand b T st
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
        have h2 := mn_shortAt_of_no_stop_lt_sand b L (c i) (fun δ => st (i :: δ))
          (fun p hp => hno (i :: p) (by simp; omega))
        omega
      have := le_mn_node hchild
      omega

private lemma prom_promAt_sand : ∀ (T : PTree n) (st : Pos n → Bool), Prom T (promAt T st)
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
      · exact Prom.node c _ (fun i => prom_promAt_sand (c i) (fun δ => st (i :: δ)))

private lemma sp_mem_sand (σ : Pos n → Bool) (γ : Pos n) : 0 ≤ sp σ γ ∧ sp σ γ ≤ 1 := by
  cases h : σ γ <;> simp [sp, bv, h]

private lemma val_cutAt_mem_sand (hd : 2 ≤ n + 1) {pa : ℝ}
    (hpa : ∀ {b : ℕ}, 1 ≤ b → pa ∈ SCAng.sandI (n + 1) b) :
    ∀ (b : ℕ) (T : PTree n) (a : Pos n) (base : Pos n → ℝ),
      1 ≤ b → NoPinBelow b T → (∀ γ, 0 ≤ base γ ∧ base γ ≤ 1) → base a = pa →
      Bridge.val (cutAt T a) base ∈ SCAng.sandI (n + 1) b := by
  intro b
  induction b with
  | zero => intros; omega
  | succ b ih =>
      intro T a base hb hnb hbase hbasea
      cases T with
      | leaf =>
          cases a with
          | nil => simpa [cutAt, Bridge.val, hbasea] using hpa hb
          | cons i a =>
              have := (noPinBelow_iff (b + 1) (.leaf : PTree n)).1 hnb
              simp at this
      | node c =>
          cases a with
          | nil => simpa [cutAt, Bridge.val, hbasea] using hpa hb
          | cons j a =>
              by_cases hb0 : b = 0
              · subst b
                simp only [cutAt, Bridge.val]
                have hm := SCAng.fwdV_mem_uIcc hd ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
                  (q := fun i => Bridge.val (if i = j then cutAt (c i) a else c i)
                    (fun δ => base (i :: δ))) (fun i => by
                      rw [Set.uIcc_of_le zero_le_one]
                      exact Bridge.val_mem hd _ _ (fun δ => hbase _))
                rw [SCAng.fwd_one hd] at hm
                simpa only [SCAng.sandI_one, Set.uIcc_comm, Nat.zero_add] using hm
              · have hb1 : 1 ≤ b := by omega
                have hnbi : ∀ i, NoPinBelow b (c i) := by
                  intro i
                  apply (noPinBelow_iff b (c i)).2
                  have hr := (noPinBelow_iff (b + 1) (node c)).1 hnb
                  have hi := mn_node_le c i
                  omega
                simp only [cutAt, Bridge.val]
                have hm := SCAng.fwdV_mem_uIcc hd (SCAng.iter_mem hd b)
                  (SCAng.iter_mem hd (b - 1))
                  (q := fun i => Bridge.val (if i = j then cutAt (c i) a else c i)
                    (fun δ => base (i :: δ))) (fun i => by
                      by_cases hij : i = j
                      · subst i
                        simp only [if_pos rfl]
                        apply ih (c j) a (fun δ => base (j :: δ)) hb1 (hnbi j)
                          (fun δ => hbase _) hbasea
                      · simp only [if_neg hij]
                        have hc := Bridge.isCritOccTree_of_noPinBelow hd (hnbi i)
                          (fun δ => hbase (i :: δ))
                        have hs := SCAng.sand_mem hd hb1 hc
                        simpa [Bridge.occ, SCAng.sandI] using hs)
                rw [SCAng.iter_succ' b, SCAng.iter_succ' (b - 1),
                  Nat.sub_add_cancel hb1] at hm
                simpa only [SCAng.sandI_succ] using hm

private lemma sub_cutAt_of_not_prefix_sand {n : ℕ} :
    ∀ (T : PTree n) (a v : Pos n) {s : PTree n},
      ¬ (a <+: v) → T.sub v = some s →
      (cutAt T a).sub v = some s ∨
        ∃ p : Pos n, a = v ++ p ∧ (cutAt T a).sub v = some (cutAt s p)
  | T, a, [], s, _, hsub => by
      rw [sub_nil] at hsub
      cases hsub
      exact Or.inr ⟨a, rfl, sub_nil _⟩
  | .leaf, _, _ :: _, _, _, hsub => by simp [PTree.sub] at hsub
  | .node c, [], i :: v', _, hnp, _ => False.elim (hnp List.nil_prefix)
  | .node c, j :: a', i :: v', s, hnp, hsub => by
      simp only [cutAt, PTree.sub] at hsub ⊢
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl]
        have hnp' : ¬ (a' <+: v') := fun h => hnp (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        rcases sub_cutAt_of_not_prefix_sand (c i) a' v' hnp' hsub with h | ⟨p, rfl, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨p, rfl, h⟩
      · rw [if_neg hij]
        exact Or.inl hsub

private lemma sub_cutAt_self_sand {T s : PTree n} {a : Pos n} (ha : T.sub a = some s) :
    (cutAt T a).sub a = some leaf := by
  induction T generalizing a s with
  | leaf => cases a <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
      cases a with
      | nil => rfl
      | cons i a =>
          rw [sub_cons] at ha
          simpa [cutAt, sub_cons] using ih i ha

/-- Frozen `SHELL-SAND` statement, proved by the regular shell margin and the critical sandwich. -/
theorem shell_in_sand_proof (hd : 2 ≤ n + 1) {L b Bbuf : ℕ} (hL : 1 ≤ L) (hb : 1 ≤ b) {ω : ℝ} {g : ℕ}
    {T0 : PTree n} {stopped : Pos n → Bool} (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
    {J : ℕ → Fin (n + 1)}
    (hc : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c) (σ : Pos n → Bool) :
    ∀ k < la L (lamK ω g Bbuf) / L, ∀ s ∈ leaves (full L : PTree n),
      tf (actT b T0 stopped st) σ (some (k4a L Bbuf ω g J, pN n)) (Phi.K4.chainPath J (k * L) ++ s) ∈
        SCAng.sandI (n + 1) b := by
  let lA := la L (lamK ω g Bbuf)
  have hlA0 : lA ≠ 0 := by
    have h := Phi.K4.k4case2_pos (stopped := fun p => stopped p = true) (by rw [hc]; decide)
    simpa only [lA] using h
  have hbc : ¬((∃ k ≤ lA / L, Phi.K4.notRegAt L b T0 J k) ∨
      (∃ j ≤ lA, Phi.K4.exitsAt T0 J j)) := by
    intro hbad
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .b := by
      simp [Phi.K4.k4case2, lA, hlA0, hbad]
    rw [hc] at heq
    contradiction
  have hdc : ¬∃ k ≤ lA / L, stopped (Phi.K4.chainPath J (k * L)) = true := by
    intro hbad
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d := by
      simp [Phi.K4.k4case2, lA, hlA0, hbc, hbad]
    rw [hc] at heq
    contradiction
  have hnreg : ∀ k ≤ lA / L, ¬Phi.K4.notRegAt L b T0 J k := by
    intro k hk hnr
    exact hbc (Or.inl ⟨k, hk, hnr⟩)
  have hnstop : ∀ k ≤ lA / L, stopped (Phi.K4.chainPath J (k * L)) = false := by
    intro k hk
    apply Bool.eq_false_iff.mpr
    intro hst
    exact hdc ⟨k, hk, hst⟩
  have hsubreg : ∀ k ≤ lA / L, ∃ s, T0.sub (Phi.K4.chainPath J (k * L)) = some s ∧
      L + b + 2 ≤ s.mn := by
    intro k hk
    have hnr := hnreg k hk
    cases hs : T0.sub (Phi.K4.chainPath J (k * L)) with
    | none => simp [Phi.K4.notRegAt, hs] at hnr
    | some s =>
        have hmn : L + b + 2 ≤ s.mn := by
          simp only [Phi.K4.notRegAt, hs, not_lt] at hnr
          exact hnr
        exact ⟨s, rfl, hmn⟩
  intro k hk s hs
  have hsL : s.length = L := (mem_leaves_full L s).1 hs
  obtain ⟨sr, hsr, hsrmn⟩ := hsubreg k hk.le
  have hrstop : stopped (Phi.K4.chainPath J (k * L)) = false := hnstop k hk.le
  have hrlen : (Phi.K4.chainPath J (k * L)).length = k * L := by
    simp [Phi.K4.chainPath]
  have hrdvd : L ∣ (Phi.K4.chainPath J (k * L)).length := ⟨k, by rw [hrlen, Nat.mul_comm]⟩
  have hnpre : ∀ u : Pos n, u <+: Phi.K4.chainPath J (k * L) →
      u ≠ Phi.K4.chainPath J (k * L) → stopped u = false := by
    intro u hu hune
    cases hst : stopped u with
    | false => rfl
    | true =>
        exfalso
        have hdvd := layoutAux_dvd_length_sand L b T0.mx T0 u .regular (hstop u hst).2
        obtain ⟨j, hjk, rfl⟩ := eq_chainPath_of_prefix_sand hL hdvd hu
        rw [hnstop j (hjk.trans hk.le)] at hst
        exact Bool.false_ne_true hst
  have hsubshort : (shortAt b T0 stopped).sub (Phi.K4.chainPath J (k * L)) =
      some (shortAt b sr (fun δ => stopped (Phi.K4.chainPath J (k * L) ++ δ))) :=
    sub_shortAt_of_no_strict_stop_sand b _ T0 stopped hsr hnpre
  have hno : ∀ p : Pos n, p.length < L →
      stopped (Phi.K4.chainPath J (k * L) ++ p) = false := by
    intro p hp
    cases hstp : stopped (Phi.K4.chainPath J (k * L) ++ p) with
    | false => rfl
    | true =>
        exfalso
        by_cases hp0 : p = []
        · subst p
          simp only [List.append_nil, hrstop, Bool.false_eq_true] at hstp
        · have hdvd := layoutAux_dvd_length_sand L b T0.mx T0
            (Phi.K4.chainPath J (k * L) ++ p) .regular
            (hstop (Phi.K4.chainPath J (k * L) ++ p) hstp).2
          rw [List.length_append] at hdvd
          have hpdvd : L ∣ p.length := (Nat.dvd_add_right hrdvd).mp hdvd
          have hppos : 0 < p.length := List.length_pos_of_ne_nil hp0
          have := Nat.le_of_dvd hppos hpdvd
          omega
  have hshortmn : L + b + 1 ≤
      (shortAt b sr (fun δ => stopped (Phi.K4.chainPath J (k * L) ++ δ))).mn := by
    have h := mn_shortAt_of_no_stop_lt_sand b L sr
      (fun δ => stopped (Phi.K4.chainPath J (k * L) ++ δ)) hno
    omega
  have hprefix_T0 : ∀ j ≤ (Phi.K4.chainPath J (k * L)).length,
      ∃ sw, T0.sub ((Phi.K4.chainPath J (k * L)).take j) = some sw ∧ b + 2 ≤ sw.mn := by
    intro j hj
    set q := j / L
    have hqL : q * L ≤ j := Nat.div_mul_le_self j L
    have hqk : q ≤ k := by
      rw [hrlen] at hj
      exact le_of_mul_le_mul_right (hqL.trans hj) (by omega)
    obtain ⟨sq, hsq, hsqmn⟩ := hsubreg q (hqk.trans hk.le)
    have htakeq : (Phi.K4.chainPath J (k * L)).take (q * L) = Phi.K4.chainPath J (q * L) :=
      chainPath_take_sand J (Nat.mul_le_mul_right L hqk)
    set p := ((Phi.K4.chainPath J (k * L)).take j).drop (q * L)
    have hplen : p.length ≤ L := by
      have hmod : j % L < L := Nat.mod_lt j (by omega)
      have hdm : L * q + j % L = j := Nat.div_add_mod j L
      simp only [p, List.length_drop, List.length_take, min_eq_left hj]
      have heq : j - q * L = j % L := (Nat.sub_eq_iff_eq_add hqL).2 (by
        simpa [Nat.add_comm, Nat.mul_comm] using hdm.symm)
      rw [heq]
      exact hmod.le
    obtain ⟨sw, hsw, hswmn⟩ := sub_of_le_mn (t := sq) p (by omega)
    have hconcat : (Phi.K4.chainPath J (k * L)).take (q * L) ++ p =
        (Phi.K4.chainPath J (k * L)).take j := by
      have htake_q : ((Phi.K4.chainPath J (k * L)).take j).take (q * L) =
          (Phi.K4.chainPath J (k * L)).take (q * L) := by
        rw [List.take_take, min_eq_left hqL]
      dsimp only [p]
      rw [← htake_q, List.take_append_drop]
    refine ⟨sw, ?_, by omega⟩
    rw [← hconcat, htakeq, sub_append _ _ hsq]
    exact hsw
  have hprefix_short : ∀ j ≤ (Phi.K4.chainPath J (k * L)).length, ∀ s',
      (shortAt b T0 stopped).sub ((Phi.K4.chainPath J (k * L)).take j) = some s' → 2 ≤ s'.mn := by
    intro j hj s' hs'
    obtain ⟨sw, hsw, hswmn⟩ := hprefix_T0 j hj
    have hno' : ∀ u : Pos n, u <+: (Phi.K4.chainPath J (k * L)).take j →
        u ≠ (Phi.K4.chainPath J (k * L)).take j → stopped u = false := by
      intro u hu hne
      apply hnpre u (hu.trans (List.take_prefix _ _))
      intro hur
      subst u
      apply hne
      have hlen := hu.length_le
      rw [List.length_take, min_eq_left hj] at hlen
      have hjr : j = (Phi.K4.chainPath J (k * L)).length := by omega
      rw [hjr, List.take_length]
    have hsub := sub_shortAt_of_no_strict_stop_sand b _ T0 stopped hsw hno'
    rw [hsub] at hs'
    cases hs'
    have := mn_shortAt_ge_sand b sw
      (fun δ => stopped ((Phi.K4.chainPath J (k * L)).take j ++ δ))
    omega
  obtain ⟨s₂, hs₂, hp₂⟩ := Bridge.prom_sub (Phi.K4.chainPath J (k * L))
    (prom_promAt_sand (shortAt b T0 stopped) st) hsubshort hprefix_short
  have hs₂mn : L + b ≤ s₂.mn := by
    have := mn_le_prom hp₂
    omega
  obtain ⟨sv, hsv, hmsv⟩ := sub_of_le_mn (t := s₂) s (by rw [hsL]; omega)
  have hsub : (actT b T0 stopped st).sub (Phi.K4.chainPath J (k * L) ++ s) = some sv := by
    rw [actT, sub_append _ _ hs₂]
    exact hsv
  have hnb : NoPinBelow b sv := (noPinBelow_iff b sv).2 (by rw [hsL] at hmsv; omega)
  have hcrit := Bridge.isCritOccTree_of_noPinBelow hd hnb
    (fun δ => sp_mem_sand σ (Phi.K4.chainPath J (k * L) ++ s ++ δ))
  have hmem := SCAng.sand_mem hd hb hcrit
  have halen : (k4a L Bbuf ω g J).length = lA := by
    simp only [k4a, Phi.K4.chainPath, List.length_map, List.length_range, lA]
  have hplen : (Phi.K4.chainPath J (k * L) ++ s).length ≤ (k4a L Bbuf ω g J).length := by
    rw [List.length_append, hrlen, hsL, halen]
    have hdvd : L ∣ lA := ⟨⌊(lamK ω g Bbuf - 1) / L⌋₊, rfl⟩
    have heq : lA = (lA / L) * L := (Nat.div_mul_cancel hdvd).symm
    calc
      k * L + L = (k + 1) * L := by ring
      _ ≤ (lA / L) * L := Nat.mul_le_mul_right L hk
      _ = lA := heq.symm
  have hpN0 : 0 ≤ pN n := by unfold pN; positivity
  have hpN1 : pN n ≤ 1 := by
    unfold pN
    have hd' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
    rw [div_le_one (by linarith)]
    linarith
  have hpNsand : ∀ {h : ℕ}, 1 ≤ h → pN n ∈ SCAng.sandI (n + 1) h := by
    intro h hh
    simpa [pN] using SCAng.sand_fixed hd hh
  by_cases hpa : Phi.K4.chainPath J (k * L) ++ s = k4a L Bbuf ω g J
  · have hcut : (cutAt (actT b T0 stopped st) (k4a L Bbuf ω g J)).sub
        (Phi.K4.chainPath J (k * L) ++ s) = some leaf := by
      rw [← hpa]
      exact sub_cutAt_self_sand hsub
    rw [tf, tvO, Bridge.occ, hcut]
    simpa [Bridge.val, hpa] using hpNsand hb
  · have hnap : ¬(k4a L Bbuf ω g J <+: Phi.K4.chainPath J (k * L) ++ s) := by
      intro hap
      have hlen := hap.length_le
      have heq : k4a L Bbuf ω g J = Phi.K4.chainPath J (k * L) ++ s :=
        hap.eq_of_length (by rw [halen] at hlen ⊢; omega)
      exact hpa heq.symm
    rcases sub_cutAt_of_not_prefix_sand (actT b T0 stopped st) (k4a L Bbuf ω g J)
      (Phi.K4.chainPath J (k * L) ++ s) hnap hsub with hcut | ⟨q, haq, hcut⟩
    · rw [tf, tvO, Bridge.occ, hcut]
      have hcrit' := Bridge.isCritOccTree_of_noPinBelow hd hnb
        (σ := fun δ => if Phi.K4.chainPath J (k * L) ++ s ++ δ = k4a L Bbuf ω g J then pN n
          else sp σ (Phi.K4.chainPath J (k * L) ++ s ++ δ)) (fun γ => by
            by_cases hγ : Phi.K4.chainPath J (k * L) ++ s ++ γ = k4a L Bbuf ω g J
            · simp [hγ, hpN0, hpN1]
            · simp only [List.append_assoc] at hγ ⊢
              simp [hγ, sp_mem_sand])
      have hmem' := SCAng.sand_mem hd hb hcrit'
      simpa [Bridge.occ] using hmem'
    · rw [tf, tvO, Bridge.occ, hcut]
      apply val_cutAt_mem_sand hd hpNsand b sv q
        (fun δ => if Phi.K4.chainPath J (k * L) ++ s ++ δ = k4a L Bbuf ω g J then pN n
          else sp σ (Phi.K4.chainPath J (k * L) ++ s ++ δ)) hb hnb
      · intro γ
        by_cases hγ : Phi.K4.chainPath J (k * L) ++ s ++ γ = k4a L Bbuf ω g J
        · simp [hγ, hpN0, hpN1]
        · simp only [List.append_assoc] at hγ ⊢
          simp [hγ, sp_mem_sand]
      · simp [haq]

end CritFPTAS.SC.Proj.N
