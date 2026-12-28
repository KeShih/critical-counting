import CritFPTAS.SCProjLayout
import CritFPTAS.SCProjN_k4c_reach

noncomputable section

namespace CritFPTAS.SC.Proj.N

open Finset CritFPTAS.Probe2Layout CritFPTAS.Probe2Layout.PTree CritFPTAS.SCAn.Poisson
open CritFPTAS.SC.Proj

variable {n : ℕ}

private lemma exists_node_of_tv_recur (hd : 2 ≤ n + 1) {T : PTree n} {σ : Pos n → Bool}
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

private lemma sub_cutAt_node_k5 {T : PTree n} {r a : Pos n} {c : Fin (n + 1) → PTree n}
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

private lemma occ_cutAt_eq_of_incomp {T : PTree n} {base : Pos n → ℝ} {a r : Pos n} {pa : ℝ}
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

private lemma sub_cutAt_self_k5 {T s : PTree n} {a : Pos n} (ha : T.sub a = some s) :
    (cutAt T a).sub a = some leaf := by
  induction T generalizing a s with
  | leaf => cases a <;> simp_all [PTree.sub, cutAt]
  | node c ih =>
      cases a with
      | nil => rfl
      | cons i a =>
          rw [sub_cons] at ha
          simpa [cutAt, sub_cons] using ih i ha

/-- Proof of `K5-CHAIN` (`SCProjK5Chain.lean:395`), using the earlier post-shortening layout interface. -/
theorem k5_chain_proof
    (hlayout : ∀ (hd : 2 ≤ n + 1) {L b m : ℕ} (hL : 1 ≤ L) (hm : 0 < m) (T0 : PTree n)
      (stopped : Pos n → Bool) (hstop : StopOK L b T0 stopped) (st : Pos n → Bool)
      (J : ℕ → Fin (n + 1))
      (hreg : ∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ IsRegular L b s)
      (hns : ∀ j < m, stopped (K5.node J (j * L)) = false) (σ : Pos n → Bool),
      (∀ k < m * L, tv (actT b T0 stopped st) σ (K5.node J k) =
          SCAng.fwdV (lamc (n + 1)) (fun i => tv (actT b T0 stopped st) σ (K5.node J k ++ [i]))) ∧
        (∀ k < m * L, ∀ i, i ≠ J k →
          SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J k ++ [i] ++ δ))) ∧
        SCAng.IsCritOccTree (n + 1) b (fun δ => tv (actT b T0 stopped st) σ (K5.node J (m * L) ++ δ)))
    (hd : 2 ≤ n + 1) :
    ∀ α : ℝ, α < 1 → ∃ (C : ℝ) (b₀ : ℕ), 0 ≤ C ∧ 1 ≤ b₀ ∧ ∀ b : ℕ, b₀ ≤ b →
      ∀ (L Bbuf : ℕ), 1 ≤ L → ∀ (ω : ℝ) (g : ℕ) (T0 : PTree n) (stopped : Pos n → Bool),
        StopOK L b T0 stopped → ∀ (st : Pos n → Bool) (J : ℕ → Fin (n + 1)) (σ : Pos n → Bool),
        Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .c →
        |tv (actT b T0 stopped st) σ [] -
            tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []| ≤
          C / Real.sqrt b * dpow n (α * (la L (lamK ω g Bbuf) : ℝ)) := by
  intro α hα
  obtain ⟨C, hC, b₀, hb₀, hchain⟩ := K5.k5_tree_chain_hat hd hα
  refine ⟨C, b₀, hC, hb₀, fun b hb L Bbuf hL ω g T0 stopped hstop st J σ hc => ?_⟩
  let lA := la L (lamK ω g Bbuf)
  obtain ⟨m, hm, halen, -⟩ := k4c_reach_proof hL hc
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
  have hreg : ∀ j < m, ∃ s, T0.sub (K5.node J (j * L)) = some s ∧ IsRegular L b s := by
    intro j hj
    have hnr : ¬Phi.K4.notRegAt L b T0 J j := by
      intro h
      have hjm : j ≤ lA / L := by
        rw [hlAm]
        exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_right L hj.le)
      exact hbc (Or.inl ⟨j, hjm, h⟩)
    cases hs : T0.sub (Phi.K4.chainPath J (j * L)) with
    | none => simp [Phi.K4.notRegAt, hs] at hnr
    | some s =>
        refine ⟨s, hs, ?_⟩
        simp only [Phi.K4.notRegAt, hs, not_lt] at hnr
        exact hnr
  have hns : ∀ j < m, stopped (K5.node J (j * L)) = false := by
    intro j hj
    apply Bool.eq_false_iff.mpr
    intro hst
    have hjm : j ≤ lA / L := by
      rw [hlAm]
      exact (Nat.le_div_iff_mul_le (by omega)).2 (Nat.mul_le_mul_right L hj.le)
    have hdc : ∃ k ≤ lA / L, stopped (Phi.K4.chainPath J (k * L)) = true :=
      ⟨j, hjm, hst⟩
    have heq : Phi.K4.k4case2 L b Bbuf ω g T0 J (fun p => stopped p = true) = .d := by
      simp [Phi.K4.k4case2, lA, hlA0, hbc, hdc]
    rw [hc] at heq
    contradiction
  obtain ⟨hq, hside, hbot⟩ := hlayout hd hL hm T0 stopped hstop st J hreg hns σ
  have hq' : ∀ k < m * L,
      tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) (K5.node J k) =
        SCAng.fwdV (lamc (n + 1)) (fun i =>
          tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) (K5.node J k ++ [i])) := by
    intro k hk
    obtain ⟨c, hr⟩ := exists_node_of_tv_recur hd (hq k hk)
    have hne : K5.node J k ≠ k4a L Bbuf ω g J := by
      rw [ha]
      intro heq
      have hlen := congrArg List.length heq
      simp only [Bridge.node_length] at hlen
      omega
    have har : ¬k4a L Bbuf ω g J <+: K5.node J k := by
      rw [ha]
      intro hp
      have hlen := hp.length_le
      simp only [Bridge.node_length] at hlen
      omega
    obtain ⟨c', hc'⟩ := sub_cutAt_node_k5 hr hne har
    simpa only [tvO] using (Bridge.occ_node (σ := fun δ =>
      if δ = k4a L Bbuf ω g J then pN n else sp σ δ) hc')
  have hagree : ∀ k < m * L, ∀ i, i ≠ J k →
      tv (actT b T0 stopped st) σ (K5.node J k ++ [i]) =
        tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) (K5.node J k ++ [i]) := by
    intro k hk i hi
    have hra : ¬K5.node J k ++ [i] <+: k4a L Bbuf ω g J := by
      rw [ha]
      intro hp
      have heq : K5.node J k ++ [i] = K5.node J (k + 1) := by
        rw [List.prefix_iff_eq_take.mp hp]
        simp only [List.length_append, Bridge.node_length, List.length_singleton]
        rw [Bridge.node_take J (by omega : k + 1 ≤ m * L)]
      rw [K5.node_succ] at heq
      have hsing : [i] = [J k] := List.append_cancel_left heq
      exact hi (by simpa using hsing)
    have har : ¬k4a L Bbuf ω g J <+: K5.node J k ++ [i] := by
      rw [ha]
      intro hp
      have hlen := hp.length_le
      simp only [List.length_append, Bridge.node_length, List.length_singleton] at hlen
      have heqLen : m * L = k + 1 := by omega
      have heq : K5.node J (m * L) = K5.node J k ++ [i] :=
        hp.eq_of_length (by simp [Bridge.node_length, heqLen])
      rw [heqLen, K5.node_succ] at heq
      have hsing : [J k] = [i] := List.append_cancel_left heq
      exact hi (by simpa using hsing.symm)
    exact (occ_cutAt_eq_of_incomp (pa := pN n) hra har).symm
  have hbotrec : tv (actT b T0 stopped st) σ (K5.node J (m * L)) =
      SCAng.fwdV (lamc (n + 1)) (fun i =>
        tv (actT b T0 stopped st) σ (K5.node J (m * L) ++ [i])) := by
    simpa using hbot.recur [] (by simp; omega)
  obtain ⟨c, hc⟩ := exists_node_of_tv_recur hd hbotrec
  have hcut := sub_cutAt_self_k5 hc
  have hhat : tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n)
      (K5.node J (m * L)) = 1 / ((n + 1 : ℕ) : ℝ) := by
    rw [ha]
    unfold tvO Bridge.occ
    rw [hcut]
    simp [Bridge.val, pN]
  have key := hchain b hb (m * L) J (tv (actT b T0 stopped st) σ)
    (tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n))
    hq hq' hside hagree hbot hhat
  change |tv (actT b T0 stopped st) σ [] -
    tvO (actT b T0 stopped st) σ (k4a L Bbuf ω g J) (pN n) []| ≤
      C / Real.sqrt b * dpow n (α * (lA : ℝ))
  simpa only [hlAm, dpow] using key

end CritFPTAS.SC.Proj.N
