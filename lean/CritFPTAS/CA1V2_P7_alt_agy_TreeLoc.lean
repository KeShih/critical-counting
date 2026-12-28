import CritFPTAS.CA1V2_P7_alt_agy_Eval
import CritFPTAS.SCCoverN_proj_vanish
import CritFPTAS.KIDN_unmatched_vanish
import CritFPTAS.SCProjFinal
import CritFPTAS.CompT11
import CritFPTAS.d6phi2N_layoutT0_last_le

/-!
# CA-1 v2, P7 (altAgy). Tree spin locality (`k3Nb_in_declBalls`, `k4U_spin_local`) and vanishing wrappers
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altAgy

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 D8

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Section 2. Tree spin locality (`k3Nb_in_declBalls`, `k4U_spin_local`, `trD_eq_hcD_G`) -/

section TreeLocality
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- Graph distance between `layLab c r` and `layLab c (r ++ u)` in a cut `c` is at most `u.length`. -/
theorem edist_layLab_prefix {u₀ pre : x.V} {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some pre) c)
    {r u : SC.Proj.Pos (d - 1)} {vr vw : x.V}
    (hr : CompT11.layLab c r = some vr) (hw : CompT11.layLab c (r ++ u) = some vw) :
    x.P.GS.edist vr vw ≤ (u.length : ℕ∞) := by
  induction u using List.reverseRecOn generalizing vw with
  | nil =>
    rw [List.append_nil] at hw
    rw [Option.some.inj (hr.symm.trans hw)]; simp
  | append_singleton u' k ih =>
    rw [← List.append_assoc] at hw
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 c hcut.root_mem hw
    obtain ⟨α, i₀, hwα, rfl⟩ := wordOf_dropLast (by simp : (r ++ u') ++ [k] ≠ []) hwδ
    rw [List.dropLast_concat] at hwα
    have hpar_lab : CompT11.layLab c (r ++ u') = some (c.lab α) := by
      simp [CompT11.layLab, hwα]
    have hadj := hcut.adj (α ++ [i₀]) hδ (by simp)
    rw [List.dropLast_concat, hlabδ] at hadj
    have hstep : x.P.GS.edist (c.lab α) vw ≤ 1 :=
      SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj .nil)
    have hpre := ih hpar_lab
    calc x.P.GS.edist vr vw
        ≤ x.P.GS.edist vr (c.lab α) + x.P.GS.edist (c.lab α) vw := SimpleGraph.edist_triangle
      _ ≤ (u'.length : ℕ∞) + 1 := add_le_add hpre hstep
      _ = ((u' ++ [k]).length : ℕ∞) := by simp

/-- Depth bound on every non-regular subtree of `actT` (`promAt (shortAt b T0 sp) st`)
for a `4`-balanced tree `T0` with `StopRootsOK L b T0 sp`. -/
theorem nonreg_subtree_mx_le {L0 b0 : ℕ} (hL : 1 ≤ L0)
    {T0 : Probe2Layout.PTree (d - 1)} (hbal : Probe2Layout.PTree.Balanced 4 T0)
    {sp st : SC.Proj.Pos (d - 1) → Bool} (hstop : SCShort.StopRootsOK L0 b0 T0 sp)
    {r : SC.Proj.Pos (d - 1)} {s : Probe2Layout.PTree (d - 1)}
    (hreach : ∃ k, r.length = k * L0 ∧ ∀ m < k, SC.Proj.isRegOf L0 b0 T0 sp (r.take (m * L0)) = true)
    (hnotreg : SC.Proj.isRegOf L0 b0 T0 sp r = false)
    (hsub : (SC.Proj.actT b0 T0 sp st).sub r = some s) :
    s.mx ≤ Probe2Layout.Blast L0 b0 := by
  -- First note `actT.sub r ≤ (shortAt b0 T0 sp).sub r ≤ T0.sub r` in `mx`
  have hprom_mx : ∀ (t : Probe2Layout.PTree (d - 1)) (st' : SC.Proj.Pos (d - 1) → Bool),
      (SC.Proj.promAt t st').mx ≤ t.mx := by
    intro t; induction t with
    | leaf => intro _; simp [SC.Proj.promAt]
    | node c ih =>
      intro st'; simp only [SC.Proj.promAt]; split_ifs
      · simp [Probe2Layout.PTree.mx]
      · simp only [Probe2Layout.PTree.mx]
        exact Nat.add_le_add_left (Finset.sup_mono_fun fun i _ => ih i _) 1
  have hsub_prom : ∀ (t : Probe2Layout.PTree (d - 1)) (st' : SC.Proj.Pos (d - 1) → Bool)
      (p : SC.Proj.Pos (d - 1)) (s' : Probe2Layout.PTree (d - 1)),
      (SC.Proj.promAt t st').sub p = some s' →
      ∃ t', t.sub p = some t' ∧ s'.mx ≤ t'.mx := by
    intro t st' p; induction p generalizing t st' with
    | nil => intro s' hs; simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at hs; subst hs
             exact ⟨t, Probe2Layout.PTree.sub_nil t, hprom_mx t st'⟩
    | cons k p ih =>
      intro s' hs; cases t with
      | leaf => simp [SC.Proj.promAt, Probe2Layout.PTree.sub] at hs
      | node c =>
        simp only [SC.Proj.promAt] at hs; split_ifs at hs
        · simp [Probe2Layout.PTree.sub] at hs
        · exact ih (c k) (fun δ => st' (k :: δ)) s' hs
  obtain ⟨t_sh, ht_sh, hmx_le⟩ := hsub_prom (SC.Proj.shortAt b0 T0 sp) st r s hsub
  -- Now compare `(shortAt b0 T0 sp).sub r` with `T0.sub r`
  have hshort_sub : ∀ (t : Probe2Layout.PTree (d - 1)) (sp' : SC.Proj.Pos (d - 1) → Bool)
      (p : SC.Proj.Pos (d - 1)) (t' : Probe2Layout.PTree (d - 1)),
      (SC.Proj.shortAt b0 t sp').sub p = some t' →
      (t'.mx ≤ b0 + 1) ∨ (∃ t0, t.sub p = some t0 ∧ t'.mx ≤ t0.mx ∧
        (∀ q, q <+: p → q ≠ p → sp' q = false) ∧ (sp' p = true → t'.mx ≤ b0 + 1)) := by
    intro t sp' p; induction p generalizing t sp' with
    | nil =>
      intro t' ht'
      simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at ht'; subst ht'
      cases t with
      | leaf => right; exact ⟨.leaf, Probe2Layout.PTree.sub_nil _, le_rfl,
          fun _ h1 h2 => absurd (List.eq_nil_of_prefix_nil h1) h2, fun _ => Nat.zero_le _⟩
      | node c =>
        simp only [SC.Proj.shortAt]; split_ifs with hsp0
        · left; exact Probe2Layout.PTree.mx_cap_le _ (b0 + 1)
        · right
          have hsh_mx : ∀ (u : Probe2Layout.PTree (d - 1)) (sp'' : SC.Proj.Pos (d - 1) → Bool),
              (SC.Proj.shortAt b0 u sp'').mx ≤ u.mx := by
            have hcap_self : ∀ (k : ℕ) (u : Probe2Layout.PTree (d - 1)), (Probe2Layout.PTree.cap k u).mx ≤ u.mx := by
              intro k; induction k with
              | zero => intro u; simp [Probe2Layout.PTree.cap, Probe2Layout.PTree.mx]
              | succ k ihk =>
                intro u; cases u with
                | leaf => simp [Probe2Layout.PTree.cap]
                | node c'' =>
                  simp only [Probe2Layout.PTree.cap, Probe2Layout.PTree.mx]
                  exact Nat.add_le_add_left (Finset.sup_mono_fun fun i _ => ihk (c'' i)) 1
            intro u; induction u with
            | leaf => intro _; simp [SC.Proj.shortAt]
            | node c' ih' =>
              intro sp''; simp only [SC.Proj.shortAt]; split_ifs
              · exact hcap_self (b0 + 1) (.node c')
              · simp only [Probe2Layout.PTree.mx]
                exact Nat.add_le_add_left (Finset.sup_mono_fun fun i _ => ih' i _) 1
          refine ⟨.node c, Probe2Layout.PTree.sub_nil _, ?_,
            fun _ h1 h2 => absurd (List.eq_nil_of_prefix_nil h1) h2, fun h => absurd h hsp0⟩
          simp only [Probe2Layout.PTree.mx]
          exact Nat.add_le_add_left (Finset.sup_mono_fun fun i _ => hsh_mx (c i) _) 1
    | cons k p ih =>
      intro t' ht'; cases t with
      | leaf => simp [SC.Proj.shortAt, Probe2Layout.PTree.sub] at ht'
      | node c =>
        simp only [SC.Proj.shortAt] at ht'; split_ifs at ht' with hsp0
        · left
          have hcap : (Probe2Layout.PTree.cap (b0 + 1) (.node c)).mx ≤ b0 + 1 :=
            Probe2Layout.PTree.mx_cap_le _ (b0 + 1)
          have hsub_mx : ∀ (u : Probe2Layout.PTree (d - 1)) (q : SC.Proj.Pos (d - 1)) (v : Probe2Layout.PTree (d - 1)),
              u.sub q = some v → v.mx ≤ u.mx := by
            intro u q; induction q generalizing u with
            | nil => intro v hv; simp at hv; subst hv; exact le_rfl
            | cons j q' ihq =>
              intro v hv; cases u with
              | leaf => simp [Probe2Layout.PTree.sub] at hv
              | node c' =>
                have := ihq (c' j) v hv
                have hle_c : (c' j).mx ≤ (Probe2Layout.PTree.node c').mx := by
                  simp only [Probe2Layout.PTree.mx]
                  exact (Finset.le_sup (f := fun i => (c' i).mx) (mem_univ j)).trans (Nat.le_add_left _ 1)
                exact this.trans hle_c
          exact (hsub_mx _ _ _ ht').trans hcap
        · rcases ih (c k) (fun δ => sp' (k :: δ)) t' ht' with h1 | ⟨t0, ht0, hmx0, hanc, hself⟩
          · exact Or.inl h1
          · refine Or.inr ⟨t0, ht0, hmx0, fun q hqp hqne => ?_, hself⟩
            cases q with
            | nil => cases h0 : sp' [] <;> simp [h0] at hsp0 ⊢
            | cons j q' =>
              obtain ⟨rfl, hqp'⟩ := List.cons_prefix_cons.mp hqp
              exact hanc q' hqp' (fun h => hqne (by rw [h]))
  rcases hshort_sub T0 sp r t_sh ht_sh with h1 | ⟨t0, ht0, hmx0, hanc, hself⟩
  · unfold Probe2Layout.Blast; omega
  · by_cases hspr : sp r = true
    · have := hself hspr; unfold Probe2Layout.Blast; omega
    · -- Neither `r` nor any strict prefix of `r` is stopped; by `hnotreg` and `hreach`, `(r, .last) ∈ layoutT0`!
      have hsprF : sp r = false := by cases h : sp r <;> simp [h] at hspr ⊢
      -- By `hreach`, `r` is in `layoutT0 L0 b0 T0` (as `.regular` or `.last`), and since `r` and all
      -- strict prefixes are unstopped, `isRegOf = false` forces `(r, .last) ∈ layoutT0`!
      have hbal_t0 := Probe2Layout.PTree.Balanced.sub r hbal ht0
      have hmn_lt : t0.mn < L0 + b0 + 2 := by
        by_contra hge; push Not at hge
        -- If `L0 + b0 + 2 ≤ t0.mn`, then `(r, .regular) ∈ layoutT0`, and since no prefix of `r` is stopped,
        -- `(r, .regular) ∈ inheritLayout (layoutT0 L0 b0 T0) sp`, contradicting `hnotreg`!
        obtain ⟨k, hlen, hprev⟩ := hreach
        have hpathsLen : ∀ (n : ℕ) (q : SC.Proj.Pos (d - 1)), q.length = n → q ∈ Layout2.pathsLen n := by
          intro n; induction n with
          | zero => intro q hq; rw [List.eq_nil_of_length_eq_zero hq]; simp [Layout2.pathsLen]
          | succ n ihn =>
            intro q hq; cases q with
            | nil => simp at hq
            | cons a q' =>
              simp only [Layout2.pathsLen, List.mem_flatMap, List.mem_map]
              exact ⟨a, List.mem_finRange a, q', ihn q' (by simpa using hq), rfl⟩
        have hmem_T0 : ∀ (f : ℕ) (t : Probe2Layout.PTree (d - 1)), t.mx ≤ f →
            ∀ (p : SC.Proj.Pos (d - 1)) (s0 : Probe2Layout.PTree (d - 1)) (m0 : ℕ),
              p.length = m0 * L0 → t.sub p = some s0 → L0 + b0 + 2 ≤ s0.mn →
              (∀ j < m0, ∃ sj, t.sub (p.take (j * L0)) = some sj ∧ L0 + b0 + 2 ≤ sj.mn) →
              (p, Probe2Layout.PieceKind.regular) ∈ Layout2.layoutAux L0 b0 f t := by
          intro f; induction f with
          | zero =>
            intro t hmx p s0 m0 hplen hsp hmn _
            cases m0 with
            | zero =>
              have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hplen)
              subst hp0; simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at hsp; subst hsp
              have := Probe2Layout.PTree.mn_le_mx t; omega
            | succ m0' =>
              have hpos : 0 < p.length := by rw [hplen]; nlinarith
              cases p with
              | nil => simp at hpos
              | cons _ _ =>
                cases t with
                | leaf => simp [Probe2Layout.PTree.sub] at hsp
                | node c => simp [Probe2Layout.PTree.mx] at hmx
          | succ f ihf =>
            intro t hmx p s0 m0 hplen hsp hmn hall
            cases m0 with
            | zero =>
              have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hplen)
              subst hp0; simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at hsp; subst hsp
              unfold Layout2.layoutAux; rw [if_pos ⟨hL, hmn⟩]; simp
            | succ m0' =>
              obtain ⟨s0', hs0', hmn0'⟩ := hall 0 (Nat.zero_lt_succ _)
              simp only [Nat.zero_mul, List.take_zero, Probe2Layout.PTree.sub_nil, Option.some.injEq] at hs0'
              subst hs0'
              unfold Layout2.layoutAux; rw [if_pos ⟨hL, hmn0'⟩]
              refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ?_)
              have htakeL : p.take L0 ∈ Layout2.pathsLen L0 :=
                hpathsLen L0 (p.take L0) (List.length_take_of_le (by rw [hplen]; nlinarith))
              refine ⟨p.take L0, htakeL, ?_⟩
              have hp_eq : p = p.take L0 ++ p.drop L0 := (List.take_append_drop L0 p).symm
              have hsub_split : t.sub p = (t.sub (p.take L0)).bind (fun u => u.sub (p.drop L0)) := by
                conv_lhs => rw [hp_eq]
                exact N2.sub_append t (p.take L0) (p.drop L0)
              rw [hsp] at hsub_split
              obtain ⟨u, hu, hdrop⟩ := Option.bind_eq_some_iff.mp hsub_split.symm
              rw [hu]; refine List.mem_map.mpr ⟨(p.drop L0, .regular), ?_, by simp [← hp_eq]⟩
              have humx : u.mx ≤ f := by
                have hlt_u : u.mx + (p.take L0).length ≤ t.mx := by
                  have aux_mx : ∀ (t1 : Probe2Layout.PTree (d - 1)) (q1 : SC.Proj.Pos (d - 1)) (v1 : Probe2Layout.PTree (d - 1)),
                      t1.sub q1 = some v1 → v1.mx + q1.length ≤ t1.mx := by
                    intro t1 q1; induction q1 generalizing t1 with
                    | nil => intro v1 hv1; simp at hv1; subst hv1; simp
                    | cons j q' ihq =>
                      intro v1 hv1; cases t1 with
                      | leaf => simp [Probe2Layout.PTree.sub] at hv1
                      | node c' =>
                        have h1 := ihq (c' j) v1 hv1
                        have h2 : (c' j).mx ≤ Finset.univ.sup (fun i => (c' i).mx) :=
                          Finset.le_sup (f := fun i => (c' i).mx) (mem_univ j)
                        simp only [Probe2Layout.PTree.mx, List.length_cons]; omega
                  exact aux_mx t (p.take L0) u hu
                have hltL : (p.take L0).length = L0 := List.length_take_of_le (by rw [hplen]; nlinarith)
                omega
              refine ihf u humx (p.drop L0) s0 m0' (by rw [List.length_drop, hplen, Nat.succ_mul, Nat.add_sub_cancel]) hdrop hmn fun j hj => ?_
              obtain ⟨sj, hsj, hmnj⟩ := hall (j + 1) (by omega)
              have htk : p.take ((j + 1) * L0) = p.take L0 ++ (p.drop L0).take (j * L0) := by
                rw [show (j + 1) * L0 = L0 + j * L0 by ring, List.take_add]
              rw [htk, N2.sub_append, hu] at hsj
              exact ⟨sj, hsj, hmnj⟩
        have hall_prev : ∀ j < k, ∃ sj, T0.sub (r.take (j * L0)) = some sj ∧ L0 + b0 + 2 ≤ sj.mn := by
          intro j hj
          have hregj := hprev j hj
          simp only [SC.Proj.isRegOf, decide_eq_true_eq] at hregj
          have hlayj : (r.take (j * L0), Probe2Layout.PieceKind.regular) ∈ Layout2.layoutT0 L0 b0 T0 := by
            unfold Layout2.inheritLayout at hregj
            obtain ⟨⟨q, k'⟩, hqf, hqeq⟩ := List.mem_map.mp hregj
            by_cases hspq : sp q = true
            · simp [hspq] at hqeq
            · simp only [hspq, Bool.false_eq_true, ↓reduceIte] at hqeq
              rw [← hqeq]; exact (List.mem_filter.mp hqf).1
          -- Every `.regular` entry of `layoutT0` has `L0 + b0 + 2 ≤ s.mn`
          have hreg_mn : ∀ (f : ℕ) (t : Probe2Layout.PTree (d - 1)) (q : SC.Proj.Pos (d - 1)),
              (q, Probe2Layout.PieceKind.regular) ∈ Layout2.layoutAux L0 b0 f t →
              ∃ sq, t.sub q = some sq ∧ L0 + b0 + 2 ≤ sq.mn := by
            intro f; induction f with
            | zero =>
              intro t q hq; simp only [Layout2.layoutAux, List.mem_singleton, Prod.mk.injEq] at hq
              obtain ⟨rfl, hk0⟩ := hq; unfold Layout2.blockKind at hk0
              split_ifs at hk0 with hcond
              exact ⟨t, Probe2Layout.PTree.sub_nil t, hcond⟩
            | succ f ihf =>
              intro t q hq; unfold Layout2.layoutAux at hq; split_ifs at hq with hcond
              · rcases List.mem_cons.mp hq with h0 | h1
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h0; exact ⟨t, Probe2Layout.PTree.sub_nil t, hcond.2⟩
                · obtain ⟨q1, _, hq1⟩ := List.mem_flatMap.mp h1
                  cases hsq1 : t.sub q1 with
                  | none => rw [hsq1] at hq1; simp at hq1
                  | some s1 =>
                    rw [hsq1] at hq1; obtain ⟨⟨q2, k2⟩, hq2, hq2eq⟩ := List.mem_map.mp hq1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq2eq
                    obtain ⟨sq, hsq, hmnq⟩ := ihf s1 q2 hq2
                    exact ⟨sq, by rw [N2.sub_append, hsq1]; exact hsq, hmnq⟩
              · simp at hq
          exact hreg_mn T0.mx T0 _ hlayj
        have hmem_r : (r, Probe2Layout.PieceKind.regular) ∈ Layout2.layoutT0 L0 b0 T0 :=
          hmem_T0 T0.mx T0 le_rfl r t0 k hlen ht0 hge hall_prev
        have hinh : (r, Probe2Layout.PieceKind.regular) ∈ Layout2.inheritLayout (Layout2.layoutT0 L0 b0 T0) sp := by
          unfold Layout2.inheritLayout
          refine List.mem_map.mpr ⟨(r, .regular), List.mem_filter.mpr ⟨hmem_r, ?_⟩, by simp [hsprF]⟩
          simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq]
          intro q _ hq
          rw [hanc q.1 hq.1.2 hq.2] at hq
          exact Bool.false_ne_true hq.1.1
        have : SC.Proj.isRegOf L0 b0 T0 sp r = true := by
          unfold SC.Proj.isRegOf; exact decide_eq_true hinh
        rw [hnotreg] at this; cases this
      have hmx_t0 : t0.mx ≤ Probe2Layout.Blast L0 b0 := by
        have := hbal_t0.mx_le; unfold Probe2Layout.Blast; omega
      exact (hmx_le.trans hmx0).trans hmx_t0

/-- Every position in `SC.Proj.k3Nb L0 (actT b0 T0 sp st) isReg z` has graph distance at most
`Blast L0 b0` (hence `≤ Dc - 1`) from some vertex on the arm from `D.u` to `z`. -/
theorem k3Nb_in_declBalls {L0 b0 Dc : ℕ} (hL : 1 ≤ L0) (hDc : Probe2Layout.Blast L0 b0 + 1 ≤ Dc)
    {u₀ pre : x.V} {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some pre) c)
    (hbal : Probe2Layout.PTree.Balanced 4 (CompT11.layT c))
    {sp st : SC.Proj.Pos (d - 1) → Bool} (hstop : SCShort.StopRootsOK L0 b0 (CompT11.layT c) sp)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes (SC.Proj.actT b0 (CompT11.layT c) sp st))
    {A : List x.V} (hA : SCShort.armOf pre (CompT11.layLab c) z = some A)
    {q : SC.Proj.Pos (d - 1)} (hq : q ∈ SC.Proj.k3Nb L0 (SC.Proj.actT b0 (CompT11.layT c) sp st)
      (SC.Proj.isRegOf L0 b0 (CompT11.layT c) sp) z)
    {y : x.V} (hy : CompT11.layLab c q = some y) :
    ∃ k, 1 ≤ k ∧ k ≤ A.length ∧
      y ∈ SC.Cover.declBalls x.P.GS (Dc - 1) [(A.take k).getLast?.getD pre] := by
  let T0 := CompT11.layT c
  let T := SC.Proj.actT b0 T0 sp st
  let isReg := SC.Proj.isRegOf L0 b0 T0 sp
  -- First show `A` vertices at prefix `r <+: z` appear as `(A.take (r.length + 2)).getLast?`
  have hmapM_spec : ∀ (os : List (Option x.V)) (vs : List x.V), os.mapM id = some vs →
      vs.length = os.length ∧ ∀ (k : ℕ), os[k]? = (vs[k]?).map some := by
    intro os; induction os with
    | nil => intro vs h; simp at h; subst h; simp
    | cons o os ih =>
      intro vs h
      cases o with
      | none => simp at h
      | some v0 =>
        simp only [List.mapM_cons, id_eq, Option.pure_def, Option.bind_some] at h
        obtain ⟨v0', hv0', h1⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl := Option.some.inj hv0'
        obtain ⟨vs', hvs', h2⟩ := Option.bind_eq_some_iff.mp h1
        obtain rfl := Option.some.inj h2
        obtain ⟨hlen', hget'⟩ := ih vs' hvs'
        refine ⟨by simp [hlen'], fun k => ?_⟩
        cases k with
        | zero => simp
        | succ k' => simpa using hget' k'
  have harm_pref : ∀ (r : SC.Proj.Pos (d - 1)), r <+: z →
      ∃ vr, CompT11.layLab c r = some vr ∧
        r.length + 2 ≤ A.length ∧ (A.take (r.length + 2)).getLast?.getD pre = vr := by
    intro r hr
    unfold SCShort.armOf at hA
    dsimp only at hA
    cases hmap : ((List.range (z.length + 1)).map (fun k => CompT11.layLab c (z.take k))).mapM id with
    | none => rw [hmap] at hA; simp at hA
    | some vs =>
      rw [hmap] at hA; cases hA
      obtain ⟨hlen_vs', hget_vs'⟩ := hmapM_spec _ vs hmap
      have hlen_vs : vs.length = z.length + 1 := by simpa using hlen_vs'
      have hrl : r.length ≤ z.length := hr.length_le
      have htake_r : z.take r.length = r := by
        obtain ⟨t, rfl⟩ := hr; simp
      have hget_r : CompT11.layLab c r = some (vs[r.length]'(by omega)) := by
        have h1 := hget_vs' r.length
        simp only [List.getElem?_map, List.getElem?_range (by omega : r.length < z.length + 1),
          Option.map_some, htake_r] at h1
        have h2 : vs[r.length]? = some (vs[r.length]'(by omega)) := List.getElem?_eq_getElem (by omega)
        rw [h2] at h1; exact Option.some.inj h1
      refine ⟨vs[r.length]'(by omega), hget_r, by simp [hlen_vs]; omega, ?_⟩
      rw [List.getLast?_eq_getElem?, List.length_take_of_le (by simp [hlen_vs]; omega)]
      simp [List.getElem?_take_of_lt (by omega : r.length + 1 < r.length + 2),
        List.getElem?_eq_getElem (by omega : r.length < vs.length)]
  have aux_len : ∀ (t1 : Probe2Layout.PTree (d - 1)) (u1 : SC.Proj.Pos (d - 1)),
      u1 ∈ SC.Proj.nodes t1 ∪ SC.Proj.leaves t1 → u1.length ≤ t1.mx := by
    intro t1; induction t1 with
    | leaf =>
      intro u1 hu1
      simp only [SC.Proj.nodes, SC.Proj.leaves, empty_union, mem_singleton] at hu1
      subst hu1; simp
    | node c1 ih1 =>
      intro u1 hu1
      rcases mem_union.mp hu1 with hn | hl
      · rcases mem_insert.mp hn with rfl | hn'
        · simp
        · obtain ⟨j, _, hu'⟩ := mem_biUnion.mp hn'
          obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hu'
          have := ih1 j v1 (mem_union_left _ hv1)
          have hsup : (c1 j).mx ≤ Finset.univ.sup (fun i => (c1 i).mx) :=
            Finset.le_sup (f := fun i => (c1 i).mx) (mem_univ j)
          simp only [Probe2Layout.PTree.mx, List.length_cons]; omega
      · obtain ⟨j, _, hu'⟩ := mem_biUnion.mp hl
        obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hu'
        have := ih1 j v1 (mem_union_right _ hv1)
        have hsup : (c1 j).mx ≤ Finset.univ.sup (fun i => (c1 i).mx) :=
          Finset.le_sup (f := fun i => (c1 i).mx) (mem_univ j)
        simp only [Probe2Layout.PTree.mx, List.length_cons]; omega
  have hfull_mx : ∀ n : ℕ, (Probe2Layout.PTree.full n : Probe2Layout.PTree (d - 1)).mx = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ihn =>
      simp only [Probe2Layout.PTree.full, Probe2Layout.PTree.mx, ihn]
      rw [Finset.sup_const Finset.univ_nonempty]; omega
  -- Induction on `expNb`
  have aux : ∀ (f : ℕ) (r : SC.Proj.Pos (d - 1)) (k : ℕ),
      r.length = k * L0 → (∀ m < k, isReg (r.take (m * L0)) = true) →
      q ∈ SC.Proj.expNb L0 T isReg f r z →
      ∃ j, 1 ≤ j ∧ j ≤ A.length ∧
        y ∈ SC.Cover.declBalls x.P.GS (Dc - 1) [(A.take j).getLast?.getD pre] := by
    intro f; induction f with
    | zero => intro r k _ _ hq'; simp [SC.Proj.expNb] at hq'
    | succ f ihf =>
      intro r k hrlen hprev hq'
      unfold SC.Proj.expNb at hq'
      by_cases hrz : r <+: z
      · simp only [hrz, ↓reduceIte] at hq'
        obtain ⟨vr, hvr, hlen_r, hlast_r⟩ := harm_pref r hrz
        have hball_vr : x.P.GS.edist vr y ≤ ((Dc - 1 : ℕ) : ℕ∞) →
            ∃ j, 1 ≤ j ∧ j ≤ A.length ∧
              y ∈ SC.Cover.declBalls x.P.GS (Dc - 1) [(A.take j).getLast?.getD pre] := fun hd =>
          ⟨r.length + 2, by omega, hlen_r, by
            rw [hlast_r]; unfold SC.Cover.declBalls SCArms.N.geo_cnt_ball
            exact mem_biUnion.mpr ⟨vr, by simp, mem_filter.mpr ⟨mem_univ _, hd⟩⟩⟩
        by_cases hreg_r : isReg r = true
        · simp only [hreg_r, ↓reduceIte] at hq'
          rcases mem_insert.mp hq' with rfl | hq''
          · have hd1 : x.P.GS.edist vr y ≤ 1 := by
              cases hr0 : r with
              | nil =>
                rw [hr0] at hvr hy; simp at hy; rw [Option.some.inj (hvr.symm.trans hy)]; simp
              | cons a r' =>
                have hne_r : r ≠ [] := by rw [hr0]; simp
                have hr_eq : r = r.dropLast ++ [r.getLast hne_r] := (List.dropLast_append_getLast hne_r).symm
                have h1 := edist_layLab_prefix x hcut hy (hr_eq ▸ hvr)
                rw [SimpleGraph.edist_comm]; simpa using h1
            exact hball_vr (hd1.trans (by exact_mod_cast (by unfold Probe2Layout.Blast at hDc; omega : 1 ≤ Dc - 1)))
          · rcases mem_union.mp hq'' with hblk | hrec
            · obtain ⟨u, hu, rfl⟩ := mem_image.mp hblk
              have hulen : u.length ≤ L0 := by
                have := aux_len (Probe2Layout.PTree.full L0) u hu
                rwa [hfull_mx L0] at this
              have hdu := edist_layLab_prefix x hcut hvr hy
              exact hball_vr (hdu.trans (by exact_mod_cast (by unfold Probe2Layout.Blast at hDc; omega : u.length ≤ Dc - 1)))
            · by_cases hshort : z.length < r.length + L0
              · simp [hshort] at hrec
              · simp only [hshort, ↓reduceIte] at hrec
                refine ihf (z.take (r.length + L0)) (k + 1) ?_ ?_ hrec
                · rw [List.length_take_of_le (by omega), hrlen]; ring
                · intro m hm
                  have htk : (z.take (r.length + L0)).take (m * L0) =
                      if m < k then r.take (m * L0) else r := by
                    by_cases hmk : m < k
                    · rw [if_pos hmk, List.take_take, Nat.min_eq_left (by nlinarith)]
                      obtain ⟨t, rfl⟩ := hrz
                      rw [List.take_append_of_le_length (by nlinarith)]
                    · have hmeq : m = k := by omega
                      subst hmeq; rw [if_neg (lt_irrefl _), List.take_take, Nat.min_eq_left (by omega), ← hrlen]
                      obtain ⟨t, rfl⟩ := hrz; simp
                  rw [htk]; split_ifs with hmk
                  · exact hprev m hmk
                  · exact hreg_r
        · simp only [hreg_r, ↓reduceIte] at hq'
          rcases mem_insert.mp hq' with rfl | hq''
          · have hd1 : x.P.GS.edist vr y ≤ 1 := by
              cases hr0 : r with
              | nil =>
                rw [hr0] at hvr hy; simp at hy; rw [Option.some.inj (hvr.symm.trans hy)]; simp
              | cons a r' =>
                have hne_r : r ≠ [] := by rw [hr0]; simp
                have hr_eq : r = r.dropLast ++ [r.getLast hne_r] := (List.dropLast_append_getLast hne_r).symm
                have h1 := edist_layLab_prefix x hcut hy (hr_eq ▸ hvr)
                rw [SimpleGraph.edist_comm]; simpa using h1
            exact hball_vr (hd1.trans (by exact_mod_cast (by unfold Probe2Layout.Blast at hDc; omega : 1 ≤ Dc - 1)))
          · cases hsubr : T.sub r with
            | none => rw [hsubr] at hq''; simp at hq''
            | some sr =>
              rw [hsubr] at hq''
              obtain ⟨u, hu, rfl⟩ := mem_image.mp hq''
              have hregF : isReg r = false := by cases h : isReg r <;> simp [h] at hreg_r ⊢
              have hmx := nonreg_subtree_mx_le hL hbal hstop ⟨k, hrlen, hprev⟩ hregF hsubr
              have hulen : u.length ≤ sr.mx := aux_len sr u hu
              have hdu := edist_layLab_prefix x hcut hvr hy
              exact hball_vr (hdu.trans (by exact_mod_cast (by omega : u.length ≤ Dc - 1)))
      · simp [hrz] at hq'
  exact aux (z.length + 1) [] 0 (by simp) (fun _ h => by omega) hq

/-- At any independent set `σ ∈ indepSets x.P.G x.P.S` with `D.u ∉ σ` and any interior node `z`
of a realized slot tree `D`, `layLab D.c z = some v` satisfies `v ∈ x.P.S` and `trD = hcD x.P.G`. -/
theorem trD_eq_hcD_G (hd : 2 ≤ d) {u₀ : x.V} {D : D8.SlotD x.V d}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some D.u) D.c)
    (hadj : x.P.GS.Adj D.u u₀)
    (hreal : CompT11.IsRealize x.P.GS D.u (D8.T0D D) (CompT11.layLab D.c))
    {T : Probe2Layout.PTree (d - 1)} (hsub : SC.Proj.nodes T ⊆ SC.Proj.nodes (D8.T0D D))
    {σ : Finset x.V} (hσ : σ ∈ indepSets x.P.G x.P.S) (hu_nmem : D.u ∉ σ)
    {z : SC.Proj.Pos (d - 1)} (hz : z ∈ SC.Proj.nodes T) :
    ∃ v, CompT11.layLab D.c z = some v ∧ v ∈ x.P.S ∧
      SC.Proj.trD (decide (D.u ∈ σ)) (D8.sigTD D σ) z =
        SCAn.Poisson.hcD x.P.G (fun _ => lamc d) v σ := by
  have hz0 : z ∈ SC.Proj.nodes (D8.T0D D) := hsub hz
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hreal.1 z hz0)
  have hvS : v ∈ x.P.S := by
    obtain ⟨δ, hδ, hwδ, hlabδ⟩ := CompT11.layLab_word_t11 D.c hcut.root_mem hv
    cases hδ0 : δ with
    | nil =>
      rw [hδ0, hcut.root_lab] at hlabδ; subst hlabδ; exact hadj.2.2
    | cons a δ' =>
      have hadj' := hcut.adj δ hδ (by rw [hδ0]; simp)
      rw [hlabδ] at hadj'; exact hadj'.2.2
  have hσ_univ : σ ∈ indepSets x.P.GS univ :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), fun a ha b hb hab =>
      (mem_filter.mp hσ).2 a ha b hb hab.1⟩
  let R : SC.Proj.Realize x.P.GS D.u (D8.T0D D) :=
    ⟨CompT11.layLab D.c, hreal.1, hreal.2.1, hreal.2.2.1, hreal.2.2.2⟩
  have hbr := (SC.Proj.realize_bridge x.P.GS D.u (D8.T0D D) R σ hσ_univ).2 z hz0 v hv hu_nmem
  have hd1 : d - 1 + 1 = d := by omega
  have hσS : σ ⊆ x.P.S := mem_powerset.mp (mem_filter.mp hσ).1
  have hhcD : SCAn.Poisson.hcD x.P.GS (fun _ => lamc d) v σ =
      SCAn.Poisson.hcD x.P.G (fun _ => lamc d) v σ := by
    unfold SCAn.Poisson.hcD
    congr 1; congr 1
    by_cases hGS : ∀ y ∈ σ, ¬ x.P.GS.Adj v y
    · have hG : ∀ y ∈ σ, ¬ x.P.G.Adj v y := fun y hy hadj => hGS y hy ⟨hadj, hvS, hσS hy⟩
      rw [if_pos hGS, if_pos hG]
    · have hG : ¬ ∀ y ∈ σ, ¬ x.P.G.Adj v y := fun h => hGS fun y hy hadj => h y hy hadj.1
      rw [if_neg hGS, if_neg hG]
  have hlam : lamc (d - 1 + 1) = lamc d := congrArg lamc hd1
  rw [hlam] at hbr
  exact ⟨v, hv, hvS, hbr.trans hhcD⟩

/-! ### `(K4)` stopped scalar `k4U` spin locality against `D4.stretchFaces` -/

private theorem val_congr_leaves {n : ℕ} (T : Probe2Layout.PTree n) (f₁ f₂ : SC.Proj.Pos n → ℝ)
    (h : ∀ γ ∈ SC.Proj.leaves T, f₁ γ = f₂ γ) :
    SC.Proj.Bridge.val T f₁ = SC.Proj.Bridge.val T f₂ := by
  induction T generalizing f₁ f₂ with
  | leaf => exact h [] (by simp [SC.Proj.leaves])
  | node c ih =>
    simp only [SC.Proj.Bridge.val]
    congr 1; funext i
    exact ih i (fun δ => f₁ (i :: δ)) (fun δ => f₂ (i :: δ)) fun δ hδ =>
      h (i :: δ) (by simp only [SC.Proj.leaves, mem_biUnion, mem_univ, true_and, mem_image]; exact ⟨i, δ, hδ, rfl⟩)

private theorem leaves_sub_mem {n : ℕ} (T : Probe2Layout.PTree n) (r : SC.Proj.Pos n)
    {s : Probe2Layout.PTree n} (hs : T.sub r = some s) {γ : SC.Proj.Pos n}
    (hγ : γ ∈ SC.Proj.leaves s) : r ++ γ ∈ SC.Proj.leaves T := by
  induction r generalizing T with
  | nil => simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at hs; subst hs; simpa using hγ
  | cons a r ih =>
    cases T with
    | leaf => simp [Probe2Layout.PTree.sub] at hs
    | node c =>
      simp only [List.cons_append, SC.Proj.leaves, mem_biUnion, mem_univ, true_and, mem_image]
      exact ⟨a, r ++ γ, ih (c a) hs, rfl⟩

private theorem leaves_cutAt_sub {n : ℕ} (T : Probe2Layout.PTree n) (a γ : SC.Proj.Pos n)
    (hγ : γ ∈ SC.Proj.leaves (SC.Proj.cutAt T a)) :
    γ = a ∨ γ ∈ SC.Proj.leaves T := by
  induction a generalizing T γ with
  | nil =>
    simp only [SC.Proj.cutAt, SC.Proj.leaves, mem_singleton] at hγ
    exact Or.inl hγ
  | cons k a ih =>
    cases T with
    | leaf => simp only [SC.Proj.cutAt] at hγ; exact Or.inr hγ
    | node c =>
      simp only [SC.Proj.cutAt, SC.Proj.leaves, mem_biUnion, mem_univ, true_and, mem_image] at hγ ⊢
      obtain ⟨j, δ, hδ, rfl⟩ := hγ
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte] at hδ
        rcases ih (c j) δ hδ with rfl | hL
        · exact Or.inl rfl
        · exact Or.inr ⟨j, δ, hL, rfl⟩
      · simp only [if_neg hjk] at hδ
        exact Or.inr ⟨j, δ, hδ, rfl⟩

theorem tf_congr_leaves {n : ℕ} (T : Probe2Layout.PTree n) (ov : Option (SC.Proj.Pos n × ℝ))
    (σ₁ σ₂ : SC.Proj.Pos n → Bool) (h : ∀ γ ∈ SC.Proj.leaves T, σ₁ γ = σ₂ γ) (r : SC.Proj.Pos n) :
    SC.Proj.tf T σ₁ ov r = SC.Proj.tf T σ₂ ov r := by
  cases ov with
  | none =>
    simp only [SC.Proj.tf, SC.Proj.tv, SC.Proj.Bridge.occ]
    cases hs : T.sub r with
    | none => rfl
    | some s =>
      exact val_congr_leaves s _ _ fun γ hγ => by
        simp [SC.Proj.sp, h (r ++ γ) (leaves_sub_mem T r hs hγ)]
  | some apa =>
    obtain ⟨a, pa⟩ := apa
    simp only [SC.Proj.tf, SC.Proj.tvO, SC.Proj.Bridge.occ]
    cases hs : (SC.Proj.cutAt T a).sub r with
    | none => rfl
    | some s =>
      exact val_congr_leaves s _ _ fun γ hγ => by
        by_cases heq : r ++ γ = a
        · simp [heq]
        · have hL := (leaves_cutAt_sub T a (r ++ γ) (leaves_sub_mem _ r hs hγ)).resolve_left heq
          simp [heq, SC.Proj.sp, h (r ++ γ) hL]

private theorem fullV_congr {n : ℕ} (h : ℕ) (t₁ t₂ : SC.Proj.Pos n → ℝ)
    (ht : ∀ γ, γ.length = h → t₁ γ = t₂ γ) :
    SC.Proj.fullV (𝕜 := ℝ) h t₁ = SC.Proj.fullV (𝕜 := ℝ) h t₂ := by
  induction h generalizing t₁ t₂ with
  | zero => exact ht [] rfl
  | succ h ih =>
    simp only [SC.Proj.fullV]
    congr 1; funext i
    exact ih (fun δ => t₁ (i :: δ)) (fun δ => t₂ (i :: δ)) fun δ hδ => ht (i :: δ) (by simp [hδ])

private theorem blkA_congr {n : ℕ} (h : ℕ) (t₁ t₂ : SC.Proj.Pos n → ℝ)
    (τ₁ τ₂ : SC.Proj.Pos n → Bool)
    (ht : ∀ γ, γ.length = h → t₁ γ = t₂ γ)
    (hτ : ∀ γ, γ.length = h → τ₁ γ = τ₂ γ) (s : SC.Proj.Pos n) :
    SC.Proj.blkA (𝕜 := ℝ) h t₁ τ₁ s = SC.Proj.blkA (𝕜 := ℝ) h t₂ τ₂ s := by
  induction h generalizing t₁ t₂ τ₁ τ₂ s with
  | zero => rfl
  | succ h ih =>
    cases s with
    | nil => rfl
    | cons j s' =>
      simp only [SC.Proj.blkA]
      have hhK : ∀ (u₁ u₂ : SC.Proj.Pos n → Bool) (k : Fin (n + 1)),
          (∀ γ, γ.length = h + 1 → u₁ γ = u₂ γ) →
          SC.Proj.hK (𝕜 := ℝ) h t₁ u₁ k = SC.Proj.hK (𝕜 := ℝ) h t₂ u₂ k := by
        intro u₁ u₂ k hu
        unfold SC.Proj.hK
        congr 1
        · congr 1; exact fullV_congr h _ _ fun δ hδ => by rw [hu (k :: δ) (by simp [hδ])]
        · congr 1; exact fullV_congr h _ _ fun δ hδ => ht (k :: δ) (by simp [hδ])
      have hk2 : SC.Proj.k2F (𝕜 := ℝ) h t₁ τ₁ j (j :: s') = SC.Proj.k2F (𝕜 := ℝ) h t₂ τ₂ j (j :: s') := by
        unfold SC.Proj.k2F
        rw [fullV_congr (h + 1) t₁ t₂ ht,
            fullV_congr h (fun δ => t₁ (j :: δ)) (fun δ => t₂ (j :: δ)) (fun δ hδ => ht (j :: δ) (by simp [hδ]))]
        have hp1 : ∏ k ∈ univ.filter (· < j), SC.Proj.hK (𝕜 := ℝ) h t₁ τ₁ k =
            ∏ k ∈ univ.filter (· < j), SC.Proj.hK (𝕜 := ℝ) h t₂ τ₂ k :=
          Finset.prod_congr rfl fun k _ => hhK τ₁ τ₂ k hτ
        have hp2 : ∏ k : Fin (n + 1), SC.Proj.hK (𝕜 := ℝ) h t₁ (Function.update τ₁ (j :: s') true) k =
            ∏ k : Fin (n + 1), SC.Proj.hK (𝕜 := ℝ) h t₂ (Function.update τ₂ (j :: s') true) k :=
          Finset.prod_congr rfl fun k _ => hhK _ _ k fun γ hγ => by
            by_cases hjs : γ = j :: s'
            · simp [hjs]
            · simp [hjs, hτ γ hγ]
        rw [hp1, hp2]
      rw [hk2, ih (fun δ => t₁ (j :: δ)) (fun δ => t₂ (j :: δ))
        (fun δ => τ₁ (j :: δ)) (fun δ => τ₂ (j :: δ))
        (fun δ hδ => ht (j :: δ) (by simp [hδ]))
        (fun δ hδ => hτ (j :: δ) (by simp [hδ])) s']

theorem chain_eq_chainPath {c : SCCutsPre.Cut x.V (d - 1 + 1)} (v : ℕ → x.V) (j k : ℕ) :
    D8.chain c v j k =
      SC.Phi.K4.chainPath (fun m => D8.nextIdx c (v (j + 2 + m)) (D8.chain c v j m)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [D8.chain, SC.Phi.K4.chainPath, ih, List.range_succ, List.map_append, List.map_singleton]

theorem nodes_of_prefix {n : ℕ} {T : Probe2Layout.PTree n} {p q : SC.Proj.Pos n}
    (hpq : p <+: q) (hq : q ∈ SC.Proj.nodes T) : p ∈ SC.Proj.nodes T := by
  induction p generalizing T q with
  | nil =>
    cases T with
    | leaf => simp [SC.Proj.nodes] at hq
    | node c => exact CompT11.nil_mem_nodes_node_t11 c
  | cons a p ih =>
    cases q with
    | nil => cases List.eq_nil_of_prefix_nil hpq
    | cons b q' =>
      obtain ⟨rfl, hpq'⟩ := List.cons_prefix_cons.mp hpq
      cases T with
      | leaf => simp [SC.Proj.nodes] at hq
      | node c =>
        have hq' := (CompT11.mem_nodes_cons_t11 a q').mp hq
        exact (CompT11.mem_nodes_cons_t11 a p).mpr (ih hpq' hq')

private theorem node_of_sub_mn {n : ℕ} {T s : Probe2Layout.PTree n} {r u : SC.Proj.Pos n}
    (hs : T.sub r = some s) (hmn : u.length < s.mn) : r ++ u ∈ SC.Proj.nodes T := by
  have aux : ∀ (t : Probe2Layout.PTree n) (v : SC.Proj.Pos n), v.length < t.mn → v ∈ SC.Proj.nodes t := by
    intro t; induction t with
    | leaf => intro v hv; simp [Probe2Layout.PTree.mn] at hv
    | node c ih =>
      intro v hv
      cases v with
      | nil => exact CompT11.nil_mem_nodes_node_t11 c
      | cons a v' =>
        have hle : (c a).mn + 1 ≥ (Probe2Layout.PTree.node c).mn := by
          simp only [Probe2Layout.PTree.mn]
          have : Finset.univ.inf' Finset.univ_nonempty (fun i => (c i).mn) ≤ (c a).mn :=
            Finset.inf'_le (f := fun i => (c i).mn) (mem_univ a)
          omega
        simp only [List.length_cons] at hv
        exact (CompT11.mem_nodes_cons_t11 a v').mpr (ih a v' (by omega))
  have hv := aux s u hmn
  induction r generalizing T with
  | nil => simp only [Probe2Layout.PTree.sub_nil, Option.some.injEq] at hs; subst hs; simpa using hv
  | cons a r ih =>
    cases T with
    | leaf => simp [Probe2Layout.PTree.sub] at hs
    | node c => exact (CompT11.mem_nodes_cons_t11 a (r ++ u)).mpr (ih hs)

private theorem walk_of_prefix_nodes {u₀ pre : x.V} {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) u₀ (some pre) c)
    (hreal : CompT11.IsRealize x.P.GS pre (CompT11.layT c) (CompT11.layLab c))
    {p u : SC.Proj.Pos (d - 1)} {vp vq : x.V}
    (hq : p ++ u ∈ SC.Proj.nodes (CompT11.layT c))
    (hp : CompT11.layLab c p = some vp) (hvq : CompT11.layLab c (p ++ u) = some vq) :
    ∃ (pw : x.P.GS.Walk vp vq), pw.IsPath ∧ pw.length = u.length ∧
      (∀ z ∈ pw.support, ∃ r', r' <+: u ∧ CompT11.layLab c (p ++ r') = some z) ∧
      (∀ a u', u = a :: u' → CompT11.layLab c (p ++ [a]) = some (pw.getVert 1)) := by
  induction u generalizing p vp with
  | nil =>
    rw [List.append_nil] at hvq
    obtain rfl := Option.some.inj (hp.symm.trans hvq)
    refine ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl, fun z hz => ?_, fun _ _ h => by cases h⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
    exact ⟨[], List.nil_prefix, by simpa using hp⟩
  | cons a u' ih =>
    have hp_nd : p ∈ SC.Proj.nodes (CompT11.layT c) :=
      nodes_of_prefix (List.prefix_append p (a :: u')) hq
    have hpa_nd : p ++ [a] ∈ SC.Proj.nodes (CompT11.layT c) := by
      refine nodes_of_prefix ?_ hq
      exact ⟨u', by simp⟩
    obtain ⟨v1, hv1⟩ := Option.isSome_iff_exists.mp (hreal.1 (p ++ [a]) hpa_nd)
    have hadj : x.P.GS.Adj vp v1 := hreal.2.2.1 p hp_nd a vp v1 hp hv1
    have hq' : (p ++ [a]) ++ u' ∈ SC.Proj.nodes (CompT11.layT c) := by simpa using hq
    have hvq' : CompT11.layLab c ((p ++ [a]) ++ u') = some vq := by simpa using hvq
    obtain ⟨w', hw'_path, hw'_len, hw'_sup, _⟩ := ih hq' hv1 hvq'
    have hvp_nmem : vp ∉ w'.support := by
      intro hmem
      obtain ⟨r', hr', hlab_r'⟩ := hw'_sup vp hmem
      have hnd_r' : (p ++ [a]) ++ r' ∈ SC.Proj.nodes (CompT11.layT c) :=
        nodes_of_prefix (by obtain ⟨t, rfl⟩ := hr'; exact ⟨t, by simp [List.append_assoc]⟩) hq'
      have heq := (layLab_inj_nodes hcut).1 hnd_r' hp_nd (hlab_r'.trans hp.symm)
      have := congrArg List.length heq
      simp at this
    refine ⟨SimpleGraph.Walk.cons hadj w', SimpleGraph.Walk.IsPath.cons hw'_path hvp_nmem,
      by simp [hw'_len], fun z hz => ?_, fun a0 u0 h0 => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨[], List.nil_prefix, by simpa using hp⟩
      · obtain ⟨r', hr', hlab_r'⟩ := hw'_sup z hz'
        exact ⟨a :: r', List.cons_prefix_cons.mpr ⟨rfl, hr'⟩, by simpa using hlab_r'⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h0
      simpa [SimpleGraph.Walk.getVert] using hv1

/-- Spin locality of `SC.Proj.k4U` on a stopped directional slot `D`: toggling `σ` at any vertex
`y` outside `strSet x.P.GS (Dc - 1) v i₁ j₂` and outside `leaves (actT)` leaves `k4U` unchanged. -/
theorem k4U_spin_local {L0 b0 Bbuf Dc i₁ j j₂ : ℕ} {ω : ℝ}
    (hL : 1 ≤ L0) (hb : 2 ≤ b0) (hDc : L0 + 1 ≤ Dc) (hω : 0 ≤ ω)
    (hij : i₁ ≤ j) (hjj₂ : j < j₂) (hj₂ : j₂ ≤ x.t)
    (hw : x.P.live w)
    {c : SCCutsPre.Cut x.V (d - 1 + 1)}
    (hcut : SCCutsPre.IsCut x.P.GS (d - 1 + 1) (D6.vertex x w (j + 1)) (some (D6.vertex x w j)) c)
    (hreal : CompT11.IsRealize x.P.GS (D6.vertex x w j) (CompT11.layT c) (CompT11.layLab c))
    {sp st : SC.Proj.Pos (d - 1) → Bool}
    (hstop : SCShort.StopRootsOK L0 b0 (CompT11.layT c) sp)
    {y : x.V}
    (hy_not_str : y ∉ SC.Cover.strSet x.P.GS (Dc - 1) (D6.vertex x w) i₁ j₂)
    (hy_not_leaf : ∀ γ ∈ SC.Proj.leaves (SC.Proj.actT b0 (CompT11.layT c) sp st),
      CompT11.layLab c γ ≠ some y)
    (σ : Finset x.V) :
    let v := D6.vertex x w
    let D : D8.SlotD x.V d := ⟨v j, c, fun k => D8.nextIdx c (v (j + 2 + k)) (D8.chain c v j k)⟩
    let T := SC.Proj.actT b0 (D8.T0D D) sp st
    let isReg := SC.Proj.isRegOf L0 b0 (D8.T0D D) sp
    SC.Proj.k4U L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J (fun q => sp q = true) T isReg
        (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) =
      SC.Proj.k4U L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J (fun q => sp q = true) T isReg
        (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) := by
  intro v D T isReg
  have hbp := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  have hadj_v : ∀ k < x.t, x.P.GS.Adj (v k) (v (k + 1)) := hbp.2.1
  have hinj_v : ∀ a b, a ≤ x.t → b ≤ x.t → v a = v b → a = b := hbp.2.2.1
  have hcp_len : ∀ (J : ℕ → Fin (d - 1 + 1)) (k : ℕ), (SC.Phi.K4.chainPath J k).length = k :=
    fun _ _ => by simp [SC.Phi.K4.chainPath]
  have hv_mem_str : ∀ k, i₁ ≤ k → k ≤ j₂ → v k ∈ SC.Cover.strSet x.P.GS (Dc - 1) v i₁ j₂ := by
    intro k hk1 hk2
    unfold SC.Cover.strSet
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨k, ?_, rfl⟩))
    rw [List.mem_range'_1]; omega
  have hy_ne_v : ∀ k, i₁ ≤ k → k ≤ j₂ → y ≠ v k := fun k hk1 hk2 heq =>
    hy_not_str (heq ▸ hv_mem_str k hk1 hk2)
  have hsig_eq : ∀ {q : SC.Proj.Pos (d - 1)}, CompT11.layLab c q ≠ some y →
      D8.sigTD D (insert y σ) q = D8.sigTD D (σ.erase y) q := by
    intro q hq
    unfold D8.sigTD SC.Proj.pullS
    cases hlab : CompT11.layLab c q with
    | none => rfl
    | some u =>
      have huy : u ≠ y := fun heq => hq (by rw [hlab, heq])
      simp [huy]
  have hleaves_eq : ∀ γ ∈ SC.Proj.leaves T,
      D8.sigTD D (insert y σ) γ = D8.sigTD D (σ.erase y) γ :=
    fun γ hγ => hsig_eq (hy_not_leaf γ hγ)
  have hDu_eq : decide (D.u ∈ insert y σ) = decide (D.u ∈ σ.erase y) := by
    have hne : D.u ≠ y := (hy_ne_v j hij (by omega)).symm
    simp [hne]
  have htv_eq : ∀ ov r, SC.Proj.tf T (D8.sigTD D (insert y σ)) ov r =
      SC.Proj.tf T (D8.sigTD D (σ.erase y)) ov r :=
    fun ov r => tf_congr_leaves T ov _ _ hleaves_eq r
  unfold SC.Proj.k4U
  cases hcase : SC.Phi.K4.k4case2 L0 b0 Bbuf ω (j₂ - j) (D8.T0D D) D.J (fun q => sp q = true) with
  | a =>
    have hroot_eq : D8.sigTD D (insert y σ) [] = D8.sigTD D (σ.erase y) [] := by
      refine hsig_eq ?_
      have hlab0 : CompT11.layLab c [] = some (v (j + 1)) := by
        simp only [CompT11.layLab, CompT11.wordOf, Option.map_some]; exact congrArg some hcut.root_lab
      rw [hlab0]; intro heq; exact hy_ne_v (j + 1) (by omega) (by omega) (Option.some.inj heq).symm
    simp only [SC.Proj.yT, SC.Proj.parS, ↓reduceIte, SC.Proj.sp, hDu_eq, hroot_eq]
    have htv0 := htv_eq none []
    simp only [SC.Proj.tf] at htv0
    rw [htv0]
  | b => rfl
  | d => rfl
  | c =>
    set a := SC.Proj.k4a L0 Bbuf ω (j₂ - j) D.J with ha_def
    have hreach : SC.Proj.Reach L0 isReg a := SC.Proj.k4c_reach hL hcase
    obtain ⟨m, hm1, halen, hregm⟩ := hreach
    have hla_pos : 1 ≤ Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := by
      have : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
      rw [← this, halen]; nlinarith
    have hlam_ge1 : 1 ≤ Probe2Layout.lamK ω (j₂ - j) Bbuf := by
      by_contra hlt; push Not at hlt
      have hdiv : (Probe2Layout.lamK ω (j₂ - j) Bbuf - 1) / (L0 : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have hfl : ⌊(Probe2Layout.lamK ω (j₂ - j) Bbuf - 1) / (L0 : ℝ)⌋₊ = 0 :=
        Nat.floor_eq_zero.mpr (by linarith)
      unfold Probe2Layout.la at hla_pos; rw [hfl, mul_zero] at hla_pos; omega
    have hla_lt : a.length + 1 < j₂ - j := by
      have h1 := (Probe2Layout.la_spec hL hlam_ge1).1
      have h2 : Probe2Layout.lamK ω (j₂ - j) Bbuf ≤ ((j₂ - j : ℕ) : ℝ) - 4 := by
        unfold Probe2Layout.lamK
        have h3 : (1 - ω) * ((j₂ - j : ℕ) : ℝ) ≤ ((j₂ - j : ℕ) : ℝ) := by
          nlinarith [(Nat.cast_nonneg (j₂ - j) : (0 : ℝ) ≤ (j₂ - j : ℕ))]
        have h4 : (0 : ℝ) ≤ 4 * (Bbuf : ℝ) := by positivity
        linarith
      have h3 : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
      rw [← h3] at h1
      have h4 : ((a.length + 1 : ℕ) : ℝ) < ((j₂ - j : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    have hpieces : SC.Proj.PiecesOK L0 T isReg :=
      piecesOK_of_stopRootsOK hL hb (D8.T0D D) sp st hstop
    have hnodes_sub : SC.Proj.nodes T ⊆ SC.Proj.nodes (D8.T0D D) :=
      (nodes_promAt_sub _ _).trans (allPos_shortAt_sub b0 sp (D8.T0D D)).1
    have hblk_node : ∀ k < m, ∀ u : SC.Proj.Pos (d - 1), u.length ≤ L0 →
        a.take (k * L0) ++ u ∈ SC.Proj.nodes (D8.T0D D) := by
      intro k hk u hu
      obtain ⟨s, hs, hmn⟩ := hpieces (a.take (k * L0)) (hregm k hk)
      exact hnodes_sub (node_of_sub_mn hs (by omega))
    have ha_take_chain : ∀ t ≤ a.length, a.take t = D8.chain c v j t := by
      intro t ht
      rw [ha_def, SC.Proj.k4a, ← chain_eq_chainPath]
      have hlen_a : (D8.chain c v j (Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf))).length =
          Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := by
        rw [chain_eq_chainPath]; exact hcp_len _ _
      have ht' : t ≤ Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := by
        have : a.length = Probe2Layout.la L0 (Probe2Layout.lamK ω (j₂ - j) Bbuf) := hcp_len _ _
        omega
      -- `chain c v j t` is a prefix of `chain c v j l` for `t ≤ l`
      have hpref : ∀ l1 l2, l1 ≤ l2 → (D8.chain c v j l2).take l1 = D8.chain c v j l1 := by
        intro l1 l2 h12
        induction l2 with
        | zero =>
          have : l1 = 0 := by omega
          subst this; rfl
        | succ l2 ih2 =>
          by_cases heq : l1 = l2 + 1
          · subst heq
            have hll : (D8.chain c v j (l2 + 1)).length = l2 + 1 := by
              rw [chain_eq_chainPath]; exact hcp_len _ _
            exact List.take_of_length_le (by rw [hll])
          · have hll : (D8.chain c v j l2).length = l2 := by
              rw [chain_eq_chainPath]; exact hcp_len _ _
            simp only [D8.chain]
            rw [List.take_append_of_le_length (by omega), ih2 (by omega)]
      exact hpref t _ ht'
    have hchain_nodes : ∀ t < a.length, D8.chain c v j t ∈ SC.Proj.nodes (D8.T0D D) := by
      intro t ht
      rw [← ha_take_chain t (by omega)]
      have hqm : t / L0 < m := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← halen]; exact ht)
      have hsplit : a.take t = a.take (t / L0 * L0) ++ (a.take t).drop (t / L0 * L0) := by
        have hle : t / L0 * L0 ≤ t := Nat.div_mul_le_self t L0
        conv_lhs => rw [← List.take_append_drop (t / L0 * L0) (a.take t)]
        rw [List.take_take, Nat.min_eq_left hle]
      rw [hsplit]
      refine hblk_node (t / L0) hqm _ ?_
      rw [List.length_drop, List.length_take_of_le (by omega)]
      have := Nat.lt_div_mul_add (a := t) (b := L0) (by omega)
      omega
    -- Prove `layLab c (D8.chain c v j t) = some (v (j + 1 + t))` for all `t ≤ a.length` by strong induction
    have hchain_lab : ∀ t ≤ a.length, CompT11.layLab c (D8.chain c v j t) = some (v (j + 1 + t)) := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        cases t with
        | zero =>
          simp only [D8.chain, Nat.add_zero, CompT11.layLab, CompT11.wordOf, Option.map_some]
          exact congrArg some hcut.root_lab
        | succ t' =>
          have hcur := ih t' (by omega) (by omega)
          have hnd := hchain_nodes t' (by omega)
          have hadj_n : x.P.GS.Adj (v (j + 1 + t')) (v (j + 2 + t')) := by
            have := hadj_v (j + 1 + t') (by omega)
            rwa [show j + 1 + t' + 1 = j + 2 + t' by omega] at this
          have hch_child : ∃ idx, CompT11.layLab c (D8.chain c v j t' ++ [idx]) = some (v (j + 2 + t')) := by
            rcases hreal.2.2.2 (D8.chain c v j t') hnd (v (j + 1 + t')) (v (j + 2 + t')) hcur hadj_n with
              heq_u | ⟨hne_ch, hpar_lab⟩ | hex
            · exfalso; have := hinj_v (j + 2 + t') j (by omega) (by omega) heq_u; omega
            · exfalso
              cases t' with
              | zero => exact hne_ch rfl
              | succ t'' =>
                have hdl : (D8.chain c v j (t'' + 1)).dropLast = D8.chain c v j t'' := by simp [D8.chain]
                rw [hdl, ih t'' (by omega) (by omega)] at hpar_lab
                have := hinj_v (j + 1 + t'') (j + 2 + (t'' + 1)) (by omega) (by omega) (Option.some.inj hpar_lab)
                omega
            · exact hex
          obtain ⟨idx, hidx⟩ := hch_child
          have hsome : ((List.finRange (d - 1 + 1)).find?
              fun k => decide (CompT11.layLab c (D8.chain c v j t' ++ [k]) = some (v (j + 2 + t')))).isSome :=
            List.find?_isSome.mpr ⟨idx, List.mem_finRange idx, decide_eq_true hidx⟩
          obtain ⟨idx', hidx'⟩ := Option.isSome_iff_exists.mp hsome
          have hspec : CompT11.layLab c (D8.chain c v j t' ++ [idx']) = some (v (j + 2 + t')) :=
            of_decide_eq_true (by simpa using List.find?_some hidx')
          simp only [D8.chain, D8.nextIdx, hidx', Option.getD_some]
          simpa [show j + 1 + (t' + 1) = j + 2 + t' by omega] using hspec
    have ha_take_lab : ∀ t ≤ a.length, CompT11.layLab c (a.take t) = some (v (j + 1 + t)) := fun t ht => by
      rw [ha_take_chain t ht]; exact hchain_lab t ht
    -- Check `tv`, `tvO`, `yT` at `a`, and `k3Q`
    have htv0 : SC.Proj.tv T (D8.sigTD D (insert y σ)) [] = SC.Proj.tv T (D8.sigTD D (σ.erase y)) [] :=
      htv_eq none []
    have htvO0 : SC.Proj.tvO T (D8.sigTD D (insert y σ)) a (SC.Proj.pN (d - 1)) [] =
        SC.Proj.tvO T (D8.sigTD D (σ.erase y)) a (SC.Proj.pN (d - 1)) [] :=
      htv_eq (some (a, SC.Proj.pN (d - 1))) []
    have ha_pos : 0 < a.length := by rw [halen]; exact Nat.mul_pos (by omega) (by omega)
    have hyT_a : SC.Proj.yT (SC.Proj.pN (d - 1)) (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) a =
        SC.Proj.yT (SC.Proj.pN (d - 1)) (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) a := by
      have ha_lab : CompT11.layLab c a = some (v (j + 1 + a.length)) := by
        simpa using ha_take_lab a.length le_rfl
      have ha_ne : a ≠ [] := List.ne_nil_of_length_pos ha_pos
      have ha_dl_lab : CompT11.layLab c a.dropLast = some (v (j + a.length)) := by
        have : a.dropLast = a.take (a.length - 1) := List.dropLast_eq_take
        rw [this]; simpa [show j + 1 + (a.length - 1) = j + a.length by omega] using
          ha_take_lab (a.length - 1) (by omega)
      have hsp_a : D8.sigTD D (insert y σ) a = D8.sigTD D (σ.erase y) a :=
        hsig_eq (by rw [ha_lab]; intro h; exact hy_ne_v (j + 1 + a.length) (by omega) (by omega) (Option.some.inj h).symm)
      have hsp_dl : D8.sigTD D (insert y σ) a.dropLast = D8.sigTD D (σ.erase y) a.dropLast :=
        hsig_eq (by rw [ha_dl_lab]; intro h; exact hy_ne_v (j + a.length) (by omega) (by omega) (Option.some.inj h).symm)
      simp only [SC.Proj.yT, SC.Proj.parS, if_neg ha_ne, SC.Proj.sp, hsp_a, hsp_dl]
    -- Check `bA` at every regular block root `a.take (k * L0)` (`k < m`)
    have hbA_eq : ∀ k < m, ∀ s : SC.Proj.Pos (d - 1),
        SC.Proj.bA L0 T (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) (a.take (k * L0)) s =
        SC.Proj.bA L0 T (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) (a.take (k * L0)) s := by
      intro k hk s
      have hk1_le : (k + 1) * L0 ≤ a.length := by rw [halen]; exact Nat.mul_le_mul_right L0 hk
      have hk_le : k * L0 ≤ a.length := by
        have : k * L0 ≤ (k + 1) * L0 := Nat.mul_le_mul_right L0 (Nat.le_succ k); omega
      have hk_add_L : (k + 1) * L0 = k * L0 + L0 := Nat.succ_mul k L0
      have hpar_eq : SC.Proj.parS (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) (a.take (k * L0)) =
          SC.Proj.parS (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) (a.take (k * L0)) := by
        by_cases hk0 : k = 0
        · subst hk0; simp only [Nat.zero_mul, List.take_zero, SC.Proj.parS, ↓reduceIte]; exact hDu_eq
        · have hkl_pos : 0 < k * L0 := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)
          have hne : a.take (k * L0) ≠ [] := by
            intro h0; have := congrArg List.length h0
            rw [List.length_take_of_le hk_le] at this; simp at this; omega
          have hdl : (a.take (k * L0)).dropLast = a.take (k * L0 - 1) := by
            rw [List.dropLast_eq_take, List.length_take_of_le hk_le,
                List.take_take, Nat.min_eq_left (by omega)]
          have hlab_dl : CompT11.layLab c (a.take (k * L0)).dropLast = some (v (j + k * L0)) := by
            rw [hdl]; simpa [show j + 1 + (k * L0 - 1) = j + k * L0 by omega] using
              ha_take_lab (k * L0 - 1) (by omega)
          simp only [SC.Proj.parS, if_neg hne]
          exact hsig_eq (by rw [hlab_dl]; intro h; exact hy_ne_v (j + k * L0) (by omega) (by omega) (Option.some.inj h).symm)
      unfold SC.Proj.bA
      rw [hpar_eq]
      split_ifs
      · rfl
      · refine blkA_congr L0 _ _ _ _ (fun γ _ => htv_eq (some (a, SC.Proj.pN (d - 1))) (a.take (k * L0) ++ γ))
          (fun γ hγlen => ?_) s
        -- Show `layLab c (a.take (k * L0) ++ γ) ≠ some y`!
        refine hsig_eq fun hlab_y => ?_
        have hnd_q : a.take (k * L0) ++ γ ∈ SC.Proj.nodes (D8.T0D D) := hblk_node k hk γ (by omega)
        by_cases hpref_a : a.take (k * L0) ++ γ = a.take ((k + 1) * L0)
        · rw [hpref_a, ha_take_lab ((k + 1) * L0) hk1_le] at hlab_y
          exact hy_ne_v (j + 1 + (k + 1) * L0) (by omega) (by omega) (Option.some.inj hlab_y).symm
        · -- Find the FIRST index `t < L0` where `γ[t] ≠ a[k * L0 + t]`!
          have hex_diff : ∃ (t : ℕ) (ht : t < L0), γ[t]'(by omega) ≠ a[k * L0 + t]'(by omega) := by
            by_contra hall; push Not at hall
            apply hpref_a
            apply List.ext_getElem
            · rw [List.length_append, List.length_take_of_le hk_le,
                  List.length_take_of_le hk1_le, hγlen, hk_add_L]
            · intro idx h1 h2
              rw [List.getElem_take]
              have htk_len : (a.take (k * L0)).length = k * L0 := List.length_take_of_le hk_le
              by_cases hlt : idx < k * L0
              · rw [List.getElem_append_left (by omega), List.getElem_take]
              · rw [List.getElem_append_right (by omega)]
                simp only [htk_len]
                have hdiff_lt : idx - k * L0 < L0 := by
                  rw [List.length_take_of_le hk1_le, hk_add_L] at h2; omega
                have := hall (idx - k * L0) hdiff_lt
                simpa [Nat.add_sub_of_le (by omega : k * L0 ≤ idx)] using this
          classical
          let t := Nat.find hex_diff
          have ht_spec := Nat.find_spec hex_diff
          have ht_lt : t < L0 := ht_spec.1
          have ht_ne : γ[t]'(by omega) ≠ a[k * L0 + t]'(by omega) := ht_spec.2
          have ht_min : ∀ (s' : ℕ) (hs' : s' < t), γ[s']'(by omega) = a[k * L0 + s']'(by omega) := by
            intro s' hs'
            by_contra hne'
            exact Nat.find_min hex_diff hs' ⟨by omega, hne'⟩
          have hpref_eq : a.take (k * L0) ++ γ.take t = a.take (k * L0 + t) := by
            apply List.ext_getElem
            · rw [List.length_append, List.length_take_of_le hk_le,
                  List.length_take_of_le (by omega), List.length_take_of_le (by omega)]
            · intro idx h1 h2
              rw [List.getElem_take]
              have htk_len : (a.take (k * L0)).length = k * L0 := List.length_take_of_le hk_le
              by_cases hlt : idx < k * L0
              · rw [List.getElem_append_left (by omega), List.getElem_take]
              · rw [List.getElem_append_right (by omega), List.getElem_take]
                simp only [htk_len]
                have := ht_min (idx - k * L0) (by rw [List.length_take_of_le (by omega)] at h2; omega)
                simpa [Nat.add_sub_of_le (by omega : k * L0 ≤ idx)] using this
          set p₀ := a.take (k * L0 + t) with hp₀_def
          set u₀ := γ.drop t with hu₀_def
          have hq_split : a.take (k * L0) ++ γ = p₀ ++ u₀ := by
            rw [← hpref_eq, List.append_assoc, List.take_append_drop]
          have hp₀_lab : CompT11.layLab c p₀ = some (v (j + 1 + (k * L0 + t))) :=
            ha_take_lab (k * L0 + t) (by omega)
          have hnd_pu : p₀ ++ u₀ ∈ SC.Proj.nodes (D8.T0D D) := hq_split ▸ hnd_q
          have hvq_pu : CompT11.layLab c (p₀ ++ u₀) = some y := hq_split ▸ hlab_y
          obtain ⟨pw, hpw_path, hpw_len, _, hpw_v1⟩ :=
            walk_of_prefix_nodes x hcut hreal hnd_pu hp₀_lab hvq_pu
          have hu₀_cons : u₀ = γ[t]'(by omega) :: γ.drop (t + 1) := by
            rw [hu₀_def, List.drop_eq_getElem_cons (by omega)]
          have hlen_u₀ : u₀.length = L0 - t := by rw [hu₀_def, List.length_drop, hγlen]
          have hv1_lab : CompT11.layLab c (p₀ ++ [γ[t]'(by omega)]) = some (pw.getVert 1) :=
            hpw_v1 (γ[t]'(by omega)) (γ.drop (t + 1)) hu₀_cons
          have hp1_nd : p₀ ++ [γ[t]'(by omega)] ∈ SC.Proj.nodes (D8.T0D D) :=
            nodes_of_prefix ⟨γ.drop (t + 1), by rw [List.append_assoc, List.singleton_append, ← hu₀_cons]⟩ hnd_pu
          -- `pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) + 1)`
          have hne_fwd : pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) + 1) := by
            intro heq
            have ha_step : a.take (k * L0 + t + 1) = p₀ ++ [a[k * L0 + t]'(by omega)] :=
              List.take_succ_eq_append_getElem (by omega)
            have ha_step_nd : p₀ ++ [a[k * L0 + t]'(by omega)] ∈ SC.Proj.nodes (D8.T0D D) := by
              rw [← ha_step]
              have hsp1 : a.take (k * L0 + t + 1) = a.take (k * L0) ++ (a.take (k * L0 + t + 1)).drop (k * L0) := by
                conv_lhs => rw [← List.take_append_drop (k * L0) (a.take (k * L0 + t + 1))]
                rw [List.take_take, Nat.min_eq_left (by omega)]
              rw [hsp1]; exact hblk_node k hk _ (by rw [List.length_drop, List.length_take_of_le (by omega)]; omega)
            have ha_step_lab : CompT11.layLab c (p₀ ++ [a[k * L0 + t]'(by omega)]) =
                some (v (j + 1 + (k * L0 + t) + 1)) := by
              rw [← ha_step]; simpa [Nat.add_assoc] using ha_take_lab (k * L0 + t + 1) (by omega)
            have hinj_eq := (layLab_inj_nodes hcut).1 hp1_nd ha_step_nd (hv1_lab.trans ((congrArg some heq).trans ha_step_lab.symm))
            exact ht_ne (List.singleton_injective (List.append_cancel_left hinj_eq))
          -- `pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) - 1)`
          have hne_bwd : pw.getVert 1 ≠ v (j + 1 + (k * L0 + t) - 1) := by
            intro heq
            by_cases hkt0 : k * L0 + t = 0
            · have hv1_eq : CompT11.layLab c (p₀ ++ [γ[t]'(by omega)]) = some (v j) := by
                rw [hv1_lab, heq, hkt0]; simp
              exact (layLab_inj_nodes hcut).2 _ hp1_nd hv1_eq
            · have hpref_prev : a.take (k * L0 + t - 1) <+: p₀ := by
                refine ⟨p₀.drop (k * L0 + t - 1), ?_⟩
                conv_rhs => rw [← List.take_append_drop (k * L0 + t - 1) p₀]
                rw [hp₀_def, List.take_take, Nat.min_eq_left (by omega)]
              have hprev_nd : a.take (k * L0 + t - 1) ∈ SC.Proj.nodes (D8.T0D D) :=
                nodes_of_prefix hpref_prev (nodes_of_prefix (List.prefix_append p₀ u₀) hnd_pu)
              have hprev_lab : CompT11.layLab c (a.take (k * L0 + t - 1)) = some (v (j + 1 + (k * L0 + t) - 1)) := by
                simpa [show j + 1 + (k * L0 + t - 1) = j + 1 + (k * L0 + t) - 1 by omega] using
                  ha_take_lab (k * L0 + t - 1) (by omega)
              have hinj_eq := (layLab_inj_nodes hcut).1 hp1_nd hprev_nd (hv1_lab.trans ((congrArg some heq).trans hprev_lab.symm))
              have hlen_eq := congrArg List.length hinj_eq
              simp only [List.length_append, List.length_singleton, hp₀_def,
                List.length_take_of_le (by omega : k * L0 + t ≤ a.length),
                List.length_take_of_le (by omega : k * L0 + t - 1 ≤ a.length)] at hlen_eq
              omega
          -- Therefore `y ∈ strSet x.P.GS (Dc - 1) v i₁ j₂`, contradicting `hy_not_str`!
          apply hy_not_str
          unfold SC.Cover.strSet
          refine mem_union_right _ (mem_biUnion.mpr ⟨j + 1 + (k * L0 + t),
            mem_Ico.mpr ⟨by omega, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
          exact ⟨pw, hpw_path, by omega, fun _ => ⟨hne_fwd, Or.inr hne_bwd⟩⟩
    -- Induction on `expQ` using `hbA_eq`
    have hexpQ_eq : ∀ f k, k ≤ m →
        SC.Proj.expQ L0 T isReg (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) f (a.take (k * L0)) a =
        SC.Proj.expQ L0 T isReg (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) f (a.take (k * L0)) a := by
      intro f; induction f with
      | zero => intro _ _; rfl
      | succ f ihf =>
        intro k hk
        unfold SC.Proj.expQ
        split_ifs with heq hcond
        · rfl
        · have hklt : k < m := by
            by_contra hge; have hkeq : k = m := by omega
            subst hkeq; rw [← halen, List.take_length] at heq; exact heq rfl
          have htk_next : a.take ((a.take (k * L0)).length + L0) = a.take ((k + 1) * L0) := by
            rw [List.length_take_of_le (by rw [halen]; nlinarith)]; congr 1; ring
          rw [htk_next, hbA_eq k hklt, ihf (k + 1) (by omega)]
        · rfl
    have hk3Q_eq : SC.Proj.k3Q L0 T isReg (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ insert y σ)) (D8.sigTD D (insert y σ)) a =
        SC.Proj.k3Q L0 T isReg (some (a, SC.Proj.pN (d - 1)))
          (decide (D.u ∈ σ.erase y)) (D8.sigTD D (σ.erase y)) a := by
      simpa [SC.Proj.k3Q] using hexpQ_eq (a.length + 1) 0 (Nat.zero_le m)
    dsimp only
    rw [htv0, htvO0, hk3Q_eq, hyT_a, hDu_eq]

end TreeLocality

/-! ## Section 3. Unmatched physical & auxiliary vanishing wrappers -/

section UnmatchedVanish
open MeasureTheory
variable {d : ℕ} (x : Instc d)

/-- Any finite Gibbs sum of `hcD x.P.G (fun _ => lamc d) z σ * C σ` vanishes when `z ∈ x.P.S`
and `C` omits `σ` at `z`. -/
theorem unmatched_phys_sum_zero (hd : 2 ≤ d) {z : x.V} (hz : z ∈ x.P.S) (C : Finset x.V → ℂ)
    (hCt : ∀ σ, C (insert z σ) = C (σ.erase z)) :
    ∑ σ ∈ indepSets x.P.G x.P.S,
      (gibbsW x.P σ : ℂ) * (SCAn.Poisson.hcD x.P.G (fun _ => lamc d) z σ : ℂ) * C σ = 0 := by
  have h := SC.KID.unmatched_spin_sum_zero SC.Cover.N.proj_vanish_proof hd x.P z hz univ C
    (fun h => absurd (mem_univ z) h) hCt
  rw [← Finset.sum_subset (subset_univ (indepSets x.P.G x.P.S))] at h
  · refine (Finset.sum_congr rfl fun σ hσ => ?_).symm.trans h
    simp [SC.Phi.Hid2.spinLaw, hσ]
  · intro σ _ hσ; simp [SC.Phi.Hid2.spinLaw, hσ]

/-- Any integral over `Hid2.phaseLaw` of `(Hid2.phaseVal (φ q) - 1) * C φ` vanishes when `C` is
bounded measurable and independent of `φ q`. -/
theorem unmatched_aux_integral_zero (q : D8.Dart x) (C : (D8.Dart x → ℝ) → ℂ)
    (hCm : Measurable C) (hCb : ∃ M : ℝ, ∀ φ, ‖C φ‖ ≤ M)
    (hCt : ∀ φ (t : ℝ), C (Function.update φ q t) = C φ) :
    (∫ φ : D8.Dart x → ℝ, (SC.Phi.Hid2.phaseVal (φ q) - 1) * C φ ∂SC.Phi.Hid2.phaseLaw) = 0 := by
  have : IsProbabilityMeasure SC.Phi.Hid2.phaseLaw1 := SC.Phi.N2.phaseLaw1_prob
  have : IsProbabilityMeasure (SC.Phi.Hid2.phaseLaw (V := x.V)) := by
    unfold SC.Phi.Hid2.phaseLaw; infer_instance
  obtain ⟨M, hM⟩ := hCb
  have hph_cont : Continuous SC.Phi.Hid2.phaseVal := by unfold SC.Phi.Hid2.phaseVal; fun_prop
  have hph_bd : ∀ t : ℝ, ‖SC.Phi.Hid2.phaseVal t - 1‖ ≤ 3 := fun t => by
    calc ‖SC.Phi.Hid2.phaseVal t - 1‖
        ≤ ‖SC.Phi.Hid2.phaseVal t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 + 1 := by
        unfold SC.Phi.Hid2.phaseVal
        rw [norm_mul, Complex.norm_ofNat, mul_comm Complex.I (t : ℂ),
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_one]
      _ = 3 := by norm_num
  have hInt : Integrable (fun φ : D8.Dart x → ℝ => (SC.Phi.Hid2.phaseVal (φ q) - 1) * C φ)
      SC.Phi.Hid2.phaseLaw := by
    refine Integrable.of_bound ?_ (3 * max M 0) (ae_of_all _ fun φ => ?_)
    · exact (((hph_cont.measurable.comp (measurable_pi_apply q)).sub measurable_const).mul hCm).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hph_bd (φ q)) ((hM φ).trans (le_max_left M 0)) (norm_nonneg _) (by norm_num)
  unfold SC.Phi.Hid2.phaseLaw
  refine SC.KID.integral_pi_update_eq_zero SC.Phi.Hid2.phaseLaw1 q _ hInt fun φ => ?_
  have hrew : (fun t : ℝ => (SC.Phi.Hid2.phaseVal (Function.update φ q t q) - 1) *
      C (Function.update φ q t)) = fun t => (SC.Phi.Hid2.phaseVal t - 1) * C φ :=
    funext fun t => by rw [Function.update_self, hCt φ t]
  rw [hrew]
  exact SC.Cover.N.proj_vanish_proof.2 (C φ)

end UnmatchedVanish

end CritFPTAS.CA1V2J.P7.altAgy
