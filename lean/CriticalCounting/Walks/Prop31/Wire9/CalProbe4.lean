import CriticalCounting.Walks.Prop31.Wire9.CalProbe3

/-!
# Walks Prop 3.1, lane L17 (Wire9): the probe bound at a continuation node (B4.3.2), main step

See `CalProbe3.lean`. **`probe_fail`**: at a nonstopped node `y ≠ []` of the continuation tree of
an ordinary departure, for a probe residual `W ⊆ W_y(ω)` containing the site and missing at most
`v` besides the deleted vertices of `W_y(ω)`:
`fail(⟨W, y_s, ι_s⟩, R₀) ≤ τ₀ + (d+1)(M₀(y) + Σ_{z∈S_*} K(y_s,z) J_z(ω))`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

/-- **The probe bound at a continuation node** (B4.3.2). -/
theorem probe_fail (hd : 2 ≤ d) (hinj : PortInj P) (hτ1 : c0.τ₀ ≤ 1) (hst : c0.st.S ⊆ Sst)
    (hstG : P.Good c0.st) {u₀ : V} (hS0 : c0.st.S = Sst.erase u₀) (hu₀ : u₀ ∈ c0.D)
    {qj : V} (hq : P.nbr (σ j).1 (σ j).2 = some qj) (hqD : qj ∈ c0.D)
    (hp : p ∈ prefTree P c0.st) (ho : (ctxOf σ ρ c0 p j).oC P χ t)
    (R₀ : ℕ) (hR₀ : R₀ = c0.R₀) (y : List (Fin d)) (hns : tstop P (ctxOf σ ρ c0 p j) χ t y = false) (hy0 : y ≠ [])
    (a : AsgS (Supp ρ) c0.s) {bt : Dart V d} (hbt : tβ P (ctxOf σ ρ c0 p j) χ t y = some bt)
    (Wp : Finset V) (hW : Wp ⊆ tWf P (ctxOf σ ρ c0 p j) χ t y a.1) (hWb : bt.1 ∈ Wp)
    (hWv : ∀ z, z ∉ Wp → z = pEnd P c0.st p ∨ z ∉ tWf P (ctxOf σ ρ c0 p j) χ t y a.1) :
    fail P ⟨Wp, bt.1, bt.2⟩ R₀ ≤ c0.τ₀ + (d + 1) * (M0c P Sst σ ρ c0 p j χ t R₀ (R₀ + 1) y +
      ∑ z ∈ Sst, kW P (ctxOf σ ρ c0 p j) χ t Sst R₀ y z * maskS c0.Dw ∅ z c0.s a) := by
  classical
  set c := ctxOf σ ρ c0 p j with hcdef
  set v := pEnd P c0.st p
  have hd1 : 1 ≤ d := by omega
  -- the root
  obtain ⟨bt₀, hbt₀, hb₀R, -, -⟩ := nonstop_site P c χ t (wordOf y) 0 hτ1
    (not_cStop_of_tstop P c χ t hns (Nat.zero_le _))
  have hw0 : wDart P (σ j) χ t = some bt₀ := hbt₀
  have h0 : tβ P c χ t [] = some bt₀ := hbt₀
  have htl : t < ℓ j := ho.1
  have hRcst := Rt_subset_cst P Sst σ ρ c0 hst p j χ t
  have hcst : cstF P Sst σ c0.D j χ t = ⟨(Sst \ c0.D) \ emit P (σ j) χ t, bt₀.1, bt₀.2⟩ :=
    cst_of_wDart P hw0
  rw [hcst] at hRcst
  have hb0R' : bt₀.1 ∈ c.Rt P χ t := by
    have : c.cR P χ t (wordOf y) 0 = c.Rt P χ t := by simp [Ctx.cR, cRes, erUp_zero]
    rw [this] at hb₀R; exact hb₀R
  have hrok := rootOK_of_wDart P hq hqD htl hw0 (hRcst hb0R')
  obtain ⟨hqf, hqfS⟩ := qf_spec P hrok
  rw [cst_of_wDart P hw0] at hqf hqfS
  set Scst := (Sst \ c0.D) \ emit P (σ j) χ t
  set qf0 := qf P Sst c0.D (σ j) χ t
  -- the node
  obtain ⟨bt', hbt', hbtR, hbv, hvR⟩ := nonstop_site P c χ t (wordOf y) y.length hτ1
    (not_cStop_of_tstop P c χ t hns le_rfl)
  have hbb : bt' = bt := by
    have : tβ P c χ t y = some bt' := hbt'
    rw [hbt] at this; exact (Option.some_injective _ this).symm
  subst hbb
  -- liveness of the continuation word from the Rep-5 root
  have hns' : tstop P c χ t ([] ++ List.ofFn (wordOf y)) = false := by
    rw [List.nil_append, ofFn_wordOf]; exact hns
  have hR0 : tR P c χ t [] = c.Rt P χ t := by simp [tR, Ctx.cR, cRes, erUp_zero]
  have hL0 := live_below P c χ t hτ1 [] h0 (wordOf y) hns'
  rw [hR0] at hL0
  have hL := hL0.mono P hRcst
  have hrun := runF_of_live P hL
  have hdrt : drt P (some bt₀) (wordOf y) y.length = some bt' := by
    have := tβ_append P c χ t [] (wordOf y)
    rw [h0, List.nil_append, ofFn_wordOf] at this
    rw [← this]; exact hbt
  rw [hdrt] at hrun
  simp only [Option.map_some] at hrun
  have hs1 : 1 ≤ y.length := List.length_pos_iff.2 hy0
  obtain ⟨c', r, hg, hnb, hSP, herase, hdep⟩ := gdata P (S := Scst) (T := Sst)
    (fun z hz => (mem_sdiff.1 (mem_sdiff.1 hz).1).1) (hRcst hb0R') hqf hqfS hs1 hrun
  simp only at hg hnb
  -- residual sets
  have htR : tR P c χ t y = c.Rt P χ t \ erUp P (some bt₀) (wordOf y) y.length := by
    rw [tR_eq P c χ t y h0, hR0]
  have hWR : Wp ⊆ tR P c χ t y := fun z hz => by
    have := hW hz; rw [tWf_eq] at this; exact (mem_sdiff.1 this).1
  have hRtp : c.Rt P χ t ⊆ pSet P c0.st p := fun z hz => by
    simp only [Ctx.Rt, wRes, mem_sdiff, c, ctxOf] at hz; exact hz.1.1
  have hdead : ∀ z ∈ c' :: r, z ∉ Wp := fun z hz hzW => by
    have := hWR hzW; rw [htR] at this; exact (mem_sdiff.1 this).2 (herase z hz)
  -- the probe bound of L14
  have hprobe := probe_le P hd1 (CriticalCounting.HardCore.Walk.degree_le_of_portNumbering P) hinj (S := Wp) (Sst := Sst)
    (y := bt'.1) (ι := bt'.2) (pr := c') (r := r) (Plain := plain P Sst σ ρ c0 j χ a.1)
    (Pp := pPiv P ρ c0 p) (v := v)
    (fun z hz => hst (pSet_subset P c0.st p (hRtp (by
      have := hWR hz; rw [htR] at this; exact (mem_sdiff.1 this).1))))
    hWb hnb (hdead c' (List.mem_cons_self)) hSP hdead ?_ (pPiv_sub P ρ c0 hstG hp hst)
    (fun z hz hzW => pPiv_dead P ρ c0 hp hz (hRtp (by
      have := hWR hzW; rw [htR] at this; exact (mem_sdiff.1 this).1)))
    (pEnd_not_pPiv P ρ c0 hstG hp) hWR hvR R₀
  · -- bound the four terms
    have hv1 : Kle (Geom.onSet G (tR P c χ t y)) d R₀ bt'.1 v ≤ c0.τ₀ := by
      have hn := not_cStop_of_tstop P c χ t hns le_rfl
      simp only [Ctx.cStop, Exc, not_or] at hn
      have hC := hn.1.2.2
      simp only [stopC, not_exists, not_and, not_le] at hC
      have := (hC bt'.1 (by simp [Ctx.cSite, hbt'])).le
      rw [hR₀]
      exact this
    have hgOf : gOf P (cstF P Sst σ c0.D) (qfF P Sst σ c0.D) j χ t y.length (wordOf y) =
        bt'.1 :: c' :: r := by
      show eOf P (cstF P Sst σ c0.D j χ t).x (qfF P Sst σ c0.D j χ t)
          (cstF P Sst σ c0.D j χ t).inc y.length (wordOf y) ++ [(cstF P Sst σ c0.D j χ t).x] = _
      rw [hcst]; exact hg
    have hend : endV P (cstF P Sst σ c0.D j χ t) y.length (wordOf y) = bt'.1 := by
      show ((P.runF (cstF P Sst σ c0.D j χ t) y.length (wordOf y)).map HState.x).getD
          (cstF P Sst σ c0.D j χ t).x = bt'.1
      rw [hcst, hrun]; rfl
    have hpl := plain_sum_le P Sst σ ρ c0 j χ R₀ bt'.1 a
    have hkW : ∑ z ∈ Sst, kW P c χ t Sst R₀ y z * maskS c0.Dw ∅ z c0.s a =
        ∑ z ∈ Sst, Kle (Geom.onSet G Sst) d R₀ bt'.1 z * maskS c0.Dw ∅ z c0.s a :=
      sum_congr rfl fun z hz => by
        simp only [kW]
        rw [show tβ P c χ t y = some bt' from hbt']
        simp [hz]
    have hM : M0c P Sst σ ρ c0 p j χ t R₀ (R₀ + 1) y =
        (∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ bt'.1 z) +
        (∑ z, Kle (Geom.onSet G Sst) d R₀ bt'.1 z * Aχ P σ j χ z) +
        (max (Geom.hz (Geom.onSet G Sst) d (bt'.1 :: c' :: r) (R₀ + 1)) 0 +
          qp (Geom.onSet G Sst) d (pPiv P ρ c0 p) v (R₀ + 1) bt'.1) := by
      simp only [M0c, retM, hend, hgOf]
      rfl
    rw [hkW, hM]
    have hK1 := sum_nonneg fun z (_ : z ∈ c0.D) => Kle_nonneg (d := d) (Geom.onSet G Sst) R₀ bt'.1 z
    have hK2 := sum_nonneg fun z (_ : z ∈ (univ : Finset V)) =>
      mul_nonneg (Kle_nonneg (d := d) (Geom.onSet G Sst) R₀ bt'.1 z) (Aχ_nonneg P σ j χ z)
    have hK3 := sum_nonneg fun z (_ : z ∈ Sst) =>
      mul_nonneg (Kle_nonneg (d := d) (Geom.onSet G Sst) R₀ bt'.1 z)
        (by unfold maskS; split_ifs <;> norm_num : (0 : ℝ) ≤ maskS c0.Dw ∅ z c0.s a)
    have hz0 := le_max_left (Geom.hz (Geom.onSet G Sst) d (bt'.1 :: c' :: r) (R₀ + 1)) 0
    have hz1 := le_max_right (Geom.hz (Geom.onSet G Sst) d (bt'.1 :: c' :: r) (R₀ + 1)) 0
    have hq0 := qp_nonneg (d := d) (Geom.onSet G Sst) (pPiv P ρ c0 p) v (R₀ + 1) bt'.1
    have hd0 : (1 : ℝ) ≤ d + 1 := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
    refine hprobe.trans ?_
    nlinarith
  · -- the classification of the deleted vertices (`hDel`)
    intro z hzS hzW
    rcases hWv z hzW with hzv | hzT
    · exact Or.inl hzv
    right
    have hzT' : z ∈ tR P c χ t y → z ∈ Asg.U c0.Dw a.1 := by
      intro hzR
      by_contra hU
      apply hzT
      rw [tWf_eq]; exact mem_sdiff.2 ⟨hzR, hU⟩
    by_cases hzR : z ∈ tR P c χ t y
    · left
      simp only [plain, mem_filter]
      exact ⟨hzS, Or.inr (Or.inr (hzT' hzR))⟩
    by_cases hzRt : z ∈ c.Rt P χ t
    · have hzE : z ∈ erUp P (some bt₀) (wordOf y) y.length := by
        by_contra hE; exact hzR (by rw [htR]; exact mem_sdiff.2 ⟨hzRt, hE⟩)
      obtain ⟨i, hi, b, hb, hzb⟩ := erUp_cover P hzE
      have hbm := hdep i hi b hb
      rcases hzb with rfl | hadj
      · exact Or.inr (Or.inr (Or.inr (Or.inl hbm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b.1, hbm, hadj.symm⟩)))
    · by_cases hzP : z ∈ pSet P c0.st p
      · by_cases hzD : z ∈ c0.D
        · left; simp only [plain, mem_filter]; exact ⟨hzS, Or.inl hzD⟩
        · have hzE : z ∈ emit P (σ j) χ t := by
            by_contra hE
            apply hzRt
            simp only [Ctx.Rt, wRes, c, ctxOf, mem_sdiff, mem_union, notMem_empty, or_false]
            exact ⟨⟨hzP, hzD⟩, hE⟩
          obtain ⟨i, hi, b, hb, hzb⟩ := erUp_cover P hzE
          left
          simp only [plain, mem_filter]
          refine ⟨hzS, Or.inr (Or.inl ?_)⟩
          have hpiv : wPiv P (σ j) χ i = some b.1 := by simp [wPiv, hb]
          have hnb1 : nbO G (wPiv P (σ j) χ i) z = 1 := by
            rw [hpiv]
            simp only [nbO, indS, nbhd, mem_insert, SimpleGraph.mem_neighborFinset]
            rw [if_pos]; rcases hzb with h | h
            · exact Or.inl h
            · exact Or.inr h
          unfold Aχ
          rw [← hnb1]
          exact single_le_sum (f := fun t' => nbO G (wPiv P (σ j) χ t') z)
            (fun _ _ => nbO_nonneg (G := G) _ _) (mem_range.2 (by omega))
      · rcases outer_cover P ρ c0 hS0 hp hzS hzP with hzu | hzp | hzp
        · left; simp only [plain, mem_filter]; exact ⟨hzS, Or.inl (hzu ▸ hu₀)⟩
        · exact Or.inr (Or.inl hzp)
        · exact Or.inr (Or.inr (Or.inl hzp))
end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
