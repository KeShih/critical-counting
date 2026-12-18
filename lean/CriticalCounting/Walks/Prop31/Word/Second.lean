import CriticalCounting.Walks.Prop31.Word.Extend
import CriticalCounting.Walks.Prop31.Word.MBound
import CriticalCounting.Walks.Prop31.Join.Masses
import Mathlib.Analysis.MeanInequalities

/-!
# Walks Prop 3.1, lane L13: the second term of (eq:remaining) (B4.2.15–B4.2.16)

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 821–823):

> For the second, put `q = 2/r = 2 − 4/(P_1+2)` and write `[q]` for entrywise power. [...]
> `G(G^{[q]}) ⪯ G`. Dropping restrictions and using symmetry yields
> `𝒮 H_{pt}^q ≤ (G G^{[q]} s̄)(x) ⪯ 1`. Hölder with (eq:M) bounds the second term.

Blueprint B4.2.16 (B4.2.15 is L11's `green_powq_le`). Instead of Hölder we use the pointwise
weighted AM–GM (Young) inequality `M^{2−r} H ≤ ((2−r)/2) M² + (r/2) H^{2/r}`, which gives
`𝒮(1_{ord} M^{2−r} H) ≤ 𝒮 M² + 𝒮 H^q` (the same conclusion `⪯ 1` once both are `⪯ 1`).
O3 ("prefixes are vertex-simple, so `Σ_{p : x → v} P(p) ≤ G(x,v)`") is proved from L9's prefix
lists (`vlist_inj` under `PortInj`, `vlist_mem_SP`, `resG_eq_green_onSet`).

## Main statements
* `young_rpow`: `a^{2−r} b ≤ ((2−r)/2) a² + (r/2) b^{2/r}`.
* `sum_prefTree_end_le` (O3): `Σ_{p ∈ prefTree, v_p = v} P(p) ≤ G_{S}(x, v)` (`S = st.S`).
* `secondTerm_young`: `𝒮(1_{ord} M^{2−r} H_{pt}) ≤ 𝒮 M² + 𝒮(H_{pt}^q)`.
* **`secondTerm_Hq`**: `𝒮(H_{pt}^q) ≤ C_gp·S` with `C_gp` the constant of `green_powq_le`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict

/-- **Young / weighted AM–GM**: `a^{2−r} b ≤ ((2−r)/2) a² + (r/2) b^{2/r}` for `a, b ≥ 0`, `0 < r ≤ 2`. -/
lemma young_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r) (hr2 : r ≤ 2) :
    a ^ (2 - r) * b ≤ (2 - r) / 2 * a ^ (2 : ℝ) + r / 2 * b ^ (2 / r) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := (2 - r) / 2) (w₂ := r / 2)
    (p₁ := a ^ (2 : ℝ)) (p₂ := b ^ (2 / r)) (by linarith) (by linarith)
    (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _) (by ring)
  have e1 : (a ^ (2 : ℝ)) ^ ((2 - r) / 2) = a ^ (2 - r) := by
    rw [← Real.rpow_mul ha]; congr 1; ring
  have e2 : (b ^ (2 / r)) ^ (r / 2) = b := by
    rw [← Real.rpow_mul hb, show 2 / r * (r / 2) = 1 by field_simp, Real.rpow_one]
  rw [e1, e2] at h
  exact h

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-! ### O3: the prefix tree is a family of simple paths -/

section O3

variable (P : PortNumbering G d)

lemma live_of_mem_prefTree {st : HState V d} {p : Pref d} (hp : p ∈ prefTree P st) :
    (P.runF st p.1 p.2).isSome := by
  simp only [prefTree, mem_sigma, mem_filter, mem_univ, true_and] at hp
  exact hp.2

lemma mu_of_mem_prefTree {st : HState V d} {p : Pref d} (hp : p ∈ prefTree P st) :
    Hist.mu P st p.1 p.2 = ((d : ℝ)⁻¹) ^ p.1 := by
  simp [Hist.mu, live_of_mem_prefTree P hp]

lemma pEnd_eq_stOf {st : HState V d} {p : Pref d} (hp : (P.runF st p.1 p.2).isSome) :
    pEnd P st p = (Join.stOf P st p.1 p.2).x := by
  unfold pEnd Join.stOf
  rcases h : P.runF st p.1 p.2 with _ | s'
  · rw [h] at hp; cases hp
  · simp

/-- **O3**: `Σ_{p ∈ prefTree, v_p = v} P(p) ≤ G_{st.S}(st.x, v)` (prefixes are vertex-simple paths in
the alive set; `PortInj` makes the slot word ↦ path map injective). -/
theorem sum_prefTree_end_le (hinj : PortInj P) (st : HState V d) (hst : P.Good st) (v : V) :
    ∑ p ∈ (prefTree P st).filter (fun p => pEnd P st p = v), Hist.mu P st p.1 p.2 ≤
      HardCore.Walk.green (Geom.onSet G st.S) d st.x v := by
  classical
  set A := (prefTree P st).filter (fun p => pEnd P st p = v)
  set g : Pref d → List V := fun p => Join.vlist P st p.1 p.2
  have hlive : ∀ p ∈ A, Join.Live P st p.1 p.2 := fun p hp =>
    live_of_mem_prefTree P (mem_filter.1 hp).1
  have hinjA : Set.InjOn g A := by
    rintro ⟨t, w⟩ hp ⟨t', w'⟩ hp' he
    have hlen := congrArg List.length he
    simp only [g, Join.length_vlist] at hlen
    have htt : t = t' := by omega
    subst htt
    have h1 : Join.Live P st t w := hlive ⟨t, w⟩ hp
    have h2 : Join.Live P st t w' := hlive ⟨t, w'⟩ hp'
    have hww := Join.vlist_inj hinj h1 h2 he
    rw [hww]
  have hsub : A.image g ⊆ Join.pathsIn G st.S st.x v := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hl
    have hL := hlive p hp
    rw [Join.mem_pathsIn]
    refine ⟨Join.vlist_mem_SP hL, Join.vlist_getLast p.1 p.2, ?_, fun z hz => ?_⟩
    · rw [Join.vlist_head, ← pEnd_eq_stOf P hL]
      exact congrArg some (mem_filter.1 hp).2
    · -- all vertices are alive in `st.S`
      change z ∈ Join.vlist P st p.1 p.2 at hz
      have hsplit := List.take_append_drop p.1 (Join.vlist P st p.1 p.2)
      rw [← hsplit, List.mem_append] at hz
      rcases hz with hz | hz
      · exact Join.take_vlist_mem hL z hz
      · have hdrop : (Join.vlist P st p.1 p.2).drop p.1 = [st.x] := by
          have h1 : ((Join.vlist P st p.1 p.2).drop p.1).length = 1 := by
            rw [List.length_drop, Join.length_vlist]; omega
          obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp h1
          have h2 := Join.vlist_getLast (P := P) (s₀ := st) p.1 p.2
          rw [← hsplit, hc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h2
          rw [hc]; simpa using h2
        rw [hdrop, List.mem_singleton] at hz
        rw [hz]; exact hst.1
  calc ∑ p ∈ A, Hist.mu P st p.1 p.2 = ∑ p ∈ A, HardCore.Geometry.wt d (g p) := by
        refine sum_congr rfl fun p hp => ?_
        rw [mu_of_mem_prefTree P (mem_filter.1 hp).1]
        simp [HardCore.Geometry.wt, g, Join.length_vlist, inv_pow]
    _ = ∑ l ∈ A.image g, HardCore.Geometry.wt d l := (sum_image hinjA).symm
    _ ≤ ∑ l ∈ Join.pathsIn G st.S st.x v, HardCore.Geometry.wt d l :=
        sum_le_sum_of_subset_of_nonneg hsub fun l _ _ => HardCore.Geometry.wt_nonneg d l
    _ = HardCore.Walk.green (Geom.onSet G st.S) d st.x v :=
        Join.resG_eq_green_onSet hst.1 v

end O3

/-! ### The second term -/

section Second

variable (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j)))

/-- **Young step of B4.2.16**: `𝒮(1_{ord} M^{2−r} H_{pt}) ≤ 𝒮 M² + 𝒮(H_{pt}^{2/r})`. -/
theorem secondTerm_young (c0 : Ctx V d (Supp ρ)) {r : ℝ} (hr0 : 0 < r) (hr2 : r ≤ 2) :
    sumS P c0.st ρ (fun p j χ t => if (ctxOf σ ρ c0 p j).oC P χ t then
        (ctxOf σ ρ c0 p j).μC P χ t ^ (2 - r) * (ctxOf σ ρ c0 p j).Hpt P χ t else 0) ≤
      sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2) +
      sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ (2 / r)) := by
  have h := sumS_lin P (V' := V) ρ c0.st 1 1 0 (fun p j χ t => (ctxOf σ ρ c0 p j).μC P χ t ^ 2)
    (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ (2 / r)) (fun _ _ _ _ => 0)
  simp only [one_mul, zero_mul, add_zero] at h
  rw [← h]
  refine sumS_mono P c0.st ρ fun p j χ t => ?_
  have hμ : 0 ≤ (ctxOf σ ρ c0 p j).μC P χ t := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hH := (ctxOf σ ρ c0 p j).Hpt_nonneg P χ t
  have hY := young_rpow hμ hH hr0 hr2
  have h1 : 0 ≤ (ctxOf σ ρ c0 p j).μC P χ t ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (ctxOf σ ρ c0 p j).Hpt P χ t ^ (2 / r) := Real.rpow_nonneg hH _
  rw [Real.rpow_two] at hY
  split_ifs
  · nlinarith
  · positivity

/-- **B4.2.16 (`𝒮 H_{pt}^q ⪯ 1`)**: with `G = G_{Gs}` the Green function of the current graph
(`st.S ⊆ Gs`), O3, the visit masses `hsbar` (`Σ_j E_{ρ_j} Σ_t 𝟙_{N[a_t]} ≤ s̄`), (W2)
`Σ_z G(x,z)s̄(z) ≤ S` and L11's `green_powq_le` (B4.2.15):
`𝒮(H_{pt}^q) ≤ greenPowConst·A·(⌊log₂n⌋+2)²·ℓ(n)·S`. -/
theorem secondTerm_Hq (hd2 : 2 ≤ d) (hinj : PortInj P) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (c0 : Ctx V d (Supp ρ)) (hst : P.Good c0.st) (Gs : Finset V) (hstS : c0.st.S ⊆ Gs)
    {q A S : ℝ} (hq1 : 1 ≤ q) (hq2 : q ≤ 2) (hA : (2 * (Fintype.card V : ℝ)) ^ (2 - q) ≤ A)
    (sbar : V → ℝ) (hsbar : ∀ z, ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
      ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) z ≤ sbar z)
    (hS : ∑ z, gr G d Gs c0.st.x z * sbar z ≤ S) :
    sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ q) ≤
      greenPowConst d * A * ((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ) ^ 2 *
        Geom.ell (Fintype.card V) * S := by
  classical
  set Gr : V → V → ℝ := fun a b => HardCore.Walk.green (Geom.onSet G Gs) d a b
  set Cg := greenPowConst d * A * ((Nat.log 2 (Fintype.card V) + 2 : ℕ) : ℝ) ^ 2 *
    Geom.ell (Fintype.card V)
  have hGr0 : ∀ a b, 0 ≤ Gr a b := fun a b => HardCore.Walk.green_nonneg _ _
  have hq0 : 0 ≤ q := by linarith
  -- the pivot's Green weight to `v`, as a function of an optional pivot
  set hv : Option V → V → ℝ := fun y v => match y with
    | none => 0
    | some a => Gr a v ^ q
  have hv0 : ∀ y v, 0 ≤ hv y v := fun y v => by
    rcases y with _ | a
    · exact le_rfl
    · exact Real.rpow_nonneg (hGr0 a v) q
  -- (a) dropping restrictions
  have hHle : ∀ p j (χ : Word d (ℓ j)) t, (ctxOf σ ρ c0 p j).Hpt P χ t ^ q ≤
      hv (wPiv P (σ j) χ t) (pEnd P c0.st p) := by
    intro p j χ t
    have hR : (ctxOf σ ρ c0 p j).Rt P χ t ⊆ Gs := fun z hz => by
      have h1 : z ∈ pSet P c0.st p := by
        simp only [Ctx.Rt, wRes, mem_sdiff] at hz; exact hz.1.1
      exact hstS (pSet_subset P c0.st p h1)
    unfold Ctx.Hpt
    show (match wPiv P (σ j) χ t with
      | none => 0
      | some a => HardCore.Walk.green (Geom.onSet G ((ctxOf σ ρ c0 p j).Rt P χ t)) d a
          (pEnd P c0.st p)) ^ q ≤ hv (wPiv P (σ j) χ t) (pEnd P c0.st p)
    rcases wPiv P (σ j) χ t with _ | a
    · simp [hv, show (0 : ℝ) ^ q = 0 from Real.zero_rpow (by linarith)]
    · exact Real.rpow_le_rpow (HardCore.Walk.green_nonneg _ _)
        (Geom.green_onSet_anti hR a _) hq0
  -- (b), (c): the outer sum through the end vertex and O3
  set F : V → ℝ := fun v => ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
    ∑ t ∈ range (ℓ j), hv (wPiv P (σ j) χ t) v
  have hF0 : ∀ v, 0 ≤ F v := fun v => sum_nonneg fun j _ => sum_nonneg fun χ _ =>
    mul_nonneg (ρ.nonneg j χ) (sum_nonneg fun t _ => hv0 _ _)
  have hmu : ∀ p ∈ prefTree P c0.st, 0 ≤ Hist.mu P c0.st p.1 p.2 :=
    fun p _ => Hist.mu_nonneg P c0.st p.1 p.2
  have step1 : sumS P c0.st ρ (fun p j χ t => (ctxOf σ ρ c0 p j).Hpt P χ t ^ q) ≤
      ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * F (pEnd P c0.st p) :=
    sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => sum_le_sum
      fun χ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hHle p j χ t) (ρ.nonneg j χ))
      (hmu p hp)
  have step2 : ∑ p ∈ prefTree P c0.st, Hist.mu P c0.st p.1 p.2 * F (pEnd P c0.st p) ≤
      ∑ v, Gr c0.st.x v * F v := by
    rw [← sum_fiberwise (prefTree P c0.st) (pEnd P c0.st)]
    refine sum_le_sum fun v _ => ?_
    calc ∑ p ∈ (prefTree P c0.st).filter (fun p => pEnd P c0.st p = v),
          Hist.mu P c0.st p.1 p.2 * F (pEnd P c0.st p)
        = (∑ p ∈ (prefTree P c0.st).filter (fun p => pEnd P c0.st p = v),
            Hist.mu P c0.st p.1 p.2) * F v := by
          rw [sum_mul]
          exact sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
      _ ≤ HardCore.Walk.green (Geom.onSet G c0.st.S) d c0.st.x v * F v :=
          mul_le_mul_of_nonneg_right (sum_prefTree_end_le P hinj c0.st hst v) (hF0 v)
      _ ≤ Gr c0.st.x v * F v :=
          mul_le_mul_of_nonneg_right (Geom.green_onSet_anti hstS _ _) (hF0 v)
  -- (d) visits
  have hsbar0 : ∀ z, 0 ≤ sbar z := fun z => (sum_nonneg fun j _ => sum_nonneg fun χ _ =>
    mul_nonneg (ρ.nonneg j χ) (sum_nonneg fun t _ => nbO_nonneg (G := G) _ _)).trans (hsbar z)
  have hvle : ∀ y v, hv y v ≤ ∑ a, Gr a v ^ q * nbO G y a := by
    intro y v
    rcases y with _ | b
    · simp only [hv, nbO, mul_zero, sum_const_zero, le_refl]
    · simp only [hv, nbO, indS, mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      exact single_le_sum (f := fun a => Gr a v ^ q) (fun a _ => Real.rpow_nonneg (hGr0 a v) q)
        (by simp [HardCore.Geometry.nbhd])
  have step3 : ∀ v, F v ≤ ∑ a, Gr a v ^ q * sbar a := by
    intro v
    calc F v ≤ ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j),
          ∑ a, Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a :=
          sum_le_sum fun j _ => sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
            (sum_le_sum fun t _ => hvle _ v) (ρ.nonneg j χ)
      _ = ∑ a, Gr a v ^ q * (∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ *
            ∑ t ∈ range (ℓ j), nbO G (wPiv P (σ j) χ t) a) := by
          calc ∑ j, ∑ χ : Word d (ℓ j), ρ.p j χ * ∑ t ∈ range (ℓ j),
                ∑ a, Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a
              = ∑ j, ∑ χ : Word d (ℓ j), ∑ t ∈ range (ℓ j), ∑ a,
                  ρ.p j χ * (Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a) := by simp only [mul_sum]
            _ = ∑ j, ∑ χ : Word d (ℓ j), ∑ a, ∑ t ∈ range (ℓ j),
                  ρ.p j χ * (Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a) :=
                sum_congr rfl fun j _ => sum_congr rfl fun χ _ => sum_comm
            _ = ∑ j, ∑ a, ∑ χ : Word d (ℓ j), ∑ t ∈ range (ℓ j),
                  ρ.p j χ * (Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a) :=
                sum_congr rfl fun j _ => sum_comm
            _ = ∑ a, ∑ j, ∑ χ : Word d (ℓ j), ∑ t ∈ range (ℓ j),
                  ρ.p j χ * (Gr a v ^ q * nbO G (wPiv P (σ j) χ t) a) := sum_comm
            _ = _ := by
                simp only [mul_sum]
                exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => sum_congr rfl fun χ _ =>
                  sum_congr rfl fun t _ => by ring
      _ ≤ ∑ a, Gr a v ^ q * sbar a := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hsbar a) (Real.rpow_nonneg (hGr0 a v) q)
  -- (e) symmetry and `G G^{[q]} ⪯ G`
  have hdegS : ∀ v, (Geom.onSet G Gs).degree v ≤ d + 1 := Geom.onSet_degree hdeg Gs
  have step4 : ∑ v, Gr c0.st.x v * F v ≤ Cg * S := by
    calc ∑ v, Gr c0.st.x v * F v ≤ ∑ v, Gr c0.st.x v * ∑ a, Gr a v ^ q * sbar a :=
          sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (step3 v) (hGr0 _ _)
      _ = ∑ a, sbar a * ∑ v, Gr c0.st.x v * Gr v a ^ q := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
          rw [show Gr a v = Gr v a from HardCore.Walk.green_symm a v]
          ring
      _ ≤ ∑ a, sbar a * (Cg * Gr c0.st.x a) := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (green_powq_le hd2 hdegS hq1 hq2 hA c0.st.x a) (hsbar0 a)
      _ = Cg * ∑ a, gr G d Gs c0.st.x a * sbar a := by
          rw [mul_sum]; exact sum_congr rfl fun a _ => by simp only [gr, Gr]; ring
      _ ≤ Cg * S := by
          have hCg : 0 ≤ Cg := by
            have h1 := greenPowConst_pos d
            have h2 : 0 ≤ A := le_trans (by positivity) hA
            have h3 : 0 ≤ Geom.ell (Fintype.card V) := by
              unfold Geom.ell; exact Real.log_nonneg (by linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)])
            positivity
          exact mul_le_mul_of_nonneg_left hS hCg
  exact step1.trans (step2.trans step4)

end Second

end CriticalCounting.Walks.Prop31.Word
