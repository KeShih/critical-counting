import CriticalCounting.Walks.Prop31.Word.Visits

/-!
# Walks Prop 3.1, lane L13: the exceptional-departure counts (B4.2.8), the `exc` field of `TypeHyps`

Paper (*Critical Ising and hard-core counting by compressing walks*, §9.2, tex 792–795):

> There are at most `τ_0^{−1} Σ_t G(a_t, v) ≤ P` tests passing (eq:source). For visits to `D_p` the
> expected remaining number from any raw prefix is bounded by `b(D_p)` before internal failure.
> Markov restarts thus give at most `P` such visits except on mass `e^{−cL⁴}`.

Blueprint B4.2.8 (i)–(ii), with R-B4b MINOR 1 (walks live in `S_*`) and MINOR 2 (the cutoff only
concerns prefixes of cost `≤ S`: on supported words it never fires).

For a supported (internally live, cost `≤ S`) word, an exceptional departure before the first
(b)-time is (a) a visit of the pivot to `A = D ∪ (S_* ∖ S_p)` or (c) a passing source test. The
sources are at most `τ₀⁻¹ Σ_t G(a_t, v) ≤ τ₀⁻¹ S` (W1 at `v`, symmetry); the visits exceed `2kM`
only on raw mass `≤ 2^{−k}` (`visits_tail`, from the potential of `Visits.lean` and L11's
`khas_tail`), where `M ≥ b_{S_*}(A)`.

## Main statements
* `visits_tail`: `P_raw(#visits to A > 2kM) ≤ 2^{−k}`.
* **`exc_of`**: the `exc` field of `TypeHyps` (literally) for `ε₁ = 2^{−k}`, any `N ≥ 2kM + τ₀⁻¹S`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Word

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Predict
  CriticalCounting.Walks.Prop31.Predict.FinFilt CriticalCounting.Walks.Prop31.Top

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- **Visits to `A`**: `P_raw(Σ_t c_t > 2kM) ≤ 2^{−k}` when `b_{S_*}(A) ≤ M`. -/
theorem visits_tail (hinj : PortInj P) (hd : 0 < d) (Sw A Sst : Finset V) (σ₀ : Dart V d) {L : ℕ}
    (hSw : Sw ⊆ Sst) {M : ℝ} (hMpos : 0 < M) (hM : AccLe G d Sst (indS A) M) {k : ℕ}
    (hk : 1 ≤ k) :
    (wordFilt d L hd).prob (fun χ => 2 * k * M <
      rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L 0 χ) ≤ (1 / 2 : ℝ) ^ k := by
  refine khas_tail (fun t χ => cV_nonneg P Sw A σ₀ χ t) (fun t => cV_meas P Sw A σ₀ hd t) hMpos
    ?_ hk 0
  intro t g hg hgm
  have h1 := sum_rem_le_psi P Sw A σ₀ hinj hd (L - t) t rfl g hg hgm
  have h2 : ∑ χ : Word d L, g χ * psiV P Sw A σ₀ χ t ≤ ∑ χ : Word d L, g χ * M :=
    sum_le_sum fun χ _ => mul_le_mul_of_nonneg_left
      (psiV_le P Sw A σ₀ Sst hSw hM hMpos.le χ t) (hg χ)
  unfold FinFilt.E
  simp only [wordFilt_p]
  rw [← mul_sum, ← mul_sum]
  have hp : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ L := by positivity
  have h3 : ∑ χ : Word d L, g χ * rem (fun t (χ : Word d L) => cV P Sw A σ₀ χ t) L t χ ≤
      M * ∑ χ : Word d L, g χ := by
    rw [mul_sum]
    have : ∑ χ : Word d L, g χ * M = ∑ χ : Word d L, M * g χ :=
      sum_congr rfl fun χ _ => mul_comm _ _
    linarith
  calc _ ≤ ((d : ℝ)⁻¹) ^ L * (M * ∑ χ : Word d L, g χ) := mul_le_mul_of_nonneg_left h3 hp
    _ = _ := by ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
  [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]

namespace Ctx

variable (c : Ctx V d Ω) {L : ℕ}

/-- A live word is alive at every departure. -/
lemma aliveW_of_live {q₀ : V} (hσ : c.σ₀.1 ∈ c.Sst.erase q₀) {χ : Word d L}
    (hL : Live P (c.Sst.erase q₀) (some c.σ₀) χ) (t : ℕ) (ht : t < L) :
    aliveW P (c.Sst.erase q₀) c.σ₀ χ t := by
  intro t' ht'
  rcases Nat.eq_zero_or_pos t' with h0 | hpos
  · subst h0
    exact ⟨c.σ₀.1, rfl, by simpa [emit, erUp_zero] using hσ⟩
  · obtain ⟨y, hy, hyS, hyE⟩ := hL (t' - 1) (by omega)
    rw [show t' - 1 + 1 = t' by omega] at hy hyE
    exact ⟨y.1, by simp [wPiv, wDart, hy], mem_sdiff.2 ⟨hyS, hyE⟩⟩

/-- **The `exc` field of `TypeHyps`** (B4.2.8): outside the raw event "more than `2kM` visits to
`A = D ∪ (S_* ∖ S_p)`" (mass `≤ 2^{−k}`), a supported word has at most `N` exceptional departures
before its first (b)-time, for any `N ≥ 2kM + τ₀⁻¹S`. -/
theorem exc_of (hinj : PortInj P) (hd : 0 < d) {q₀ : V} (hq : P.nbr c.σ₀.1 c.σ₀.2 = some q₀)
    (ρj : Word d L → ℝ) {S M : ℝ} {k N : ℕ}
    (hlive : ∀ χ, ρj χ ≠ 0 → c.σ₀.1 ∈ c.Sst ∧ c.σ₀.1 ≠ q₀ ∧
      (P.runF ⟨c.Sst.erase q₀, c.σ₀.1, c.σ₀.2⟩ L χ).isSome)
    (hW1 : ∀ χ, ρj χ ≠ 0 → AccLe G d c.Sst
      (Geom.nbW G (Geom.nomPath P c.σ₀.1 c.σ₀.2 q₀ L χ)) S)
    (hScut : S ≤ c.Scut) (hstS : c.st.S ⊆ c.Sst) (hv : c.vT P ∈ c.Sst)
    (hMpos : 0 < M) (hM : AccLe G d c.Sst (indS (c.D ∪ (c.Sst \ pSet P c.st c.p))) M)
    (hτ : 0 < c.τ₀) (hk : 1 ≤ k) (hN : 2 * k * M + c.τ₀⁻¹ * S ≤ N) :
    ∃ EX : Word d L → Prop, (wordFilt d L hd).prob EX ≤ (1 / 2 : ℝ) ^ k ∧
      ∀ χ, ρj χ ≠ 0 → ¬ EX χ →
        ((range L).filter (fun t => ¬ c.oC P χ t ∧ t < c.TbC P χ)).card ≤ N := by
  classical
  set Sw := c.Sst.erase q₀
  set A := c.D ∪ (c.Sst \ pSet P c.st c.p)
  refine ⟨fun χ => 2 * k * M < rem (fun t (χ : Word d L) => cV P Sw A c.σ₀ χ t) L 0 χ,
    visits_tail P hinj hd Sw A c.Sst c.σ₀ (erase_subset _ _) hMpos hM hk, fun χ hχ hEX => ?_⟩
  obtain ⟨hσS, hσq, hrun⟩ := hlive χ hχ
  have hσW : c.σ₀.1 ∈ Sw := mem_erase.2 ⟨hσq, hσS⟩
  have hL : Live P Sw (some c.σ₀) χ := (runF_isSome_iff P Sw c.σ₀.1 c.σ₀.2 χ).1 hrun
  have hal := c.aliveW_of_live P hσW hL
  have hW := hW1 χ hχ
  -- the cutoff never fires on supported words
  have hcut : ∀ t, t < L → AccLe G d c.Sst (c.preL P χ t) c.Scut := by
    intro t ht
    refine (hW.mono (fun z => ?_) hScut)
    rw [nbW_nomPath_eq P hq (Live.drt_isSome P hL L) z]
    unfold preL nbhdList
    have := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (show t + 1 ≤ L + 1 by omega))
      (fun i _ _ => nbO_nonneg (G := G) ((drt P (some (c.σ₀.1, c.σ₀.2)) χ i).map Prod.fst) z)
    simpa [wPiv, wDart] using this
  -- source weight of a departure
  set x : ℕ → ℝ := fun t => (wPiv P c.σ₀ χ t).elim 0 (fun a => gr G d c.Sst a (c.vT P))
  have hx0 : ∀ t, 0 ≤ x t := fun t => by
    simp only [x]; rcases wPiv P c.σ₀ χ t with _ | a
    · exact le_rfl
    · exact gr_nonneg G d c.Sst a _
  -- pointwise: an exceptional departure before `Tb` is a visit or a passing source test
  have hpt : ∀ t ∈ range L, (if ¬ c.oC P χ t ∧ t < c.TbC P χ then (1 : ℝ) else 0) ≤
      cV P Sw A c.σ₀ χ t + c.τ₀⁻¹ * x t := by
    intro t htr
    have ht := mem_range.1 htr
    have hcv0 := cV_nonneg P Sw A c.σ₀ χ t
    have hxt : 0 ≤ c.τ₀⁻¹ * x t := mul_nonneg (inv_nonneg.2 hτ.le) (hx0 t)
    split_ifs with h
    · obtain ⟨hno, hTb⟩ := h
      obtain ⟨a, ha, haW⟩ := hal t ht t le_rfl
      have hexc : Exc G d (c.Rt P χ t) c.R₀ c.τ₀ (wPiv P c.σ₀ χ t) (c.vT P) := by
        by_contra he; exact hno ⟨ht, he, hcut t ht⟩
      have hnB : ¬ stopB (c.Rt P χ t) (c.vT P) := by
        intro hb
        exact not_of_lt_hitTime (Q := fun t => stopB (c.Rt P χ t) (c.vT P))
          (by unfold TbC at hTb; convert hTb) hb
      rcases hexc with hA | hB | hC
      · -- a visit to `A`
        have haR : a ∉ c.Rt P χ t := hA a ha
        have haA : a ∈ A := by
          obtain ⟨haS, haE⟩ := mem_sdiff.1 haW
          by_contra hnot
          simp only [A, mem_union, mem_sdiff, not_or, not_and, not_not] at hnot
          apply haR
          simp only [Rt, wRes, mem_sdiff, mem_union, notMem_empty, or_false]
          exact ⟨⟨hnot.2 (mem_erase.1 haS).2, hnot.1⟩, haE⟩
        have : cV P Sw A c.σ₀ χ t = 1 := by
          unfold cV; rw [if_pos ⟨ht, hal t ht, a, ha, haA⟩]
        linarith
      · exact absurd hB hnB
      · -- a passing source test
        obtain ⟨z, hz, hzv⟩ := hC
        rw [ha] at hz; cases hz
        have hR : c.Rt P χ t ⊆ c.Sst := fun w hw => hstS (pSet_subset P c.st c.p
          (by simp only [Rt, wRes, mem_sdiff] at hw; exact hw.1.1))
        have h1 : c.τ₀ ≤ x t := by
          simp only [x, ha, Option.elim_some]
          exact hzv.trans ((shortG_le_green _ _ _ _).trans (Geom.green_onSet_anti hR _ _))
        have h2 : 1 ≤ c.τ₀⁻¹ * x t := by rw [le_inv_mul_iff₀ hτ, mul_one]; exact h1
        linarith
    · positivity
  have hxs : ∀ t, x t ≤ ∑ z, gr G d c.Sst (c.vT P) z * nbO G (wPiv P c.σ₀ χ t) z := by
    intro t
    simp only [x]
    rcases wPiv P c.σ₀ χ t with _ | a
    · exact sum_nonneg fun z _ => mul_nonneg (gr_nonneg G d c.Sst _ z) (nbO_nonneg (G := G) _ _)
    · simp only [Option.elim_some]
      rw [show gr G d c.Sst a (c.vT P) = gr G d c.Sst (c.vT P) a by
        unfold gr; exact HardCore.Walk.green_symm _ _]
      exact site_le_nb (G := G) (d := d) c.Sst _ a a (mem_insert_self _ _)
  have hsum : ∑ t ∈ range L, x t ≤ S := by
    calc ∑ t ∈ range L, x t
        ≤ ∑ t ∈ range L, ∑ z, gr G d c.Sst (c.vT P) z * nbO G (wPiv P c.σ₀ χ t) z :=
          sum_le_sum fun t _ => hxs t
      _ = ∑ z, gr G d c.Sst (c.vT P) z * ∑ t ∈ range L, nbO G (wPiv P c.σ₀ χ t) z := by
          rw [sum_comm]; simp only [mul_sum]
      _ ≤ ∑ z, gr G d c.Sst (c.vT P) z * Geom.nbW G (Geom.nomPath P c.σ₀.1 c.σ₀.2 q₀ L χ) z :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (list_le_nbW P hq hrun z)
            (gr_nonneg G d c.Sst _ z)
      _ ≤ S := hW _ hv
  have hrem : rem (fun t (χ : Word d L) => cV P Sw A c.σ₀ χ t) L 0 χ ≤ 2 * k * M := not_lt.1 hEX
  have hcard : (((range L).filter (fun t => ¬ c.oC P χ t ∧ t < c.TbC P χ)).card : ℝ) ≤ N := by
    calc (((range L).filter (fun t => ¬ c.oC P χ t ∧ t < c.TbC P χ)).card : ℝ)
        = ∑ t ∈ range L, (if ¬ c.oC P χ t ∧ t < c.TbC P χ then (1 : ℝ) else 0) := by
          rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]; simp
      _ ≤ ∑ t ∈ range L, (cV P Sw A c.σ₀ χ t + c.τ₀⁻¹ * x t) := sum_le_sum hpt
      _ = rem (fun t (χ : Word d L) => cV P Sw A c.σ₀ χ t) L 0 χ + c.τ₀⁻¹ * ∑ t ∈ range L, x t := by
          rw [sum_add_distrib, ← mul_sum]; unfold rem; rw [range_eq_Ico]
      _ ≤ 2 * k * M + c.τ₀⁻¹ * S := add_le_add hrem
          (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hτ.le))
      _ ≤ N := hN
  exact_mod_cast hcard

end Ctx

end CriticalCounting.Walks.Prop31.Word
