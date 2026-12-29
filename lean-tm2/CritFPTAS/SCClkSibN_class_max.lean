import CritFPTAS.SCClkSibBasic

/-!
# scclksib node `class_max` ([CLASS-MAX]): proof (sorry-free)

Frozen statement: `SCClkSibNodes.lean` (`N.class_max`, sha256 `0d3b99b5…a569`), conclusion
`ClassMaxStmt d` (`SCClkSibDefs.lean`). No `may_assume` hypotheses.

Source (clocks.md §9): "For each residue class of `l mod h`, multiply these factors in order. The
resulting nonnegative supermartingale sampled at the successive endpoints has the expectation of the
square root of its maximum bounded by 2, by the `1/y` crossing bound".

Proof (Burkholder function at `r = 1/2`, sampled at the class endpoints). With `M_t = e^{classSum_t}`,
`Y_t = max(1, max_{m ≤ t} M_m)` and `Φ_t = √Y_t + M_t/√Y_t`, strong induction on the horizon
(the skeleton of `SCGreen.class_supermart_of`) gives `E Φ_N ≤ 2`:
* off the endpoints `Φ` is read on the previous prefix (`classSum`, `preMax` unchanged);
* at an endpoint `N = s + ℓ` (`s ≡ c`), with `Y' = Y_{s-1}` read on the prefix of length `s − 1`,
  `M_N ≤ Y_N ≤ max(Y', M_N)` and `√z + M/√z` increasing on `[M, ∞)` give
  `Φ_N ≤ √Y' + M_N/√Y'`; the factor `e^{X_N − A_s}` is integrated by `SCGreen.class_supermart_step`
  (`E[e^{X_{s+ℓ}} | 𝓕_s] ≤ e^{A_s}`), returning `E Φ_{s-1} ≤ 2`; the first endpoint uses
  `SCGreen.class_supermart`.
Finally `max_m e^{classSum_m/2} ≤ √Y_N ≤ Φ_N`.

Reused (root): `SCGreen.class_supermart`, `class_supermart_step`, `class_supermart_split`,
`class_supermart_classSum_wpre`, `class_supermart_wpre_wpre`, `class_supermart_wpre_self`,
`class_supermart_gap`, `condE_wpre_mul`, `sum_mass_wpre` (sngreenFinal / sngreenN_class_supermart);
`preMax` lemmas of `SCClkSibBasic`. Negative search: no maximal inequality for class products on the
letter model (`SCAngTree.cross_le` needs per-step row conditions).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkSib
namespace NP

open Finset SCGreen

variable {d : ℕ}

/-- `√z + M/√z` decreases from `max(Y', M)` down to `Y'`: if `M ≤ Y ≤ max(Y', M)` and `Y' ≥ 1`
then `√Y + M/√Y ≤ √Y' + M/√Y'`. -/
theorem class_max_f_le {M Y Y' : ℝ} (hM : 0 ≤ M) (hY' : 1 ≤ Y') (hY1 : M ≤ Y)
    (hY2 : Y ≤ max Y' M) (hY0 : 1 ≤ Y) :
    Real.sqrt Y + M / Real.sqrt Y ≤ Real.sqrt Y' + M / Real.sqrt Y' := by
  set a := Real.sqrt Y with ha
  set b := Real.sqrt Y' with hb
  have ha1 : 1 ≤ a := by rw [ha, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY0
  have hb1 : 1 ≤ b := by rw [hb, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hY'
  have ha2 : a ^ 2 = Y := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = Y' := Real.sq_sqrt (by linarith)
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  rcases le_or_gt M Y' with hMY | hMY
  · -- `Y ≤ Y'`, so `a ≤ b`, and `ab ≥ a² ≥ M`
    have hYY : Y ≤ Y' := hY2.trans (max_le le_rfl hMY)
    have hab : a ≤ b := by rw [ha, hb]; exact Real.sqrt_le_sqrt hYY
    have e : b + M / b - (a + M / a) = (b - a) * (a * b - M) / (a * b) := by
      field_simp; ring
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ a * b - M := by nlinarith
    have : 0 ≤ (b - a) * (a * b - M) / (a * b) := div_nonneg (mul_nonneg h1 h2) (by positivity)
    linarith
  · -- `Y = M`
    have hYM : Y = M := le_antisymm (hY2.trans (max_le hMY.le le_rfl)) hY1
    have ha2' : a ^ 2 = M := ha2.trans hYM
    have e : b + M / b - (a + M / a) = (b - a) ^ 2 / b := by
      rw [← ha2']; field_simp; ring
    have : 0 ≤ (b - a) ^ 2 / b := div_nonneg (sq_nonneg _) hbpos.le
    linarith

/-- `max_{m ≤ N+1} F(P_m) = max(max_{m ≤ N} F(P_m), F(P_{N+1}))`, read on the prefix of length `N`. -/
theorem class_max_preMax_succ (F : Fn d) {N : ℕ} (w : Word d (N + 1)) :
    preMax F (N + 1) w = max (preMax F N (wpre w N (Nat.le_succ N))) (F (N + 1) w) := by
  apply le_antisymm
  · refine preMax_le F w (fun m hm => ?_)
    rcases Nat.lt_or_ge m (N + 1) with h | h
    · have hmN : m ≤ N := by omega
      have e : wpre w m hm = wpre (wpre w N (Nat.le_succ N)) m hmN :=
        (class_supermart_wpre_wpre w (Nat.le_succ N) hmN).symm
      rw [e]
      exact (le_preMax F _ m hmN).trans (le_max_left _ _)
    · obtain rfl : m = N + 1 := le_antisymm hm h
      rw [class_supermart_wpre_self]
      exact le_max_right _ _
  · refine max_le (preMax_le F _ (fun m hm => ?_)) (le_preMax_self F w)
    rw [class_supermart_wpre_wpre w (Nat.le_succ N) hm]
    exact le_preMax F w m (hm.trans (Nat.le_succ N))

/-- `M_t = e^{classSum_t}`. -/
def cmM (ℓ c : ℕ) (X A : Fn d) : Fn d := fun t w => Real.exp (classSum ℓ c X A t w)

/-- `Y_t = max(1, max_{m ≤ t} M_m)`. -/
def cmY (ℓ c : ℕ) (X A : Fn d) : Fn d := fun t w => max 1 (preMax (cmM ℓ c X A) t w)

/-- `Φ_t = √Y_t + M_t/√Y_t`. -/
def cmPhi (ℓ c : ℕ) (X A : Fn d) : Fn d := fun t w =>
  Real.sqrt (cmY ℓ c X A t w) + cmM ℓ c X A t w / Real.sqrt (cmY ℓ c X A t w)

theorem cmY_one_le (ℓ c : ℕ) (X A : Fn d) (t : ℕ) (w : Word d t) : 1 ≤ cmY ℓ c X A t w :=
  le_max_left _ _

theorem cmM_le_cmY (ℓ c : ℕ) (X A : Fn d) (t : ℕ) (w : Word d t) :
    cmM ℓ c X A t w ≤ cmY ℓ c X A t w :=
  (le_preMax_self _ w).trans (le_max_right _ _)

/-- Off the endpoints the class sum is read on the previous prefix (as in `class_supermart_of`). -/
theorem class_max_classSum_off (ℓ c : ℕ) (X A : Fn d) {N₀ : ℕ}
    (hI : ¬ ∃ s, N₀ + 1 = s + ℓ ∧ s % (ℓ + 1) = c) (w : Word d (N₀ + 1)) :
    classSum ℓ c X A (N₀ + 1) w = classSum ℓ c X A N₀ (wpre w N₀ (Nat.le_succ N₀)) := by
  rw [class_supermart_classSum_wpre]
  unfold classSum
  refine Finset.sum_congr rfl fun s' _ => if_congr ?_ rfl rfl
  refine and_congr_right fun h => ⟨fun h2 => ?_, fun h2 => by omega⟩
  by_contra hne
  exact hI ⟨s', by omega, h⟩

/-- Between consecutive endpoints `s₀` and `s + ℓ` (`s = s₀ + 1 ≡ c`) the class sum is constant. -/
theorem class_max_classSum_between (ℓ c : ℕ) (X A : Fn d) {s₀ : ℕ}
    (hs : (s₀ + 1) % (ℓ + 1) = c) (w : Word d (s₀ + 1 + ℓ)) {m : ℕ} (hm1 : s₀ ≤ m)
    (hm2 : m < s₀ + 1 + ℓ) :
    classSum ℓ c X A m (wpre w m hm2.le) =
      classSum ℓ c X A s₀ (wpre w s₀ (by omega)) := by
  rw [class_supermart_classSum_wpre, class_supermart_classSum_wpre]
  refine Finset.sum_congr rfl fun s' _ => if_congr ?_ rfl rfl
  refine and_congr_right fun h => ⟨fun h2 => ?_, fun h2 => by omega⟩
  have hlt : s' < s₀ + 1 := by omega
  have := class_supermart_gap hlt (h.trans hs.symm)
  omega

/-- The first endpoints: before `ℓ` (class `c = 0`) every class sum vanishes. -/
theorem class_max_classSum_early (ℓ c : ℕ) (X A : Fn d) {m : ℕ} (hm : m < ℓ) (w : Word d m) :
    classSum ℓ c X A m w = 0 := by
  unfold classSum
  exact Finset.sum_eq_zero fun s' _ => if_neg fun h => by omega

theorem class_max_sum_mass (hd : 2 ≤ d) (N : ℕ) : ∑ w : Word d N, mass d N = 1 := by
  have h := sum_mass_wpre (d := d) hd (Nat.zero_le N) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h]
  simp [mass]

/-- **`E Φ_N ≤ 2`** (the Burkholder function at `r = 1/2`). -/
theorem class_max_phi (hd : 2 ≤ d) (ℓ c : ℕ) (X A : Fn d)
    (hXA : ∀ s (w : Word d s), condE (fun m w' => Real.exp (X m w')) ℓ s w ≤ Real.exp (A s w))
    (N : ℕ) : nomE (cmPhi ℓ c X A) N ≤ 2 := by
  have hmass : ∀ n, 0 ≤ mass d n := fun n => by unfold mass; positivity
  have hcwm : ∀ (k t : ℕ) (f : Word d t → ℝ) (F : Fn d) (t' : ℕ) (u : Word d t') (ht : t ≤ t'),
      condE (fun m w => (if h : t ≤ m then f (wpre w t h) else 0) * F m w) k t' u =
        f (wpre u t ht) * condE F k t' u := fun k _ f F t' u ht => condE_wpre_mul k f F t' u ht
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  by_cases hI : ∃ s, N = s + ℓ ∧ s % (ℓ + 1) = c
  · obtain ⟨s, rfl, hs⟩ := hI
    rcases s with _ | s₀
    · -- the first endpoint `N = ℓ`: `Y_N = max(1, M_N)`, `Φ_N ≤ 1 + M_N`
      have hpt : ∀ w : Word d (0 + ℓ), cmPhi ℓ c X A (0 + ℓ) w ≤ 1 + cmM ℓ c X A (0 + ℓ) w := by
        intro w
        have hY2 : cmY ℓ c X A (0 + ℓ) w ≤ max 1 (cmM ℓ c X A (0 + ℓ) w) := by
          refine max_le (le_max_left _ _) (preMax_le _ w (fun m hm => ?_))
          rcases Nat.lt_or_ge m (0 + ℓ) with h | h
          · have : cmM ℓ c X A m (wpre w m hm) = 1 := by
              unfold cmM; rw [class_max_classSum_early ℓ c X A (by omega)]; simp
            rw [this]; exact le_max_left _ _
          · obtain rfl : m = 0 + ℓ := le_antisymm hm h
            rw [class_supermart_wpre_self]; exact le_max_right _ _
        have h := class_max_f_le (Real.exp_pos _).le le_rfl (cmM_le_cmY ℓ c X A _ w) hY2
          (cmY_one_le ℓ c X A _ w)
        rw [Real.sqrt_one, div_one] at h
        unfold cmPhi; exact h
      calc nomE (cmPhi ℓ c X A) (0 + ℓ)
          ≤ nomE (fun t w => 1 + cmM ℓ c X A t w) (0 + ℓ) := nomE_mono _ hpt
        _ = 1 + nomE (fun t w => Real.exp (classSum ℓ c X A t w)) (0 + ℓ) := by
            unfold nomE cmM
            rw [show (∑ w : Word d (0 + ℓ), mass d (0 + ℓ) *
                (1 + Real.exp (classSum ℓ c X A (0 + ℓ) w))) =
              ∑ w : Word d (0 + ℓ), mass d (0 + ℓ) +
                ∑ w : Word d (0 + ℓ), mass d (0 + ℓ) * Real.exp (classSum ℓ c X A (0 + ℓ) w) by
              rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring,
              class_max_sum_mass hd]
        _ ≤ 1 + 1 := by gcongr; exact class_supermart hd ℓ c X A hXA (0 + ℓ)
        _ = 2 := by norm_num
    · -- a later endpoint `N = s + ℓ`, `s = s₀ + 1`
      set s := s₀ + 1 with hsdef
      have hs₀N : s₀ ≤ s + ℓ := by omega
      set Y' : Word d s₀ → ℝ := fun v => cmY ℓ c X A s₀ v with hY'
      set M' : Word d s₀ → ℝ := fun v => cmM ℓ c X A s₀ v with hM'
      -- the class sum at the endpoint
      have hsplit : ∀ w : Word d (s + ℓ), classSum ℓ c X A (s + ℓ) w =
          classSum ℓ c X A s₀ (wpre (wpre w s (Nat.le_add_right s ℓ)) s₀ (Nat.le_succ s₀)) +
            (X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ))) := by
        intro w
        rw [class_supermart_split ℓ c X A hs w, class_supermart_wpre_wpre,
          class_supermart_classSum_wpre]
        congr 1
        refine Finset.sum_congr rfl fun s' _ => ?_
        exact if_congr (and_congr_right fun _ => by omega) rfl rfl
      -- pointwise: `Φ_N ≤ √Y' + M_N/√Y'`
      have hpt : ∀ w : Word d (s + ℓ), cmPhi ℓ c X A (s + ℓ) w ≤
          Real.sqrt (Y' (wpre w s₀ hs₀N)) + cmM ℓ c X A (s + ℓ) w / Real.sqrt (Y' (wpre w s₀ hs₀N)) := by
        intro w
        have hY2 : cmY ℓ c X A (s + ℓ) w ≤ max (Y' (wpre w s₀ hs₀N)) (cmM ℓ c X A (s + ℓ) w) := by
          refine max_le ((cmY_one_le ℓ c X A s₀ _).trans (le_max_left _ _))
            (preMax_le _ w (fun m hm => ?_))
          rcases Nat.lt_or_ge m (s + ℓ) with h | h
          · rcases Nat.lt_or_ge m s₀ with h' | h'
            · have e : wpre w m hm = wpre (wpre w s₀ hs₀N) m h'.le :=
                (class_supermart_wpre_wpre w hs₀N h'.le).symm
              rw [e]
              exact ((le_preMax _ _ m h'.le).trans (le_max_right _ _)).trans (le_max_left _ _)
            · have hb := class_max_classSum_between ℓ c X A hs w h' h
              have e : cmM ℓ c X A m (wpre w m hm) = cmM ℓ c X A s₀ (wpre w s₀ hs₀N) := by
                unfold cmM; rw [hb]
              rw [e]
              exact (cmM_le_cmY ℓ c X A s₀ _).trans (le_max_left _ _)
          · obtain rfl : m = s + ℓ := le_antisymm hm h
            rw [class_supermart_wpre_self]; exact le_max_right _ _
        exact class_max_f_le (Real.exp_pos _).le (cmY_one_le ℓ c X A s₀ _)
          (cmM_le_cmY ℓ c X A _ w) hY2 (cmY_one_le ℓ c X A _ w)
      -- the two parts
      have hpart1 : ∑ w : Word d (s + ℓ), mass d (s + ℓ) * Real.sqrt (Y' (wpre w s₀ hs₀N)) =
          ∑ v : Word d s₀, mass d s₀ * Real.sqrt (Y' v) :=
        sum_mass_wpre hd hs₀N (fun v => Real.sqrt (Y' v))
      set g : Word d s → ℝ := fun u => classSum ℓ c X A s₀ (wpre u s₀ (Nat.le_succ s₀)) -
        Real.log (Real.sqrt (Y' (wpre u s₀ (Nat.le_succ s₀)))) with hg
      have hYpos : ∀ v, 0 < Real.sqrt (Y' v) := fun v =>
        Real.sqrt_pos.2 (lt_of_lt_of_le one_pos (cmY_one_le ℓ c X A s₀ v))
      have hpart2 : ∑ w : Word d (s + ℓ), mass d (s + ℓ) *
            (cmM ℓ c X A (s + ℓ) w / Real.sqrt (Y' (wpre w s₀ hs₀N))) ≤
          ∑ u : Word d s, mass d s * Real.exp (g u) := by
        set S : Fn d := fun t w => (if h : s ≤ t then g (wpre w s h) else 0) + (X t w -
          (if h : s ≤ t then A s (wpre w s h) else 0)) with hSdef
        have hS : ∀ w : Word d (s + ℓ), S (s + ℓ) w = g (wpre w s (Nat.le_add_right s ℓ)) +
            (X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ))) := by
          intro w; simp only [hSdef, dif_pos (Nat.le_add_right s ℓ)]
        have hstep := class_supermart_step hcwm ℓ X A hXA S s g hS
        have e2 : ∀ w : Word d (s + ℓ),
            wpre (wpre w s (Nat.le_add_right s ℓ)) s₀ (Nat.le_succ s₀) = wpre w s₀ hs₀N :=
          fun w => class_supermart_wpre_wpre w _ _
        have hpw : ∀ w : Word d (s + ℓ), cmM ℓ c X A (s + ℓ) w / Real.sqrt (Y' (wpre w s₀ hs₀N)) =
            Real.exp (S (s + ℓ) w) := by
          intro w
          rw [hS w]
          have hgw : g (wpre w s (Nat.le_add_right s ℓ)) = classSum ℓ c X A s₀ (wpre w s₀ hs₀N) -
              Real.log (Real.sqrt (Y' (wpre w s₀ hs₀N))) := by
            simp only [hg]; rw [e2 w]
          rw [hgw]
          have hM : cmM ℓ c X A (s + ℓ) w = Real.exp (classSum ℓ c X A s₀ (wpre w s₀ hs₀N) +
              (X (s + ℓ) w - A s (wpre w s (Nat.le_add_right s ℓ)))) := by
            unfold cmM; rw [hsplit w, e2 w]
          rw [hM]
          have hp := hYpos (wpre w s₀ hs₀N)
          rw [Real.exp_add, Real.exp_add, Real.exp_sub (classSum ℓ c X A s₀ (wpre w s₀ hs₀N)),
            Real.exp_log hp]
          field_simp
        refine le_trans (le_of_eq ?_) hstep
        unfold nomE
        exact sum_congr rfl fun w _ => by rw [hpw w]
      have hpart3 : ∑ u : Word d s, mass d s * Real.exp (g u) =
          ∑ v : Word d s₀, mass d s₀ * (M' v / Real.sqrt (Y' v)) := by
        have h := sum_mass_wpre hd (Nat.le_succ s₀) (fun v => M' v / Real.sqrt (Y' v))
        rw [← h]
        refine sum_congr rfl fun u _ => ?_
        congr 1
        have hp := hYpos (wpre u s₀ (Nat.le_succ s₀))
        simp only [hg, hM']
        rw [Real.exp_sub, Real.exp_log hp]
        rfl
      calc nomE (cmPhi ℓ c X A) (s + ℓ)
          ≤ ∑ w : Word d (s + ℓ), mass d (s + ℓ) * (Real.sqrt (Y' (wpre w s₀ hs₀N)) +
              cmM ℓ c X A (s + ℓ) w / Real.sqrt (Y' (wpre w s₀ hs₀N))) :=
            sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hpt w) (hmass _)
        _ = ∑ w : Word d (s + ℓ), mass d (s + ℓ) * Real.sqrt (Y' (wpre w s₀ hs₀N)) +
              ∑ w : Word d (s + ℓ), mass d (s + ℓ) *
                (cmM ℓ c X A (s + ℓ) w / Real.sqrt (Y' (wpre w s₀ hs₀N))) := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun w _ => by ring
        _ ≤ ∑ v : Word d s₀, mass d s₀ * Real.sqrt (Y' v) +
              ∑ v : Word d s₀, mass d s₀ * (M' v / Real.sqrt (Y' v)) := by
            rw [hpart1, ← hpart3]; gcongr
        _ = nomE (cmPhi ℓ c X A) s₀ := by
            unfold nomE cmPhi
            rw [← sum_add_distrib]
            exact sum_congr rfl fun v _ => by simp only [hY', hM']; ring
        _ ≤ 2 := ih s₀ (by omega)
  · rcases N with _ | N₀
    · -- horizon `0`, not an endpoint: `Φ_0 = 2`
      have h0 : ∀ w : Word d 0, classSum ℓ c X A 0 w = 0 := by
        intro w
        unfold classSum
        refine Finset.sum_eq_zero fun s' hs' => if_neg ?_
        rintro ⟨h1, h2⟩
        have hs'0 : s' = 0 := by simpa using hs'
        subst hs'0
        exact hI ⟨0, by omega, h1⟩
      have hphi : ∀ w : Word d 0, cmPhi ℓ c X A 0 w = 2 := by
        intro w
        have hM1 : cmM ℓ c X A 0 w = 1 := by unfold cmM; rw [h0]; simp
        have hP : preMax (cmM ℓ c X A) 0 w = 1 := by
          apply le_antisymm
          · refine preMax_le _ w (fun m hm => ?_)
            obtain rfl : m = 0 := by omega
            rw [class_supermart_wpre_self, hM1]
          · rw [← hM1]; exact le_preMax_self _ w
        have hY1 : cmY ℓ c X A 0 w = 1 := by unfold cmY; rw [hP]; simp
        unfold cmPhi; rw [hY1, hM1]; norm_num
      unfold nomE
      simp only [hphi]
      rw [← sum_mul, class_max_sum_mass hd]; norm_num
    · -- off the endpoints `Φ` is read on the previous prefix
      have hc : ∀ w : Word d (N₀ + 1), cmPhi ℓ c X A (N₀ + 1) w =
          cmPhi ℓ c X A N₀ (wpre w N₀ (Nat.le_succ N₀)) := by
        intro w
        have hM : cmM ℓ c X A (N₀ + 1) w = cmM ℓ c X A N₀ (wpre w N₀ (Nat.le_succ N₀)) := by
          unfold cmM; rw [class_max_classSum_off ℓ c X A hI w]
        have hY : cmY ℓ c X A (N₀ + 1) w = cmY ℓ c X A N₀ (wpre w N₀ (Nat.le_succ N₀)) := by
          unfold cmY
          rw [class_max_preMax_succ, hM, max_eq_left (le_preMax_self _ _)]
        unfold cmPhi; rw [hM, hY]
      unfold nomE
      simp only [hc]
      rw [sum_mass_wpre hd (Nat.le_succ N₀) (fun v => cmPhi ℓ c X A N₀ v)]
      exact ih N₀ (by omega)

/-- **[CLASS-MAX]** (frozen `N.class_max`; signature verbatim). -/
theorem class_max {d : ℕ} (hd : 2 ≤ d) : ClassMaxStmt d := by
  intro ℓ c X A hXA N
  refine (nomE_mono N fun w => ?_).trans (class_max_phi hd ℓ c X A hXA N)
  refine (preMax_le _ w (fun m hm => ?_))
  -- `e^{classSum_m/2} = √(M_m) ≤ √(Y_N) ≤ Φ_N`
  have h1 : Real.exp (classSum ℓ c X A m (wpre w m hm) / 2) =
      Real.sqrt (cmM ℓ c X A m (wpre w m hm)) := by
    unfold cmM; rw [SCClkRows.NP.rd_sqrt_exp]
  rw [h1]
  have h2 : cmM ℓ c X A m (wpre w m hm) ≤ cmY ℓ c X A N w :=
    (le_preMax _ w m hm).trans (le_max_right _ _)
  have h3 : 0 ≤ cmM ℓ c X A N w / Real.sqrt (cmY ℓ c X A N w) :=
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  unfold cmPhi
  exact (Real.sqrt_le_sqrt h2).trans (le_add_of_nonneg_right h3)

end NP
end SCClkSib
end CritFPTAS

#print axioms CritFPTAS.SCClkSib.NP.class_max
