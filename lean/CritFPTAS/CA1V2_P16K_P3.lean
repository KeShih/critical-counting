import CritFPTAS.CA1V2_P16K_I

/-!
# P16K-P3. R5 at components (P3): the predictor eliminated

Frozen target: `P16K.P3` and its split `P3a`, `P3b` (lean/CritFPTAS/CA1V2_P16K_I.lean, file
SHA-256 `d54fe678…a151`; statement SHA-256 `P3` `8a9a5053…`, `P3a` `f43b7d27…`, `P3b`
`19293f41…`; reports/P16K-pieces.md §2 (P3)). Proof source combination.md §2.2 (B28)–(B29).

## Proved here (no `sorry`, standard axioms)

* `linear_play_eq`: under (B28) on every `Good` word (`variation ≤ allowance`) the guard of
  `Predict.play` removes nothing, so `linear (play f r) = linear r` on good words.
* **Doob potential** (generic, any `G` on slot sequences): `ext`, `condPot`, `condPot_split`,
  `drift_condPot`, `driftSum_condPot`, `condPot_full`, and
  `linear_hedge_condPot : G (slots w) = linear (hedge (condPot t G)) w + ext G t []`.
  The hedge of the conditional-expectation potential has zero drift, so it absorbs every
  centred fluctuation of `G` exactly; its quadratic variation is `changes (condPot t G)`
  (`Predict.changes_bound`).
* **Policy-free forms of the frozen pieces.** `P3U`, `P3aU` (unguarded predictor plus (B28)) and
  `P3Doob`, `P3aDoob` (no policy at all: a function `G` of the view, the cover and the slot
  sequence, its uniform mean `ext G t []`, and its conditional variances), with
  `p3_of_U : P3U → P3`, `p3a_of_U : P3aU → P3a`, `p3U_of_doob : P3Doob → P3U`,
  `p3aU_of_doob : P3aDoob → P3aU`, `p3_of_doob`, `p3a_of_doob`.
* **Finding R1, formal core.** `reL_hedge_eq_zero`: a potential increment that does not depend
  on the next slot contributes nothing to the hedge's linear term (it is pure drift).
  `mem_sites_of_tail`: every part's time sites contain its pad tail `[last, last + g − 1]`
  (`padIv`, `ell0 = 1`), and `six_le_g`: `g ≥ 6` for the plan. Hence the existing `Predict.potential`/`propose` (which counts a piece
  only once all its sites are revealed) admits a component at least `g − 1 ≥ 5` steps after its
  terminal; if the weight's slot dependence ends at the terminal (argued, not checked), the
  component is pure drift there, and `propose` absorbs nothing. A predictor for `P3a` must be
  indexed by the last issuing time (combination.md:72), or be the Doob potential above.

## Open (named `Prop`s, not proved)

`P3U`/`P3Doob` (each implies the frozen `P3`), `P3aU`/`P3aDoob` (each implies `P3a`), and the
frozen `P3b`. Truth: PLAUSIBLE, not refuted; the risks are in the final report of p16k-P3.

Revision 6: nothing here unfolds `D7.sampleLaw`, `Hid2.muPhi2` or `N2.nuD`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.P3
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-! ## 1. Removing the guard -/

section Guard
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d)

/-- **Guard removal.** If the policy meets (B28) on every good word, the extension test of
`Predict.play` keeps it along every good word. -/
theorem linear_play_eq (f : Units hd Q ε h p x) (r : Input hd Q ε h p x)
    (q : Score.View hd Q ε h p x) (a : D7.Cover (plan hd Q ε h) p x) (u : U3) (z v : ℂ)
    (hb : ∀ b, Good x b → variation (r q a u z v) b ≤ allowance hd Q ε h p x f q a b)
    (w : Word d x.t) (hw : Good x w) :
    linear (play hd Q ε h p x f r q a u z v) w = linear (r q a u z v) w :=
  linear_eq _ _ w fun _ hj =>
    guard_eq (Good x) (allowance hd Q ε h p x f q a) (r q a u z v) hb w hw hj

end Guard

/-! ## 2. The Doob potential -/

section Doob
variable {d : ℕ}

/-- Average of `G` over all slot extensions of `l` by `k` further slots. -/
def ext (G : List (Fin d) → ℝ) : ℕ → List (Fin d) → ℝ
  | 0, l => G l
  | k + 1, l => (∑ y, ext G k (l ++ [y])) / d

/-- The conditional expectation of `G` given the prefix `l`, at horizon `t`, under the
uniform slot law (failing slots included). -/
def condPot (t : ℕ) (G : List (Fin d) → ℝ) (l : List (Fin d)) : ℝ := ext G (t - l.length) l

lemma condPot_split {t : ℕ} (G : List (Fin d) → ℝ) (s : List (Fin d)) (hs : s.length < t) :
    condPot t G s = (∑ y, condPot t G (s ++ [y])) / d := by
  have h1 : t - s.length = (t - (s.length + 1)) + 1 := by omega
  simp only [condPot, List.length_append, List.length_singleton]
  rw [h1, ext]

lemma drift_condPot (hd : 2 ≤ d) {t : ℕ} (G : List (Fin d) → ℝ) (l : List (Letter d))
    (hl : l.length < t) : Predict.drift (condPot t G) l = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hs : (l.map rawSlot).length < t := by simpa using hl
  unfold Predict.drift Predict.step
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, condPot_split G _ hs]
  field_simp
  ring

lemma driftSum_condPot (hd : 2 ≤ d) {t : ℕ} (G : List (Fin d) → ℝ) (w : Word d t) :
    driftSum (condPot t G) w = 0 := by
  unfold driftSum
  refine Finset.sum_eq_zero fun j hj => drift_condPot hd G _ ?_
  rw [List.length_take, wordToList_length]
  exact lt_of_le_of_lt (min_le_left _ _) (mem_range.mp hj)

lemma condPot_full {t : ℕ} (G : List (Fin d) → ℝ) (w : Word d t) :
    condPot t G ((wordToList w).map rawSlot) = G ((wordToList w).map rawSlot) := by
  simp [condPot, wordToList_length, ext]

/-- **The Doob predictor absorbs every centred fluctuation exactly**: the terminal value of `G`
is the hedge's linear term plus the uniform mean `ext G t []`. -/
theorem linear_hedge_condPot (hd : 2 ≤ d) {t : ℕ} (G : List (Fin d) → ℝ) (w : Word d t) :
    G ((wordToList w).map rawSlot) = linear (hedge (condPot t G)) w + ext G t [] := by
  have h1 := terminal (condPot t G) hd w
  rw [condPot_full, driftSum_condPot hd, add_zero] at h1
  simpa [condPot] using h1

/-- **Finding R1, formal core.** If the potential's increment at `l` does not depend on the next
slot, the hedge's linear increment there vanishes: the increment is pure drift. -/
theorem reL_hedge_eq_zero (hd : 2 ≤ d) (F : List (Fin d) → ℝ) (l : List (Letter d))
    (b : Letter d) (hc : ∀ k k', Predict.step F l k = Predict.step F l k') :
    ReL rawSlot (fun _ => True) (hedge F) l b = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [linear_inc F hd l b]
  unfold Predict.drift
  rw [Finset.sum_congr rfl (fun k _ => hc k (rawSlot b)), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Doob

/-! ## 3. Finding R1: the pad tail lies in the time sites -/

section Tail
variable {d : ℕ}

/-- Every part's time sites contain its pad tail `[last, last + g − 1]` (inside the horizon),
because `pad = Icc (first − ℓ₀) (last + g − ℓ₀)` with `ℓ₀ = 1` (SCPhiPlace.lean:95). -/
theorem mem_sites_of_tail (L : Plan d) {t : ℕ} (I : Part d t) (j : Fin (t + 1))
    (h0 : I.recd.base.first - 1 ≤ j.val)
    (h2 : j.val ≤ I.recd.base.last + L.block.toV1.g - 1) :
    j ∈ Fibre.sites L I := by
  unfold Fibre.sites
  refine mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, ?_⟩)
  unfold IRec.supp IRec.pad padIv
  refine mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨?_, ?_⟩))
  · simpa [ell0] using h0
  · simpa [ell0] using h2

/-- The block gap of the plan is at least `6` (`D0.gap = max 6 _`), so the pad tail past the
terminal has at least `5` sites. -/
theorem six_le_g {m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    6 ≤ (plan hd Q ε h).block.toV1.g :=
  le_max_left _ _

end Tail

/-! ## 4. Policy-free forms of the frozen pieces -/

/-- **(P3U) R5 with an unguarded predictor.** One policy `l` for all words, samples, covers and
orders, meeting (B28) (`variation ≤ allowance`) on every good word at every realizable view, and
dominating the optional exponent plus the unmarked component sum up to `χℰ/2 + log B₀`. -/
def P3U : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ l : Input hd Q ε h p x,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      variation (l (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        unmarkedC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) ≤
      linear (l (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 + Real.log (D0.base0 hd ε h)

/-- **(P3aU)** The optional part of `P3U` (the `P3a` split). -/
def P3aU : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ l : Input hd Q ε h p x,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      variation (l (Score.view hd Q ε h p x η) a u z v) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) ≤
      linear (l (Score.view hd Q ε h p x η) a u z v) w +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4

/-- **(P3Doob) R5 with no policy.** A real function `G` of the view, the cover and the slot
sequence (chosen after `u, z, v`), whose conditional variances meet (B28) on every good word,
and whose terminal value dominates the optional exponent plus the unmarked sum plus its own
uniform mean, up to `χℰ/2 + log B₀`. -/
def P3Doob : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        unmarkedC hd Q ε h p x w η a u z v θ (altCore.cperm hd ε h) +
          ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 2 + Real.log (D0.base0 hd ε h)

/-- **(P3aDoob)** The optional part of `P3Doob` (the `P3a` split). -/
def P3aDoob : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
  OK (plan hd Q ε h).K ε p x → (plan hd Q ε h).block.g < x.t → x.t < x.P.S.card →
  (∃ w : Word d x.t, x.P.live w ∧ maskBare x.P x.n x.T w ≠ 0) →
  ∀ u : U3, u ≠ 0 → (∀ j, ‖u j‖ ≤ (plan hd Q ε h).K.ρu) →
  ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ Real.exp (plan hd Q ε h).K.ν →
  ∀ v ∈ InterpLog.tube (plan hd Q ε h).K.rv,
  ∃ G : Score.View hd Q ε h p x → D7.Cover (plan hd Q ε h) p x → List (Fin d) → ℝ,
  (∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ (a : D7.Cover (plan hd Q ε h) p x) (b : Word d x.t), Good x b →
      changes (condPot x.t (G (Score.view hd Q ε h p x η) a)) b ≤
        allowance hd Q ε h p x (altAgy.euStatic hd Q ε h p x) (Score.view hd Q ε h p x η) a b) ∧
  ∀ w : Word d x.t, x.P.live w → maskBare x.P x.n x.T w ≠ 0 →
  ∀ η : D6.Sample (plan hd Q ε h) p x, η.1 ∈ indepSets x.P.G x.P.S →
  ∀ (a : D7.Cover (plan hd Q ε h) p x) (θ : Fin x.t → Fin m),
    Connected.exponent (Fibre.optional hd Q ε h p x w η a u z v θ) (δK hd ε h) +
        ext (G (Score.view hd Q ε h p x η) a) x.t [] ≤
      G (Score.view hd Q ε h p x η) a ((wordToList w).map rawSlot) +
        (D0.tolerance hd ε h).χ * scoreE hd Q ε h p x w η a / 4

/-! ## 5. The reductions -/

/-- `P3U` gives the frozen `P3` (the policy itself is the predictor input). -/
theorem p3_of_U (hU : P3U) : P3 := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨l, hb, hl⟩ := hU hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨l, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  rw [linear_play_eq hd Q ε h p x _ l _ a u z v (hb η hη a) w hg]
  exact hl w hw hm η hη a θ

/-- `P3aU` gives the frozen `P3a`. -/
theorem p3a_of_U (hU : P3aU) : P3a := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨l, hb, hl⟩ := hU hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨l, fun w hw hm η hη a θ => ?_⟩
  have hg : Good x w := ⟨x.P.sdl_bareLive_of_live w hw, hm⟩
  rw [linear_play_eq hd Q ε h p x _ l _ a u z v (hb η hη a) w hg]
  exact hl w hw hm η hη a θ

/-- `P3Doob` gives `P3U`, with the hedge of the conditional-expectation potential. -/
theorem p3U_of_doob (hD : P3Doob) : P3U := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨G, hb, hl⟩ := hD hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨fun q a _ _ _ => hedge (condPot x.t (G q a)), fun η hη a b hgb => ?_,
    fun w hw hm η hη a θ => ?_⟩
  · exact (changes_bound _ hd b).trans (hb η hη a b hgb)
  · have he := linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
    have h1 := hl w hw hm η hη a θ
    dsimp only
    linarith

/-- `P3aDoob` gives `P3aU`. -/
theorem p3aU_of_doob (hD : P3aDoob) : P3aU := by
  intro d m hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  obtain ⟨G, hb, hl⟩ := hD hd Q ε h p x hx ht hn hex u hu hu' z hz hz' v hv
  refine ⟨fun q a _ _ _ => hedge (condPot x.t (G q a)), fun η hη a b hgb => ?_,
    fun w hw hm η hη a θ => ?_⟩
  · exact (changes_bound _ hd b).trans (hb η hη a b hgb)
  · have he := linear_hedge_condPot hd (G (Score.view hd Q ε h p x η) a) w
    have h1 := hl w hw hm η hη a θ
    dsimp only
    linarith

theorem p3_of_doob (hD : P3Doob) : P3 := p3_of_U (p3U_of_doob hD)

theorem p3a_of_doob (hD : P3aDoob) : P3a := p3a_of_U (p3aU_of_doob hD)

/-- With the split, `P3aDoob` and the frozen `P3b` give `P3`. -/
theorem p3_of_doob_split (hD : P3aDoob) (h3b : P3b) : P3 :=
  p3_of_split (p3a_of_doob hD) h3b

end CritFPTAS.CA1V2J.P16.P16K.P3
end
