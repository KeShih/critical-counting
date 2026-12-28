import CritFPTAS.CA1V2_P7
import CritFPTAS.CA1V2_P7_alt_opus_Pins

/-!
# P7 (alternate, Opus). Agreement from the signed history identity

`agreement_of_core` gives the `Each.agreement` field (CA1V2JSelected.lean:188)
at `ca1` from the core signed identity of `P7.agreement_of_restricted`, with
`P7.BoundaryMass` discharged by Revision 3 (`altOpus.boundaryMass`).

The stretch links `U` play no role in the total: for a final history the
restricted products of all groupings sum to `spinTarget` for every `U`
(`restricted_total`). Hence the core identity is equivalent to the U-free
statement `Histories` (`core_iff`): at every positive degree the averaged
placements of the residual finals sum to their unsplit slot sums.

Remaining hypothesis (named, not proved here): `Histories` (equivalently `Core`).

## What `Histories` contains

`Histories` is the first line of (B25), Φ(u,1,1) = M_T c_* U 𝒞(u)
(combination.md:12,19), on the concrete D4/D6/D8 objects: the K-ID-EXPAND
identity of the previous design (KIDDefs.lean:442, `ExpandOK`, never proved).
The P7_* modules already prove the Z12 trial and Fourier integrals, the matrix
multiplicity law, the N16/U2/U4 row telescopes, the B22 endpoints, the A20
moment algebra and the restriction of replays (`init_tracks`). A proof still has
to instantiate on the actual D8 rows, under the redraw law of `Hid2.muPhi2`:
(K7)/(K8)/(K10) (projection.md:153, `SC.Cube.k10`); the (A20) arrow sum with the
cover §4 filters holding on every nonzero summand (cover.md:30,
`SC.Cover.a20_exact`); the vanishing of uncovered centred inputs, which needs the
locality of every factor (projection.md:177, `SC.Cover.projection_vanish`); and
the K3/K4 forecast expansion on the shortened cap tree at v = 1
(shortening.md:43, `SCShort.z4_at_one`). Agreement reads only `finals`, `value`,
`kit.μ` and `shadow`, so it does not depend on D10, D11 or `D0.margin`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7.altOpus
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Total
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (Q : Quadrature d m)
  (ρ : Fin x.t → Fin m)

/-- The restricted products of all groupings of a final history recover
its unsplit slot sum, whatever the stretch links (P7.lean:924, P7_Stretches.lean:268). -/
theorem restricted_total (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (ha : r ∈ finals L p x (permanents x.P w)) (U : Stretch.Links x) :
    ((D4.group L.block.g r r.work []).map fun bs =>
      Shuffle.restricted x w L p Q ρ r U bs).sum = spinTarget L p x Q w ρ r := by
  rw [← Stretch.test_sum L p x w Q ρ r hd hr hg ha U]
  apply congrArg List.sum
  refine List.map_congr_left fun bs hbs => ?_
  exact (test_restricted L p x w Q ρ hd hr hg ha hbs U).symm

private theorem sum_sub_map {α : Type} (l : List α) (f g : α → ℂ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- One history: the grouped differences sum to the difference of the two
targets, for every choice of links. -/
theorem history_difference (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : Replay d x.t} (ha : r ∈ residual L p x w) (U : Stretch.Links x) :
    ((D4.group L.block.g r r.work []).map fun bs =>
      projected L p x w Q ρ r bs - Shuffle.restricted x w L p Q ρ r U bs).sum =
    ((accepted L p x w r).map (averagedTarget L p x Q w ρ)).sum -
      spinTarget L p x Q w ρ r := by
  rw [sum_sub_map, projected_sum L p x w Q ρ ha,
    restricted_total L p x w Q ρ hd hr hg (List.mem_filter.mp ha).1 U]

/-- The list of the residual finals at one degree. -/
abbrev level (w : Word d x.t) (δ : A3) : List (Replay d x.t) :=
  (residual L p x w).filter fun a => decide (a.src.degree p.R = δ)

theorem level_sub (w : Word d x.t) (δ : A3) {r : Replay d x.t} (hr : r ∈ level L p x w δ) :
    r ∈ residual L p x w :=
  (List.mem_filter.mp hr).1

/-- The summed difference over a list of residual finals. -/
theorem list_difference (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (U : Replay d x.t → Stretch.Links x) (l : List (Replay d x.t))
    (hl : ∀ r ∈ l, r ∈ residual L p x w) :
    (l.map fun r => ((D4.group L.block.g r r.work []).map fun bs =>
      projected L p x w Q ρ r bs - Shuffle.restricted x w L p Q ρ r (U r) bs).sum).sum =
    ((l.flatMap (accepted L p x w)).map (averagedTarget L p x Q w ρ)).sum -
      (l.map (spinTarget L p x Q w ρ)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons, List.sum_cons,
      history_difference L p x w Q ρ hd hr hg (hl r List.mem_cons_self) (U r),
      ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    ring

end Total

section Statements
variable (L : Plan d) (p : Par) (x : Instc d) (Q : Quadrature d m)

/-- The core signed identity of `P7.agreement_of_restricted` (P7.lean:942). -/
def Core : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (δ : A3), δ ≠ 0 →
    ∃ U : Replay d x.t → Stretch.Links x,
      ((level L p x w δ).map fun r =>
        ((D4.group L.block.g r r.work []).map fun bs =>
          projected L p x w Q ρ r bs - Shuffle.restricted x w L p Q ρ r (U r) bs).sum).sum = 0

/-- The link-free form: at each positive degree, the averaged accepted
placements of the residual finals sum to their unsplit slot sums. -/
def Histories : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (δ : A3), δ ≠ 0 →
    (((level L p x w δ).flatMap (accepted L p x w)).map (averagedTarget L p x Q w ρ)).sum =
      ((level L p x w δ).map (spinTarget L p x Q w ρ)).sum

/-- The per-history form (sufficient, perhaps stronger). -/
def PerHistory : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m), ∀ r ∈ residual L p x w,
    ((accepted L p x w r).map (averagedTarget L p x Q w ρ)).sum = spinTarget L p x Q w ρ r

theorem core_iff (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) :
    Core L p x Q ↔ Histories L p x Q := by
  constructor
  · intro hc w hw ρ δ hδ
    obtain ⟨U,hU⟩ := hc w hw ρ δ hδ
    rw [list_difference L p x w Q ρ hd hr hg U _ (fun r h => level_sub L p x w δ h)] at hU
    exact sub_eq_zero.mp hU
  · intro hh w hw ρ δ hδ
    refine ⟨fun _ _ _ _ => 0, ?_⟩
    rw [list_difference L p x w Q ρ hd hr hg _ _ (fun r h => level_sub L p x w δ h),
      hh w hw ρ δ hδ, sub_self]

theorem histories_of_perHistory (h : PerHistory L p x Q) : Histories L p x Q := by
  intro w hw ρ δ _
  have aux (l : List (Replay d x.t)) (hl : ∀ r ∈ l, r ∈ residual L p x w) :
      ((l.flatMap (accepted L p x w)).map (averagedTarget L p x Q w ρ)).sum =
        (l.map (spinTarget L p x Q w ρ)).sum := by
    induction l with
    | nil => simp
    | cons r l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      rw [h w hw ρ r (hl r List.mem_cons_self),
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
  exact aux _ (fun r hr => level_sub L p x w δ hr)

end Statements

section Agreement
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

private theorem gap_two : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)

/-- **Agreement from the link-free history identity**, in the form of the
`Each.agreement` field after unfolding `ca1` (D13: `(ca1 hd Q).g.make ε h p x = make hd Q ε h p x`). -/
theorem agreement_of_histories (hx : OK (L₀).K ε p x) (hh : Histories L₀ p x Q) :
    Agreement (make hd Q ε h p x) :=
  agreement_of_averages p x hd Q ε h hx (boundaryMass L₀ x p) hh

/-- **Agreement from the core signed identity** (P7.lean:942, with
`BoundaryMass` discharged by Revision 3). -/
theorem agreement_of_core (hx : OK (L₀).K ε p x) (hc : Core L₀ p x Q) :
    Agreement (make hd Q ε h p x) :=
  agreement_of_histories hd Q ε h p x hx ((core_iff L₀ p x Q hd hx.1 (gap_two hd Q ε h)).mp hc)

/-- The same field at the selected design, by definitional unfolding of `ca1`. -/
theorem agreement_of_core_ca1 (hx : OK ((ca1 hd Q).g.plan ε h).K ε p x)
    (hc : Core L₀ p x Q) :
    Agreement ((ca1 hd Q).g.make ε h p x) :=
  agreement_of_core hd Q ε h p x hx hc

end Agreement

end CritFPTAS.CA1V2J.P7.altOpus
end
