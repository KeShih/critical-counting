import CritFPTAS.IntegT4Chain
import CritFPTAS.IntegT4Round

/-!
# Satisfiability of `ContactIntSpecT`: MPS — the projected chain is a real layered objective
(round 1)

Design: `formalization/reports/I4-design.md` (R1.7).  integration.md §4: "The finite signed
matrices are `U_j^* L_{j,α} U_{j−1}`, with integration against one replacing `U_t^*`."

* `padΦ`, `wProj_pad`, `cutProj_eq` — the families padded by zeros to a uniform number `Mx`.
* `Om V Mx = Option ((Option V × V) × Fin Mx)` — indices (dart, padded function) and the output.
* `keysAt t` — the keys of layer `t` (`effOutcomes`); every actual key is one
  (`keyOf_mem_keysAt`).
* `coreC`, `initF`, `finE`, **`mpsObj`** — the real objective.
* `Zc`, `yC`, `stateV` — the unprojected chain values, the SUB coefficients, the state vector.
* `core_identity` — one layer of the objective maps the state to the next state.
* **`mps_agg`, `mps_valR`** — `(mpsObj …).valR h M u v = ∑_{|w|=h} μ_h 1{live} ⟨v, pchain … h h w⟩`
  (the projected chain value of `IntegT4Chain`), for key-space data `M` and the table reading
  `toTM M 𝔗.k`.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped RealInnerProductSpace

namespace CritFPTAS.I4

variable {d : ℕ} {V : Type} [Fintype V] [DecidableEq V] (P : DirectedProblem V d)
  (𝔗 : PublicTable V d)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Zero padding of the family to `Mx` functions. -/
noncomputable def padΦ (F : ProjFam V d) (Mx : ℕ) (j : ℕ) (δ : Option V × V) (k : Fin Mx)
    (p : Word d j) : ℝ :=
  if hk : k.val < F.m j δ then F.φ j δ ⟨k.val, hk⟩ p else 0

theorem sum_pad {M : Type*} [AddCommMonoid M] {m Mx : ℕ} (hm : m ≤ Mx) (g : Fin m → M) :
    ∑ k : Fin Mx, (if hk : k.val < m then g ⟨k.val, hk⟩ else 0) = ∑ k : Fin m, g k := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if hk : i < m then g ⟨i, hk⟩ else 0) Mx,
    ← Finset.sum_range_add_sum_Ico _ hm, Finset.sum_eq_zero (s := Finset.Ico m Mx), add_zero,
    ← Fin.sum_univ_eq_sum_range (fun i => if hk : i < m then g ⟨i, hk⟩ else 0) m]
  · exact Finset.sum_congr rfl fun k _ => by simp [k.isLt]
  · intro i hi
    simp [not_lt.2 (Finset.mem_Ico.1 hi).1]

theorem wProj_pad (F : ProjFam V d) {Mx : ℕ} {j : ℕ} {δ : Option V × V} (hm : F.m j δ ≤ Mx)
    (X : Word d j → E) (p : Word d j) :
    wProj P δ (padΦ F Mx j δ) X p = wProj P δ (F.φ j δ) X p := by
  unfold wProj
  have : ∀ k : Fin Mx, padΦ F Mx j δ k p • ∑ p', (dartMass P δ p' * padΦ F Mx j δ k p') • X p' =
      if hk : k.val < F.m j δ then F.φ j δ ⟨k.val, hk⟩ p •
        ∑ p', (dartMass P δ p' * F.φ j δ ⟨k.val, hk⟩ p') • X p' else 0 := by
    intro k
    unfold padΦ
    split_ifs <;> simp
  simp only [this]
  exact sum_pad hm (fun k => F.φ j δ k p • ∑ p', (dartMass P δ p' * F.φ j δ k p') • X p')

/-- The projection at a cut, as a sum over darts and padded functions. -/
theorem cutProj_eq (F : ProjFam V d) {Mx : ℕ} (hm : ∀ j δ, F.m j δ ≤ Mx) {j : ℕ}
    (X : Word d j → E) (p : Word d j) :
    cutProj P F j X p = ∑ δ, if I14.endDart P p = some δ then
      ∑ k : Fin Mx, padΦ F Mx j δ k p • ∑ p', (dartMass P δ p' * padΦ F Mx j δ k p') • X p'
      else 0 := by
  unfold cutProj
  cases h : I14.endDart P p with
  | none => simp
  | some δ₀ =>
    simp only [Option.some.injEq]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [← wProj_pad P F (hm j δ₀) X p]
    rfl

/-- The table step at a history with end dart `δ`. -/
theorem tableStep_of_endDart (M : TableMats V d 𝔗.k E) {t : ℕ} {p : Word d t}
    {δ : Option V × V} (h : I14.endDart P p = some δ) (ℓ : Letter d) :
    tableStep P 𝔗 M p ℓ = ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
      (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) • M t δ.1 δ.2 ℓ (P.report p T) := by
  unfold I14.endDart at h
  unfold tableStep
  cases hr : P.run p with
  | none => simp [hr] at h
  | some st =>
    rw [hr] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    rfl

/-! ## The objective of the projected chain -/

/-- Indices: one per (dart, padded function), and the output `none`. -/
abbrev Om (V : Type) (Mx : ℕ) := Option ((Option V × V) × Fin Mx)

/-- The key of a step. -/
def keyOf (t : ℕ) (δ : Option V × V) (ℓ : Letter d) {k : ℕ} (o : Fin k → TrialReport V d) :
    TKey V d :=
  (t, δ.1, δ.2, ℓ, List.ofFn o)

/-- The keys at layer `t`. -/
noncomputable def keysAt (t : ℕ) : Finset (TKey V d) :=
  (Finset.univ : Finset ((Option V × V) × Letter d)).biUnion fun x =>
    (P.effOutcomes 𝔗 t x.1.1 x.1.2 x.2).image fun o => keyOf t x.1 x.2 o

theorem keyOf_mem_keysAt {t : ℕ} {p : Word d t} {δ : Option V × V} (ℓ : Letter d)
    {T : Fin 𝔗.k → List V} (hT : T ∈ Fintype.piFinset fun i => 𝔗.supp i t δ.1 δ.2 ℓ) :
    keyOf t δ ℓ (P.report p T) ∈ keysAt P 𝔗 t := by
  simp only [keysAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨(δ, ℓ), P.report p T, P.report_mem_effOutcomes 𝔗 t δ.1 δ.2 ℓ p hT, rfl⟩

theorem fst_of_mem_keysAt {t : ℕ} {κ : TKey V d} (h : κ ∈ keysAt P 𝔗 t) : κ.1 = t := by
  simp only [keysAt, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at h
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

variable (F : ProjFam V d) (Mx h : ℕ)

open Classical in
/-- The output coefficient of layer `t` (the next cut's padded functions, or the live mass at the
horizon). -/
noncomputable def outC (t : ℕ) (ω' : Om V Mx) (w : Word d (t + 1)) : ℝ :=
  match ω' with
  | some (δ', k') => if t + 1 < h then dartMass P δ' w * padΦ F Mx (t + 1) δ' k' w else 0
  | none => if t + 1 = h then (if P.live w then mass d (t + 1) else 0) else 0

open Classical in
/-- **The core of layer `t` at key `κ`**: `∑_{(ℓ,p,T) ↦ κ} out(ℓp) ∏ law(T) Φ(p)`. -/
noncomputable def coreC (t : ℕ) (κ : TKey V d) (ω' ω : Om V Mx) : ℝ :=
  match ω with
  | none => 0
  | some (δ, k) => ∑ ℓ : Letter d, ∑ p : Word d t,
      ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
        if I14.endDart P p = some δ ∧ κ = keyOf t δ ℓ (P.report p T) then
          outC P F Mx h t ω' (Fin.cons ℓ p) * (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) *
            padΦ F Mx t δ k p
        else 0

open Classical in
/-- The initial vector. -/
noncomputable def initF (ω : Om V Mx) : ℝ :=
  match ω with
  | some (δ, k) => if 0 < h then ∑ p : Word d 0, dartMass P δ p * padΦ F Mx 0 δ k p else 0
  | none => if h = 0 then ∑ p : Word d 0, (if P.live p then mass d 0 else 0) else 0

/-- The final vector (integration against one). -/
def finE (ω : Om V Mx) : ℝ :=
  match ω with
  | none => 1
  | some _ => 0

/-- **The real objective of the projected chain.** -/
noncomputable def mpsObj : ObjRealT V d :=
  ⟨Fintype.card (Om V Mx),
    (((Finset.range h).sigma fun t => keysAt P 𝔗 t).toList.map fun x =>
      (x.2, fun i j => coreC P 𝔗 F Mx h x.1 x.2 ((Fintype.equivFin (Om V Mx)).symm i)
        ((Fintype.equivFin (Om V Mx)).symm j))),
    fun i => initF P F Mx h ((Fintype.equivFin (Om V Mx)).symm i),
    fun i => finE Mx ((Fintype.equivFin (Om V Mx)).symm i)⟩

theorem mpsObj_ent : (mpsObj P 𝔗 F Mx h).ent =
    ((Finset.range h).sigma fun t => keysAt P 𝔗 t).toList.map fun x =>
      (x.2, fun i j => coreC P 𝔗 F Mx h x.1 x.2 ((Fintype.equivFin (Om V Mx)).symm i)
        ((Fintype.equivFin (Om V Mx)).symm j)) := rfl

/-! ## The chain states -/

variable (M' : TKey V d → E →L[ℝ] E) (u : E)

/-- The unprojected chain values at cut `t` (projections at the earlier cuts). -/
noncomputable def Zc : (t : ℕ) → Word d t → E
  | 0 => fun _ => u
  | t + 1 => stepF P 𝔗 (toTM M' 𝔗.k) (pchain P 𝔗 F (toTM M' 𝔗.k) u h t)

theorem pchain_eq_Zc (t : ℕ) : pchain P 𝔗 F (toTM M' 𝔗.k) u h t =
    if t < h then cutProj P F t (Zc P 𝔗 F h M' u t) else Zc P 𝔗 F h M' u t := by
  cases t with
  | zero => simp only [pchain, Zc]
  | succ t => simp only [pchain, Zc]; rfl

/-- The coefficients of the chain state at cut `t`. -/
noncomputable def yC (t : ℕ) (δ : Option V × V) (k : Fin Mx) : E :=
  ∑ p, (dartMass P δ p * padΦ F Mx t δ k p) • Zc P 𝔗 F h M' u t p

open Classical in
/-- **The state vector of the objective at layer `t`.** -/
noncomputable def stateV (t : ℕ) (ω : Om V Mx) : E :=
  match ω with
  | some (δ, k) => if t < h then yC P 𝔗 F Mx h M' u t δ k else 0
  | none => if t = h then ∑ w : Word d t, (if P.live w then mass d t else 0) •
      Zc P 𝔗 F h M' u t w else 0

theorem mps_layer (t : ℕ) (ω' : Om V Mx) :
    agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f ((mpsObj P 𝔗 F Mx h).keyOps M') u (t + 1)
        (Fintype.equivFin (Om V Mx) ω') =
      ∑ x ∈ (Finset.range h).sigma (fun t => keysAt P 𝔗 t), if x.1 = t then
        ∑ ω, coreC P 𝔗 F Mx h t x.2 ω' ω • M' x.2 (agg (mpsObj P 𝔗 F Mx h).cores
          (mpsObj P 𝔗 F Mx h).f ((mpsObj P 𝔗 F Mx h).keyOps M') u t (Fintype.equivFin (Om V Mx) ω))
        else 0 := by
  refine (ObjRealT.agg_succ_eq (mpsObj P 𝔗 F Mx h) M' u t (Fintype.equivFin (Om V Mx) ω')).trans ?_
  generalize agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f
    ((mpsObj P 𝔗 F Mx h).keyOps M') u t = A
  rw [mpsObj_ent]
  erw [List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x.2.1 = x.1 := fst_of_mem_keysAt P 𝔗 (Finset.mem_sigma.1 hx).2
  show ∑ q : Fin (Fintype.card (Om V Mx)), coreAtR t (x.2, fun i j => coreC P 𝔗 F Mx h x.1 x.2
      ((Fintype.equivFin (Om V Mx)).symm i) ((Fintype.equivFin (Om V Mx)).symm j))
      ((Fintype.equivFin (Om V Mx)) ω') q • M' x.2 (A q) = _
  by_cases hxt : x.1 = t
  · rw [if_pos hxt]
    have hc : x.2.1 = t := hx1.trans hxt
    unfold coreAtR
    rw [← (Fintype.equivFin (Om V Mx)).sum_comp]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [if_pos hc]
    simp only [Equiv.symm_apply_apply, hxt]
  · rw [if_neg hxt]
    have hc : ¬ x.2.1 = t := by rw [hx1]; exact hxt
    unfold coreAtR
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [if_neg hc]
    simp

theorem sigma_collapse {X : Type*} [AddCommMonoid X] {t : ℕ} (ht : t < h) (G : TKey V d → X) :
    ∑ x ∈ (Finset.range h).sigma (fun t => keysAt P 𝔗 t), (if x.1 = t then G x.2 else 0) =
      ∑ κ ∈ keysAt P 𝔗 t, G κ := by
  rw [Finset.sum_sigma]
  have : ∀ t' ∈ Finset.range h, ∑ κ ∈ keysAt P 𝔗 t', (if t' = t then G κ else 0) =
      if t' = t then ∑ κ ∈ keysAt P 𝔗 t', G κ else 0 := by
    intro t' _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ _ (fun t' => ∑ κ ∈ keysAt P 𝔗 t', G κ),
    if_pos (Finset.mem_range.2 ht)]

/-- The reordering of the five sums of the core identity. -/
theorem sum_reorder {X : Type*} [AddCommMonoid X] {t : ℕ}
    (G : (Option V × V) → Fin Mx → Letter d → Word d t → (Fin 𝔗.k → List V) → X) :
    ∑ δ : Option V × V, ∑ k : Fin Mx, ∑ ℓ : Letter d, ∑ p : Word d t,
        ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ), G δ k ℓ p T =
      ∑ ℓ : Letter d, ∑ p : Word d t, ∑ δ : Option V × V,
        ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ), ∑ k : Fin Mx, G δ k ℓ p T := by
  have e1 : ∀ δ : Option V × V, ∑ k : Fin Mx, ∑ ℓ : Letter d, ∑ p : Word d t,
      ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ), G δ k ℓ p T =
      ∑ ℓ : Letter d, ∑ p : Word d t, ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
        ∑ k : Fin Mx, G δ k ℓ p T := by
    intro δ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun δ _ => e1 δ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.sum_comm]

open Classical in
/-- **The core identity of one layer** (MPS). -/
theorem core_identity (hm : ∀ j δ, F.m j δ ≤ Mx) {t : ℕ} (ht : t < h) (ω' : Om V Mx) :
    ∑ κ ∈ keysAt P 𝔗 t, ∑ ω, coreC P 𝔗 F Mx h t κ ω' ω • M' κ (stateV P 𝔗 F Mx h M' u t ω) =
      ∑ w : Word d (t + 1), outC P F Mx h t ω' w • Zc P 𝔗 F h M' u (t + 1) w := by
  set G : (Option V × V) → Fin Mx → Letter d → Word d t → (Fin 𝔗.k → List V) → E :=
    fun δ k ℓ p T => if I14.endDart P p = some δ then
      (outC P F Mx h t ω' (Fin.cons ℓ p) * (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) *
        padΦ F Mx t δ k p) • M' (keyOf t δ ℓ (P.report p T)) (yC P 𝔗 F Mx h M' u t δ k)
      else 0 with hG
  -- the left side
  have hL : ∑ κ ∈ keysAt P 𝔗 t, ∑ ω, coreC P 𝔗 F Mx h t κ ω' ω • M' κ (stateV P 𝔗 F Mx h M' u t ω)
      = ∑ δ : Option V × V, ∑ k : Fin Mx, ∑ ℓ : Letter d, ∑ p : Word d t,
        ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ), G δ k ℓ p T := by
    have e1 : ∀ κ, ∑ ω, coreC P 𝔗 F Mx h t κ ω' ω • M' κ (stateV P 𝔗 F Mx h M' u t ω) =
        ∑ δ : Option V × V, ∑ k : Fin Mx, ∑ ℓ : Letter d, ∑ p : Word d t,
          ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ),
            if I14.endDart P p = some δ ∧ κ = keyOf t δ ℓ (P.report p T) then
              (outC P F Mx h t ω' (Fin.cons ℓ p) * (∏ i, (𝔗.law i t δ.1 δ.2 ℓ (T i) : ℝ)) *
                padΦ F Mx t δ k p) • M' κ (yC P 𝔗 F Mx h M' u t δ k)
            else 0 := by
      intro κ
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [coreC, zero_smul, zero_add, stateV, if_pos ht, Finset.sum_smul, ite_smul]
    simp only [e1]
    -- move the key sum inside
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    simp only [hG]
    by_cases hp : I14.endDart P p = some δ
    · simp only [hp, true_and, if_true]
      rw [Finset.sum_ite_eq' (keysAt P 𝔗 t) (keyOf t δ ℓ (P.report p T)),
        if_pos (keyOf_mem_keysAt P 𝔗 ℓ hT)]
    · simp [hp]
  -- the right side
  have hR : ∑ w : Word d (t + 1), outC P F Mx h t ω' w • Zc P 𝔗 F h M' u (t + 1) w =
      ∑ ℓ : Letter d, ∑ p : Word d t, ∑ δ : Option V × V,
        ∑ T ∈ Fintype.piFinset (fun i => 𝔗.supp i t δ.1 δ.2 ℓ), ∑ k : Fin Mx, G δ k ℓ p T := by
    rw [I14.sum_word_succ]
    refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun p _ => ?_
    have hZ : Zc P 𝔗 F h M' u (t + 1) (Fin.cons ℓ p) = tableStep P 𝔗 (toTM M' 𝔗.k) p ℓ
        (cutProj P F t (Zc P 𝔗 F h M' u t) p) := by
      show stepF P 𝔗 (toTM M' 𝔗.k) (pchain P 𝔗 F (toTM M' 𝔗.k) u h t) (Fin.cons ℓ p) = _
      unfold stepF
      rw [pchain_eq_Zc, if_pos ht]
      simp only [Fin.tail_cons, Fin.cons_zero]
    have hcut : cutProj P F t (Zc P 𝔗 F h M' u t) p = ∑ δ, if I14.endDart P p = some δ then
        ∑ k : Fin Mx, padΦ F Mx t δ k p • yC P 𝔗 F Mx h M' u t δ k else 0 :=
      cutProj_eq P F hm (Zc P 𝔗 F h M' u t) p
    rw [hZ, hcut, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    by_cases hp : I14.endDart P p = some δ
    · rw [if_pos hp, tableStep_of_endDart P 𝔗 (toTM M' 𝔗.k) hp ℓ]
      simp only [_root_.sum_apply, smul_apply, Finset.smul_sum,
        map_sum, map_smul, smul_smul, hG, hp, if_true]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun k _ => ?_
      rw [show (toTM M' 𝔗.k) t δ.1 δ.2 ℓ (P.report p T) = M' (keyOf t δ ℓ (P.report p T)) from rfl]
      congr 1
      ring
    · rw [if_neg hp]
      simp [hG, hp]
  rw [hL, hR, sum_reorder]

open Classical in
theorem stateV_succ {t : ℕ} (ω' : Om V Mx) :
    stateV P 𝔗 F Mx h M' u (t + 1) ω' =
      ∑ w : Word d (t + 1), outC P F Mx h t ω' w • Zc P 𝔗 F h M' u (t + 1) w := by
  cases ω' with
  | none =>
    simp only [stateV, outC]
    split_ifs <;> simp
  | some x =>
    obtain ⟨δ', k'⟩ := x
    simp only [stateV, outC]
    split_ifs
    · rfl
    · simp

open Classical in
/-- **MPS: the aggregate of the objective is the chain state.** -/
theorem mps_agg (hm : ∀ j δ, F.m j δ ≤ Mx) : ∀ t, t ≤ h → ∀ ω : Om V Mx,
    agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f ((mpsObj P 𝔗 F Mx h).keyOps M') u t
        (Fintype.equivFin (Om V Mx) ω) = stateV P 𝔗 F Mx h M' u t ω
  | 0, _, ω => by
    show (mpsObj P 𝔗 F Mx h).f (Fintype.equivFin (Om V Mx) ω) • u = _
    simp only [mpsObj, Equiv.symm_apply_apply]
    cases ω with
    | none =>
      simp only [initF, stateV, eq_comm (a := 0) (b := h)]
      split_ifs
      · rw [Finset.sum_smul]; rfl
      · simp
    | some x =>
      obtain ⟨δ, k⟩ := x
      simp only [initF, stateV, yC]
      split_ifs
      · rw [Finset.sum_smul]; rfl
      · simp
  | t + 1, ht, ω' => by
    rw [mps_layer]
    have ih : ∀ ω, agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f
        ((mpsObj P 𝔗 F Mx h).keyOps M') u t (Fintype.equivFin (Om V Mx) ω) =
        stateV P 𝔗 F Mx h M' u t ω := mps_agg hm t (by omega)
    simp only [ih]
    rw [sigma_collapse P 𝔗 h (by omega)
      (fun κ => ∑ ω, coreC P 𝔗 F Mx h t κ ω' ω • M' κ (stateV P 𝔗 F Mx h M' u t ω)),
      core_identity P 𝔗 F Mx h M' u hm (by omega), stateV_succ]

open Classical in
/-- **MPS: the value of the objective is the projected chain.** -/
theorem mps_valR (hm : ∀ j δ, F.m j δ ≤ Mx) (v : E) :
    (mpsObj P 𝔗 F Mx h).valR h M' u v =
      ∑ w : Word d h, (if P.live w then mass d h else 0) *
        ⟪v, pchain P 𝔗 F (toTM M' 𝔗.k) u h h w⟫ := by
  unfold ObjRealT.valR mpObjective
  have e1 : ∑ i : Fin (mpsObj P 𝔗 F Mx h).r, (mpsObj P 𝔗 F Mx h).e i •
      agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f ((mpsObj P 𝔗 F Mx h).keyOps M') u h i =
      stateV P 𝔗 F Mx h M' u h none := by
    refine (((Fintype.equivFin (Om V Mx)).sum_comp (fun i : Fin (Fintype.card (Om V Mx)) =>
      (mpsObj P 𝔗 F Mx h).e i • agg (mpsObj P 𝔗 F Mx h).cores (mpsObj P 𝔗 F Mx h).f
        ((mpsObj P 𝔗 F Mx h).keyOps M') u h i)).symm).trans ?_
    simp only [mps_agg P 𝔗 F Mx h M' u hm h le_rfl]
    rw [Fintype.sum_option]
    simp [mpsObj, finE]
  rw [e1]
  simp only [stateV, if_true, inner_sum, inner_smul_right]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pchain_eq_Zc, if_neg (lt_irrefl h)]

end CritFPTAS.I4
