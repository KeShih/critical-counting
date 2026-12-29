import CritFPTAS.SCGeomEngine

/-!
# Probe 3, track GEOM (Lean leg), part 2: per-shape bounds of geometry §4 and (G11) on the ADL

**SC-GEOMETRY port (obligation `scgeom`, 2026-12-23).** Verbatim port of the probe-3 module
`Probe3GEOMShape.lean` (sha256 `f39754cb6b5d7555a07cd32606356230f7f4d590a082da05be30c660ff14737a`, GEOM-lean.md §1), proofs unchanged; namespace
`CritFPTAS.Probe3GEOM` → `CritFPTAS.SCGeom` (GEOM-VERDICT §6.1 G-4: the engine goes to the root ADL
namespace `SCGen`, the per-shape and class theorems to `SCGeom`), imports renamed. Design log:
`formalization/reports/SCGEOM-design.md`. The original probe report references below are kept.

Report: `reports/simplify/probe3/GEOM-lean.md`.  Outside the root.  **FORMAL-COND**: every
geometric input enters as a named hypothesis citing one source line (`proof/geometry.md`, sha256
prefix e4437a26).  The engine is the root ADL (`CritFPTAS.SCGen`) plus `Probe3GEOMEngine`.

A **shape** is one diagram of geometry §3 with its `k` labels, lengths and target choices fixed
(`geometry.md:60` "Take `k` labels, lengths and target choices fixed").  The lengths `m v` are the
source's `m_v`; `L = log d` and `dneg L x = d^{−x}`.  The constants (`γ, c₁, S, K₉, C_f, …`) are
quantified **before** the diagram.  `Z` is the (N1) quantity; every conclusion is **linear in `Z`**
and every hypothesis carrying `Z` carries it to the first power: this is the formal content of
"the class-1 bounds are `∝ Z`" (no factor `t`, `n` or the number of depth scales).

## Theorems

* `h101_shape` — **geometry §4, case (b)** (`geometry.md:101–106`, H101): a cycle of length one
  or two (`C`) with a branch `Br` containing an ordinary row.  The three sub-cases are decided
  **inside** the proof (exhaustiveness is proved, not assumed):
  (b1) `t ≤ c₁A/2`: (G8) + (G7) + Cauchy–Schwarz (`caseA_core`);
  (b2) `t > c₁A/2`, head `w` childless: then `w` is the branch's ordinary row (`leaf_ord`), an
       intra-word arrival is excluded by Lemma E′ (`t = 0`), so (G9) in slope form applies and
       (G10) gains in `A`;
  (b3) `t > c₁A/2`, `w` has a child `u`: the child contact for (G3) and the backward (G4) at
       `w → R` (`caseC_sum`, via the two-vertex branch split).
  Combined with the (G6)-full and (G10) bounds by `best_of_three`, the mass is
  `≤ Pre · d^{γK₉} · Z · d^{−(κ_A/3)·M}` with `κ_A = γc₁/(2S)`, **for every `K₉ ≥ 0`**.
* `h95_shape` — **geometry §4, cycles with `l ≥ 3` vertices** (`geometry.md:95–99`, H95): the cheap
  pair is chosen and rotated to the retained arrow inside the proof (`cheap_pair`,
  `rotate_listing`); `≤ C_f^k · C_pair · C_s · Z · d^{−(γ/6)M}`.
* `g11_class2_shape` — (G11) first bound for one name (`geometry.md:109–114`): `‖g^σ‖₂² ≤
  (∏ a_off)² · Q₇`, from (G7) and `adl_tree` on the pinned diagram.
* `g11_class3_shape` — (G11) for two names on a two-cycle: the pivot array
  `K(p,q)` (both issuing pivots fixed, via `restrictAt`) has row sums `≤ Π·M_p·S_R`, column sums
  `≤ Π·M_q·S_Q` ((G6) suprema; **no factor `Z`**) and `‖K‖²_HS ≤ Π²·Q₇` ((G7)).
* `g11_op_rate` — the Schur product `√(row·col)` decays at `γ/4 − ε/2` per unit of `A+B`.

## Named hypotheses (each one step of the informal argument; none implies its conclusion)

| name | statement | source |
|---|---|---|
| `haoff`, `haoffr` | (G4)₁ forward bound off the cycle, `≤ C_f d^{−γ m_v}` | `geometry.md:51–52`, `:85` |
| `hL1` | (G6) `L¹` of the cycle (one retained pair, (G3)₁) `≤ C_pc Z` | `geometry.md:73`, `:38` |
| `hSF` | (G6) supremum `‖F‖_∞ ≤ C_sf d^{−γB/2}` | `geometry.md:69` |
| `hpiv` | the named prefix retains its pivot | `geometry.md:81` |
| `hrel` | the branch integral is `≤ G(pref λ_R)` (first contact relaxed) | `geometry.md:101`, `:56` |
| `hSG`, `hLG` | `‖G‖_∞ ≤ C_sg`, `‖G‖_{L¹(prefix measure d^{−t})} ≤ C_lg Z` | `geometry.md:102–105` |
| `hext` | extensions of a prefix have mass `≤ C_ext d^{−t}` | `geometry.md:106`, `:58`, `:12` |
| `hG7` | (G7) `Σ_i f(i)² ≤ C_q7 d^{−c₁(A+B)} Z` | `geometry.md:77` |
| `hbwd` | (G4)₂ at `w → R`, `≤ C_b d^{−γt}` | `geometry.md:53` |
| `hPuw` | (G3)₁ for a child contact `u → w`, `≤ C_uw Z` | `geometry.md:106`, `:38` |
| `hG9` | (G9), slope form `t ≤ S(m_w + K₉)` for an ordinary scalar arrival at another word | `geometry.md:89–91`; round-1 R1 |
| `hE'` | Lemma E′: an intra-word arrival has `t = 0` | `geometry.md:93`; A2 Lemma E′ |
| `hord` | the chosen branch contains an ordinary row | `geometry.md:101` |
| `hscal` | the off-cycle head is a scalar row | `geometry.md:60` |
| `hP`, `hb`, `ha`, `hsup`, `hrs` | (H95) pair bound, the two oriented (G4) bounds, test sup, `m ≤ r+s` | `geometry.md:38, 58, 49, 73` |
| `hpivR`, `hpivQ` | label mass at a fixed issuing pivot `≤ M_p` | `geometry.md:7` (rows of (G1)); `ties.md:50` |
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCGeom

open Finset CritFPTAS.SCGen

/-! ## `d^{−x}` -/

/-- `d^{−x}` with `L = log d` (reducible, so that `positivity` sees `Real.exp`). -/
abbrev dneg (L x : ℝ) : ℝ := Real.exp (-(x * L))

theorem dneg_pos (L x : ℝ) : 0 < dneg L x := Real.exp_pos _

theorem dneg_le_one {L x : ℝ} (hL : 0 ≤ L) (hx : 0 ≤ x) : dneg L x ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

theorem dneg_anti {L x y : ℝ} (hL : 0 ≤ L) (h : x ≤ y) : dneg L y ≤ dneg L x :=
  Real.exp_le_exp.2 (by nlinarith)

theorem dneg_add (L x y : ℝ) : dneg L (x + y) = dneg L x * dneg L y := by
  unfold dneg; rw [← Real.exp_add]; congr 1; ring

theorem prod_dneg {α : Type*} (L : ℝ) (s : Finset α) (f : α → ℝ) :
    ∏ v ∈ s, dneg L (f v) = dneg L (∑ v ∈ s, f v) := by
  unfold dneg
  rw [← Real.exp_sum]
  congr 1
  rw [sum_mul, ← sum_neg_distrib]

theorem dneg_eq_exp (L x : ℝ) : dneg L x = Real.exp (-(x * L)) := rfl

variable {ι Λ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]

/-- Product of forward bounds with rate `γ`: `∏_s a_v ≤ C_f^{|s|} d^{−γ Σ_s m}`. -/
theorem prod_aoff_le {s : Finset ι} {Cf γ L : ℝ} (aoff m : ι → ℝ) (h0 : ∀ v ∈ s, 0 ≤ aoff v)
    (h : ∀ v ∈ s, aoff v ≤ Cf * dneg L (γ * m v)) :
    ∏ v ∈ s, aoff v ≤ Cf ^ s.card * dneg L (γ * ∑ v ∈ s, m v) := by
  calc ∏ v ∈ s, aoff v ≤ ∏ v ∈ s, (Cf * dneg L (γ * m v)) := prod_le_prod₀ h0 h
    _ = Cf ^ s.card * dneg L (γ * ∑ v ∈ s, m v) := by
        rw [prod_mul_distrib, prod_const, prod_dneg, mul_sum]

/-- The same, crudely: `∏_s a_v ≤ C_f^{|T|}` for `s ⊆ T`. -/
theorem prod_aoff_le_pow {s T : Finset ι} (hsT : s ⊆ T) {Cf γ L : ℝ} (hCf : 1 ≤ Cf)
    (hγ : 0 ≤ γ) (hL : 0 ≤ L) (aoff m : ι → ℝ) (hm : ∀ v, 0 ≤ m v)
    (h0 : ∀ v ∈ s, 0 ≤ aoff v) (h : ∀ v ∈ s, aoff v ≤ Cf * dneg L (γ * m v)) :
    ∏ v ∈ s, aoff v ≤ Cf ^ T.card := by
  refine (prod_aoff_le aoff m h0 h).trans ?_
  have h1 : dneg L (γ * ∑ v ∈ s, m v) ≤ 1 :=
    dneg_le_one hL (mul_nonneg hγ (sum_nonneg fun v _ => hm v))
  calc Cf ^ s.card * dneg L (γ * ∑ v ∈ s, m v) ≤ Cf ^ s.card * 1 :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) _)
    _ = Cf ^ s.card := mul_one _
    _ ≤ Cf ^ T.card := pow_le_pow_right₀ hCf (card_le_card hsT)

/-- Pinned trees: `F_R(ℓ)` on the component is at most `(∏_{off} a_v) · F_R(ℓ)` on the cycle. -/
theorem pin_tree_le (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C : Finset ι} {R : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T)
    (hper : ∀ v ∈ T, D.Periodic v → v ∈ C) (hR : R ∈ C) (aoff : ι → ℝ)
    (haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v)) (ℓ : Λ) :
    (D.pin R ℓ).massOn ℓ₀ T ≤ (∏ v ∈ T \ C, aoff v) * (D.pin R ℓ).massOn ℓ₀ C := by
  refine adl_tree (D.pin R ℓ) (pin_pos D hD R ℓ) ℓ₀ hT hC hCT hper aoff fun v hv => ?_
  have hvR : v ≠ R := fun e => (mem_sdiff.1 hv).2 (e ▸ hR)
  exact pin_fwdBd D hvR ℓ (haoff v hv)

/-! ## H101: geometry §4 case (b) -/

set_option maxHeartbeats 2000000 in
/-- **H101 per shape** (`geometry.md:101–106`).  See the module docstring for the hypotheses and
their source lines.  `A = m R`, `B` = the length of the other cycle vertex (`0` for a loop),
`κ_A = γc₁/(2S)`; the conclusion decays in the total length `Σ_{v ∈ T} m_v = A + B + M_off` at
rate `κ_A/3`, with the single prefactor `d^{γK₉}`, **for every `K₉ ≥ 0`**. -/
theorem h101_shape {P I : Type*} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]
    -- constants (before the diagram)
    {γ c₁ S K₉ L Cf Cpc Csf Csg Clg Cext Cq7 Cb Cuw : ℝ}
    (hγ : 0 < γ) (hc₁ : 0 < c₁) (hc₁1 : c₁ ≤ 1) (hS1 : 1 ≤ S) (hS : 2 * γ ≤ S)
    (hK₉ : 0 ≤ K₉) (hL : 0 ≤ L) (hCf : 1 ≤ Cf) (hCpc : 0 ≤ Cpc) (hCsf : 0 ≤ Csf)
    (hCsg : 0 ≤ Csg) (hClg : 0 ≤ Clg) (hCext : 0 ≤ Cext) (hCq7 : 0 ≤ Cq7) (hCb : 0 ≤ Cb)
    (hCuw : 0 ≤ Cuw)
    -- the shape: diagram, component, cycle, branch
    (D : Diagram ι Λ) (hD : D.Pos) (ℓ₀ : Λ) {T C Br : Finset ι} {R w : ι}
    (hT : D.Closed T) (hC : D.Closed C) (hCT : C ⊆ T) (hper : ∀ v ∈ T, D.Periodic v → v ∈ C)
    (hR : R ∈ C) (hBrT : Br ⊆ T) (hBrC : Disjoint C Br) (hw : w ∈ Br) (hπw : D.π w = R)
    (hBr : ∀ v ∈ Br, v ≠ w → D.π v ∈ Br)
    -- lengths, depth, Z
    (m : ι → ℝ) (hm : ∀ v, 0 ≤ m v) (B t Z : ℝ) (hBdef : B = ∑ v ∈ C.erase R, m v)
    (ht0 : 0 ≤ t) (hZ : 0 ≤ Z)
    -- ordinary / scalar / same-word predicates
    (ord scal : ι → Prop) (sameWord : ι → ι → Prop)
    (hord : ∃ v ∈ Br, ord v) (hscal : scal w)
    -- (G4)₁ off the cycle
    (aoff : ι → ℝ) (haoff : ∀ v ∈ T \ C, D.FwdBd v (aoff v))
    (haoffr : ∀ v ∈ T \ C, aoff v ≤ Cf * dneg L (γ * m v))
    -- (G6) L¹ and sup
    (hL1 : D.massOn ℓ₀ C ≤ Cpc * Z)
    (hSF : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf * dneg L (γ / 2 * B))
    -- the branch integral and the named prefix
    (pref : Λ → P) (piv : P → I) (pivR : Λ → I) (hpiv : ∀ ℓ, piv (pref ℓ) = pivR ℓ)
    (G : P → ℝ) (hG0 : ∀ p, 0 ≤ G p)
    (hrel : ∀ ℓ, branchMass D ℓ₀ R Br ℓ ≤ G (pref ℓ))
    (hSG : ∀ p, G p ≤ Csg) (hLG : ∑ p, dneg L t * G p ≤ Clg * Z)
    (hext : ∀ p, ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = p), D.μ R ℓ ≤ Cext * dneg L t)
    -- (G7)
    (hG7 : ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ Cq7 * dneg L (c₁ * (m R + B)) * Z)
    -- (G4)₂ at the head, (G3)₁ at a child contact
    (hbwd : ∀ y, ∑ ℓ, D.A w y ℓ * D.μ R ℓ ≤ Cb * dneg L (γ * t))
    (hPuw : ∀ u ∈ Br, D.π u = w → ∑ x, ∑ y, D.μ u x * D.A u x y * D.μ w y ≤ Cuw * Z)
    -- (G9) slope form and Lemma E′
    (hG9 : scal w → ord w → ¬ sameWord w R → t ≤ S * (m w + K₉))
    (hE' : sameWord w R → t = 0) :
    D.massOn ℓ₀ T ≤
      (Cf ^ T.card * (Csf * Cext * Clg + Cpc + Real.sqrt (Cq7 * Csg * Clg) + Cuw * Cb * Csf)) *
        Real.exp (γ * K₉ * L) * Z * dneg L (γ * c₁ / (2 * S) / 3 * ∑ v ∈ T, m v) := by
  classical
  have : Nonempty Λ := ⟨ℓ₀⟩
  set κA := γ * c₁ / (2 * S) with hκA
  obtain ⟨hκ4, hκ2, hκγ, hκ0⟩ := kappaA_le hγ hc₁ hc₁1 hS1 hS
  set A := m R with hA
  set Moff := ∑ v ∈ T \ C, m v with hMoff
  have hA0 : 0 ≤ A := hm R
  have hB0 : 0 ≤ B := by rw [hBdef]; exact sum_nonneg fun v _ => hm v
  have hMoff0 : 0 ≤ Moff := sum_nonneg fun v _ => hm v
  have hMsum : ∑ v ∈ T, m v = A + B + Moff := by
    rw [← sum_sdiff hCT, ← add_sum_erase C m hR, hBdef]; ring
  have hwC : w ∉ C := fun h => Finset.disjoint_left.1 hBrC h hw
  have hwT : w ∈ T := hBrT hw
  have hwR : w ≠ R := fun e => hwC (e ▸ hR)
  -- nonnegativity
  have haoff0 : ∀ v ∈ T \ C, 0 ≤ aoff v := fun v hv => fwdBd_nonneg D hD ℓ₀ (haoff v hv)
  have hF0 : ∀ ℓ, 0 ≤ (D.pin R ℓ).massOn ℓ₀ C := fun ℓ =>
    massOn_nonneg _ (pin_pos D hD R ℓ) ℓ₀ C
  have hFle : ∀ ℓ, (D.pin R ℓ).massOn ℓ₀ C ≤ Csf := fun ℓ =>
    (hSF ℓ).trans (by
      have := dneg_le_one hL (by positivity : 0 ≤ γ / 2 * B)
      nlinarith)
  -- the prefactor
  set Pre := Cf ^ T.card * (Csf * Cext * Clg + Cpc + Real.sqrt (Cq7 * Csg * Clg) +
    Cuw * Cb * Csf) with hPre
  have hCfk : 1 ≤ Cf ^ T.card := one_le_pow₀ hCf
  have hE1 : 1 ≤ Real.exp (γ * K₉ * L) := Real.one_le_exp (by positivity)
  set Pz := Pre * Real.exp (γ * K₉ * L) * Z with hPz
  have hPz0 : 0 ≤ Pz := by positivity
  have hsq0 : 0 ≤ Real.sqrt (Cq7 * Csg * Clg) := Real.sqrt_nonneg _
  -- a bound `Cf^k · c · Z · x` with `0 ≤ c ≤ (sum)` is at most `Pz · x`
  have lift : ∀ c x : ℝ, 0 ≤ c → c ≤ Csf * Cext * Clg + Cpc + Real.sqrt (Cq7 * Csg * Clg) +
      Cuw * Cb * Csf → 0 ≤ x → Cf ^ T.card * c * Z * x ≤ Pz * x := by
    intro c x hc hcs hx
    apply mul_le_mul_of_nonneg_right _ hx
    rw [hPz, hPre]
    have h1 : Cf ^ T.card * c ≤ Cf ^ T.card * (Csf * Cext * Clg + Cpc +
        Real.sqrt (Cq7 * Csg * Clg) + Cuw * Cb * Csf) :=
      mul_le_mul_of_nonneg_left hcs (by positivity)
    have h2 : Cf ^ T.card * (Csf * Cext * Clg + Cpc + Real.sqrt (Cq7 * Csg * Clg) +
        Cuw * Cb * Csf) ≤ Cf ^ T.card * (Csf * Cext * Clg + Cpc +
        Real.sqrt (Cq7 * Csg * Clg) + Cuw * Cb * Csf) * Real.exp (γ * K₉ * L) :=
      le_mul_of_one_le_right (by positivity) hE1
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hZ
  ------------------------------------------------------------------
  -- common step (S1)+(S2): remove the other branches, split off the chosen branch
  have hCBr : D.Closed (C ∪ Br) := by
    intro v hv
    rcases mem_union.1 hv with h | h
    · exact mem_union_left _ (hC v h)
    · by_cases hvw : v = w
      · subst hvw; rw [hπw]; exact mem_union_left _ hR
      · exact mem_union_right _ (hBr v h hvw)
  have hCBrT : C ∪ Br ⊆ T := union_subset hCT hBrT
  have hS1' : D.massOn ℓ₀ T ≤ (∏ v ∈ T \ (C ∪ Br), aoff v) * D.massOn ℓ₀ (C ∪ Br) :=
    adl_tree D hD ℓ₀ hT hCBr hCBrT (fun v hv hp => mem_union_left _ (hper v hv hp)) aoff
      fun v hv => haoff v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
        fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩)
  have hBrB : ∀ v ∈ Br, D.π v ∈ Br ∨ D.π v = R := by
    intro v hv
    by_cases hvw : v = w
    · exact Or.inr (hvw ▸ hπw)
    · exact Or.inl (hBr v hv hvw)
  have hS2 := massOn_branch_split D ℓ₀ hBrC hC hR hBrB
  set Q1 := ∏ v ∈ T \ (C ∪ Br), aoff v with hQ1
  have hQ10 : 0 ≤ Q1 := prod_nonneg fun v hv => haoff0 v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
    fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩)
  have hQ1le : Q1 ≤ Cf ^ T.card :=
    prod_aoff_le_pow sdiff_subset hCf hγ.le hL aoff m hm
      (fun v hv => haoff0 v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
        fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩))
      (fun v hv => haoffr v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
        fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩))
  -- the relaxed full sum
  have hrelax : D.massOn ℓ₀ (C ∪ Br) ≤
      ∑ ℓ, D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C * G (pref ℓ) := by
    rw [hS2]
    exact sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hrel ℓ)
      (mul_nonneg (hD.1 R ℓ) (hF0 ℓ))
  ------------------------------------------------------------------
  -- (X_B): gain in B, from the (G6) supremum and the branch L¹
  have hXB : D.massOn ℓ₀ T ≤ Pz * Real.exp (-(γ / 2 * B * L)) := by
    have h1 : ∑ ℓ, D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C * G (pref ℓ) ≤
        Csf * dneg L (γ / 2 * B) * ∑ ℓ, D.μ R ℓ * G (pref ℓ) := by
      rw [mul_sum]
      refine sum_le_sum fun ℓ _ => ?_
      have := mul_le_mul_of_nonneg_left (hSF ℓ) (mul_nonneg (hD.1 R ℓ) (hG0 (pref ℓ)))
      nlinarith
    have h2 : ∑ ℓ, D.μ R ℓ * G (pref ℓ) ≤ Cext * (Clg * Z) := by
      rw [fiber_regroup (fun ℓ => D.μ R ℓ) pref G]
      calc ∑ π, (∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = π), D.μ R ℓ) * G π
          ≤ ∑ π, Cext * dneg L t * G π :=
            sum_le_sum fun π _ => mul_le_mul_of_nonneg_right (hext π) (hG0 π)
        _ = Cext * ∑ π, dneg L t * G π := by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        _ ≤ Cext * (Clg * Z) := mul_le_mul_of_nonneg_left hLG hCext
    calc D.massOn ℓ₀ T ≤ Q1 * D.massOn ℓ₀ (C ∪ Br) := hS1'
      _ ≤ Q1 * (Csf * dneg L (γ / 2 * B) * (Cext * (Clg * Z))) := by
          refine mul_le_mul_of_nonneg_left (hrelax.trans (h1.trans ?_)) hQ10
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hCsf (dneg_pos _ _).le)
      _ ≤ Cf ^ T.card * (Csf * dneg L (γ / 2 * B) * (Cext * (Clg * Z))) :=
          mul_le_mul_of_nonneg_right hQ1le (mul_nonneg (mul_nonneg hCsf (dneg_pos _ _).le)
            (mul_nonneg hCext (mul_nonneg hClg hZ)))
      _ = Cf ^ T.card * (Csf * Cext * Clg) * Z * dneg L (γ / 2 * B) := by ring
      _ ≤ Pz * dneg L (γ / 2 * B) := lift _ _ (by positivity) (by
          have : 0 ≤ Cuw * Cb * Csf := by positivity
          linarith) (dneg_pos _ _).le
      _ = Pz * Real.exp (-(γ / 2 * B * L)) := rfl
  ------------------------------------------------------------------
  -- (X_off): (G10), gain in M_off
  have hXoff0 : D.massOn ℓ₀ T ≤ Cf ^ T.card * Cpc * Z * dneg L (γ * Moff) := by
    have h1 := adl_tree D hD ℓ₀ hT hC hCT hper aoff haoff
    have h2 := prod_aoff_le (s := T \ C) aoff m haoff0 haoffr
    have hm0 : 0 ≤ D.massOn ℓ₀ C := massOn_nonneg D hD ℓ₀ C
    calc D.massOn ℓ₀ T ≤ (∏ v ∈ T \ C, aoff v) * D.massOn ℓ₀ C := h1
      _ ≤ (Cf ^ (T \ C).card * dneg L (γ * Moff)) * (Cpc * Z) :=
          mul_le_mul h2 hL1 hm0 (mul_nonneg (pow_nonneg (by linarith) _) (dneg_pos _ _).le)
      _ ≤ (Cf ^ T.card * dneg L (γ * Moff)) * (Cpc * Z) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hCpc hZ)
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hCf (card_le_card sdiff_subset)) (dneg_pos _ _).le
      _ = Cf ^ T.card * Cpc * Z * dneg L (γ * Moff) := by ring
  have hXoff : D.massOn ℓ₀ T ≤ Pz * Real.exp (-(γ * Moff * L)) :=
    hXoff0.trans (lift _ _ hCpc (by
      have : 0 ≤ Csf * Cext * Clg := by positivity
      have : 0 ≤ Cuw * Cb * Csf := by positivity
      linarith) (dneg_pos _ _).le)
  ------------------------------------------------------------------
  -- (X_A): gain in A, by the three sub-cases
  have hXA : D.massOn ℓ₀ T ≤ Pz * Real.exp (-(κA * A * L)) := by
    by_cases ht : t ≤ c₁ * A / 2
    · -- (b1): (G8) + (G7) + Cauchy–Schwarz
      set ν := dneg L t with hν
      have hν0 : 0 < ν := dneg_pos _ _
      set Φ : P → ℝ := fun π => ∑ ℓ ∈ univ.filter (fun ℓ => pref ℓ = π),
        D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C with hΦ
      have hΦ0 : ∀ π, 0 ≤ Φ π := fun π => sum_nonneg fun ℓ _ => mul_nonneg (hD.1 R ℓ) (hF0 ℓ)
      have hreg : ∑ ℓ, D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C * G (pref ℓ) = ∑ π, Φ π * G π :=
        fiber_regroup (fun ℓ => D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) pref G
      have hcore := caseA_core Φ G piv hΦ0 hG0 hν0 hSG
      have hfi : ∀ i, ∑ π ∈ univ.filter (fun π => piv π = i), Φ π =
          ∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i), D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C := by
        intro i
        rw [hΦ, group_sum_eq (fun ℓ => D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) pref piv i]
        exact sum_congr (by ext ℓ; simp [hpiv]) fun _ _ => rfl
      simp_rw [hfi] at hcore
      -- the two square roots
      have hX1 : ν⁻¹ * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2 ≤ ν⁻¹ * (Cq7 * dneg L (c₁ * (A + B)) * Z) :=
        mul_le_mul_of_nonneg_left hG7 (inv_nonneg.2 hν0.le)
      have hX2 : Csg * ∑ π, ν * G π ≤ Csg * (Clg * Z) := mul_le_mul_of_nonneg_left hLG hCsg
      have hexp : ν⁻¹ * dneg L (c₁ * (A + B)) ≤ dneg L (κA * A) ^ 2 := by
        rw [hν]
        unfold dneg
        rw [← Real.exp_neg, ← Real.exp_add, sq, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have : t - c₁ * (A + B) ≤ -(2 * (κA * A)) := by nlinarith
        nlinarith
      have hprod : (ν⁻¹ * (Cq7 * dneg L (c₁ * (A + B)) * Z)) * (Csg * (Clg * Z)) ≤
          (Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z) ^ 2 := by
        have e : (Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z) ^ 2 =
            (Cq7 * Csg * Clg) * dneg L (κA * A) ^ 2 * Z ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        rw [e]
        have h3 : (ν⁻¹ * (Cq7 * dneg L (c₁ * (A + B)) * Z)) * (Csg * (Clg * Z)) =
            (Cq7 * Csg * Clg) * (ν⁻¹ * dneg L (c₁ * (A + B))) * Z ^ 2 := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
          (sq_nonneg _)
      have hsqrt : Real.sqrt (ν⁻¹ * ∑ i, (∑ ℓ ∈ univ.filter (fun ℓ => pivR ℓ = i),
          D.μ R ℓ * (D.pin R ℓ).massOn ℓ₀ C) ^ 2) * Real.sqrt (Csg * ∑ π, ν * G π) ≤
          Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z := by
        rw [← Real.sqrt_mul (mul_nonneg (inv_nonneg.2 hν0.le)
          (sum_nonneg fun _ _ => sq_nonneg _))]
        calc Real.sqrt (_ * _) ≤ Real.sqrt ((ν⁻¹ * (Cq7 * dneg L (c₁ * (A + B)) * Z)) *
              (Csg * (Clg * Z))) := Real.sqrt_le_sqrt (mul_le_mul hX1 hX2
                (mul_nonneg hCsg (sum_nonneg fun π _ => mul_nonneg hν0.le (hG0 π)))
                (mul_nonneg (inv_nonneg.2 hν0.le) (mul_nonneg (mul_nonneg hCq7
                  (dneg_pos _ _).le) hZ)))
          _ ≤ Real.sqrt ((Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z) ^ 2) :=
              Real.sqrt_le_sqrt hprod
          _ = _ := Real.sqrt_sq (mul_nonneg (mul_nonneg hsq0 (dneg_pos _ _).le) hZ)
      calc D.massOn ℓ₀ T ≤ Q1 * D.massOn ℓ₀ (C ∪ Br) := hS1'
        _ ≤ Q1 * (Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z) := by
            refine mul_le_mul_of_nonneg_left (hrelax.trans ?_) hQ10
            rw [hreg]; exact hcore.trans hsqrt
        _ ≤ Cf ^ T.card * (Real.sqrt (Cq7 * Csg * Clg) * dneg L (κA * A) * Z) :=
            mul_le_mul_of_nonneg_right hQ1le (mul_nonneg (mul_nonneg hsq0 (dneg_pos _ _).le) hZ)
        _ = Cf ^ T.card * Real.sqrt (Cq7 * Csg * Clg) * Z * dneg L (κA * A) := by ring
        _ ≤ Pz * dneg L (κA * A) := lift _ _ hsq0 (by
            have : 0 ≤ Csf * Cext * Clg := by positivity
            have : 0 ≤ Cuw * Cb * Csf := by positivity
            linarith) (dneg_pos _ _).le
        _ = Pz * Real.exp (-(κA * A * L)) := rfl
    · push Not at ht
      by_cases hch : ∃ u ∈ Br, D.π u = w
      · -- (b3): the child contact for (G3), backward (G4) at `w → R`
        obtain ⟨u, hu, hπu⟩ := hch
        have huw : u ≠ w := by
          rintro rfl
          exact hwR (hπu.symm.trans hπw)
        have huC : u ∉ C := fun h => Finset.disjoint_left.1 hBrC h hu
        have hdisj2 : Disjoint C {u, w} := by
          rw [Finset.disjoint_left]
          intro v hvC hv
          rcases mem_insert.1 hv with rfl | hv'
          · exact huC hvC
          · rw [mem_singleton] at hv'; subst hv'; exact hwC hvC
        have hCuw : D.Closed (C ∪ {u, w}) := by
          intro v hv
          rcases mem_union.1 hv with h | h
          · exact mem_union_left _ (hC v h)
          · rcases mem_insert.1 h with rfl | h'
            · rw [hπu]; exact mem_union_right _ (by simp)
            · rw [mem_singleton] at h'; subst h'; rw [hπw]; exact mem_union_left _ hR
        have hCuwT : C ∪ {u, w} ⊆ T := union_subset hCT (by
          intro v hv; rcases mem_insert.1 hv with rfl | h'
          · exact hBrT hu
          · rw [mem_singleton] at h'; subst h'; exact hwT)
        have hS1c : D.massOn ℓ₀ T ≤ (∏ v ∈ T \ (C ∪ {u, w}), aoff v) *
            D.massOn ℓ₀ (C ∪ {u, w}) :=
          adl_tree D hD ℓ₀ hT hCuw hCuwT (fun v hv hp => mem_union_left _ (hper v hv hp)) aoff
            fun v hv => haoff v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
              fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩)
        have hBuw : ∀ v ∈ ({u, w} : Finset ι), D.π v ∈ ({u, w} : Finset ι) ∨ D.π v = R := by
          intro v hv
          rcases mem_insert.1 hv with rfl | h'
          · exact Or.inl (by rw [hπu]; simp)
          · rw [mem_singleton] at h'; subst h'; exact Or.inr hπw
        have hS2c := massOn_branch_split D ℓ₀ hdisj2 hC hR hBuw
        have hpair : ∀ ℓ, branchMass D ℓ₀ R {u, w} ℓ =
            ∑ x, ∑ y, D.μ u x * D.A u x y * (D.μ w y * D.A w y ℓ) :=
          branchMass_pair D ℓ₀ huw hwR hπu hπw
        have hcore := caseC_sum (D.μ u) (D.μ w) (D.μ R) (fun ℓ => (D.pin R ℓ).massOn ℓ₀ C)
          (D.A u) (D.A w) (hD.1 u) (hD.1 w) (hD.1 R) (hD.2 u) (hD.2 w) hF0
          (hPuw u hu hπu) hbwd hFle (mul_nonneg hCb (dneg_pos _ _).le) hCsf
        have hQ2 : ∏ v ∈ T \ (C ∪ {u, w}), aoff v ≤ Cf ^ T.card :=
          prod_aoff_le_pow sdiff_subset hCf hγ.le hL aoff m hm
            (fun v hv => haoff0 v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
              fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩))
            (fun v hv => haoffr v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
              fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩))
        have hQ20 : 0 ≤ ∏ v ∈ T \ (C ∪ {u, w}), aoff v :=
          prod_nonneg fun v hv => haoff0 v (mem_sdiff.2 ⟨(mem_sdiff.1 hv).1,
            fun h => (mem_sdiff.1 hv).2 (mem_union_left _ h)⟩)
        have hmid : D.massOn ℓ₀ (C ∪ {u, w}) ≤ Cuw * Z * (Cb * dneg L (γ * t) * Csf) := by
          rw [hS2c]
          simp_rw [hpair]
          exact hcore
        have hgain : dneg L (γ * t) ≤ dneg L (κA * A) := dneg_anti hL (by nlinarith)
        calc D.massOn ℓ₀ T ≤ (∏ v ∈ T \ (C ∪ {u, w}), aoff v) * D.massOn ℓ₀ (C ∪ {u, w}) := hS1c
          _ ≤ Cf ^ T.card * (Cuw * Z * (Cb * dneg L (γ * t) * Csf)) :=
              mul_le_mul hQ2 hmid (massOn_nonneg D hD ℓ₀ _) (by positivity)
          _ = Cf ^ T.card * (Cuw * Cb * Csf) * Z * dneg L (γ * t) := by ring
          _ ≤ Cf ^ T.card * (Cuw * Cb * Csf) * Z * dneg L (κA * A) :=
              mul_le_mul_of_nonneg_left hgain (by positivity)
          _ ≤ Pz * dneg L (κA * A) := lift _ _ (by positivity) (by
              have : 0 ≤ Csf * Cext * Clg := by positivity
              linarith) (dneg_pos _ _).le
          _ = Pz * Real.exp (-(κA * A * L)) := rfl
      · -- (b2): the head is a childless ordinary scalar row arriving at another word
        push Not at hch
        have hordw : ord w := leaf_ord D hBrT hBrC hper hBr hch hord
        have hsw : ¬ sameWord w R := by
          intro h
          have := hE' h
          nlinarith
        have hg9 := hG9 hscal hordw hsw
        have hmw : m w ≤ Moff := single_le_sum (fun v _ => hm v) (mem_sdiff.2 ⟨hwT, hwC⟩)
        have hSpos : 0 < S := by linarith
        have hlow : κA * A - γ * K₉ ≤ γ * Moff := by
          have h2 : c₁ * A / 2 < S * (m w + K₉) := lt_of_lt_of_le ht hg9
          have h3 : c₁ * A / (2 * S) < m w + K₉ := by
            rw [div_lt_iff₀ (by positivity)]; nlinarith
          have e : κA * A = γ * (c₁ * A / (2 * S)) := by rw [hκA]; ring
          rw [e]; nlinarith
        have hgain : dneg L (γ * Moff) ≤ Real.exp (γ * K₉ * L) * dneg L (κA * A) := by
          unfold dneg
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
        calc D.massOn ℓ₀ T ≤ Cf ^ T.card * Cpc * Z * dneg L (γ * Moff) := hXoff0
          _ ≤ Cf ^ T.card * Cpc * Z * (Real.exp (γ * K₉ * L) * dneg L (κA * A)) :=
              mul_le_mul_of_nonneg_left hgain (by positivity)
          _ = (Cf ^ T.card * Cpc) * Real.exp (γ * K₉ * L) * Z * dneg L (κA * A) := by ring
          _ ≤ Pz * dneg L (κA * A) := by
              rw [hPz, hPre]
              have hc : Cf ^ T.card * Cpc ≤ Cf ^ T.card * (Csf * Cext * Clg + Cpc +
                  Real.sqrt (Cq7 * Csg * Clg) + Cuw * Cb * Csf) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have : 0 ≤ Csf * Cext * Clg := by positivity
                have : 0 ≤ Cuw * Cb * Csf := by positivity
                linarith
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le) hZ) (dneg_pos _ _).le
          _ = Pz * Real.exp (-(κA * A * L)) := rfl
  ------------------------------------------------------------------
  -- combination: "Taking geometric means of the bounds on A, B, M_off"
  have hbest := best_of_three hPz0 hXB hXoff hXA
  have hrate := class1_rate hA0 hB0 hMoff0 hκ0 hκγ
  rw [hMsum]
  refine hbest.trans ?_
  show Pz * Real.exp _ ≤ Pz * dneg L (κA / 3 * (A + B + Moff))
  apply mul_le_mul_of_nonneg_left _ hPz0
  unfold dneg
  apply Real.exp_le_exp.2
  have := mul_le_mul_of_nonneg_right hrate hL
  nlinarith

end CritFPTAS.SCGeom
