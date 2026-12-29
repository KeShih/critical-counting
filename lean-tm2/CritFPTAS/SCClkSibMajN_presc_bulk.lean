import CritFPTAS.SCClkSibMajN_presc_bulk_approx

/-!
# SIB-MAJ node `presc_bulk` ([PRESC-BULK]): proof (sorry-free)

Frozen statement: `SM.PrescBulkStmt` (`SCClkSibMajDefs.lean:1814`), template `SM.N.presc_bulk`
(`SCClkSibMajNodes.lean:50`). Source: clocks.md §6.2; prescribed.tex proof of Proposition
`prescribed` ("At `s=0` the conditional probabilities in any fixed inner ball are uniformly close to
the regular tree values when `D` is large, for arbitrary feasible boundary spins … After choosing
`D`, use continuity … to choose `s_0`"). Design: SIBMAJ-design.md §4 PRESC-BULK.

**Proof.**
1. (`PB.pb_inst_bound`, helper files `_abs`, `_prim`, `_asg`, `_inst`, `_approx`.) At a bulk pivot
   of radius `r ≥ 5R+m+2` and time `≤ s₀`, `presAssigned` is within `pbPhi m s₀` of the ball
   reference `pbRef r` (the same functional evaluated in the `r`-ball at activity `λ_c`); `pbPhi`
   is small for `m` large and then `s₀` small (`pb_phi_small`).
2. (`pb_ref_iso`, helper files `_tree`, `_iso`, `_trans`.) `pbRef r` is the same for all bulk
   pivots of radius `r`: the `r`-balls are isomorphic, window to window. Write `v r` for its value
   on the rooted `d`-ary tree of `isBulk_witness`.
3. The witnesses at time `0` are bulk instances of every radius (`isBulk_witness`,
   `pb_isBulk_mono`), so `(v r)` is Cauchy; its limit is `b_R`.

Sorry-free imports only: `SCClkSibMajDefs` (through the helpers) and root modules.
Searches run before writing helpers (one line each): `grep -rn "BallTree"` (only the private
`ballTree_path_unique` of `SCClkSibMajN_presc_urow`, re-proved as `PB.pb_uniq`);
`grep -rn "occf.*inter\|opState.*inter"` (none; `SCArms.N.a5_agree_opState` is the template);
`grep -rn "Iso\|equivOfCardEq" CritFPTAS/*.lean` (no graph-ball isomorphism);
`grep -rn "arsinh.*lip\|Lipschitz.*arsinh"` (none in the root, Mathlib or `CriticalCounting`);
`grep -rn "Zf_congr\|occf_congr"` (`SCClkRows.NP.rd_occf_congr`, reused).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset SimpleGraph

namespace CritFPTAS
namespace SCClkSib
namespace SM
namespace N

open SCClkRows SCClkRows.NP PB

/-- `IsBulk` is monotone in the radius. -/
theorem pb_isBulk_mono {V : Type} [Fintype V] [DecidableEq V] {M : SCClock.ClockData V}
    {L : PresList V} {kt : ℕ → ℕ} {d R D D' : ℕ} {A : Finset V} {k n : ℕ}
    (h : IsBulk M L kt d R D A k n) (hD : D' ≤ D) : IsBulk M L kt d R D' A k n := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hbt, hreg, hann⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun y c hc => ?_,
    fun y hy => hreg y (hy.trans (by exact_mod_cast hD)),
    fun y hy => lt_of_le_of_lt (by exact_mod_cast (by omega : D' + 1 ≤ D + 1)) (hann y hy)⟩
  obtain ⟨w, hw, hlt⟩ := hbt y c hc
  exact ⟨w, hw, lt_of_le_of_lt (by exact_mod_cast hD) hlt⟩

/-- **Step 2**: the ball reference is the same for two regular tree balls with windows. -/
theorem pb_ref_iso {d R D r : ℕ} {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) [DecidableRel G₁.Adj] (T₁ : Finset V₁) (pos₁ : ℕ → V₁)
    (G₂ : SimpleGraph V₂) [DecidableRel G₂.Adj] (T₂ : Finset V₂) (pos₂ : ℕ → V₂)
    (I₁ : PBInst (restr G₁ T₁) (pos₁ (2 * R + 1)) d D (2 * R + 1) pos₁)
    (I₂ : PBInst (restr G₂ T₂) (pos₂ (2 * R + 1)) d D (2 * R + 1) pos₂)
    (hx₁ : pos₁ (2 * R + 1) ∈ T₁) (hx₂ : pos₂ (2 * R + 1) ∈ T₂) (hrD : r ≤ D)
    (hr : 2 * R + 1 ≤ r) :
    pbRef d R G₁ T₁ pos₁ r = pbRef d R G₂ T₂ pos₂ r := by
  obtain ⟨e, eD, eI, eS, eA, eP⟩ := pb_iso I₁ I₂ r hrD
  unfold pbRef
  set x₁ := pos₁ (2 * R + 1)
  set x₂ := pos₂ (2 * R + 1)
  set B₁ := pbBall G₁ T₁ x₁ r with hB₁
  set B₂ := pbBall G₂ T₂ x₂ r with hB₂
  have mem₁ : ∀ v, v ∈ B₁ ↔ (restr G₁ T₁).edist x₁ v ≤ r := fun v => by
    rw [hB₁, pbBall, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨pb_mem_of_edist G₁ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
      hx₁, h⟩⟩
  have mem₂ : ∀ v, v ∈ B₂ ↔ (restr G₂ T₂).edist x₂ v ≤ r := fun v => by
    rw [hB₂, pbBall, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨pb_mem_of_edist G₂ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
      hx₂, h⟩⟩
  have hinj : Set.InjOn e B₁ := fun u hu v hv h => eI u v ((mem₁ u).1 hu) ((mem₁ v).1 hv) h
  have hmaps : ∀ v ∈ B₁, e v ∈ B₂ := fun v hv => by
    rw [mem₂, eD v ((mem₁ v).1 hv)]; exact (mem₁ v).1 hv
  have himg : B₁.image e = B₂ := by
    ext v'
    rw [mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hmaps v hv
    · intro hv'
      obtain ⟨v, hv, rfl⟩ := eS v' ((mem₂ v').1 hv')
      exact ⟨v, (mem₁ v).2 hv, rfl⟩
  have hBT₁ : B₁ ⊆ T₁ := filter_subset _ _
  have hBT₂ : B₂ ⊆ T₂ := filter_subset _ _
  have hadj : ∀ u ∈ B₁, ∀ v ∈ B₁, G₁.Adj u v ↔ G₂.Adj (e u) (e v) := by
    intro u hu v hv
    have := eA u v ((mem₁ u).1 hu) ((mem₁ v).1 hv)
    constructor
    · intro h
      exact (this.1 ⟨h, hBT₁ hu, hBT₁ hv⟩).1
    · intro h
      exact (this.2 ⟨h, hBT₂ (hmaps u hu), hBT₂ (hmaps v hv)⟩).1
  have hposB : ∀ i, i ≤ 2 * (2 * R + 1) → (i - (2 * R + 1)) + (2 * R + 1 - i) ≤ r → pos₁ i ∈ B₁ :=
    fun i hi hir => (mem₁ _).2 (by rw [I₁.dist i hi]; exact_mod_cast hir)
  have hposE : ∀ i, i ≤ 2 * (2 * R + 1) → (i - (2 * R + 1)) + (2 * R + 1 - i) ≤ r →
      e (pos₁ i) = pos₂ i := fun i hi hir => eP i hi hir
  have hx₁B : x₁ ∈ B₁ := hposB (2 * R + 1) (by omega) (by omega)
  refine asg_transport _ _ _ pos₁ pos₂ _ _ _ _ _ _ _ R (2 * R + 1) B₁ e hinj
    (fun z hz => pb_mem_of_edist G₁ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz) hx₁B)
    (fun z' hz' => by
      have : z' ∈ B₂ := pb_mem_of_edist G₂ (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hz')
        (by rw [← hposE (2 * R + 1) (by omega) (by omega)]; exact hmaps _ hx₁B)
      rw [← himg, mem_image] at this
      exact this)
    (fun z hz i hi => ?_) (fun z hz => ?_) (fun z hz => ?_) (fun z hz i hi => ?_)
    (fun z hz i hi => ?_)
  · rw [mem_Icc] at hi
    rw [← himg, ← hposE i (by omega) (by omega)]
    exact (pb_restr_edist_image G₁ G₂ hinj hadj (hposB i (by omega) (by omega)) hz).symm
  · rw [← himg, ← hposE (2 * R + 1) (by omega) (by omega)]
    exact (pb_restr_edist_image G₁ G₂ hinj hadj hx₁B hz).symm
  · show SCGen.occf G₁ (fun _ => lamc d) B₁ z = SCGen.occf G₂ (fun _ => lamc d) B₂ (e z)
    rw [← himg]; exact pb_occf_image G₁ G₂ hinj hadj _ subset_rfl hz
  · rw [mem_Icc] at hi
    show SCGen.occf G₁ (fun _ => lamc d) (B₁.erase (pos₁ (i - 1))) z =
      SCGen.occf G₂ (fun _ => lamc d) (B₂.erase (pos₂ (i - 1))) (e z)
    have hy := hposB (i - 1) (by omega) (by omega)
    rw [← himg, ← hposE (i - 1) (by omega) (by omega), ← pb_image_erase hinj subset_rfl hy]
    exact pb_occf_image G₁ G₂ hinj hadj _ (erase_subset _ _) hz
  · rw [mem_Icc] at hi
    have hy := hposB (i - 1) (by omega) (by omega)
    have hw := hposB i (by omega) (by omega)
    unfold pbRefU
    rw [← himg, ← hposE (i - 1) (by omega) (by omega), ← hposE i (by omega) (by omega),
      ← pb_image_erase hinj subset_rfl hy]
    have hK : B₁.erase (pos₁ (i - 1)) ⊆ B₁ := erase_subset _ _
    have hmem : z ∈ B₁.erase (pos₁ (i - 1)) ↔ e z ∈ (B₁.erase (pos₁ (i - 1))).image e := by
      constructor
      · exact mem_image_of_mem e
      · intro h
        obtain ⟨v, hv, hve⟩ := mem_image.1 h
        rwa [← hinj (hK hv) hz hve]
    by_cases hzK : z ∈ B₁.erase (pos₁ (i - 1))
    · rw [if_pos hzK, if_pos (hmem.1 hzK), pb_covf_image G₁ G₂ hinj hadj _ hK hw hz,
        pb_occf_image G₁ G₂ hinj hadj _ hK hw, pb_occf_image G₁ G₂ hinj hadj _ hK hz]
    · rw [if_neg hzK, if_neg (fun h => hzK (hmem.2 h))]

/-- The bound of `PB.pb_inst_bound`. -/
def pbPhi (d R : ℕ) (C : ℝ) (m : ℕ) (s₀ : ℝ) : ℝ :=
  ((d : ℝ) + 2) ^ R * (asgK (2 / (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)))
    (4 * R + 1) * (6 * (2 * (Real.sqrt (lamc d) * s₀ + (d + 1) * (C / Real.sqrt (m + 1) +
      m * (Real.sqrt (lamc d) * s₀)))) /
      (lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d)) ^ 2))

/-- `pbPhi` is small for `m` large and then `s₀` small. -/
theorem pb_phi_small {d R : ℕ} (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) :
    ∀ η : ℝ, 0 < η → ∃ m : ℕ, ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ pbPhi d R C m s₀ ≤ η := by
  intro η hη
  have hl := lamc_pos hd
  set c₀ := lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d) with hc₀
  have hc₀0 : 0 < c₀ := by
    have : 0 < (1 + lamc d) ^ (d + 1) := pow_pos (by linarith) _
    exact div_pos (mul_pos hl (Real.exp_pos _)) (by linarith)
  set A₀ := ((d : ℝ) + 2) ^ R * (asgK (2 / c₀) (4 * R + 1) * 6 / c₀ ^ 2) with hA₀
  have hA₀0 : 0 ≤ A₀ := by
    have : 0 ≤ asgK (2 / c₀) (4 * R + 1) := by unfold asgK; positivity
    positivity
  set A₁ := 2 * A₀ * ((d : ℝ) + 1) * C with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (2 * A₁ / η) ^ 2 ≤ m := ⟨⌈(2 * A₁ / η) ^ 2⌉₊, Nat.le_ceil _⟩
  have hsq : 2 * A₁ / η ≤ Real.sqrt (m + 1) := by
    rw [show 2 * A₁ / η = Real.sqrt ((2 * A₁ / η) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hspos : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have h1 : A₁ / Real.sqrt (m + 1) ≤ η / 2 := by
    rw [div_le_iff₀ hspos]
    rw [div_le_iff₀ hη] at hsq
    linarith
  set A₂ := 2 * A₀ * Real.sqrt (lamc d) * (1 + ((d : ℝ) + 1) * m) with hA₂
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨m, min 1 (η / (2 * (A₂ + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  set s₀ := min 1 (η / (2 * (A₂ + 1)))
  have hs0 : 0 ≤ s₀ := le_min zero_le_one (by positivity)
  have h2 : A₂ * s₀ ≤ η / 2 := by
    have : s₀ ≤ η / (2 * (A₂ + 1)) := min_le_right _ _
    calc A₂ * s₀ ≤ A₂ * (η / (2 * (A₂ + 1))) := mul_le_mul_of_nonneg_left this hA₂0
      _ ≤ η / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have e : pbPhi d R C m s₀ = A₁ / Real.sqrt (m + 1) + A₂ * s₀ := by
    unfold pbPhi
    rw [← hc₀]
    simp only [hA₀, hA₁, hA₂]
    field_simp
    ring
  rw [e]; linarith

/-- **[PRESC-BULK] proved** (the frozen type `PrescBulkStmt d`). -/
theorem presc_bulk_proof {d : ℕ} (hd : 2 ≤ d) : PrescBulkStmt d := by
  intro R hR
  obtain ⟨C, hC, hprim⟩ := pb_prim hd
  have hd0 : 0 < d := by omega
  have hl := lamc_pos hd
  -- the witnesses
  let WH : ℕ → ℕ := fun r => 2 * r + 4 * R + 6
  let v : ℕ → ℝ := fun r => pbRef d R (dTreeG d (WH r)) univ
    (pbPos (dRay d (WH r) hd0 (r + 1) (4 * R + 5) (fun _ => 2)) 1) r
  -- Step 1 for any instance
  have step1 : ∀ m : ℕ, ∀ s₀ : ℝ, 0 ≤ s₀ → s₀ ≤ 1 → ∀ r : ℕ, 5 * R + m + 2 ≤ r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) → ∀ (T : Finset V) (b : V → ℝ), (∀ x ∈ T, 0 < b x ∧ b x ≤ lamc d) →
      ∀ (L : PresList V) (kt : ℕ → ℕ) (ε : ℝ), 0 < ε → ε < 1 → ∀ (A : Finset V) (k s : ℕ),
      A ∈ indepSets G T → SCClock.gridT ε k ≤ s₀ →
      IsBulk (presM G T b ε) L kt d R r A k (2 * R + 1 + s) →
      |presAssigned (presM G T b ε) L kt R A k (2 * R + 1 + s) - pbRef d R G T (pbPos L s) r| ≤
        pbPhi d R C m s₀ :=
    fun m s₀ hs₀ hs₀1 r hr V _ _ G _ hdeg T b hb L kt ε hε0 hε1 A k s hA hg hB =>
      pb_inst_bound hd hR hC hprim hr hs₀ hs₀1 G hdeg T b hb L kt ε hε0 hε1 A k s hA hg hB
  -- Step 2 for any instance
  have step2 : ∀ r : ℕ, 2 * R + 2 ≤ r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (T : Finset V) (b : V → ℝ) (L : PresList V) (kt : ℕ → ℕ) (ε : ℝ) (A : Finset V) (k s : ℕ),
      IsBulk (presM G T b ε) L kt d R r A k (2 * R + 1 + s) →
      pbRef d R G T (pbPos L s) r = v r := by
    intro r hr V _ _ G _ T b L kt ε A k s hB
    have hW := (isBulk_witness hd R r).2.2.2
    have I₁ := pb_inst_PBInst hB hr
    have I₂ := pb_inst_PBInst (s := 1) hW hr
    have hx₁ : L.x (2 * R + 1 + s) ∈ T := by
      obtain ⟨-, hxav, -⟩ := hB
      exact (SCClock.ClockData.mem_avail.1 hxav).1
    exact pb_ref_iso G T (pbPos L s) _ _ _ I₁ I₂ hx₁ (mem_univ _) le_rfl (by omega)
  -- the witness is a bulk instance of every smaller radius, at time `0`
  have hwit : ∀ r r' : ℕ, r ≤ r' → 2 * R + 2 ≤ r → ∀ m : ℕ, ∀ s₀ : ℝ, 0 ≤ s₀ → s₀ ≤ 1 →
      5 * R + m + 2 ≤ r → |presAssigned (presM (dTreeG d (WH r')) univ (fun _ => lamc d) (1 / 2))
        (dRay d (WH r') hd0 (r' + 1) (4 * R + 5) (fun _ => 2)) (fun _ => 1) R ∅ 0 (2 * R + 1 + 1) -
          v r| ≤ pbPhi d R C m s₀ := by
    intro r r' hrr' hr m s₀ hs₀ hs₀1 hmr
    obtain ⟨hdeg, hb, hA, hB⟩ := isBulk_witness hd R r'
    have hB' := pb_isBulk_mono hB hrr'
    have h1 := step1 m s₀ hs₀ hs₀1 r hmr _ _ hdeg univ _ hb _ _ (1 / 2) (by norm_num) (by norm_num)
      ∅ 0 1 hA (by simp [SCClock.gridT]; exact hs₀) hB'
    rwa [step2 r hr _ _ _ _ _ _ _ _ _ 1 hB'] at h1
  -- Step 3: `v` is Cauchy
  have hcauchy : ∀ η : ℝ, 0 < η → ∃ r₀ : ℕ, 5 * R + 2 ≤ r₀ ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧
      (∀ r, r₀ ≤ r → ∀ r', r₀ ≤ r' → |v r - v r'| ≤ 2 * η) ∧
      ∀ r, r₀ ≤ r → pbPhi d R C (r₀ - 5 * R - 2) s₀ ≤ η := by
    intro η hη
    obtain ⟨m, s₀, hs₀, hs₀1, hphi⟩ := pb_phi_small (R := R) hd hC η hη
    refine ⟨5 * R + m + 2, by omega, s₀, hs₀, hs₀1, fun r hr r' hr' => ?_, fun r _ => ?_⟩
    · have a1 := hwit r (max r r') (le_max_left _ _) (by omega) m s₀ hs₀.le hs₀1 hr
      have a2 := hwit r' (max r r') (le_max_right _ _) (by omega) m s₀ hs₀.le hs₀1 hr'
      calc |v r - v r'| ≤ |v r - presAssigned (presM (dTreeG d (WH (max r r'))) univ
            (fun _ => lamc d) (1 / 2)) (dRay d (WH (max r r')) hd0 (max r r' + 1) (4 * R + 5)
            (fun _ => 2)) (fun _ => 1) R ∅ 0 (2 * R + 1 + 1)| +
            |presAssigned (presM (dTreeG d (WH (max r r'))) univ
            (fun _ => lamc d) (1 / 2)) (dRay d (WH (max r r')) hd0 (max r r' + 1) (4 * R + 5)
            (fun _ => 2)) (fun _ => 1) R ∅ 0 (2 * R + 1 + 1) - v r'| := abs_sub_le _ _ _
        _ ≤ η + η := by
            rw [abs_sub_comm] at a1
            exact add_le_add (a1.trans hphi) (a2.trans hphi)
        _ = 2 * η := by ring
    · simpa [show 5 * R + m + 2 - 5 * R - 2 = m by omega] using hphi
  have hcs : CauchySeq v := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨r₀, -, -, -, -, h, -⟩ := hcauchy (ε / 4) (by positivity)
    refine ⟨r₀, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h n hn r₀ le_rfl) (by linarith)
  obtain ⟨bR, hbR⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨bR, fun η hη => ?_⟩
  obtain ⟨r₀, hr₀, s₀, hs₀, hs₀1, hcv, hphi⟩ := hcauchy (η / 3) (by positivity)
  -- `|v r₀ - bR| ≤ 2η/3`
  have hlim : |v r₀ - bR| ≤ 2 * (η / 3) := by
    have ht : Filter.Tendsto (fun r => |v r₀ - v r|) Filter.atTop (nhds |v r₀ - bR|) :=
      (tendsto_const_nhds.sub hbR).abs
    exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨r₀, fun r hr => hcv r₀ le_rfl r hr⟩)
  refine ⟨r₀, s₀, hs₀, ?_⟩
  intro V _ _ G _ hdeg T b hb L kt ε hε0 hε1 A k n hA hg hB
  obtain ⟨s, rfl⟩ : ∃ s, n = 2 * R + 1 + s := ⟨n - (2 * R + 1), by
    obtain ⟨-, -, hn, -⟩ := hB; omega⟩
  have hm : 5 * R + (r₀ - 5 * R - 2) + 2 ≤ r₀ := by omega
  have h1 := step1 (r₀ - 5 * R - 2) s₀ hs₀.le hs₀1 r₀ hm V G hdeg T b hb L kt ε hε0 hε1 A k s hA hg hB
  rw [step2 r₀ (by omega) V G T b L kt ε A k s hB] at h1
  calc |presAssigned (presM G T b ε) L kt R A k (2 * R + 1 + s) - bR|
      ≤ |presAssigned (presM G T b ε) L kt R A k (2 * R + 1 + s) - v r₀| + |v r₀ - bR| :=
        abs_sub_le _ _ _
    _ ≤ η / 3 + 2 * (η / 3) := add_le_add (h1.trans (hphi r₀ le_rfl)) hlim
    _ = η := by ring

end N
end SM
end SCClkSib
end CritFPTAS
