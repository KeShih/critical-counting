import CritFPTAS.CA1V2_P7K_S4_c_Aux
import CritFPTAS.CA1V2_P7K_S4_c_Loc

/-!
# CA-1 v2, P7K, Step 4 (piece 4c, physical half: the evaluation). Where a row reads the spins

`flipTo σ' η` replaces only the original spin set (`D6.observed .spin`); the redraw, statuses,
cube, phases, levels and collision weights are unchanged (all `rfl`). A row value reads the
original spins only through (CA1V2_D8.lean, CA1V2_D6.lean:520–545):

* a forecast: the vacancy at its pivot `D8.vacancy` and the direct pin `D6.direct` at its slot
  root (`fore_eq`);
* a stopped scalar: `D8.link` (`stop_eq`, hypothesis);
* an output: the heat-bath values `D8.heat` at the nodes of its layout whose arm is its main leg,
  at the actual statuses and at the forced statuses of a remote matrix input (`out_eq`); a heat
  value reads the pivot spin, the pins of the promoted trees, the route neighbourhood `k3Nb` and
  the closed tree neighbourhood of its node (`heat_local`: `SC.Proj.k3_local`, `z4K_local`).

`rowValue_flip` assembles these through every term, change, (B22) face and level split of the
row (`D8.before`, `P7.lawRow`, `P7.meanChange`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S4c
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)
open P7K.S4 (rowValue flipTo)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-! ## The heat-bath value -/

section Heat
variable (x : Instc d)

/-- The marks read by `D8.heat` (CA1V2_D8.lean:180). -/
def stH (K : PhiConst2) (D : D8.SlotD x.V d) (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1))
    (pm : D8.Dart x → Bool) : SC.Proj.Pos (d - 1) → Bool :=
  D8.marks x D (pins ∪ D8.terminals x K D none) (fun e => if e.2 = D8.zVD D z then false else pm e)

/-- The layout regularity of a deformation (`SCShort.z4KOrig` uses no stops). -/
def regOf (K : PhiConst2) (D : D8.SlotD x.V d) : D8.Deform d → SC.Proj.Pos (d - 1) → Bool
  | none => SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) (fun _ => false)
  | some (sp, _) => SC.Proj.isRegOf K.Lblk K.bblk (D8.T0D D) sp

theorem k3C_local' {n : ℕ} (L : ℕ) (T : Probe2Layout.PTree n) (isReg : SC.Proj.Pos n → Bool)
    (ov : Option (SC.Proj.Pos n × ℝ)) (σu : Bool) {σ σ' : SC.Proj.Pos n → Bool} (z : SC.Proj.Pos n)
    (hpin : ∀ γ ∈ SC.Proj.leaves T, σ γ = σ' γ)
    (hnb : z ∈ SC.Proj.nodes T → ∀ γ ∈ SC.Proj.k3Nb L T isReg z, σ γ = σ' γ) :
    SC.Proj.k3C L T isReg ov σu σ z = SC.Proj.k3C L T isReg ov σu σ' z := by
  by_cases hz : z ∈ SC.Proj.nodes T
  · exact SC.Proj.k3_local L T isReg ov σu σ σ' z hpin (hnb hz)
  · simp [SC.Proj.k3C, hz]

theorem k4C_local {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g0 : ℕ) (T0 : Probe2Layout.PTree n)
    (J : ℕ → Fin (n + 1)) (stp : SC.Proj.Pos n → Prop) (T : Probe2Layout.PTree n)
    (isReg : SC.Proj.Pos n → Bool) (σu : Bool) {σ σ' : SC.Proj.Pos n → Bool} (z : SC.Proj.Pos n)
    (hpin : ∀ γ ∈ SC.Proj.leaves T, σ γ = σ' γ)
    (hnb : z ∈ SC.Proj.nodes T → ∀ γ ∈ SC.Proj.k3Nb L T isReg z, σ γ = σ' γ) :
    SC.Proj.k4C L b Bbuf ω g0 T0 J stp T isReg σu σ z =
      SC.Proj.k4C L b Bbuf ω g0 T0 J stp T isReg σu σ' z := by
  unfold SC.Proj.k4C
  split
  · rfl
  · exact k3C_local' L T isReg none σu z hpin hnb
  · exact k3C_local' L T isReg none σu z hpin hnb
  · exact k3C_local' L T isReg _ σu z hpin hnb

theorem z4K_local' {n : ℕ} (L b Bbuf : ℕ) (ω : ℝ) (g : Option ℕ) (T0 : Probe2Layout.PTree n)
    (J : ℕ → Fin (n + 1)) (sp st : SC.Proj.Pos n → Bool) {σ σ' : SC.Proj.Pos n → Bool}
    (h1 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.actT b T0 sp st), σ γ = σ' γ)
    (h2 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt T0 st), σ γ = σ' γ) (σu : Bool) (w : ℂ)
    (z : SC.Proj.Pos n) (hnb : z ∈ SC.Proj.nodes (SC.Proj.actT b T0 sp st) →
      ∀ γ ∈ SC.Proj.k3Nb L (SC.Proj.actT b T0 sp st) (SC.Proj.isRegOf L b T0 sp) z, σ γ = σ' γ) :
    SCShort.z4K L b Bbuf ω g T0 J sp st σu σ w z = SCShort.z4K L b Bbuf ω g T0 J sp st σu σ' w z := by
  by_cases hz : z ∈ SC.Proj.nodes (SC.Proj.actT b T0 sp st)
  · exact z4K_local L b T0 sp st Bbuf ω g J h1 h2 σu w z (hnb hz)
  · unfold SCShort.z4K SCShort.z4C
    cases g with
    | none => simp [hz]
    | some g0 => simp only; split <;> simp [hz]

theorem trD_local {n : ℕ} (σu : Bool) {σ σ' : SC.Proj.Pos n → Bool} (z : SC.Proj.Pos n)
    (h0 : σ z = σ' z) (h1 : z ≠ [] → σ z.dropLast = σ' z.dropLast)
    (h2 : ∀ i, σ (z ++ [i]) = σ' (z ++ [i])) :
    SC.Proj.trD σu σ z = SC.Proj.trD σu σ' z := by
  unfold SC.Proj.trD SC.Proj.sp SC.Proj.parS
  rw [h0]
  congr 2
  · split_ifs with hz
    · rfl
    · rw [h1 hz]
  · exact Finset.prod_congr rfl fun i _ => by rw [h2 i]

/-- **The spins read by a heat-bath value** (CA1V2_D8.lean:180). -/
theorem heat_local (K : PhiConst2) (D : D8.SlotD x.V d) (s : D8.Deform d) (pins : D8.Mask d)
    {σ₁ σ₂ : Finset x.V} (g : Option ℕ) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (hb : decide (D.u ∈ σ₁) = decide (D.u ∈ σ₂))
    (hpin : ∀ γ, (γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K D s) (stH x K D pins z pm)) ∨
        γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.layout x K D none) (stH x K D pins z pm))) →
        D8.sigTD D σ₁ γ = D8.sigTD D σ₂ γ)
    (hnb : z ∈ SC.Proj.nodes (SC.Proj.promAt (D8.layout x K D s) (stH x K D pins z pm)) →
        ∀ γ ∈ SC.Proj.k3Nb K.Lblk (SC.Proj.promAt (D8.layout x K D s) (stH x K D pins z pm))
        (regOf x K D s) z, D8.sigTD D σ₁ γ = D8.sigTD D σ₂ γ)
    (htr : D8.sigTD D σ₁ z = D8.sigTD D σ₂ z ∧ (z ≠ [] → D8.sigTD D σ₁ z.dropLast = D8.sigTD D σ₂ z.dropLast) ∧
        ∀ i, D8.sigTD D σ₁ (z ++ [i]) = D8.sigTD D σ₂ (z ++ [i])) :
    D8.heat x K D s pins σ₁ g z pm = D8.heat x K D s pins σ₂ g z pm := by
  unfold D8.heat
  change _ * ((SC.Proj.trD (decide (D.u ∈ σ₁)) (D8.sigTD D σ₁) z : ℝ) : ℂ) =
    _ * ((SC.Proj.trD (decide (D.u ∈ σ₂)) (D8.sigTD D σ₂) z : ℝ) : ℂ)
  rw [hb, trD_local (decide (D.u ∈ σ₂)) z htr.1 htr.2.1 htr.2.2]
  congr 1
  cases s with
  | none =>
    have hpin0 : ∀ γ ∈ SC.Proj.leaves (SC.Proj.promAt (D8.T0D D) (stH x K D pins z pm)),
        D8.sigTD D σ₁ γ = D8.sigTD D σ₂ γ := fun γ hγ => hpin γ (.inl hγ)
    unfold SCShort.z4KOrig
    cases g with
    | none =>
      exact congrArg (fun t : ℝ => (t : ℂ)) (k3C_local' K.Lblk
        (SC.Proj.promAt (D8.T0D D) (stH x K D pins z pm)) (regOf x K D none) none
        (decide (D.u ∈ σ₂)) z hpin0 hnb)
    | some g0 =>
      exact congrArg (fun t : ℝ => (t : ℂ)) (k4C_local K.Lblk K.bblk K.Bbuf K.omegaK4 g0
        (D8.T0D D) D.J (fun _ => False) (SC.Proj.promAt (D8.T0D D) (stH x K D pins z pm))
        (regOf x K D none) (decide (D.u ∈ σ₂)) z hpin0 hnb)
  | some sv =>
    obtain ⟨sp, v⟩ := sv
    exact z4K_local' K.Lblk K.bblk K.Bbuf K.omegaK4 g (D8.T0D D) D.J sp (stH x K D pins z pm)
      (fun γ hγ => hpin γ (.inl hγ)) (fun γ hγ => hpin γ (.inr hγ)) _ v z hnb

end Heat

/-! ## The sample with a flipped spin -/

section Flip
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

theorem observed_flipTo (σ' : Finset x.V) (η : Ω L p x) :
    D6.observed x L p (flipTo L p x σ' η).1 = { D6.observed x L p η.1 with spin := σ' } := rfl

theorem status_flipTo (σ' : Finset x.V) (η : Ω L p x) (i : D6.Index d x.t) :
    D8.status L p x w (flipTo L p x σ' η) i = D8.status L p x w η i := rfl

theorem first_flipTo (σ' : Finset x.V) (η : Ω L p x) :
    D8.first L p x w (flipTo L p x σ' η) = D8.first L p x w η := rfl

theorem output_flipTo (σ' : Finset x.V) (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d)
    (pins : D8.Mask d) (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool)
    (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x (flipTo L p x σ' η) r D pins z pm R = D8.output L p x η r D pins z pm R := rfl

/-- An output depends on its heat values only at the actual statuses and, through a remote
matrix input, at the forced statuses of darts with nonzero promotion slope. -/
theorem output_congr (η : Ω L p x) (r : RowD) (D : D8.SlotD x.V d) (pins : D8.Mask d)
    (z : SC.Proj.Pos (d - 1)) (pm : D8.Dart x → Bool) {R₁ R₂ : (D8.Dart x → Bool) → ℂ}
    (h0 : R₁ pm = R₂ pm)
    (h1 : ∀ e b, deriv (D6.Grid L p x).hProm (D8.cube L p x η e) ≠ 0 →
      R₁ (Function.update pm e b) = R₂ (Function.update pm e b)) :
    D8.output L p x η r D pins z pm R₁ = D8.output L p x η r D pins z pm R₂ := by
  unfold D8.output
  cases r.ch with
  | fore => rfl
  | stop => rfl
  | phys => simp only [h0]
  | aux => simp only [h0]
  | mat =>
    simp only [h0]
    generalize r.matIO.getD (0, 0) = io
    obtain ⟨o, i⟩ := io
    dsimp only
    by_cases hd0 : deriv (D6.Grid L p x).hProm (D8.cube L p x η (D4.undart x i)) = 0
    · simp only [hd0, Complex.ofReal_zero, neg_zero, zero_mul]
    · simp only [h1 _ true hd0, h1 _ false hd0]

/-- The vacancy of a forecast and the direct pins (CA1V2_D8.lean:269, CA1V2_D6.lean:517). -/
theorem direct_eq {σ₁ σ₂ : Finset x.V} {a : D6.Label d}
    (h : ∀ u, D4.slotRoot x w a.1 a.2 = some u → (u ∈ σ₁ ↔ u ∈ σ₂)) :
    D6.direct x w σ₁ a = D6.direct x w σ₂ a := by
  unfold D6.direct
  cases hr : D4.slotRoot x w a.1 a.2 with
  | none => rfl
  | some u =>
    simp only
    by_cases h1 : u ∈ σ₁
    · rw [if_pos h1, if_pos ((h u hr).mp h1)]
    · rw [if_neg h1, if_neg (fun h2 => h1 ((h u hr).mpr h2))]

theorem d6atDepth_eq (L' : Plan d) {η₁ η₂ : D6.Draw x} (hs : η₁.status = η₂.status)
    (hr : η₁.redraw = η₂.redraw) (i : D6.Index d x.t)
    (hdir : ∀ a, D6.physical x w i = some a → D6.direct x w η₁.spin a = D6.direct x w η₂.spin a)
    (n : ℕ) : D6.atDepth x w L' η₁ i n = D6.atDepth x w L' η₂ i n := by
  unfold D6.atDepth
  rw [hs, hr]
  split
  · rfl
  · rename_i a ha
    simp only [hdir a ha]

/-- **Forecast rows** read the vacancy at the pivot and the direct pin at the slot root. -/
theorem fore_before_eq (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hc : r.ch = .fore) (i : D6.Index d x.t)
    (hv : D8.vacancy L p x w (flipTo L p x σ' η) r.pos = D8.vacancy L p x w η r.pos)
    (hdir : ∀ a, D6.physical x w i = some a → D6.direct x w σ' a = D6.direct x w η.1.1 a) :
    D8.before L p x w (flipTo L p x σ' η) I r i = D8.before L p x w η I r i := by
  have hA : ∀ n, D6.atDepth x w L (D6.observed x L p (flipTo L p x σ' η).1) i n =
      D6.atDepth x w L (D6.observed x L p η.1) i n :=
    d6atDepth_eq x w L (η₁ := D6.observed x L p (flipTo L p x σ' η).1)
      (η₂ := D6.observed x L p η.1) rfl rfl i hdir
  unfold D8.before
  simp only [hc]
  rw [hv]
  congr 1
  unfold D6.baseline D6.shortJ D6.forecast D6.incrementA D6.incrementE
  simp only [hA]
  rfl

theorem fore_atDepth_eq (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hc : r.ch = .fore) (i : D6.Index d x.t)
    (hv : D8.vacancy L p x w (flipTo L p x σ' η) r.pos = D8.vacancy L p x w η r.pos)
    (hdir : ∀ a, D6.physical x w i = some a → D6.direct x w σ' a = D6.direct x w η.1.1 a)
    (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x w (flipTo L p x σ' η) I r i n s = D8.atDepth L p x w η I r i n s := by
  have hA : ∀ n, D6.atDepth x w L (D6.observed x L p (flipTo L p x σ' η).1) i n =
      D6.atDepth x w L (D6.observed x L p η.1) i n :=
    d6atDepth_eq x w L (η₁ := D6.observed x L p (flipTo L p x σ' η).1)
      (η₂ := D6.observed x L p η.1) rfl rfl i hdir
  unfold D8.atDepth
  simp only [hc]
  rw [hv]
  congr 1
  cases s with
  | none => simp only [hA]
  | some sv =>
    obtain ⟨sp, v⟩ := sv
    simp only [hA]
    rfl

/-- **Output rows** read the spins only through their heat-bath values. -/
theorem out_atDepth_eq (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hc : r.ch ≠ .fore ∧ r.ch ≠ .stop) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d)
    (hheat : ∀ z ∈ SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x w i n) s),
      D8.arm x (D8.slot x w i n) z = some (D4.mainLeg r) → ∀ g (pm' : D8.Dart x → Bool),
        (pm' = D8.status L p x w η i ∨ ∃ e b, deriv (D6.Grid L p x).hProm (D8.cube L p x η e) ≠ 0 ∧
          pm' = Function.update (D8.status L p x w η i) e b) →
        D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) σ' g z pm' =
          D8.heat x (D6.Grid L p x) (D8.slot x w i n) s
            (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s) η.1.1 g z pm') :
    D8.atDepth L p x w (flipTo L p x σ' η) I r i n s = D8.atDepth L p x w η I r i n s := by
  unfold D8.atDepth
  have hgen : ∀ (body : RowCh → ℂ), (r.ch ≠ .fore ∧ r.ch ≠ .stop) → True := fun _ _ => trivial
  clear hgen
  rcases hch : r.ch with _ | _ | _ | _ | _
  · exact absurd hch hc.1
  · exact absurd hch hc.2
  all_goals
    simp only [hch]
    refine Finset.sum_congr rfl fun z hz => ?_
    split_ifs with harm
    · refine congrArg (D8.endpoint x w r) ?_
      funext g
      rw [output_flipTo]
      refine output_congr L p x η r _ _ z _ ?_ ?_
      · exact hheat z hz harm g _ (.inl rfl)
      · intro e b hd
        exact hheat z hz harm g _ (.inr ⟨e, b, hd, rfl⟩)
    · rfl

/-- **Stopped scalars** read the spins only through `D8.link`. -/
theorem stop_atDepth_eq (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hc : r.ch = .stop) (i : D6.Index d x.t) (n : ℕ) (s : D8.Deform d)
    (hlink : D8.link x (D6.Grid L p x) (D8.slot x w i n) s
        (D8.marks x (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none) (D8.status L p x w η i))
        σ' (D5.stopGap I.base r.pos) =
      D8.link x (D6.Grid L p x) (D8.slot x w i n) s
        (D8.marks x (D8.slot x w i n)
          (D8.terminals x (D6.Grid L p x) (D8.slot x w i n) s ∪
            D8.terminals x (D6.Grid L p x) (D8.slot x w i n) none) (D8.status L p x w η i))
        η.1.1 (D5.stopGap I.base r.pos)) :
    D8.atDepth L p x w (flipTo L p x σ' η) I r i n s = D8.atDepth L p x w η I r i n s := by
  unfold D8.atDepth
  simp only [hc]
  exact hlink

/-- The row through its levels, terms and changes: equal depth values give equal rows. -/
theorem before_of_atDepth (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) {r : RowD}
    (hc : r.ch ≠ .fore) (i : D6.Index d x.t)
    (hA : ∀ n, D8.atDepth L p x w (flipTo L p x σ' η) I r i n none =
      D8.atDepth L p x w η I r i n none) :
    D8.before L p x w (flipTo L p x σ' η) I r i = D8.before L p x w η I r i := by
  unfold D8.before
  rcases hch : r.ch with _ | _ | _ | _ | _
  · exact absurd hch hc
  all_goals simp only [hA, first_flipTo, observed_flipTo]

end Flip

/-! ## The row -/

section Row
variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

/-- The depth values of a row used by its term, level split and change (CA1V2_P7_Rows.lean:397). -/
def DepthEq (σ' : Finset x.V) (η : Ω L p x) (I : IRec2 d) (q : D4.Inc d) (i : D6.Index d x.t) :
    Prop :=
  (∀ n, D8.atDepth L p x w (flipTo L p x σ' η) I q.1 i n none =
      D8.atDepth L p x w η I q.1 i n none) ∧
    ∀ (B : D8.Mask d) (v : ℂ), D8.atDepth L p x w (flipTo L p x σ' η) I q.1 i q.1.rho
        (some (D8.stopped L x ⟨w, I, q, i⟩ B, v)) =
      D8.atDepth L p x w η I q.1 i q.1.rho (some (D8.stopped L x ⟨w, I, q, i⟩ B, v))

/-- **A row is unchanged** when its depth values are, and, for a forecast, its direct reads. -/
theorem rowValue_flip (σ' : Finset x.V) (η : Ω L p x) (e : List (Part d x.t)) (I : IRec2 d)
    (q : D4.Inc d)
    (hrow : ∀ i, D6.index x I q = some i → DepthEq L p x w σ' η I q i ∧
      (q.1.ch = .fore → D8.vacancy L p x w (flipTo L p x σ' η) q.1.pos = D8.vacancy L p x w η q.1.pos ∧
        ∀ a, D6.physical x w i = some a → D6.direct x w σ' a = D6.direct x w η.1.1 a)) :
    rowValue L p x w e (I, q) (flipTo L p x σ' η) = rowValue L p x w e (I, q) η := by
  unfold rowValue P7.averagedRow
  split
  · rfl
  · rename_i i hi
    obtain ⟨⟨hA, hB⟩, hfore⟩ := hrow i hi
    have hbefore : D8.before L p x w (flipTo L p x σ' η) I q.1 i = D8.before L p x w η I q.1 i := by
      by_cases hc : q.1.ch = .fore
      · exact fore_before_eq L p x w σ' η I hc i (hfore hc).1 (hfore hc).2
      · exact before_of_atDepth L p x w σ' η I hc i hA
    have hmean : P7.meanChange L p x (flipTo L p x σ' η) ⟨w, I, q, i⟩ (P7.deliveries x w e) 1 =
        P7.meanChange L p x η ⟨w, I, q, i⟩ (P7.deliveries x w e) 1 := by
      unfold P7.meanChange D8.change
      simp only [hA, hB]
    have hlaw : P7.lawRow L p x w (flipTo L p x σ' η) I i q (P7.deliveries x w e) 1 =
        P7.lawRow L p x w η I i q (P7.deliveries x w e) 1 := by
      change (if q.1.term = .z4 then
          (if q.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i then
            P7.meanChange L p x (flipTo L p x σ' η) ⟨w, I, q, i⟩ (P7.deliveries x w e) 1 else 0)
          else D8.before L p x w (flipTo L p x σ' η) I q.1 i) =
        (if q.1.term = .z4 then
          (if q.1.rho = D6.cap x w L (D6.actual x w L (D6.observed x L p η.1).status) i then
            P7.meanChange L p x η ⟨w, I, q, i⟩ (P7.deliveries x w e) 1 else 0)
          else D8.before L p x w η I q.1 i)
      rw [hmean, hbefore]
    exact congrArg (D8.multiplier x w q * ·) hlaw

end Row

end CritFPTAS.CA1V2J.P7K.S4c
end
