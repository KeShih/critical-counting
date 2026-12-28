import CritFPTAS.Vacancy

/-!
# CLOCK-DISCRETE, part 1: the vertex-weighted hard-core law on an induced subgraph

Spin-core shared node CLOCK-DISCRETE (`reports/simplify/SPINCORE-SIMPLIFIED.md` §3.3; design log
`reports/SCCLOCK-design.md`). This file is the generic, graph-free-of-clocks layer: the hard-core law
on `G[T]` with **vertex-dependent** activities `b : V → ℝ`, its expectations, occupancies and
covariances, the pinning identity, and the first-order expansion under a `(1-ε)` discount of the
activities on a set `C`.

Source sentences served (all from `proof/`):
* `clocks.md` §2: "Given the observed record through `t`, remove the announcing vertices and their
  neighbors, assigning the corresponding fixed spins. On the available graph the activities are
  multiplied by `e^{-t}`." — the posterior is a hard-core law with non-uniform activities.
* `clocks.md` §6.1: "If `z` is announced and the pivot survives, its multiplicative change in `p_v`
  is `1+U_v(z)`" and "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`." — the
  pinning identity `hcE_occ_mul` and the discount expansion `hcE_disc_expansion`.

Reuse (`LOCAL_WORKFLOW.md` §4a): `CritFPTAS.indepSets`, `CritFPTAS.IsIndep`, `CritFPTAS.delN`,
`CritFPTAS.Z`, `CritFPTAS.Z_delete` (pattern for `Zw_delete`), `CritFPTAS.vac` (bridge
`hcOcc_const_eq_one_sub_vac`). The main line has only the uniform-activity `Z`; `Zw` is its
vertex-weighted form, and `Zw_const` is the bridge.

No hypotheses beyond the elementary ones (`0 ≤ b`, `0 ≤ ε`, `2|T|ε ≤ 1`) are used.
-/

namespace CritFPTAS.SCClock

open Finset

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertex-weighted hard-core partition function of `G[T]`:
`Zw b T = ∑_{J ⊆ T independent} ∏_{v ∈ J} b v`. -/
noncomputable def Zw (b : V → ℝ) (T : Finset V) : ℝ := ∑ J ∈ indepSets G T, ∏ v ∈ J, b v

/-- Hard-core expectation of `f` on `G[T]` at activities `b`. -/
noncomputable def hcE (b : V → ℝ) (T : Finset V) (f : Finset V → ℝ) : ℝ :=
  (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * f J) / Zw G b T

/-- The occupation indicator `σ_z` of a configuration (an independent set). -/
def occ (z : V) (J : Finset V) : ℝ := if z ∈ J then 1 else 0

/-- Occupancy `P(σ_z = 1)` under the hard-core law on `G[T]` at activities `b`. -/
noncomputable def hcOcc (b : V → ℝ) (T : Finset V) (z : V) : ℝ := hcE G b T (occ z)

/-- Covariance of `f, g` under the hard-core law on `G[T]` at activities `b`. -/
noncomputable def hcCov (b : V → ℝ) (T : Finset V) (f g : Finset V → ℝ) : ℝ :=
  hcE G b T (fun J => f J * g J) - hcE G b T f * hcE G b T g

/-- Discount of the activities by the factor `1 - ε` on the set `C`. -/
noncomputable def disc (b : V → ℝ) (C : Finset V) (ε : ℝ) (v : V) : ℝ :=
  if v ∈ C then b v * (1 - ε) else b v

variable {G}

omit [DecidableEq V] in
theorem mem_indepSets {T I : Finset V} : I ∈ indepSets G T ↔ I ⊆ T ∧ IsIndep G I := by
  unfold indepSets; simp

omit [DecidableEq V] in
theorem empty_mem_indepSets (T : Finset V) : (∅ : Finset V) ∈ indepSets G T := by
  rw [mem_indepSets]
  exact ⟨empty_subset _, fun x hx => absurd hx (notMem_empty x)⟩

omit [DecidableEq V] in
/-- Bridge to the main-line partition function: at constant activity `Zw = Z`. -/
theorem Zw_const (lam : ℝ) (T : Finset V) : Zw G (fun _ => lam) T = Z G lam T := by
  unfold Zw Z
  refine sum_congr rfl fun J _ => ?_
  rw [prod_const]

omit [DecidableEq V] in
theorem one_le_Zw {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) : 1 ≤ Zw G b T := by
  unfold Zw
  have := single_le_sum (f := fun J : Finset V => ∏ v ∈ J, b v)
    (fun J _ => prod_nonneg fun v _ => hb v) (empty_mem_indepSets (G := G) T)
  simpa using this

omit [DecidableEq V] in
theorem Zw_pos {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) : 0 < Zw G b T :=
  lt_of_lt_of_le one_pos (one_le_Zw hb T)

/-- The deletion recurrence `Zw(T) = Zw(T - v) + b_v Zw(T - N[v])` (vertex-weighted form of
`CritFPTAS.Z_delete`). -/
theorem Zw_delete (b : V → ℝ) {T : Finset V} {v : V} (hv : v ∈ T) :
    Zw G b T = Zw G b (T.erase v) + b v * Zw G b (delN G T v) := by
  unfold Zw
  rw [← sum_filter_add_sum_filter_not (indepSets G T) (fun I => v ∈ I), add_comm]
  congr 1
  · congr 1
    ext I
    rw [mem_filter, mem_indepSets, mem_indepSets]
    constructor
    · rintro ⟨⟨hIS, hI⟩, hvI⟩
      exact ⟨fun x hx => mem_erase.mpr ⟨fun h => hvI (h ▸ hx), hIS hx⟩, hI⟩
    · rintro ⟨hIS, hI⟩
      refine ⟨⟨fun x hx => (mem_erase.mp (hIS hx)).2, hI⟩, fun h => ?_⟩
      exact (mem_erase.mp (hIS h)).1 rfl
  · rw [mul_sum]
    refine sum_bij' (fun I _ => I.erase v) (fun J _ => insert v J) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      rw [mem_filter, mem_indepSets] at hI
      obtain ⟨⟨hIS, hI⟩, hvI⟩ := hI
      rw [mem_indepSets]
      refine ⟨fun u hu => ?_, fun x hx y hy => hI x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
      have hu' := mem_erase.mp hu
      unfold delN
      rw [mem_filter, mem_erase]
      exact ⟨⟨hu'.1, hIS hu'.2⟩, hI v hvI u hu'.2⟩
    · intro J hJ
      rw [mem_indepSets] at hJ
      obtain ⟨hJS, hJ⟩ := hJ
      have hJS' : ∀ u ∈ J, u ≠ v ∧ u ∈ T ∧ ¬ G.Adj v u := by
        intro u hu
        have := hJS hu
        unfold delN at this
        rw [mem_filter, mem_erase] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      rw [mem_filter, mem_indepSets]
      refine ⟨⟨?_, ?_⟩, mem_insert_self v J⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hv
        · exact (hJS' u hu).2.1
      · intro x hx y hy
        rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
        · rw [hx, hy]; exact G.irrefl
        · rw [hx]; exact (hJS' y hy).2.2
        · rw [hy]; exact fun h => (hJS' x hx).2.2 h.symm
        · exact hJ x hx y hy
    · intro I hI
      exact insert_erase (mem_filter.mp hI).2
    · intro J hJ
      apply erase_insert
      intro hvJ
      rw [mem_indepSets] at hJ
      have := hJ.1 hvJ
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact this.1.1 rfl
    · intro I hI
      have hvI := (mem_filter.mp hI).2
      rw [← mul_prod_erase I (fun u => b u) hvI]

omit [DecidableEq V] in
/-- `Zw`, `hcE` depend only on the activities inside `T`. -/
theorem Zw_congr {b b' : V → ℝ} {T : Finset V} (h : ∀ v ∈ T, b v = b' v) :
    Zw G b T = Zw G b' T := by
  unfold Zw
  refine sum_congr rfl fun J hJ => prod_congr rfl fun v hv => h v ((mem_indepSets.mp hJ).1 hv)

theorem hcE_congr {b b' : V → ℝ} {T : Finset V} (h : ∀ v ∈ T, b v = b' v) (f : Finset V → ℝ) :
    hcE G b T f = hcE G b' T f := by
  unfold hcE
  rw [Zw_congr h]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_congr rfl fun v hv => h v ((mem_indepSets.mp hJ).1 hv)]

theorem hcE_const {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (c : ℝ) :
    hcE G b T (fun _ => c) = c := by
  have h := (Zw_pos (G := G) hb T).ne'
  unfold hcE
  rw [← sum_mul]
  change Zw G b T * c / Zw G b T = c
  field_simp

/-- Helper (pattern of `CritFPTAS.Z_delete`): independent sets of `G[T]` containing `v` are
`insert v J` for the independent sets `J` of `G[T - N[v]]`. -/
theorem sum_filter_mem_eq {T : Finset V} {v : V} (hv : v ∈ T) (g : Finset V → ℝ) :
    ∑ I ∈ (indepSets G T).filter (fun I => v ∈ I), g I =
      ∑ J ∈ indepSets G (delN G T v), g (insert v J) := by
  refine sum_bij' (fun I _ => I.erase v) (fun J _ => insert v J) ?_ ?_ ?_ ?_ ?_
  · intro I hI
    rw [mem_filter, mem_indepSets] at hI
    obtain ⟨⟨hIS, hI⟩, hvI⟩ := hI
    rw [mem_indepSets]
    refine ⟨fun u hu => ?_, fun x hx y hy => hI x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)⟩
    have hu' := mem_erase.mp hu
    unfold delN
    rw [mem_filter, mem_erase]
    exact ⟨⟨hu'.1, hIS hu'.2⟩, hI v hvI u hu'.2⟩
  · intro J hJ
    rw [mem_indepSets] at hJ
    obtain ⟨hJS, hJ⟩ := hJ
    have hJS' : ∀ u ∈ J, u ≠ v ∧ u ∈ T ∧ ¬ G.Adj v u := by
      intro u hu
      have := hJS hu
      unfold delN at this
      rw [mem_filter, mem_erase] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    rw [mem_filter, mem_indepSets]
    refine ⟨⟨?_, ?_⟩, mem_insert_self v J⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact hv
      · exact (hJS' u hu).2.1
    · intro x hx y hy
      rcases mem_insert.mp hx with hx | hx <;> rcases mem_insert.mp hy with hy | hy
      · rw [hx, hy]; exact G.irrefl
      · rw [hx]; exact (hJS' y hy).2.2
      · rw [hy]; exact fun h => (hJS' x hx).2.2 h.symm
      · exact hJ x hx y hy
  · intro I hI
    exact insert_erase (mem_filter.mp hI).2
  · intro J hJ
    apply erase_insert
    intro hvJ
    rw [mem_indepSets] at hJ
    have := hJ.1 hvJ
    unfold delN at this
    rw [mem_filter, mem_erase] at this
    exact this.1.1 rfl
  · intro I hI
    rw [insert_erase (mem_filter.mp hI).2]

/-- Helper: `∑_J (∏_J b) σ_z(J) f(J) = b_z ∑_{J' ⊆ T - N[z]} (∏_{J'} b) f(J' ∪ {z})`. -/
theorem sum_occ_mul_eq {b : V → ℝ} {T : Finset V} {z : V} (hz : z ∈ T) (f : Finset V → ℝ) :
    ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (occ z J * f J) =
      b z * ∑ J ∈ indepSets G (delN G T z), (∏ v ∈ J, b v) * f (insert z J) := by
  have h1 : ∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * (occ z J * f J) =
      ∑ J ∈ (indepSets G T).filter (fun I => z ∈ I), (∏ v ∈ J, b v) * f J := by
    rw [sum_filter]
    refine sum_congr rfl fun J _ => ?_
    unfold occ; split_ifs <;> simp
  rw [h1, sum_filter_mem_eq hz, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  have hzJ : z ∉ J := by
    intro h
    have := (mem_indepSets.mp hJ).1 h
    unfold delN at this
    rw [mem_filter, mem_erase] at this
    exact this.1.1 rfl
  rw [prod_insert hzJ]
  ring

/-- Occupancy in closed form: `P_T(σ_z = 1) = b_z Zw(T - N[z]) / Zw(T)` for `z ∈ T`. -/
theorem hcOcc_eq {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {z : V} (hz : z ∈ T) :
    hcOcc G b T z = b z * Zw G b (delN G T z) / Zw G b T := by
  unfold hcOcc hcE
  have h := sum_occ_mul_eq (G := G) (b := b) hz (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  rfl

/-- Bridge to the main-line vacancy: at constant activity `λ ≥ 0`, `P_T(σ_z = 1) = 1 - vac`. -/
theorem hcOcc_const_eq_one_sub_vac {lam : ℝ} (hl : 0 ≤ lam) {T : Finset V} {z : V} (hz : z ∈ T) :
    hcOcc G (fun _ => lam) T z = 1 - vac G lam T z := by
  have hZ := Z_pos (G := G) hl T
  rw [hcOcc_eq (fun _ => hl) hz, Zw_const, Zw_const, vac, eq_sub_iff_add_eq, ← add_div,
    div_eq_one_iff_eq hZ.ne', Z_delete lam hz]
  ring

/-- Helper: the discount multiplies a product by `(1-ε)^{|s ∩ C|}`. -/
theorem prod_disc (b : V → ℝ) (C : Finset V) (ε : ℝ) (s : Finset V) :
    ∏ v ∈ s, disc b C ε v = (∏ v ∈ s, b v) * (1 - ε) ^ (s ∩ C).card := by
  have h : ∀ v, disc b C ε v = b v * (if v ∈ C then 1 - ε else 1) := by
    intro v; unfold disc; split_ifs <;> ring
  simp only [h]
  rw [prod_mul_distrib, prod_ite_mem, prod_const]

/-- **PIN** (conditioning on an occupied site deletes its closed neighbourhood). For `z ∈ T`:
`E_T[σ_z f] = P_T(σ_z = 1) · E_{T - N[z]}[f(· ∪ {z})]`.

Source: `clocks.md` §6.1, "If `z` is announced and the pivot survives, its multiplicative change in
`p_v` is `1+U_v(z)`"; `clocks.md` §2, "remove the announcing vertices and their neighbors,
assigning the corresponding fixed spins". -/
theorem hcE_occ_mul {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) {T : Finset V} {z : V} (hz : z ∈ T)
    (f : Finset V → ℝ) :
    hcE G b T (fun J => occ z J * f J) =
      hcOcc G b T z * hcE G b (delN G T z) (fun J => f (insert z J)) := by
  have hT := (Zw_pos (G := G) hb T).ne'
  have hD := (Zw_pos (G := G) hb (delN G T z)).ne'
  rw [hcOcc_eq hb hz]
  unfold hcE
  rw [sum_occ_mul_eq hz]
  field_simp

/-- Helper: `∑_{z ∈ C} σ_z(J) = |J ∩ C|`. -/
theorem sum_occ_eq_card (C J : Finset V) : ∑ z ∈ C, occ z J = ((J ∩ C).card : ℝ) := by
  unfold occ
  rw [sum_boole, filter_mem_eq_inter, inter_comm]

/-- Helper: `∑_{z ∈ C} P(σ_z = 1) = E|J ∩ C|`. -/
theorem sum_hcOcc_eq (b : V → ℝ) (T C : Finset V) :
    ∑ z ∈ C, hcOcc G b T z =
      (∑ J ∈ indepSets G T, (∏ v ∈ J, b v) * ((J ∩ C).card : ℝ)) / Zw G b T := by
  unfold hcOcc hcE
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun J _ => ?_
  rw [← mul_sum, sum_occ_eq_card]

/-- Helper: the discount factor `r = (1-ε)^m` on the support. -/
theorem disc_factor_bounds {T C J : Finset V} (hJ : J ∈ indepSets G T) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    0 ≤ (1 - ε) ^ (J ∩ C).card ∧ (1 - ε) ^ (J ∩ C).card ≤ 1 ∧
      1 - (1 - ε) ^ (J ∩ C).card ≤ ε * (J ∩ C).card ∧ ((J ∩ C).card : ℝ) ≤ T.card := by
  have hJT : J ⊆ T := (mem_indepSets.mp hJ).1
  have hcT : ((J ∩ C).card : ℝ) ≤ T.card := by
    exact_mod_cast card_le_card (inter_subset_left.trans hJT)
  by_cases hm : (J ∩ C).card = 0
  · simp [hm]
  · have hT1 : (1 : ℝ) ≤ T.card := by
      have : (1 : ℝ) ≤ (J ∩ C).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      linarith
    have hε1 : ε ≤ 1 := by nlinarith
    have h1 : 0 ≤ 1 - ε := by linarith
    refine ⟨pow_nonneg h1 _, pow_le_one₀ h1 (by linarith), ?_, hcT⟩
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) (J ∩ C).card
    rw [← sub_eq_add_neg] at this
    linarith

/-- **DISCOUNT0** (zeroth order). Discounting the activities on `C` by `1 - ε` moves the
expectation of a `[0,1]`-valued `f` by at most `2ε ∑_{z ∈ C} P(σ_z = 1)`.

Source: `G1-clocks.md` §6 item 5 ("Each continuous drift identity … holds per step with an
`O_n(ε²)` remainder"); this is the zeroth-order bound used inside those remainders. -/
theorem hcE_disc_sub_le {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V) (f : Finset V → ℝ)
    (hf : ∀ J, 0 ≤ f J ∧ f J ≤ 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f| ≤ 2 * ε * ∑ z ∈ C, hcOcc G b T z := by
  set Js := indepSets G T with hJs
  set w : Finset V → ℝ := fun J => ∏ v ∈ J, b v with hw
  set r : Finset V → ℝ := fun J => (1 - ε) ^ (J ∩ C).card with hr
  set m : Finset V → ℝ := fun J => ((J ∩ C).card : ℝ) with hmdef
  have hw0 : ∀ J, 0 ≤ w J := fun J => prod_nonneg fun v _ => hb v
  have hR := fun J (hJ : J ∈ Js) => disc_factor_bounds (C := C) hJ hε0 hεn
  set W := ∑ J ∈ Js, w J with hW
  have hWpos : 0 < W := Zw_pos (G := G) hb T
  set Wr := ∑ J ∈ Js, w J * r J with hWr
  set Wf := ∑ J ∈ Js, w J * f J with hWf
  set Wrf := ∑ J ∈ Js, w J * r J * f J with hWrf
  set Wm := ∑ J ∈ Js, w J * m J with hWm
  have hE : hcE G b T f = Wf / W := rfl
  have hE' : hcE G (disc b C ε) T f = Wrf / Wr := by
    unfold hcE Zw
    simp only [prod_disc]
    rfl
  have hPi : ∑ z ∈ C, hcOcc G b T z = Wm / W := sum_hcOcc_eq b T C
  have hWm0 : 0 ≤ Wm := sum_nonneg fun J _ => mul_nonneg (hw0 J) (Nat.cast_nonneg _)
  have hWmT : Wm ≤ T.card * W := by
    rw [hWm, hW, mul_sum]
    exact sum_le_sum fun J hJ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hR J hJ).2.2.2 (hw0 J)
  have hWr_lb : W - ε * Wm ≤ Wr := by
    rw [hW, hWm, hWr, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun J hJ => by nlinarith [(hR J hJ).2.2.1, hw0 J]
  have hWr2 : W / 2 ≤ Wr := by nlinarith
  have hWrpos : 0 < Wr := by linarith
  -- numerator identity and bound
  have hnum_eq : W * Wrf - Wr * Wf = ∑ J ∈ Js, w J * (r J - 1) * (W * f J - Wf) := by
    have : ∑ J ∈ Js, w J * (r J - 1) * (W * f J - Wf) =
        W * Wrf - W * Wf - Wf * Wr + Wf * W := by
      calc ∑ J ∈ Js, w J * (r J - 1) * (W * f J - Wf)
          = ∑ J ∈ Js, (W * (w J * r J * f J) - W * (w J * f J) - Wf * (w J * r J) +
              Wf * w J) := sum_congr rfl fun J _ => by ring
        _ = W * Wrf - W * Wf - Wf * Wr + Wf * W := by
            rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
              ← mul_sum, ← mul_sum]
    rw [this]; ring
  have hdev : ∀ J ∈ Js, |W * f J - Wf| ≤ W := by
    intro J _
    have : W * f J - Wf = ∑ J' ∈ Js, w J' * (f J - f J') := by
      rw [hW, hWf, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun J' _ => by ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J' _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 J')]
    have h1 := hf J; have h2 := hf J'
    have : |f J - f J'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [hw0 J']
  have hnum : |W * Wrf - Wr * Wf| ≤ W * (ε * Wm) := by
    rw [hnum_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hWm, mul_sum, mul_sum]
    refine sum_le_sum fun J hJ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 J), abs_of_nonpos (by linarith [(hR J hJ).2.1])]
    have h1 := hdev J hJ
    have h2 := (hR J hJ).2.2.1
    have h3 : 0 ≤ 1 - r J := by linarith [(hR J hJ).2.1]
    calc w J * -(r J - 1) * |W * f J - Wf| ≤ w J * (1 - r J) * W := by
          rw [show w J * -(r J - 1) = w J * (1 - r J) by ring]
          exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (hw0 J) h3)
      _ ≤ w J * (ε * m J) * W := by
          apply mul_le_mul_of_nonneg_right _ hWpos.le
          exact mul_le_mul_of_nonneg_left h2 (hw0 J)
      _ = W * (ε * (w J * m J)) := by ring
  rw [hE, hE', hPi, div_sub_div _ _ hWrpos.ne' hWpos.ne', abs_div,
    abs_of_pos (mul_pos hWrpos hWpos), div_le_iff₀ (mul_pos hWrpos hWpos)]
  have hswap : |Wrf * W - Wr * Wf| = |W * Wrf - Wr * Wf| := by rw [mul_comm Wrf W]
  rw [hswap]
  calc |W * Wrf - Wr * Wf| ≤ W * (ε * Wm) := hnum
    _ ≤ 2 * ε * (Wm / W) * (Wr * W) := by
        rw [show 2 * ε * (Wm / W) * (Wr * W) = 2 * Wr * (ε * Wm) by field_simp]
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hε0 hWm0)
        linarith

/-- Helper: an absent site is never occupied. -/
theorem hcOcc_of_notMem (b : V → ℝ) {T : Finset V} {z : V} (hz : z ∉ T) : hcOcc G b T z = 0 := by
  unfold hcOcc hcE
  rw [sum_eq_zero fun J hJ => ?_, zero_div]
  have : z ∉ J := fun h => hz ((mem_indepSets.mp hJ).1 h)
  simp [occ, this]

/-- Helper: `∑_{z ∈ C} P(σ_z = 1) ≤ |T|`. -/
theorem sum_hcOcc_le_card {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V) :
    ∑ z ∈ C, hcOcc G b T z ≤ T.card := by
  rw [sum_hcOcc_eq, div_le_iff₀ (Zw_pos (G := G) hb T), Zw, mul_sum]
  refine sum_le_sum fun J hJ => ?_
  have hJT : J ⊆ T := (mem_indepSets.mp hJ).1
  have : ((J ∩ C).card : ℝ) ≤ T.card := by
    exact_mod_cast card_le_card (inter_subset_left.trans hJT)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right this (prod_nonneg fun v _ => hb v)

/-- Helper: second-order Bernoulli upper bound `(1-ε)^m ≤ 1 - mε + m²ε²` for `0 ≤ ε ≤ 1`. -/
theorem one_sub_pow_le_quad {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∀ m : ℕ, (1 - ε) ^ m ≤ 1 - m * ε + (m : ℝ) ^ 2 * ε ^ 2
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_pow_le_quad hε0 hε1 m
    have h1 : 0 ≤ 1 - ε := by linarith
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_right ih h1
    push_cast
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith [mul_nonneg (mul_nonneg hm hm) (pow_nonneg hε0 3), sq_nonneg ε]

/-- Helper: the algebraic identity behind DISCOUNT1. -/
theorem disc1_alg_id (W Wr Wf Wrf Wfm Wm ε : ℝ) (hW : W ≠ 0) (hWr : Wr ≠ 0) :
    (Wrf / Wr - Wf / W + ε * (Wfm / W - Wf / W * (Wm / W))) * (W * W * Wr) =
      W * ((W * Wrf - Wr * Wf) + ε * (W * Wfm - Wf * Wm)) -
        ε * (W * Wfm - Wf * Wm) * (W - Wr) := by
  field_simp
  ring

/-- **DISCOUNT1** (first order). Discounting the activities on `C` by `1 - ε` changes the
expectation of a `[0,1]`-valued `f` by `-ε ∑_{z ∈ C} Cov(f, σ_z)` up to
`4 |T| (∑_{z ∈ C} P(σ_z = 1)) ε²`.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is
`-∑_z p_z^v U_v(z)`" (discrete form: one step of the `(1-ε)` discount); `G1-clocks.md` §6 item 5. -/
theorem hcE_disc_expansion {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T C : Finset V) (f : Finset V → ℝ)
    (hf : ∀ J, 0 ≤ f J ∧ f J ≤ 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hεn : 2 * (T.card : ℝ) * ε ≤ 1) :
    |hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z)| ≤
      4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc G b T z) * ε ^ 2 := by
  set Js := indepSets G T with hJs
  set w : Finset V → ℝ := fun J => ∏ v ∈ J, b v with hw
  set r : Finset V → ℝ := fun J => (1 - ε) ^ (J ∩ C).card with hr
  set m : Finset V → ℝ := fun J => ((J ∩ C).card : ℝ) with hmdef
  set t : ℝ := (T.card : ℝ) with ht
  have hw0 : ∀ J, 0 ≤ w J := fun J => prod_nonneg fun v _ => hb v
  have hR := fun J (hJ : J ∈ Js) => disc_factor_bounds (C := C) hJ hε0 hεn
  have hm0 : ∀ J, 0 ≤ m J := fun J => Nat.cast_nonneg _
  -- second-order bound on `ρ = r - 1 + εm`
  have hρ : ∀ J ∈ Js, 0 ≤ r J - 1 + ε * m J ∧ r J - 1 + ε * m J ≤ ε ^ 2 * (t * m J) := by
    intro J hJ
    have h3 := (hR J hJ).2.2.1
    have h4 := (hR J hJ).2.2.2
    refine ⟨by simp only [hr, hmdef]; linarith, ?_⟩
    by_cases hm : (J ∩ C).card = 0
    · simp [hr, hmdef, hm]
    · have hT1 : (1 : ℝ) ≤ t := by
        have : (1 : ℝ) ≤ (J ∩ C).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
        linarith
      have hε1 : ε ≤ 1 := by nlinarith
      have hq := one_sub_pow_le_quad hε0 hε1 (J ∩ C).card
      simp only [hr, hmdef]
      have : ((J ∩ C).card : ℝ) ^ 2 * ε ^ 2 ≤ ε ^ 2 * (t * (J ∩ C).card) := by
        have := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (J ∩ C).card)
        nlinarith [sq_nonneg ε]
      linarith
  set W := ∑ J ∈ Js, w J with hW
  have hWpos : 0 < W := Zw_pos (G := G) hb T
  set Wr := ∑ J ∈ Js, w J * r J with hWr
  set Wf := ∑ J ∈ Js, w J * f J with hWf
  set Wrf := ∑ J ∈ Js, w J * r J * f J with hWrf
  set Wm := ∑ J ∈ Js, w J * m J with hWm
  set Wfm := ∑ J ∈ Js, w J * f J * m J with hWfm
  have hE : hcE G b T f = Wf / W := rfl
  have hE' : hcE G (disc b C ε) T f = Wrf / Wr := by
    unfold hcE Zw
    simp only [prod_disc]
    rfl
  have hPi : ∑ z ∈ C, hcOcc G b T z = Wm / W := sum_hcOcc_eq b T C
  have hCov : ∑ z ∈ C, hcCov G b T f (occ z) = Wfm / W - (Wf / W) * (Wm / W) := by
    unfold hcCov
    rw [sum_sub_distrib, ← mul_sum]
    congr 1
    · unfold hcE
      rw [← sum_div, sum_comm]
      congr 1
      refine sum_congr rfl fun J _ => ?_
      rw [← mul_sum, ← mul_sum, sum_occ_eq_card]
      simp only [hw, hmdef]
      ring
    · rw [← hPi]; rfl
  have hWm0 : 0 ≤ Wm := sum_nonneg fun J _ => mul_nonneg (hw0 J) (hm0 J)
  have hWmT : Wm ≤ t * W := by
    rw [hWm, hW, mul_sum]
    exact sum_le_sum fun J hJ => by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hR J hJ).2.2.2 (hw0 J)
  have hWr_lb : W - ε * Wm ≤ Wr := by
    rw [hW, hWm, hWr, mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun J hJ => by nlinarith [(hR J hJ).2.2.1, hw0 J]
  have hWr_ub : Wr ≤ W := by
    rw [hW, hWr]
    exact sum_le_sum fun J hJ => by nlinarith [(hR J hJ).2.1, hw0 J]
  have hWr2 : W / 2 ≤ Wr := by nlinarith
  have hWrpos : 0 < Wr := by linarith
  have hdev : ∀ J ∈ Js, |W * f J - Wf| ≤ W := by
    intro J _
    have : W * f J - Wf = ∑ J' ∈ Js, w J' * (f J - f J') := by
      rw [hW, hWf, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun J' _ => by ring
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun J' _ => ?_)
    rw [abs_mul, abs_of_nonneg (hw0 J')]
    have h1 := hf J; have h2 := hf J'
    have : |f J - f J'| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [hw0 J']
  -- N₂ = Σ w ρ (W f - Wf) and N₁ = Σ w m (W f - Wf)
  set N1 := W * Wfm - Wf * Wm with hN1
  set N2 := (W * Wrf - Wr * Wf) + ε * N1 with hN2
  have hN2_eq : N2 = ∑ J ∈ Js, w J * (r J - 1 + ε * m J) * (W * f J - Wf) := by
    have e1 : ∑ J ∈ Js, w J * (r J - 1 + ε * m J) * (W * f J - Wf) =
        W * Wrf - Wf * Wr - W * Wf + Wf * W + (ε * W) * Wfm - (ε * Wf) * Wm := by
      calc ∑ J ∈ Js, w J * (r J - 1 + ε * m J) * (W * f J - Wf)
          = ∑ J ∈ Js, (W * (w J * r J * f J) - Wf * (w J * r J) - W * (w J * f J) +
              Wf * w J + (ε * W) * (w J * f J * m J) - (ε * Wf) * (w J * m J)) :=
            sum_congr rfl fun J _ => by ring
        _ = W * Wrf - Wf * Wr - W * Wf + Wf * W + (ε * W) * Wfm - (ε * Wf) * Wm := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
            rfl
    rw [e1, hN2, hN1]
    ring
  have hN1_eq : N1 = ∑ J ∈ Js, w J * m J * (W * f J - Wf) := by
    rw [hN1, show ∑ J ∈ Js, w J * m J * (W * f J - Wf) =
        ∑ J ∈ Js, (W * (w J * f J * m J) - Wf * (w J * m J)) from
      sum_congr rfl fun J _ => by ring, sum_sub_distrib, ← mul_sum, ← mul_sum]
  have hN2b : |N2| ≤ W * (ε ^ 2 * (t * Wm)) := by
    rw [hN2_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hWm, mul_sum, mul_sum, mul_sum]
    refine sum_le_sum fun J hJ => ?_
    have hρJ := hρ J hJ
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 J), abs_of_nonneg hρJ.1]
    calc w J * (r J - 1 + ε * m J) * |W * f J - Wf|
        ≤ w J * (ε ^ 2 * (t * m J)) * W := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hρJ.2 (hw0 J)) (hdev J hJ)
            (abs_nonneg _)
          exact mul_nonneg (hw0 J) (mul_nonneg (sq_nonneg ε)
            (mul_nonneg (Nat.cast_nonneg _) (hm0 J)))
      _ = W * (ε ^ 2 * (t * (w J * m J))) := by ring
  have hN1b : |N1| ≤ W * Wm := by
    rw [hN1_eq]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hWm, mul_sum]
    refine sum_le_sum fun J hJ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (hw0 J), abs_of_nonneg (hm0 J)]
    calc w J * m J * |W * f J - Wf| ≤ w J * m J * W :=
          mul_le_mul_of_nonneg_left (hdev J hJ) (mul_nonneg (hw0 J) (hm0 J))
      _ = W * (w J * m J) := by ring
  -- the identity `X · W² · Wr = W · N₂ − ε N₁ (W − Wr)`
  set X := hcE G (disc b C ε) T f - hcE G b T f + ε * ∑ z ∈ C, hcCov G b T f (occ z) with hX
  have hXid : X * (W * W * Wr) = W * N2 - ε * N1 * (W - Wr) := by
    rw [hX, hE', hE, hCov]
    exact disc1_alg_id W Wr Wf Wrf Wfm Wm ε hWpos.ne' hWrpos.ne'
  have hden : 0 < W * W * Wr := by positivity
  have hbound : |X| * (W * W * Wr) ≤ W * (ε ^ 2 * (t * Wm)) * W + ε * (W * Wm) * (ε * Wm) := by
    rw [← abs_of_pos hden, ← abs_mul, hXid]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hWpos.le, abs_of_nonneg hε0,
      abs_of_nonneg (by linarith : 0 ≤ W - Wr)]
    have h1 : |N2| * W ≤ W * (ε ^ 2 * (t * Wm)) * W :=
      mul_le_mul_of_nonneg_right hN2b hWpos.le
    have h2 : ε * |N1| * (W - Wr) ≤ ε * (W * Wm) * (ε * Wm) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hN1b hε0) (by linarith) (by linarith)
        (by positivity)
    linarith
  rw [hPi]
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have hk : 0 ≤ t * Wm * ε ^ 2 * W :=
    mul_nonneg (mul_nonneg (mul_nonneg ht0 hWm0) (sq_nonneg ε)) hWpos.le
  have hk2 : 0 ≤ ε ^ 2 * Wm * W := mul_nonneg (mul_nonneg (sq_nonneg ε) hWm0) hWpos.le
  have hgoal : |X| ≤ 4 * t * (Wm / W) * ε ^ 2 := by
    rw [← mul_le_mul_iff_of_pos_right hden]
    refine hbound.trans ?_
    have e : 4 * t * (Wm / W) * ε ^ 2 * (W * W * Wr) =
        4 * t * Wm * ε ^ 2 * W * Wr * (W / W) := by ring
    rw [e, div_self hWpos.ne', mul_one]
    calc W * (ε ^ 2 * (t * Wm)) * W + ε * (W * Wm) * (ε * Wm)
        = ε ^ 2 * Wm * W * (t * W + Wm) := by ring
      _ ≤ ε ^ 2 * Wm * W * (t * W + t * W) :=
          mul_le_mul_of_nonneg_left (by linarith) hk2
      _ = 2 * (t * Wm * ε ^ 2 * W) * W := by ring
      _ ≤ 2 * (t * Wm * ε ^ 2 * W) * (2 * Wr) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 4 * t * Wm * ε ^ 2 * W * Wr := by ring
  exact hgoal

end CritFPTAS.SCClock
