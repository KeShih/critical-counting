import CritFPTAS.InterMarks
import CritFPTAS.InterPot

/-!
# `few_changes`, part 1: positions along `P` and the excursion kernel

For a vertex-simple path `P` (the first path of `intersection.md` §4):

* positions `pos P v = P.idxOf v`, `P`-edges `PE P a b`, endpoints `IsEnd P` and internal vertices
  `IsInt P` of `P`, and the elementary facts relating them (`PE_iff`, `PE_end_unique`, …);
* the excursion weights `Gs t a b c e`: nonbacktracking walks `a = z₀, b = z₁, …, z_t = c,
  z_{t+1} = e` using no edge of `P` and no endpoint of `P` among `z₁, …, z_t`, of weight `d^{-t}`;
  they are invariant under reversal (`Gs_rev`), and the total "exit weight" from a dart (recording
  `2/d` at an internal vertex, `1` at an endpoint) is at most one (`F_le_one`);
* the excursion functional `Hn` (the potential of the walk during an excursion, with arrival
  values `φ` and endpoint value `c`) and its bound by the `Gs`-sums (`Hn_le`);
* ports `portN v w = (pos v, rank of w among the external neighbours of v)` and the kernels
  `Rk` (excursion from a departure port to an arrival port, with the recording factor `2/d`) and
  `Ek` (excursion ending at an endpoint) on `Fin m × Fin (d - 1)`: `Rk` is symmetric
  (`Rk_symm`) and `Σ_x Rk y x + Ek y ≤ 1` (`Rk_row`).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.FewCh

open CritFPTAS.Intersection CritFPTAS.IntersectionBound Finset

section PathFacts

variable {V : Type*} [Fintype V] [DecidableEq V] (P : List V)

/-- `ab` is an edge of `P`. -/
def PE (a b : V) : Prop := s(a, b) ∈ edgesL P

instance (a b : V) : Decidable (PE P a b) := inferInstanceAs (Decidable (s(a, b) ∈ edgesL P))

/-- Position along `P`. -/
def pos (v : V) : ℕ := P.idxOf v

/-- Endpoints of `P`. -/
def IsEnd (v : V) : Prop := v ∈ P ∧ (pos P v = 0 ∨ pos P v + 1 = P.length)

/-- Internal vertices of `P`. -/
def IsInt (v : V) : Prop := v ∈ P ∧ 0 < pos P v ∧ pos P v + 1 < P.length

instance (v : V) : Decidable (IsEnd P v) := by unfold IsEnd; infer_instance
instance (v : V) : Decidable (IsInt P v) := by unfold IsInt; infer_instance

variable {P}

theorem PE_comm {a b : V} : PE P a b ↔ PE P b a := by
  unfold PE; rw [Sym2.eq_swap]

theorem pos_lt {v : V} (h : v ∈ P) : pos P v < P.length := List.idxOf_lt_length_of_mem h

theorem getElem_pos {v : V} (h : v ∈ P) : P[pos P v]'(pos_lt h) = v := List.getElem_idxOf _

theorem pos_getElem (hP : P.Nodup) (j : ℕ) (hj : j < P.length) : pos P P[j] = j :=
  hP.idxOf_getElem j hj

theorem pos_inj {a b : V} (ha : a ∈ P) (hb : b ∈ P) (h : pos P a = pos P b) : a = b := by
  rw [← getElem_pos ha, ← getElem_pos hb]; simp only [h]

theorem PE_iff (hP : P.Nodup) {a b : V} :
    PE P a b ↔ a ∈ P ∧ b ∈ P ∧ (pos P a + 1 = pos P b ∨ pos P b + 1 = pos P a) := by
  constructor
  · intro h
    have hm := mem_of_mem_edgesL h
    refine ⟨hm.1, hm.2, ?_⟩
    unfold PE edgesL at h
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.1 h
    simp only [List.length_zipWith, List.length_tail] at hj
    simp only [List.getElem_zipWith, List.getElem_tail] at hje
    rcases Sym2.eq_iff.1 hje with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [← h1, ← h2, pos_getElem hP, pos_getElem hP]
    · right; rw [← h1, ← h2, pos_getElem hP, pos_getElem hP]
  · rintro ⟨ha, hb, h | h⟩
    · have := getElem_mem_edgesL P (pos P a) (by have := pos_lt hb; omega)
      unfold PE
      rwa [getElem_pos ha, show P[pos P a + 1]'(by have := pos_lt hb; omega) = b by
        simp only [h]; exact getElem_pos hb] at this
    · have := getElem_mem_edgesL P (pos P b) (by have := pos_lt ha; omega)
      unfold PE
      rw [Sym2.eq_swap]
      rwa [getElem_pos hb, show P[pos P b + 1]'(by have := pos_lt ha; omega) = a by
        simp only [h]; exact getElem_pos ha] at this

theorem PE_mem {a b : V} (h : PE P a b) : a ∈ P ∧ b ∈ P := mem_of_mem_edgesL h

theorem PE_ne (hP : P.Nodup) {a b : V} (h : PE P a b) : a ≠ b := by
  rintro rfl
  have := ((PE_iff hP).1 h).2.2
  omega

theorem isInt_iff {v : V} : IsInt P v ↔ v ∈ P ∧ ¬ IsEnd P v := by
  unfold IsInt IsEnd
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun ⟨_, h⟩ => by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · by_contra h; exact h2 ⟨h1, Or.inl (by omega)⟩
    · have := pos_lt h1
      by_contra h; exact h2 ⟨h1, Or.inr (by omega)⟩

theorem not_isEnd_of_isInt {v : V} (h : IsInt P v) : ¬ IsEnd P v := (isInt_iff.1 h).2

/-- At an endpoint the two `P`-edges coincide. -/
theorem PE_end_unique (hP : P.Nodup) {u v w : V} (hv : IsEnd P v) (h1 : PE P u v)
    (h2 : PE P v w) : u = w := by
  obtain ⟨hu, -, h1⟩ := (PE_iff hP).1 h1
  obtain ⟨-, hw, h2⟩ := (PE_iff hP).1 h2
  have hlu := pos_lt hu
  have hlw := pos_lt hw
  apply pos_inj hu hw
  rcases hv.2 with h | h <;> omega

/-- The two `P`-neighbours of an internal vertex are on opposite sides. -/
theorem PE_int_other (hP : P.Nodup) {u v w : V} (h1 : PE P u v) (h2 : PE P v w) (hw : w ≠ u) :
    (pos P u < pos P v ↔ pos P v < pos P w) ∧
      (pos P u < pos P v → pos P w = pos P v + 1) ∧
      (pos P v < pos P u → pos P w + 1 = pos P v) := by
  obtain ⟨hu, -, h1⟩ := (PE_iff hP).1 h1
  obtain ⟨-, hw', h2⟩ := (PE_iff hP).1 h2
  have hne : pos P w ≠ pos P u := fun h => hw (pos_inj hw' hu h)
  omega

end PathFacts

section Excursion

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (P : List V) (d : ℕ)

/-- A non-`P` edge of `G`. -/
def OkE (a b : V) : Prop := G.Adj a b ∧ ¬ PE P a b

instance (a b : V) : Decidable (OkE G P a b) := by unfold OkE; infer_instance

variable {G P} in
theorem OkE_comm {a b : V} : OkE G P a b ↔ OkE G P b a := by
  unfold OkE; rw [PE_comm, G.adj_comm]

/-- Excursion weights: `Gs t a b c e` is `d^{-t}` times the number of nonbacktracking walks
`a = z₀, b = z₁, …, z_t = c, z_{t+1} = e` using no edge of `P`, none of `z₁, …, z_t` an endpoint of
`P`. -/
noncomputable def Gs : ℕ → V → V → V → V → ℝ
  | 0, a, b, c, e => if a = c ∧ b = e ∧ OkE G P a b then 1 else 0
  | t + 1, a, b, c, e =>
      if OkE G P a b ∧ ¬ IsEnd P b then ∑ w, if w ≠ a then (d : ℝ)⁻¹ * Gs t b w c e else 0
      else 0

theorem Gs_nonneg : ∀ t a b c e, 0 ≤ Gs G P d t a b c e
  | 0, a, b, c, e => by unfold Gs; split_ifs <;> norm_num
  | t + 1, a, b, c, e => by
    unfold Gs
    split_ifs
    · exact sum_nonneg fun w _ => by
        split_ifs
        · exact mul_nonneg (by positivity) (Gs_nonneg t _ _ _ _)
        · exact le_rfl
    · exact le_rfl

theorem Gs_zero_left {t : ℕ} {a b c e : V} (h : ¬ OkE G P a b) : Gs G P d t a b c e = 0 := by
  cases t <;> simp [Gs, h]

theorem Gs_zero_right {c e : V} (h : ¬ OkE G P c e) : ∀ t a b, Gs G P d t a b c e = 0
  | 0, a, b => by
    unfold Gs
    rw [if_neg]
    rintro ⟨rfl, rfl, h'⟩; exact h h'
  | t + 1, a, b => by
    unfold Gs
    split_ifs
    · exact sum_eq_zero fun w _ => by rw [Gs_zero_right h t]; simp
    · rfl

theorem ite_mul_sum_aux {ι : Type*} [Fintype ι] {p : Prop} [Decidable p] (x : ℝ) (f : ι → ℝ) :
    (if p then x * ∑ i, f i else 0) = ∑ i, if p then x * f i else 0 := by
  split_ifs <;> simp [mul_sum]

/-- Recursion of the excursion weights at the far end. -/
theorem Gs_succ_back : ∀ (t : ℕ) (a b c e : V), Gs G P d (t + 1) a b c e =
    if OkE G P c e ∧ ¬ IsEnd P c then ∑ z, if z ≠ e then (d : ℝ)⁻¹ * Gs G P d t a b z c else 0
    else 0
  | 0, a, b, c, e => by
    simp only [Gs]
    rw [Fintype.sum_eq_single e (fun w hw => by simp [hw]),
      Fintype.sum_eq_single a (fun z hz => by simp [Ne.symm hz])]
    by_cases hbc : b = c
    · subst hbc
      by_cases hae : a = e
      · subst hae; simp
      · by_cases hab : OkE G P a b <;> by_cases hb : IsEnd P b <;>
          by_cases hbe : OkE G P b e <;> simp [hab, hb, hbe, hae, Ne.symm hae]
    · simp [hbc]
  | t + 1, a, b, c, e => by
    rw [Gs]
    have ih : ∀ w, Gs G P d (t + 1) b w c e = if OkE G P c e ∧ ¬ IsEnd P c then
        ∑ z, if z ≠ e then (d : ℝ)⁻¹ * Gs G P d t b w z c else 0 else 0 :=
      fun w => Gs_succ_back t b w c e
    simp_rw [ih]
    have hz : ∀ z, Gs G P d (t + 1) a b z c = if OkE G P a b ∧ ¬ IsEnd P b then
        ∑ w, if w ≠ a then (d : ℝ)⁻¹ * Gs G P d t b w z c else 0 else 0 := fun z => rfl
    simp_rw [hz]
    by_cases hce : OkE G P c e ∧ ¬ IsEnd P c
    · rw [if_pos hce]
      by_cases hab : OkE G P a b ∧ ¬ IsEnd P b
      · rw [if_pos hab]
        simp only [if_pos hab]
        have e1 : ∀ w, (if w ≠ a then (d : ℝ)⁻¹ * (if OkE G P c e ∧ ¬ IsEnd P c then
            ∑ z, (if z ≠ e then (d : ℝ)⁻¹ * Gs G P d t b w z c else 0) else 0) else 0) =
            ∑ z, (if w ≠ a ∧ z ≠ e then (d : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Gs G P d t b w z c) else 0) := by
          intro w
          rw [if_pos hce]
          by_cases hw : w ≠ a
          · rw [if_pos hw, mul_sum]
            exact sum_congr rfl fun z _ => by by_cases hz : z ≠ e <;> simp [hw, hz]
          · simp [hw]
        have e2 : ∀ z, (if z ≠ e then (d : ℝ)⁻¹ * ∑ w, (if w ≠ a then
            (d : ℝ)⁻¹ * Gs G P d t b w z c else 0) else 0) =
            ∑ w, (if w ≠ a ∧ z ≠ e then (d : ℝ)⁻¹ * ((d : ℝ)⁻¹ * Gs G P d t b w z c) else 0) := by
          intro z
          by_cases hz : z ≠ e
          · rw [if_pos hz, mul_sum]
            refine sum_congr rfl fun w _ => ?_
            by_cases hw : w ≠ a <;> simp [hw, hz]
          · simp [hz]
        simp_rw [e1, e2]
        exact sum_comm
      · rw [if_neg hab]
        simp only [if_neg hab, mul_zero, ite_self, sum_const_zero]
    · rw [if_neg hce]
      by_cases hab : OkE G P a b ∧ ¬ IsEnd P b
      · rw [if_pos hab]
        exact sum_eq_zero fun w _ => by simp [hce]
      · rw [if_neg hab]

/-- **Reversal**: the excursion weights are invariant under reversing the walk. -/
theorem Gs_rev : ∀ (t : ℕ) (a b c e : V), Gs G P d t a b c e = Gs G P d t e c b a
  | 0, a, b, c, e => by
    simp only [Gs]
    by_cases h : a = c ∧ b = e
    · obtain ⟨rfl, rfl⟩ := h
      simp [OkE_comm]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.2.1.symm, h'.1.symm⟩)]
  | t + 1, a, b, c, e => by
    conv_lhs => rw [Gs]
    conv_rhs => rw [Gs_succ_back]
    simp_rw [Gs_rev t b _ c e]
    by_cases h : OkE G P a b ∧ ¬ IsEnd P b
    · rw [if_pos h, if_pos ⟨OkE_comm.1 h.1, h.2⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨OkE_comm.1 h'.1, h'.2⟩)]

variable {G P} in
/-- Edges of `P` are edges of `G`. -/
theorem PE_adj (hP : IsSPath G P) {a b : V} (h : PE P a b) : G.Adj a b := by
  obtain ⟨ha, hb, hab⟩ := (PE_iff hP.2.1).1 h
  have hch := List.isChain_iff_getElem.1 hP.2.2
  rcases hab with h1 | h1
  · have := hch (pos P a) (by have := pos_lt hb; omega)
    have e : P[pos P a + 1]'(by have := pos_lt hb; omega) = b := by
      simp only [h1]; exact getElem_pos hb
    rwa [getElem_pos ha, e] at this
  · have := hch (pos P b) (by have := pos_lt ha; omega)
    have e : P[pos P b + 1]'(by have := pos_lt ha; omega) = a := by
      simp only [h1]; exact getElem_pos ha
    rw [getElem_pos hb, e] at this
    exact this.symm

variable {P} in
/-- The two `P`-neighbours of an internal vertex. -/
theorem int_nbrs (hP : P.Nodup) {v : V} (hv : IsInt P v) :
    PE P v (P[pos P v + 1]'(by have := hv.2.2; omega)) ∧
      PE P v (P[pos P v - 1]'(by have := hv.2.2; omega)) ∧
      P[pos P v + 1]'(by have := hv.2.2; omega) ≠ P[pos P v - 1]'(by have := hv.2.2; omega) := by
  obtain ⟨hm, h0, h1⟩ := hv
  refine ⟨(PE_iff hP).2 ⟨hm, List.getElem_mem _, Or.inl ?_⟩,
    (PE_iff hP).2 ⟨hm, List.getElem_mem _, Or.inr ?_⟩, ?_⟩
  · rw [pos_getElem hP]
  · rw [pos_getElem hP]; omega
  · intro h
    have := (List.Nodup.getElem_inj_iff hP).1 h
    omega

variable {G P} in
/-- At an internal vertex entered along a non-`P` edge from `a`, at most `d - 2` non-`P`
continuations other than `a`. -/
theorem card_ext_le (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {a v : V}
    (hv : IsInt P v) (ha : OkE G P a v) :
    (univ.filter (fun w => w ≠ a ∧ OkE G P v w)).card + 2 ≤ d := by
  obtain ⟨h1, h2, hne⟩ := int_nbrs hP.2.1 hv
  set S := univ.filter (fun w => w ≠ a ∧ OkE G P v w)
  set T : Finset V := {P[pos P v + 1]'(by have := hv.2.2; omega),
    P[pos P v - 1]'(by have := hv.2.2; omega)}
  have hT : T.card = 2 := card_pair hne
  have hnotA : ∀ x, PE P v x → x ≠ a := fun x hx hxa => by
    subst hxa; exact ha.2 (PE_comm.1 hx)
  have hsub : S ∪ T ⊆ nbr G a v := by
    intro w hw
    rw [mem_nbr]
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨-, hwa, hok⟩ := mem_filter.1 hw
      exact ⟨hok.1, hwa⟩
    · simp only [T, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨PE_adj hP h1, hnotA _ h1⟩
      · exact ⟨PE_adj hP h2, hnotA _ h2⟩
  have hdisj : Disjoint S T := by
    rw [disjoint_left]
    intro w hwS hwT
    obtain ⟨-, -, hok⟩ := mem_filter.1 hwS
    simp only [T, mem_insert, mem_singleton] at hwT
    rcases hwT with rfl | rfl
    · exact hok.2 h1
    · exact hok.2 h2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hT] at this
  exact this.trans (card_nbr_le hdeg ha.1)

/-- The external neighbours of `v` (non-`P` edges at `v`). -/
noncomputable def extN (v : V) : Finset V := univ.filter (fun w => OkE G P v w)

variable {G P} in
theorem card_extN_le (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {v : V}
    (hv : IsInt P v) : (extN G P v).card + 2 ≤ d + 1 := by
  obtain ⟨h1, h2, hne⟩ := int_nbrs hP.2.1 hv
  set T : Finset V := {P[pos P v + 1]'(by have := hv.2.2; omega),
    P[pos P v - 1]'(by have := hv.2.2; omega)}
  have hT : T.card = 2 := card_pair hne
  have hsub : extN G P v ∪ T ⊆ G.neighborFinset v := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases mem_union.1 hw with hw | hw
    · exact (mem_filter.1 hw).2.1
    · simp only [T, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact PE_adj hP h1
      · exact PE_adj hP h2
  have hdisj : Disjoint (extN G P v) T := by
    rw [disjoint_left]
    intro w hwS hwT
    have hok := (mem_filter.1 hwS).2
    simp only [T, mem_insert, mem_singleton] at hwT
    rcases hwT with rfl | rfl
    · exact hok.2 h1
    · exact hok.2 h2
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hT, SimpleGraph.card_neighborFinset_eq_degree] at this
  exact this.trans (hdeg v)

/-! ### Exit weights -/

/-- `Σ_{t < K} Σ_{c,e} Gs t a b c e · ω c e`: the total `ω`-weight collected at the darts reached by
the excursion walks from the dart `(a, b)`. -/
noncomputable def Fw (ω : V → V → ℝ) (K : ℕ) (a b : V) : ℝ :=
  ∑ t ∈ range K, ∑ c, ∑ e, Gs G P d t a b c e * ω c e

theorem Fw_nonneg {ω : V → V → ℝ} (hω : ∀ c e, 0 ≤ ω c e) (K : ℕ) (a b : V) :
    0 ≤ Fw G P d ω K a b :=
  sum_nonneg fun t _ => sum_nonneg fun c _ => sum_nonneg fun e _ =>
    mul_nonneg (Gs_nonneg G P d t a b c e) (hω c e)

theorem Fw_zero_left {ω : V → V → ℝ} {K : ℕ} {a b : V} (h : ¬ OkE G P a b) :
    Fw G P d ω K a b = 0 :=
  sum_eq_zero fun t _ => sum_eq_zero fun c _ => sum_eq_zero fun e _ => by
    rw [Gs_zero_left G P d h, zero_mul]

theorem sum4_comm {α β γ δ : Type*} [Fintype β] [Fintype γ] [Fintype δ] (s : Finset α)
    (f : α → β → γ → δ → ℝ) :
    ∑ a ∈ s, ∑ b, ∑ c, ∑ w, f a b c w = ∑ w, ∑ a ∈ s, ∑ b, ∑ c, f a b c w := by
  calc ∑ a ∈ s, ∑ b, ∑ c, ∑ w, f a b c w = ∑ a ∈ s, ∑ b, ∑ w, ∑ c, f a b c w :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a ∈ s, ∑ w, ∑ b, ∑ c, f a b c w := sum_congr rfl fun a _ => sum_comm
    _ = ∑ w, ∑ a ∈ s, ∑ b, ∑ c, f a b c w := sum_comm

/-- First-step recursion of the exit weights. -/
theorem Fw_succ (ω : V → V → ℝ) (K : ℕ) (a b : V) :
    Fw G P d ω (K + 1) a b = (if OkE G P a b then ω a b else 0) +
      (if OkE G P a b ∧ ¬ IsEnd P b then
        (d : ℝ)⁻¹ * ∑ w, (if w ≠ a then Fw G P d ω K b w else 0) else 0) := by
  unfold Fw
  rw [sum_range_succ', add_comm]
  congr 1
  · simp only [Gs]
    rw [Fintype.sum_eq_single a (fun c hc => sum_eq_zero fun e _ => by simp [Ne.symm hc]),
      Fintype.sum_eq_single b (fun e he => by simp [Ne.symm he])]
    by_cases h : OkE G P a b <;> simp [h]
  · by_cases h : OkE G P a b ∧ ¬ IsEnd P b
    · rw [if_pos h]
      have hpt : ∀ t c e, Gs G P d (t + 1) a b c e * ω c e =
          ∑ w, if w ≠ a then (d : ℝ)⁻¹ * (Gs G P d t b w c e * ω c e) else 0 := by
        intro t c e
        rw [Gs, if_pos h, sum_mul]
        refine sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
      simp_rw [hpt]
      rw [sum4_comm, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : w ≠ a
      · simp [hw, mul_sum]
      · simp [hw]
    · rw [if_neg h]
      refine sum_eq_zero fun t _ => sum_eq_zero fun c _ => sum_eq_zero fun e _ => ?_
      rw [Gs, if_neg h, zero_mul]

theorem Fw_mono {ω : V → V → ℝ} (hω : ∀ c e, 0 ≤ ω c e) {K K' : ℕ} (hK : K ≤ K') (a b : V) :
    Fw G P d ω K a b ≤ Fw G P d ω K' a b :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hK) fun t _ _ =>
    sum_nonneg fun c _ => sum_nonneg fun e _ => mul_nonneg (Gs_nonneg G P d t a b c e) (hω c e)

/-- The exit weight: `2/d` for recording at an internal vertex, `1` at an endpoint. -/
noncomputable def wtE (c e : V) : ℝ :=
  (if IsInt P e ∧ ¬ PE P c e then 2 / (d : ℝ) else 0) + (if IsEnd P e then 1 else 0)

theorem wtE_nonneg (c e : V) : 0 ≤ wtE P d c e := by
  unfold wtE; split_ifs <;> positivity

variable {G P} in
/-- **Substochasticity of the excursions**: the total exit weight from any dart is at most one. -/
theorem F_le_one (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    ∀ (K : ℕ) (a b : V), Fw G P d (wtE P d) K a b ≤ 1
  | 0, a, b => by simp [Fw]
  | K + 1, a, b => by
    rw [Fw_succ]
    by_cases hab : OkE G P a b
    · have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have hdpos : (0 : ℝ) < d := by linarith
      rw [if_pos hab]
      have hsum : ∑ w, (if w ≠ a then Fw G P d (wtE P d) K b w else 0) ≤
          ((univ.filter (fun w => w ≠ a ∧ OkE G P b w)).card : ℝ) := by
        rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
        refine sum_le_sum fun w _ => ?_
        by_cases hw : w ≠ a
        · rw [if_pos hw]
          by_cases hok : OkE G P b w
          · rw [if_pos ⟨hw, hok⟩, Nat.cast_one]
            exact F_le_one hd hP hdeg K b w
          · rw [if_neg (fun h => hok h.2), Fw_zero_left G P d hok]
        · rw [if_neg hw, if_neg (fun h => hw h.1)]
      have hs0 : 0 ≤ ∑ w, (if w ≠ a then Fw G P d (wtE P d) K b w else 0) :=
        sum_nonneg fun w _ => by
          split_ifs
          · exact Fw_nonneg G P d (wtE_nonneg P d) K b w
          · exact le_rfl
      by_cases hbE : IsEnd P b
      · have : wtE P d a b = 1 := by
          unfold wtE
          rw [if_neg (fun h => not_isEnd_of_isInt h.1 hbE), if_pos hbE]; ring
        rw [this, if_neg (fun h => h.2 hbE)]; norm_num
      · rw [if_pos ⟨hab, hbE⟩]
        by_cases hbI : IsInt P b
        · have hw : wtE P d a b = 2 / d := by
            unfold wtE; rw [if_pos ⟨hbI, hab.2⟩, if_neg hbE]; ring
          have hc := card_ext_le d hP hdeg hbI hab
          have hc' : ((univ.filter (fun w => w ≠ a ∧ OkE G P b w)).card : ℝ) ≤ d - 2 := by
            have : ((univ.filter (fun w => w ≠ a ∧ OkE G P b w)).card : ℝ) + 2 ≤ d := by
              exact_mod_cast hc
            linarith
          rw [hw]
          calc 2 / (d : ℝ) + (d : ℝ)⁻¹ * ∑ w, (if w ≠ a then Fw G P d (wtE P d) K b w else 0)
              ≤ 2 / d + (d : ℝ)⁻¹ * (d - 2) := by
                gcongr; exact hsum.trans hc'
            _ = 1 := by field_simp; ring
        · have hw : wtE P d a b = 0 := by
            unfold wtE; rw [if_neg (fun h => hbI h.1), if_neg hbE]; ring
          have hc : ((univ.filter (fun w => w ≠ a ∧ OkE G P b w)).card : ℝ) ≤ d := by
            have h1 : univ.filter (fun w => w ≠ a ∧ OkE G P b w) ⊆ nbr G a b := by
              intro w hw; rw [mem_nbr]; obtain ⟨-, h1, h2⟩ := mem_filter.1 hw; exact ⟨h2.1, h1⟩
            exact_mod_cast (card_le_card h1).trans (card_nbr_le hdeg hab.1)
          rw [hw, zero_add]
          calc (d : ℝ)⁻¹ * ∑ w, (if w ≠ a then Fw G P d (wtE P d) K b w else 0)
              ≤ (d : ℝ)⁻¹ * d := by gcongr; exact hsum.trans hc
            _ = 1 := by field_simp
    · rw [if_neg hab, if_neg (fun h => hab h.1)]; norm_num

/-! ### The excursion functional -/

/-- The potential during an excursion (`N` further steps allowed), at the dart `(a, b)`: recording
at an internal vertex entered along a non-`P` edge is worth `(2/d) φ a b` (the next step along `P`
is one of two), stepping onto an endpoint of `P` is worth `c`, and any other non-`P` step continues
the excursion. -/
noncomputable def Hn (φ : V → V → ℝ) (c : ℝ) : ℕ → V → V → ℝ
  | 0, a, b => if IsInt P b ∧ ¬ PE P a b then 2 / (d : ℝ) * φ a b else 0
  | N + 1, a, b => (if IsInt P b ∧ ¬ PE P a b then 2 / (d : ℝ) * φ a b else 0) +
      if IsEnd P b then 0 else
        (d : ℝ)⁻¹ * ∑ w ∈ (nbr G a b).filter (fun w => ¬ PE P b w),
          (if IsEnd P w then c else Hn φ c N b w)

/-- The weight collected by `Hn` at a dart. -/
noncomputable def ωH (φ : V → V → ℝ) (c : ℝ) (a e : V) : ℝ :=
  (if IsInt P e ∧ ¬ PE P a e then 2 / (d : ℝ) * φ a e else 0) + (if IsEnd P e then c else 0)

theorem ωH_nonneg {φ : V → V → ℝ} (hφ : ∀ a b, 0 ≤ φ a b) {c : ℝ} (hc : 0 ≤ c) (a e : V) :
    0 ≤ ωH P d φ c a e := by
  unfold ωH
  have := hφ a e
  split_ifs <;> positivity

theorem Hn_nonneg {φ : V → V → ℝ} (hφ : ∀ a b, 0 ≤ φ a b) {c : ℝ} (hc : 0 ≤ c) :
    ∀ N a b, 0 ≤ Hn G P d φ c N a b
  | 0, a, b => by unfold Hn; have := hφ a b; split_ifs <;> positivity
  | N + 1, a, b => by
    unfold Hn
    have h1 : 0 ≤ (if IsInt P b ∧ ¬ PE P a b then 2 / (d : ℝ) * φ a b else 0) := by
      have := hφ a b; split_ifs <;> positivity
    have h2 : 0 ≤ (if IsEnd P b then 0 else (d : ℝ)⁻¹ * ∑ w ∈ (nbr G a b).filter
        (fun w => ¬ PE P b w), (if IsEnd P w then c else Hn G P d φ c N b w)) := by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (by positivity) (sum_nonneg fun w _ => by
          split_ifs
          · exact hc
          · exact Hn_nonneg hφ hc N b w)
    linarith

/-- **The excursion functional is bounded by the excursion sums.** -/
theorem Hn_le {φ : V → V → ℝ} (hφ : ∀ a b, 0 ≤ φ a b) {c : ℝ} (hc : 0 ≤ c) :
    ∀ (N : ℕ) (a b : V), OkE G P a b → Hn G P d φ c N a b ≤ Fw G P d (ωH P d φ c) (N + 1) a b
  | 0, a, b, hab => by
    rw [Fw_succ, if_pos hab]
    have h1 : Fw G P d (ωH P d φ c) 0 = fun _ _ => 0 := by funext x y; simp [Fw]
    simp only [h1, ite_self, sum_const_zero, mul_zero, add_zero]
    unfold Hn ωH
    have : 0 ≤ (if IsEnd P b then c else 0) := by split_ifs <;> linarith
    linarith
  | N + 1, a, b, hab => by
    rw [Fw_succ, if_pos hab]
    unfold Hn
    have h1 : (if IsInt P b ∧ ¬ PE P a b then 2 / (d : ℝ) * φ a b else 0) ≤ ωH P d φ c a b := by
      unfold ωH
      have : 0 ≤ (if IsEnd P b then c else 0) := by split_ifs <;> linarith
      linarith
    refine add_le_add h1 ?_
    by_cases hbE : IsEnd P b
    · rw [if_pos hbE, if_neg (fun h => h.2 hbE)]
    · rw [if_neg hbE, if_pos ⟨hab, hbE⟩]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hnn : ∀ w, 0 ≤ (if w ≠ a then Fw G P d (ωH P d φ c) (N + 1) b w else 0) := fun w => by
        split_ifs
        · exact Fw_nonneg G P d (ωH_nonneg P d hφ hc) _ b w
        · exact le_rfl
      calc ∑ w ∈ (nbr G a b).filter (fun w => ¬ PE P b w),
            (if IsEnd P w then c else Hn G P d φ c N b w)
          ≤ ∑ w ∈ (nbr G a b).filter (fun w => ¬ PE P b w),
            (if w ≠ a then Fw G P d (ωH P d φ c) (N + 1) b w else 0) := by
            refine sum_le_sum fun w hw => ?_
            obtain ⟨hwn, hwP⟩ := mem_filter.1 hw
            obtain ⟨hadj, hwa⟩ := mem_nbr.1 hwn
            have hok : OkE G P b w := ⟨hadj, hwP⟩
            rw [if_pos hwa]
            by_cases hwE : IsEnd P w
            · rw [if_pos hwE, Fw_succ, if_pos hok]
              have hω : c ≤ ωH P d φ c b w := by
                unfold ωH; rw [if_pos hwE]
                have : 0 ≤ (if IsInt P w ∧ ¬ PE P b w then 2 / (d : ℝ) * φ b w else 0) := by
                  have := hφ b w; split_ifs <;> positivity
                linarith
              have h2 : 0 ≤ (if OkE G P b w ∧ ¬ IsEnd P w then (d : ℝ)⁻¹ * ∑ z,
                  (if z ≠ b then Fw G P d (ωH P d φ c) N w z else 0) else 0) := by
                split_ifs
                · exact mul_nonneg (by positivity) (sum_nonneg fun z _ => by
                    split_ifs
                    · exact Fw_nonneg G P d (ωH_nonneg P d hφ hc) _ w z
                    · exact le_rfl)
                · exact le_rfl
              linarith
            · rw [if_neg hwE]
              exact Hn_le hφ hc N b w hok
        _ ≤ ∑ w, (if w ≠ a then Fw G P d (ωH P d φ c) (N + 1) b w else 0) :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hnn w

/-! ### Ports and the kernels `Rk`, `Ek` -/

/-- Rank of `w` among the external neighbours of `v` (in a fixed enumeration of `V`). -/
noncomputable def extIdx (v w : V) : ℕ :=
  ((extN G P v).filter (fun u => Fintype.equivFin V u < Fintype.equivFin V w)).card

/-- The port of the based dart `(v, w)` (at `v`, external neighbour `w`), as a pair of naturals. -/
noncomputable def portN (v w : V) : ℕ × ℕ := (pos P v, extIdx G P v w)

/-- Valid based darts: `v` internal, `vw` a non-`P` edge. -/
def ValidD (v w : V) : Prop := IsInt P v ∧ OkE G P v w

instance (v w : V) : Decidable (ValidD G P v w) := by unfold ValidD; infer_instance

theorem extIdx_lt {v w : V} (hw : w ∈ extN G P v) : extIdx G P v w < (extN G P v).card := by
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h => ?_⟩
  have := h hw
  simp at this

theorem extIdx_inj {v w w' : V} (hw : w ∈ extN G P v) (hw' : w' ∈ extN G P v)
    (h : extIdx G P v w = extIdx G P v w') : w = w' := by
  set e := Fintype.equivFin V
  have key : ∀ x y, x ∈ extN G P v → y ∈ extN G P v → e x < e y →
      extIdx G P v x < extIdx G P v y := by
    intro x y hx hy hxy
    apply card_lt_card
    refine ⟨fun u hu => ?_, fun hsub => ?_⟩
    · obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
      exact mem_filter.2 ⟨hu1, hu2.trans hxy⟩
    · have := hsub (mem_filter.2 ⟨hx, hxy⟩)
      simp at this
  rcases lt_trichotomy (e w) (e w') with h1 | h1 | h1
  · have := key _ _ hw hw' h1; omega
  · exact e.injective h1
  · have := key _ _ hw' hw h1; omega

variable {G P} in
theorem portN_inj (hP : P.Nodup) {v w v' w' : V} (h1 : ValidD G P v w) (h2 : ValidD G P v' w')
    (h : portN G P v w = portN G P v' w') : v = v' ∧ w = w' := by
  simp only [portN, Prod.mk.injEq] at h
  have hv : v = v' := pos_inj h1.1.1 h2.1.1 h.1
  subst hv
  exact ⟨rfl, extIdx_inj G P (mem_filter.2 ⟨mem_univ _, h1.2⟩) (mem_filter.2 ⟨mem_univ _, h2.2⟩)
    h.2⟩

variable {G P} in
theorem portN_lt (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {v w : V}
    (h : ValidD G P v w) : (portN G P v w).1 < P.length ∧ (portN G P v w).2 < d - 1 := by
  refine ⟨pos_lt h.1.1, ?_⟩
  have h1 := extIdx_lt G P (mem_filter.2 ⟨mem_univ _, h.2⟩)
  have h2 := card_extN_le d hP hdeg h.1
  simp only [portN]
  omega

/-- A port as a pair of naturals. -/
def toN {m q : ℕ} (y : Fin m × Fin q) : ℕ × ℕ := ((y.1 : ℕ), (y.2 : ℕ))

theorem toN_inj {m q : ℕ} : Function.Injective (toN (m := m) (q := q)) := by
  intro y y' h
  simp only [toN, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

variable {G P} in
theorem exists_port (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) {v w : V}
    (h : ValidD G P v w) : ∃ y : Fin P.length × Fin (d - 1), toN y = portN G P v w := by
  obtain ⟨h1, h2⟩ := portN_lt d hP hdeg h
  exact ⟨(⟨_, h1⟩, ⟨_, h2⟩), rfl⟩

/-- `Σ_x [toN x = p] g x ≤ g` at the unique such port. -/
theorem sum_toN_le {m q : ℕ} (g : Fin m × Fin q → ℝ) (p : ℕ × ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ x, toN x = p → g x ≤ B) : (∑ x, if toN x = p then g x else 0) ≤ B := by
  by_cases hx : ∃ x : Fin m × Fin q, toN x = p
  · obtain ⟨x₀, hx₀⟩ := hx
    rw [Fintype.sum_eq_single x₀ (fun x hx => by
      rw [if_neg]; intro h; exact hx (toN_inj (h.trans hx₀.symm)))]
    rw [if_pos hx₀]; exact hg x₀ hx₀
  · push Not at hx
    rw [sum_eq_zero fun x _ => if_neg (hx x)]; exact hB

theorem sum_toN_eq {m q : ℕ} (g : Fin m × Fin q → ℝ) (y : Fin m × Fin q) :
    (∑ x, if toN x = toN y then g x else 0) = g y := by
  rw [Fintype.sum_eq_single y (fun x hx => by rw [if_neg]; intro h; exact hx (toN_inj h))]
  simp

/-- Excursion sums over `t < K`. -/
noncomputable def Gsum (K : ℕ) (a b c e : V) : ℝ := ∑ t ∈ range K, Gs G P d t a b c e

/-- Excursion kernel between based darts: departure along `(v, w)`, arrival along `(w', v')`. -/
noncomputable def Rd (K : ℕ) (v w v' w' : V) : ℝ := 2 / (d : ℝ) * Gsum G P d K v w w' v'

/-- Excursions from the dart `(v, w)` ending at an endpoint of `P`. -/
noncomputable def Ed (K : ℕ) (v w : V) : ℝ :=
  ∑ c, ∑ e, if IsEnd P e then Gsum G P d K v w c e else 0

theorem Gsum_nonneg (K : ℕ) (a b c e : V) : 0 ≤ Gsum G P d K a b c e :=
  sum_nonneg fun t _ => Gs_nonneg G P d t a b c e

theorem Rd_nonneg (K : ℕ) (v w v' w' : V) : 0 ≤ Rd G P d K v w v' w' :=
  mul_nonneg (by positivity) (Gsum_nonneg G P d K _ _ _ _)

theorem Ed_nonneg (K : ℕ) (v w : V) : 0 ≤ Ed G P d K v w :=
  sum_nonneg fun c _ => sum_nonneg fun e _ => by
    split_ifs
    · exact Gsum_nonneg G P d K _ _ _ _
    · exact le_rfl

theorem Rd_symm (K : ℕ) (v w v' w' : V) : Rd G P d K v w v' w' = Rd G P d K v' w' v w := by
  unfold Rd Gsum
  congr 1
  exact sum_congr rfl fun t _ => Gs_rev G P d t v w w' v'

theorem Fw_eq_Gsum (ω : V → V → ℝ) (K : ℕ) (a b : V) :
    Fw G P d ω K a b = ∑ c, ∑ e, Gsum G P d K a b c e * ω c e := by
  unfold Fw Gsum
  simp_rw [sum_mul]
  calc ∑ t ∈ range K, ∑ c, ∑ e, Gs G P d t a b c e * ω c e
      = ∑ c, ∑ t ∈ range K, ∑ e, Gs G P d t a b c e * ω c e := sum_comm
    _ = ∑ c, ∑ e, ∑ t ∈ range K, Gs G P d t a b c e * ω c e :=
        sum_congr rfl fun c _ => sum_comm

variable {m q : ℕ}

/-- The excursion kernel on ports (recording factor `2/d` included). -/
noncomputable def Rk (K : ℕ) (y x : Fin m × Fin q) : ℝ :=
  ∑ a : V × V, ∑ b : V × V,
    if ValidD G P a.1 a.2 ∧ portN G P a.1 a.2 = toN y ∧ ValidD G P b.1 b.2 ∧
      portN G P b.1 b.2 = toN x then Rd G P d K a.1 a.2 b.1 b.2 else 0

/-- Excursions from a departure port ending at an endpoint of `P`. -/
noncomputable def Ek (K : ℕ) (y : Fin m × Fin q) : ℝ :=
  ∑ a : V × V, if ValidD G P a.1 a.2 ∧ portN G P a.1 a.2 = toN y then Ed G P d K a.1 a.2 else 0

theorem Rk_nonneg (K : ℕ) (y x : Fin m × Fin q) : 0 ≤ Rk G P d K y x :=
  sum_nonneg fun a _ => sum_nonneg fun b _ => by
    split_ifs
    · exact Rd_nonneg G P d K _ _ _ _
    · exact le_rfl

theorem Ek_nonneg (K : ℕ) (y : Fin m × Fin q) : 0 ≤ Ek G P d K y :=
  sum_nonneg fun a _ => by
    split_ifs
    · exact Ed_nonneg G P d K _ _
    · exact le_rfl

theorem Rk_symm (K : ℕ) (y x : Fin m × Fin q) : Rk G P d K y x = Rk G P d K x y := by
  unfold Rk
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases h : ValidD G P b.1 b.2 ∧ portN G P b.1 b.2 = toN y ∧ ValidD G P a.1 a.2 ∧
      portN G P a.1 a.2 = toN x
  · rw [if_pos h, if_pos ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩, Rd_symm]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩)]

variable {G P} in
/-- `Rk` applied at the port of a valid based dart. -/
theorem Rk_apply (hP : P.Nodup) (K : ℕ) {v w : V} (hvw : ValidD G P v w) {y : Fin m × Fin q}
    (hy : toN y = portN G P v w) (g : Fin m × Fin q → ℝ) :
    ∑ x, Rk G P d K y x * g x = ∑ b : V × V, if ValidD G P b.1 b.2 then
      Rd G P d K v w b.1 b.2 * ∑ x, (if toN x = portN G P b.1 b.2 then g x else 0) else 0 := by
  have hsingle : ∀ x, Rk G P d K y x = ∑ b : V × V, if ValidD G P b.1 b.2 ∧
      portN G P b.1 b.2 = toN x then Rd G P d K v w b.1 b.2 else 0 := by
    intro x
    unfold Rk
    rw [Fintype.sum_eq_single (v, w)]
    · refine sum_congr rfl fun b _ => ?_
      by_cases hb : ValidD G P b.1 b.2 ∧ portN G P b.1 b.2 = toN x
      · rw [if_pos ⟨hvw, hy.symm, hb⟩, if_pos hb]
      · rw [if_neg (fun h => hb h.2.2), if_neg hb]
    · intro a ha
      refine sum_eq_zero fun b _ => if_neg fun h => ha ?_
      obtain ⟨h1, h2⟩ := portN_inj hP h.1 hvw (h.2.1.trans hy)
      exact Prod.ext h1 h2
  simp_rw [hsingle, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : ValidD G P b.1 b.2
  · rw [if_pos hb, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : portN G P b.1 b.2 = toN x
    · rw [if_pos ⟨hb, hx⟩, if_pos hx.symm]
    · rw [if_neg (fun h => hx h.2), if_neg (fun h => hx h.symm)]; ring
  · rw [if_neg hb]
    exact sum_eq_zero fun x _ => by rw [if_neg (fun h => hb h.1), zero_mul]

variable {G P} in
theorem Ek_apply (hP : P.Nodup) (K : ℕ) {v w : V} (hvw : ValidD G P v w) {y : Fin m × Fin q}
    (hy : toN y = portN G P v w) : Ek G P d K y = Ed G P d K v w := by
  unfold Ek
  rw [Fintype.sum_eq_single (v, w)]
  · rw [if_pos ⟨hvw, hy.symm⟩]
  · intro a ha
    refine if_neg fun h => ha ?_
    obtain ⟨h1, h2⟩ := portN_inj hP h.1 hvw (h.2.trans hy)
    exact Prod.ext h1 h2

variable {G P} in
/-- Departing to an endpoint of `P` is an excursion ending at an endpoint. -/
theorem one_le_Ed {K : ℕ} (hK : 1 ≤ K) {v w : V} (hvw : OkE G P v w) (hw : IsEnd P w) :
    1 ≤ Ed G P d K v w := by
  unfold Ed
  have h1 : Gsum G P d K v w v w ≥ 1 := by
    unfold Gsum
    have : Gs G P d 0 v w v w = 1 := by simp [Gs, hvw]
    calc (1 : ℝ) = Gs G P d 0 v w v w := this.symm
      _ ≤ ∑ t ∈ range K, Gs G P d t v w v w :=
          single_le_sum (fun t _ => Gs_nonneg G P d t v w v w) (mem_range.2 hK)
  calc (1 : ℝ) ≤ (if IsEnd P w then Gsum G P d K v w v w else 0) := by rw [if_pos hw]; exact h1
    _ ≤ ∑ e, (if IsEnd P e then Gsum G P d K v w v e else 0) :=
        single_le_sum (f := fun e => if IsEnd P e then Gsum G P d K v w v e else 0)
          (fun e _ => by split_ifs; exact Gsum_nonneg G P d K _ _ _ _; exact le_rfl) (mem_univ w)
    _ ≤ ∑ c, ∑ e, (if IsEnd P e then Gsum G P d K v w c e else 0) :=
        single_le_sum (f := fun c => ∑ e, if IsEnd P e then Gsum G P d K v w c e else 0)
          (fun c _ => sum_nonneg fun e _ => by
            split_ifs; exact Gsum_nonneg G P d K _ _ _ _; exact le_rfl) (mem_univ v)

theorem sum_ite_le_one_of_unique {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) (huniq : ∀ a a', p a → p a' → a = a') (hf : ∀ a, p a → f a ≤ 1) :
    (∑ a, if p a then f a else 0) ≤ 1 := by
  by_cases h : ∃ a, p a
  · obtain ⟨a₀, ha₀⟩ := h
    rw [Fintype.sum_eq_single a₀ (fun a ha => if_neg fun hp => ha (huniq a a₀ hp ha₀)),
      if_pos ha₀]
    exact hf a₀ ha₀
  · push Not at h
    rw [sum_eq_zero fun a _ => if_neg (h a)]; norm_num

variable {G P} in
/-- **Row sums**: `Σ_x Rk y x + Ek y ≤ 1`. -/
theorem Rk_row (hd : 2 ≤ d) (hP : IsSPath G P) (hdeg : ∀ v, G.degree v ≤ d + 1) (K : ℕ)
    (y : Fin m × Fin q) : ∑ x, Rk G P d K y x + Ek G P d K y ≤ 1 := by
  by_cases hy : ∃ v w, ValidD G P v w ∧ portN G P v w = toN y
  · obtain ⟨v, w, hvw, hpy⟩ := hy
    have h1 := Rk_apply d hP.2.1 K hvw hpy.symm (fun _ => 1)
    simp only [mul_one] at h1
    rw [h1, Ek_apply d hP.2.1 K hvw hpy.symm]
    have h2 : ∀ b : V × V, (if ValidD G P b.1 b.2 then Rd G P d K v w b.1 b.2 *
        ∑ x : Fin m × Fin q, (if toN x = portN G P b.1 b.2 then (1 : ℝ) else 0) else 0) ≤
        if ValidD G P b.1 b.2 then Rd G P d K v w b.1 b.2 else 0 := by
      intro b
      split_ifs
      · exact mul_le_of_le_one_right (Rd_nonneg G P d K _ _ _ _)
          (sum_toN_le _ _ 1 zero_le_one (fun _ _ => le_rfl))
      · exact le_rfl
    refine (add_le_add (sum_le_sum fun b _ => h2 b) le_rfl).trans ?_
    have hF := F_le_one d hd hP hdeg K v w
    rw [Fw_eq_Gsum] at hF
    refine le_trans ?_ hF
    have hR : (∑ b : V × V, if ValidD G P b.1 b.2 then Rd G P d K v w b.1 b.2 else 0) =
        ∑ c, ∑ e, if ValidD G P e c then Rd G P d K v w e c else 0 := by
      rw [Fintype.sum_prod_type]; exact sum_comm
    rw [hR]
    unfold Ed
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    unfold Rd wtE
    have hg := Gsum_nonneg G P d K v w c e
    have h2d : (0 : ℝ) ≤ 2 / d := by positivity
    by_cases hv : ValidD G P e c
    · have hI : IsInt P e ∧ ¬ PE P c e := ⟨hv.1, fun h => hv.2.2 (PE_comm.1 h)⟩
      simp only [if_pos hv, if_pos hI]
      by_cases hE : IsEnd P e
      · simp only [if_pos hE]; nlinarith
      · simp only [if_neg hE]; nlinarith
    · simp only [if_neg hv]
      have h3 : 0 ≤ (if IsInt P e ∧ ¬ PE P c e then 2 / (d : ℝ) else 0) := by
        split_ifs; exact h2d; exact le_rfl
      by_cases hE : IsEnd P e
      · simp only [if_pos hE]; nlinarith
      · simp only [if_neg hE]; nlinarith
  · push Not at hy
    have hR : ∀ x, Rk G P d K y x = 0 := fun x =>
      sum_eq_zero fun a _ => sum_eq_zero fun b _ => if_neg fun h => hy a.1 a.2 h.1 h.2.1
    have hE : Ek G P d K y = 0 := sum_eq_zero fun a _ => if_neg fun h => hy a.1 a.2 h.1 h.2
    simp [hR, hE]

variable {G P} in
/-- **The excursion functional at a departure port** is bounded by the kernels `Rk`, `Ek`. -/
theorem Hn_le_port (hP : IsSPath G P) {K N : ℕ} (hK : N + 1 ≤ K) {v w : V}
    (hvw : ValidD G P v w) {y : Fin m × Fin q} (hy : toN y = portN G P v w)
    (g : Fin m × Fin q → ℝ) (hg : ∀ x, 0 ≤ g x) {c : ℝ} (hc : 0 ≤ c) {φ : V → V → ℝ}
    (hφ0 : ∀ a b, 0 ≤ φ a b)
    (hφ : ∀ a b, ValidD G P b a → φ a b ≤ ∑ x, if toN x = portN G P b a then g x else 0) :
    Hn G P d φ c N v w ≤ ∑ x, Rk G P d K y x * g x + Ek G P d K y * c := by
  refine (Hn_le G P d hφ0 hc N v w hvw.2).trans ?_
  refine (Fw_mono G P d (ωH_nonneg P d hφ0 hc) hK v w).trans ?_
  rw [Fw_eq_Gsum, Rk_apply d hP.2.1 K hvw hy, Ek_apply d hP.2.1 K hvw hy]
  have hR : (∑ b : V × V, if ValidD G P b.1 b.2 then Rd G P d K v w b.1 b.2 *
      ∑ x, (if toN x = portN G P b.1 b.2 then g x else 0) else 0) =
      ∑ c', ∑ e, if ValidD G P e c' then Rd G P d K v w e c' *
        ∑ x, (if toN x = portN G P e c' then g x else 0) else 0 := by
    rw [Fintype.sum_prod_type]; exact sum_comm
  have hE : Ed G P d K v w * c = ∑ c', ∑ e, (if IsEnd P e then Gsum G P d K v w c' e else 0) * c := by
    unfold Ed; rw [sum_mul]; simp_rw [sum_mul]
  rw [hR, hE, ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  unfold ωH Rd
  have hG := Gsum_nonneg G P d K v w c' e
  have hS : 0 ≤ ∑ x, (if toN x = portN G P e c' then g x else 0) :=
    sum_nonneg fun x _ => by split_ifs; exact hg x; exact le_rfl
  rw [mul_add]
  refine add_le_add ?_ ?_
  · by_cases h1 : IsInt P e ∧ ¬ PE P c' e
    · rw [if_pos h1]
      by_cases hok : OkE G P c' e
      · have hv : ValidD G P e c' := ⟨h1.1, OkE_comm.1 hok⟩
        rw [if_pos hv]
        have := hφ c' e hv
        have h2 : (0 : ℝ) ≤ 2 / d := by positivity
        calc Gsum G P d K v w c' e * (2 / d * φ c' e)
            = 2 / d * Gsum G P d K v w c' e * φ c' e := by ring
          _ ≤ 2 / d * Gsum G P d K v w c' e * ∑ x, (if toN x = portN G P e c' then g x else 0) :=
              mul_le_mul_of_nonneg_left this (by positivity)
      · have : Gsum G P d K v w c' e = 0 :=
          sum_eq_zero fun t _ => Gs_zero_right G P d hok t v w
        rw [this, zero_mul]
        split_ifs
        · simp
        · exact le_rfl
    · rw [if_neg h1, mul_zero]
      split_ifs
      · exact mul_nonneg (Rd_nonneg G P d K _ _ _ _) hS
      · exact le_rfl
  · split_ifs <;> nlinarith

end Excursion

end CritFPTAS.FewCh
