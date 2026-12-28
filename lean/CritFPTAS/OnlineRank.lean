import CritFPTAS.BinMatBasic
import CritFPTAS.BinMatDiag

/-!
# Leading blocks of a symmetric binary matrix and their rank increments

For `D : Matrix (Fin k) (Fin k) (ZMod 2)`, `lead k j = {i : i < j}`, `rk D j` is the rank of the
leading `j × j` block and `inc D j = rk D (j+1) − rk D j ∈ {0, 1, 2}` the increment at step `j` of
the online revelation (`intersection.md` §2).

* `inc_dichotomy`: changing only the diagonal entry `(j, j)` from `0` to `1` either keeps both
  increments equal to `2`, or gives increments `≤ 1`, at least one of which is `1`. (Proof with
  principal bases: for a symmetric matrix the rank is the largest size of a nonsingular principal
  submatrix, and `det X₁[S ∪ j] = det X₀[S ∪ j] + det X₀[S]`, `det_insert_flip`.) The note's
  exact statement (`{0, 1}`) is not needed: only lower bounds on conditional means are used.
* `inc_pos_col`: a positive increment means column `j` (on the rows `≤ j`) is not a combination
  of the earlier columns (otherwise the `(j+1)` block factors through the `j` block).
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

section PB

variable {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]

/-- Rows `I` of a matrix with nonsingular principal block `I × I`, restricted to columns
`P ⊇ I`, are independent. -/
theorem pb_indep (D : Matrix ι ι F) {I P : Finset ι} (hIP : I ⊆ P)
    (hI : (D.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).det ≠ 0) :
    LinearIndependent F (fun i : I => fun p : P => D i p) := by
  have hA : LinearIndependent F (D.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).row :=
    linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hI))
  apply LinearIndependent.of_comp
    (LinearMap.funLeft F F (fun i : I => (⟨i.val, hIP i.prop⟩ : P)))
  exact hA

/-- Extension of a nonsingular principal block inside `P` to a principal basis of `D[P, P]`. -/
theorem pb_ext (D : Matrix ι ι F) (hD : D.IsSymm) {I P : Finset ι}
    (hIP : I ⊆ P)
    (hI : (D.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).det ≠ 0) :
    ∃ S : Finset ι, I ⊆ S ∧ S ⊆ P ∧
      S.card = (D.submatrix (Subtype.val : P → ι) (Subtype.val : P → ι)).rank ∧
      (D.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0 := by
  set Y := D.submatrix (Subtype.val : P → ι) (Subtype.val : P → ι) with hYdef
  have hY : Y.IsSymm := hD.submatrix _
  set L : Finset P := I.subtype (· ∈ P) with hLdef
  let e : L → I := fun i => ⟨i.val.val, Finset.mem_subtype.1 i.prop⟩
  have he : Function.Injective e := by
    intro a b hab
    apply Subtype.ext; apply Subtype.ext
    exact (congrArg Subtype.val hab :)
  have hL : LinearIndependent F (fun i : L => Y i) :=
    (pb_indep D hIP hI).comp e he
  obtain ⟨S', hLS', hcard, hdet, -⟩ := symm_principal_basis Y hY L hL
  refine ⟨S'.map (Function.Embedding.subtype _), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_map]
    exact ⟨⟨i, hIP hi⟩, hLS' (Finset.mem_subtype.2 hi), rfl⟩
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hx
    exact a.prop
  · rw [Finset.card_map, hcard]
  · set S := S'.map (Function.Embedding.subtype (· ∈ P))
    let f : S' → S := fun s => ⟨s.val.val, Finset.mem_map_of_mem _ s.prop⟩
    have hf : Function.Bijective f := by
      constructor
      · intro a b hab
        apply Subtype.ext; apply Subtype.ext
        exact (congrArg Subtype.val hab :)
      · rintro ⟨x, hx⟩
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        exact ⟨⟨a, ha⟩, rfl⟩
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective f hf)]
    exact hdet

/-- A nonsingular principal block inside `Q` has size at most `rank D[Q, Q]`. -/
theorem pb_card_le (D : Matrix ι ι F) {S Q : Finset ι} (hSQ : S ⊆ Q)
    (hS : (D.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0) :
    S.card ≤ (D.submatrix (Subtype.val : Q → ι) (Subtype.val : Q → ι)).rank := by
  have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hS))
  rw [Fintype.card_coe] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le (D.submatrix (Subtype.val : Q → ι) (Subtype.val : Q → ι))
    (fun s : S => (⟨s.val, hSQ s.prop⟩ : Q)) (fun s : S => (⟨s.val, hSQ s.prop⟩ : Q))

end PB

variable {k : ℕ}

/-- The leading index set `{i : i < j}`. -/
def lead (k j : ℕ) : Finset (Fin k) := univ.filter (fun i => i.val < j)

/-- Rank of the leading `j × j` block. -/
noncomputable def rk (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : ℕ :=
  (D.submatrix (Subtype.val : lead k j → Fin k) (Subtype.val : lead k j → Fin k)).rank

/-- The rank increment at step `j`. -/
noncomputable def inc (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : ℕ := rk D (j + 1) - rk D j

/-- `D` and `D'` agree on the leading `j × j` block. -/
def AgreeOn (j : ℕ) (D D' : Matrix (Fin k) (Fin k) (ZMod 2)) : Prop :=
  ∀ a b : Fin k, a.val < j → b.val < j → D a b = D' a b

theorem mem_lead {i : Fin k} {j : ℕ} (h : i ∈ lead k j) : i.val < j := by
  simpa [lead] using h

theorem mem_lead_iff {i : Fin k} {j : ℕ} : i ∈ lead k j ↔ i.val < j := by
  simp [lead]

theorem AgreeOn.mono {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {i j : ℕ} (h : AgreeOn j D D')
    (hij : i ≤ j) : AgreeOn i D D' :=
  fun a b ha hb => h a b (lt_of_lt_of_le ha hij) (lt_of_lt_of_le hb hij)

theorem lead_mono {i j : ℕ} (h : i ≤ j) : lead k i ⊆ lead k j := by
  intro x hx
  rw [mem_lead_iff] at hx ⊢
  omega

theorem rk_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} (h : AgreeOn j D D') :
    rk D j = rk D' j := by
  unfold rk
  congr 1
  ext a b
  exact h a b (mem_lead a.2) (mem_lead b.2)

theorem inc_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} (h : AgreeOn (j + 1) D D') :
    inc D j = inc D' j := by
  unfold inc
  rw [rk_congr h, rk_congr (h.mono (Nat.le_succ j))]

theorem rk_mono (D : Matrix (Fin k) (Fin k) (ZMod 2)) {i j : ℕ} (h : i ≤ j) : rk D i ≤ rk D j := by
  unfold rk
  exact Matrix.rank_submatrix_le (D.submatrix (Subtype.val : lead k j → Fin k) Subtype.val)
    (fun s : lead k i => (⟨s.val, lead_mono h s.prop⟩ : lead k j))
    (fun s : lead k i => (⟨s.val, lead_mono h s.prop⟩ : lead k j))

theorem rk_le_succ (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : rk D j ≤ rk D (j + 1) :=
  rk_mono D (Nat.le_succ j)

theorem rk_zero (D : Matrix (Fin k) (Fin k) (ZMod 2)) : rk D 0 = 0 := by
  unfold rk
  have h0 : Fintype.card (lead k 0) = 0 := by
    rw [Fintype.card_coe, Finset.card_eq_zero]
    ext i; simp [lead]
  have := Matrix.rank_le_card_height
    (D.submatrix (Subtype.val : lead k 0 → Fin k) (Subtype.val : lead k 0 → Fin k))
  omega

theorem rk_full (D : Matrix (Fin k) (Fin k) (ZMod 2)) : rk D k = D.rank := by
  unfold rk
  have h : ∀ x : Fin k, x ∈ lead k k := fun x => by simp [lead]
  exact Matrix.rank_submatrix D (Equiv.subtypeUnivEquiv h) (Equiv.subtypeUnivEquiv h)

theorem rk_of_le {D : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} (hj : k ≤ j) : rk D j = rk D k := by
  have : lead k j = lead k k := by
    ext i; simp only [mem_lead_iff]; omega
  unfold rk; rw [this]

theorem inc_le_two (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : inc D j ≤ 2 := by
  unfold inc
  by_cases hj : j < k
  · set j' : Fin k := ⟨j, hj⟩ with hj'
    set Q := lead k (j + 1)
    set P := lead k j
    have hjQ : j' ∈ Q := by rw [mem_lead_iff]; simp [j']
    set Y := D.submatrix (Subtype.val : Q → Fin k) (Subtype.val : Q → Fin k) with hY
    set A := D.submatrix (Subtype.val : P → Fin k) (Subtype.val : P → Fin k) with hA
    set ιm : Matrix Q P (ZMod 2) := Matrix.of fun q p => if (q : Fin k) = p then 1 else 0 with hι
    set R : Matrix Q Q (ZMod 2) := Matrix.of fun q q' => if (q : Fin k) = j' then Y q q' else 0
      with hR
    set C : Matrix Q Q (ZMod 2) :=
      Matrix.of fun q q' => if (q : Fin k) ≠ j' ∧ (q' : Fin k) = j' then Y q q' else 0 with hC
    set B := ιm * A * ιmᵀ with hB
    have hBapp : ∀ a b : Q, B a b =
        ∑ p : P, ∑ p' : P, (if (a : Fin k) = p' then 1 else 0) * D p' p *
          (if (b : Fin k) = p then 1 else 0) := by
      intro a b
      rw [hB, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    have hdec : Y = B + R + C := by
      ext q q'
      have hsum : ∀ (a b : Q), (a : Fin k) ≠ j' → (b : Fin k) ≠ j' → B a b = D a b := by
        intro a b ha hb
        have haP : (a : Fin k) ∈ P := by
          have := mem_lead a.2; rw [mem_lead_iff]
          have : (a : Fin k).val ≠ j := fun h => ha (Fin.ext h)
          omega
        have hbP : (b : Fin k) ∈ P := by
          have := mem_lead b.2; rw [mem_lead_iff]
          have : (b : Fin k).val ≠ j := fun h => hb (Fin.ext h)
          omega
        rw [hBapp, Finset.sum_eq_single ⟨b, hbP⟩]
        · rw [Finset.sum_eq_single ⟨a, haP⟩]
          · simp
          · intro p _ hp
            rw [if_neg (show ¬ ((a : Fin k) = p) from fun h => hp (Subtype.ext h.symm)), zero_mul,
              zero_mul]
          · simp
        · intro p _ hp
          refine Finset.sum_eq_zero (fun p' _ => ?_)
          rw [if_neg (show ¬ ((b : Fin k) = p) from fun h => hp (Subtype.ext h.symm)), mul_zero]
        · simp
      have hjP : ∀ p : P, (j' : Fin k) ≠ p := by
        intro p h; have := mem_lead p.2; rw [← h] at this; simp [j'] at this
      have hrow0 : ∀ (b : Q), B ⟨j', hjQ⟩ b = 0 := by
        intro b
        rw [hBapp]
        refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun p' _ => ?_))
        rw [if_neg (hjP p'), zero_mul, zero_mul]
      have hcol0 : ∀ (a : Q), B a ⟨j', hjQ⟩ = 0 := by
        intro a
        rw [hBapp]
        refine Finset.sum_eq_zero (fun p _ => Finset.sum_eq_zero (fun p' _ => ?_))
        rw [if_neg (hjP p), mul_zero]
      rw [Matrix.add_apply, Matrix.add_apply]
      by_cases hq : (q : Fin k) = j'
      · have hqe : q = ⟨j', hjQ⟩ := Subtype.ext hq
        rw [hqe, hrow0]
        simp [hR, hC]
      · by_cases hq' : (q' : Fin k) = j'
        · have hqe : q' = ⟨j', hjQ⟩ := Subtype.ext hq'
          rw [hqe, hcol0]
          simp [hR, hC, hq]
        · rw [hsum q q' hq hq']
          simp [hR, hC, hY, hq, hq']
    have h1 : B.rank ≤ rk D j :=
      le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
    have h2 : R.rank ≤ 1 := by
      have := Matrix.rank_le_card_of_support_subset R {⟨j', hjQ⟩} (by
        intro q hq
        rw [Finset.mem_coe, Finset.mem_singleton]
        by_contra hne
        apply hq
        funext q'
        show R q q' = 0
        rw [hR, Matrix.of_apply, if_neg (fun h => hne (Subtype.ext h))])
      simpa using this
    have h3 : C.rank ≤ 1 := by
      rw [← Matrix.rank_transpose]
      have := Matrix.rank_le_card_of_support_subset Cᵀ {⟨j', hjQ⟩} (by
        intro q hq
        rw [Finset.mem_coe, Finset.mem_singleton]
        by_contra hne
        apply hq
        funext q'
        show C q' q = 0
        rw [hC, Matrix.of_apply, if_neg (fun h => hne (Subtype.ext h.2))])
      simpa using this
    have h4 : rk D (j + 1) ≤ rk D j + 2 := by
      show Y.rank ≤ _
      rw [hdec]
      have := rank_add_le (B + R) C
      have := rank_add_le B R
      omega
    omega
  · rw [rk_of_le (show k ≤ j + 1 by omega), rk_of_le (show k ≤ j by omega)]
    omega

theorem sum_inc (D : Matrix (Fin k) (Fin k) (ZMod 2)) : ∑ j : Fin k, inc D j = D.rank := by
  rw [Fin.sum_univ_eq_sum_range (fun j => inc D j) k]
  have key : ∀ n, ∑ i ∈ range n, inc D i = rk D n - rk D 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      unfold inc
      have h1 := rk_le_succ D n
      have h2 := rk_mono D (Nat.zero_le n)
      omega
  rw [key, rk_full, rk_zero, Nat.sub_zero]

/-- Flipping the diagonal entry `(j, j)`: `det X₁[T ∪ j] = det X₀[T ∪ j] + det X₀[T]`. -/
theorem det_insert_flip (X0 X1 : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k)
    (hag : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → X0 a b = X1 a b) (hjj : X1 j j = X0 j j + 1)
    (T : Finset (Fin k)) (hT : j ∉ T) :
    (X1.submatrix (Subtype.val : ↥(insert j T) → Fin k) Subtype.val).det =
      (X0.submatrix (Subtype.val : ↥(insert j T) → Fin k) Subtype.val).det +
      (X0.submatrix (Subtype.val : T → Fin k) Subtype.val).det := by
  set j' : ↥(insert j T) := ⟨j, Finset.mem_insert_self j T⟩ with hj'
  have hA : X1.submatrix (Subtype.val : ↥(insert j T) → Fin k) Subtype.val =
      X0.submatrix (Subtype.val : ↥(insert j T) → Fin k) Subtype.val +
        diagonal (Pi.single j' 1) := by
    ext a b
    rw [Matrix.add_apply, submatrix_apply, submatrix_apply, diagonal_apply]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl]
      by_cases haj : a = j'
      · have ha : (a : Fin k) = j := congrArg Subtype.val haj
        rw [ha, hjj, haj, Pi.single_eq_same]
      · have : (a : Fin k) ≠ j := fun h => haj (Subtype.ext h)
        rw [hag a a (Or.inl this), Pi.single_eq_of_ne haj, add_zero]
    · have hne : (a : Fin k) ≠ b := fun h => hab (Subtype.ext h)
      have hor : (a : Fin k) ≠ j ∨ (b : Fin k) ≠ j := by
        by_contra hc
        rw [not_or, not_not, not_not] at hc
        exact hne (hc.1.trans hc.2.symm)
      rw [if_neg hab, add_zero, hag a b hor]
  rw [hA, det_add_diagonal_single, one_mul]
  congr 1
  let e : {i : ↥(insert j T) // i ≠ j'} ≃ T :=
    { toFun := fun i => ⟨i.1.1, by
        have h1 := i.1.2
        have h2 : (i.1 : Fin k) ≠ j := fun h => i.2 (Subtype.ext h)
        exact Finset.mem_of_mem_insert_of_ne h1 h2⟩
      invFun := fun t => ⟨⟨t.1, Finset.mem_insert_of_mem t.2⟩, by
        intro h
        have : (t : Fin k) = j := congrArg Subtype.val h
        exact hT (this ▸ t.2)⟩
      left_inv := fun i => rfl
      right_inv := fun t => rfl }
  rw [← Matrix.det_submatrix_equiv_self e (X0.submatrix (Subtype.val : T → Fin k) Subtype.val)]
  rfl

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

/-- A symmetric leading block has a nonsingular principal submatrix of size its rank. -/
theorem exists_pb_lead {X : Matrix (Fin k) (Fin k) (ZMod 2)} (hX : X.IsSymm) (j : ℕ) :
    ∃ S : Finset (Fin k), S ⊆ lead k j ∧ S.card = rk X j ∧
      (X.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0 := by
  have h0 : (X.submatrix (Subtype.val : (∅ : Finset (Fin k)) → Fin k)
      (Subtype.val : (∅ : Finset (Fin k)) → Fin k)).det ≠ 0 := by
    rw [Matrix.det_isEmpty]; exact one_ne_zero
  obtain ⟨S, -, hS, hc, hd⟩ := pb_ext X hX (Finset.empty_subset (lead k j)) h0
  exact ⟨S, hS, hc, hd⟩

theorem card_le_rk {X : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} {S : Finset (Fin k)}
    (hS : S ⊆ lead k j)
    (hd : (X.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0) :
    S.card ≤ rk X j :=
  pb_card_le X hS hd

/-- Changing the diagonal entry `(j, j)` from `0` to `1`: the increments at `j` are `(2, 2)`, or
both `≤ 1` and not both `0`. -/
theorem inc_dichotomy (X0 X1 : Matrix (Fin k) (Fin k) (ZMod 2)) (hs0 : X0.IsSymm)
    (hs1 : X1.IsSymm) (j : Fin k) (hag : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → X0 a b = X1 a b)
    (h0 : X0 j j = 0) (h1 : X1 j j = 1) :
    (inc X0 j = 2 ∧ inc X1 j = 2) ∨ (inc X0 j ≤ 1 ∧ inc X1 j ≤ 1 ∧ 1 ≤ inc X0 j + inc X1 j) := by
  have hagj : AgreeOn j X0 X1 := by
    intro a b ha _
    exact hag a b (Or.inl (fun h => by rw [h] at ha; exact lt_irrefl _ ha))
  have hjj : X1 j j = X0 j j + 1 := by rw [h0, h1]; rfl
  have hjj' : X0 j j = X1 j j + 1 := by rw [h0, h1]; rfl
  have hag' : ∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → X1 a b = X0 a b := fun a b h => (hag a b h).symm
  have hr : rk X0 j = rk X1 j := rk_congr hagj
  have hjlead : ∀ S : Finset (Fin k), S ⊆ lead k (j.val + 1) → j ∉ S → S ⊆ lead k j := by
    intro S hS hj i hi
    have := mem_lead (hS hi)
    rw [mem_lead_iff]
    have : i.val ≠ j.val := fun h => hj (Fin.ext h ▸ hi)
    omega
  -- `+2` for one value forces `+2` for the other
  have two : ∀ (Y0 Y1 : Matrix (Fin k) (Fin k) (ZMod 2)), Y0.IsSymm →
      (∀ a b : Fin k, (a ≠ j ∨ b ≠ j) → Y0 a b = Y1 a b) → Y1 j j = Y0 j j + 1 →
      rk Y0 j = rk Y1 j → rk Y0 (j.val + 1) = rk Y0 j + 2 → rk Y1 j + 2 ≤ rk Y1 (j.val + 1) := by
    intro Y0 Y1 hY0 hagY hjY hrY h2
    obtain ⟨S, hS, hc, hd⟩ := exists_pb_lead hY0 (j.val + 1)
    have hjS : j ∈ S := by
      by_contra hjS
      have := card_le_rk (hjlead S hS hjS) hd
      omega
    have hT : j ∉ S.erase j := Finset.notMem_erase j S
    have hins : insert j (S.erase j) = S := Finset.insert_erase hjS
    have hT0 : (Y0.submatrix (Subtype.val : ↥(S.erase j) → Fin k) Subtype.val).det = 0 := by
      by_contra hne
      have := card_le_rk (hjlead _ ((Finset.erase_subset j S).trans hS) hT) hne
      rw [Finset.card_erase_of_mem hjS] at this
      omega
    have hflip := det_insert_flip Y0 Y1 j hagY hjY (S.erase j) hT
    rw [hins, hT0, add_zero] at hflip
    have := card_le_rk (X := Y1) hS (by rw [hflip]; exact hd)
    omega
  have hle0 := inc_le_two X0 j
  have hle1 := inc_le_two X1 j
  have hm0 := rk_le_succ X0 j
  have hm1 := rk_le_succ X1 j
  unfold inc at hle0 hle1 ⊢
  by_cases hc : rk X0 (j.val + 1) = rk X0 j + 2
  · have := two X0 X1 hs0 hag hjj hr hc
    left; omega
  · have hc' : rk X1 (j.val + 1) ≠ rk X1 j + 2 := by
      intro h
      have := two X1 X0 hs1 hag' hjj' hr.symm h
      omega
    right
    refine ⟨by omega, by omega, ?_⟩
    -- one of the two values extends a principal basis of the leading block
    obtain ⟨I, hI, hIc, hId⟩ := exists_pb_lead hs0 j
    have hjI : j ∉ I := fun h => by have := mem_lead (hI h); omega
    have hflip := det_insert_flip X0 X1 j hag hjj I hjI
    have hIone : (X0.submatrix (Subtype.val : I → Fin k) Subtype.val).det = 1 :=
      (zmod2_cases _).resolve_left hId
    have hsub : insert j I ⊆ lead k (j.val + 1) := by
      intro i hi
      rw [Finset.mem_insert] at hi
      rw [mem_lead_iff]
      rcases hi with rfl | hi
      · omega
      · have := mem_lead (hI hi); omega
    have hcard : (insert j I).card = rk X0 j + 1 := by rw [Finset.card_insert_of_notMem hjI, hIc]
    rcases zmod2_cases (X0.submatrix (Subtype.val : ↥(insert j I) → Fin k) Subtype.val).det with
      h | h
    · have hd1 : (X1.submatrix (Subtype.val : ↥(insert j I) → Fin k) Subtype.val).det ≠ 0 := by
        rw [hflip, h, hIone]; decide
      have := card_le_rk hsub hd1
      omega
    · have := card_le_rk (X := X0) hsub (by rw [h]; exact one_ne_zero)
      omega

/-- A positive increment at `j`: column `j`, on the rows `≤ j`, is not a combination of the columns
`< j`. -/
theorem inc_pos_col (D : Matrix (Fin k) (Fin k) (ZMod 2)) (hD : D.IsSymm) (j : Fin k)
    (hinc : 1 ≤ inc D j) (w : Fin k → ZMod 2) (hw : ∀ i, j ≤ i → w i = 0) :
    ¬ ∀ a : Fin k, a ≤ j → (D *ᵥ w) a = D a j := by
  intro H
  set Q := lead k (j.val + 1)
  set P := lead k j.val
  have hsym : ∀ a b, D a b = D b a := fun a b => by
    have := congrFun (congrFun hD.eq b) a; simpa [Matrix.transpose_apply] using this
  -- `(D w)_a` is a sum over `P`
  have hDw : ∀ a : Fin k, (D *ᵥ w) a = ∑ p : P, D a p * w p := by
    intro a
    rw [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · rw [Finset.sum_coe_sort P (fun i => D a i * w i)]
    · intro i _ hi
      rw [mem_lead_iff, not_lt] at hi
      rw [hw i (by exact hi), mul_zero]
  have hQa : ∀ a : Q, (a : Fin k) ≤ j := fun a => by
    have := mem_lead a.2; exact Nat.lt_succ_iff.1 this
  set Wm : Matrix P Q (ZMod 2) := Matrix.of fun p q =>
    if (q : Fin k) = j then w p else (if (p : Fin k) = q then 1 else 0) with hWm
  set Vm : Matrix Q P (ZMod 2) := Matrix.of fun a p =>
    if (a : Fin k) = j then w p else (if (a : Fin k) = p then 1 else 0) with hVm
  have e1 : D.submatrix (Subtype.val : Q → Fin k) (Subtype.val : Q → Fin k) =
      D.submatrix (Subtype.val : Q → Fin k) (Subtype.val : P → Fin k) * Wm := by
    ext a q
    rw [Matrix.mul_apply]
    simp only [hWm, Matrix.of_apply, submatrix_apply]
    by_cases hq : (q : Fin k) = j
    · simp only [hq, if_true]
      rw [← hDw, H a (hQa a)]
    · have hqP : (q : Fin k) ∈ P := by
        have := mem_lead q.2; rw [mem_lead_iff]
        have : (q : Fin k).val ≠ j.val := fun h => hq (Fin.ext h)
        omega
      simp only [hq, if_false]
      rw [Finset.sum_eq_single ⟨q, hqP⟩]
      · simp
      · intro p _ hp; rw [if_neg (fun h => hp (Subtype.ext h)), mul_zero]
      · simp
  have e2 : D.submatrix (Subtype.val : Q → Fin k) (Subtype.val : P → Fin k) =
      Vm * D.submatrix (Subtype.val : P → Fin k) (Subtype.val : P → Fin k) := by
    ext a q
    rw [Matrix.mul_apply]
    simp only [hVm, Matrix.of_apply, submatrix_apply]
    by_cases ha : (a : Fin k) = j
    · simp only [ha, if_true]
      have hqj : (q : Fin k) ≤ j := le_of_lt (mem_lead q.2)
      calc D j q = D q j := hsym _ _
        _ = (D *ᵥ w) q := (H q hqj).symm
        _ = ∑ p : P, D q p * w p := hDw q
        _ = ∑ p : P, w p * D p q := by
          refine Finset.sum_congr rfl (fun p _ => ?_); rw [hsym q p, mul_comm]
    · have haP : (a : Fin k) ∈ P := by
        have := mem_lead a.2; rw [mem_lead_iff]
        have : (a : Fin k).val ≠ j.val := fun h => ha (Fin.ext h)
        omega
      simp only [ha, if_false]
      rw [Finset.sum_eq_single ⟨a, haP⟩]
      · simp
      · intro p _ hp; rw [if_neg (fun h => hp (Subtype.ext h.symm)), zero_mul]
      · simp
  have hle : rk D (j.val + 1) ≤ rk D j.val := by
    show (D.submatrix (Subtype.val : Q → Fin k) (Subtype.val : Q → Fin k)).rank ≤
      (D.submatrix (Subtype.val : P → Fin k) (Subtype.val : P → Fin k)).rank
    rw [e1]
    refine le_trans (Matrix.rank_mul_le_left _ _) ?_
    rw [e2]
    exact Matrix.rank_mul_le_right _ _
  unfold inc at hinc
  omega

end CritFPTAS.Online
