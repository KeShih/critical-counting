import CritFPTAS.OnlineRank

/-!
# The online principal basis, colors and trials (`intersection.md` §2)

`acc D j` is the set of accepted indices before step `j`: a principal basis of the leading block
(`acc_spec`), grown online (`acc_mono`); the new index `j` is accepted at its own step exactly when
the rank increases (`mem_acc_succ_iff`). It is defined by choosing, at each step, a principal basis
of the next leading block containing the current one; such a basis exists by
`symm_principal_basis` (the rows of a nonsingular principal block are independent).

A coloring `c` (`true` = red, `false` = blue) splits the accepted indices. Step `j` is a *trial* if
the row `D[j, R]` lies outside the row span of `D[B, R]` (`R`, `B`: red and blue accepted indices
before `j`); a *success* is a trial at which `j` is accepted and colored blue.

All these notions at step `j` depend only on the leading `(j+1) × (j+1)` block and on the colors of
the indices `≤ j` (`acc_congr`, `isTrial_congr`, `isSucc_congr`).
-/

namespace CritFPTAS.Online

open Matrix Finset CritFPTAS.BinMat

section Aux

variable {ι : Type*} [DecidableEq ι] {F : Type*} [Field F]

/-- Rows `I` of a matrix with nonsingular principal block `I × I`, restricted to columns
`P ⊇ I`, are independent. -/
private lemma indep_rows_of_det (D : Matrix ι ι F) {I P : Finset ι} (hIP : I ⊆ P)
    (hI : (D.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).det ≠ 0) :
    LinearIndependent F (fun i : I => fun p : P => D i p) := by
  have hA : LinearIndependent F (D.submatrix (Subtype.val : I → ι) (Subtype.val : I → ι)).row :=
    linearIndependent_rows_iff_isUnit.2
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hI))
  apply LinearIndependent.of_comp
    (LinearMap.funLeft F F (fun i : I => (⟨i.val, hIP i.prop⟩ : P)))
  exact hA

/-- Extension of a nonsingular principal block inside `P` to a principal basis of `D[P, P]`. -/
private lemma exists_principal_ext (D : Matrix ι ι F) (hD : D.IsSymm) {I P : Finset ι}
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
    (indep_rows_of_det D hIP hI).comp e he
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
private lemma card_le_rank_of_det (D : Matrix ι ι F) {S Q : Finset ι} (hSQ : S ⊆ Q)
    (hS : (D.submatrix (Subtype.val : S → ι) (Subtype.val : S → ι)).det ≠ 0) :
    S.card ≤ (D.submatrix (Subtype.val : Q → ι) (Subtype.val : Q → ι)).rank := by
  have h1 := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hS))
  rw [Fintype.card_coe] at h1
  rw [← h1]
  exact Matrix.rank_submatrix_le (D.submatrix (Subtype.val : Q → ι) (Subtype.val : Q → ι))
    (fun s : S => (⟨s.val, hSQ s.prop⟩ : Q)) (fun s : S => (⟨s.val, hSQ s.prop⟩ : Q))

end Aux

variable {k : ℕ}

/-- One step of the online principal basis. -/
noncomputable def accStep (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) (I : Finset (Fin k)) :
    Finset (Fin k) :=
  if h : ∃ S : Finset (Fin k), I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D (j + 1) ∧
      (D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0 then h.choose
  else I

/-- The accepted indices before step `j`. -/
noncomputable def acc (D : Matrix (Fin k) (Fin k) (ZMod 2)) : ℕ → Finset (Fin k)
  | 0 => ∅
  | j + 1 => accStep D j (acc D j)

theorem acc_spec {D : Matrix (Fin k) (Fin k) (ZMod 2)} (hD : D.IsSymm) (j : ℕ) :
    acc D j ⊆ lead k j ∧ (acc D j).card = rk D j ∧
      (D.submatrix (Subtype.val : acc D j → Fin k) (Subtype.val : acc D j → Fin k)).det ≠ 0 := by
  induction j with
  | zero =>
    have h0 : acc D 0 = ∅ := rfl
    refine ⟨by rw [h0]; exact Finset.empty_subset _, by rw [h0, rk_zero]; rfl, ?_⟩
    have : IsEmpty ↥(acc D 0) := ⟨fun x => absurd x.2 (by simp [acc])⟩
    rw [Matrix.det_isEmpty]; exact one_ne_zero
  | succ j ih =>
    obtain ⟨hsub, hcard, hdet⟩ := ih
    have hlead : lead k j ⊆ lead k (j + 1) := by
      intro i hi
      simp only [lead, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      omega
    have h : ∃ S : Finset (Fin k), acc D j ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D (j + 1) ∧
        (D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0 :=
      exists_principal_ext D hD (hsub.trans hlead) hdet
    have hacc : acc D (j + 1) = h.choose := by
      show accStep D j (acc D j) = _
      rw [accStep, dif_pos h]
    rw [hacc]
    exact h.choose_spec.2

theorem acc_mono (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : acc D j ⊆ acc D (j + 1) := by
  show acc D j ⊆ accStep D j (acc D j)
  unfold accStep
  split_ifs with h
  · exact h.choose_spec.1
  · exact Finset.Subset.refl _

theorem acc_mono' (D : Matrix (Fin k) (Fin k) (ZMod 2)) {i j : ℕ} (h : i ≤ j) :
    acc D i ⊆ acc D j := by
  exact monotone_nat_of_le_succ (f := acc D) (fun n => acc_mono D n) h

theorem mem_acc_succ_iff {D : Matrix (Fin k) (Fin k) (ZMod 2)} (hD : D.IsSymm) (j : Fin k) :
    j ∈ acc D (j.val + 1) ↔ 1 ≤ inc D j := by
  obtain ⟨hs0, hc0, -⟩ := acc_spec hD j.val
  obtain ⟨hs1, hc1, hd1⟩ := acc_spec hD (j.val + 1)
  have hle := rk_le_succ D j.val
  have hnot : j ∉ acc D j.val := by
    intro hj
    have := hs0 hj
    simp [lead] at this
  constructor
  · intro hj
    by_contra hinc
    have hinc0 : rk D (j.val + 1) = rk D j.val := by
      unfold inc at hinc; omega
    have heq : acc D j.val = acc D (j.val + 1) :=
      Finset.eq_of_subset_of_card_le (acc_mono D j.val) (by omega)
    exact hnot (heq ▸ hj)
  · intro hinc
    by_contra hj
    have hsub : acc D (j.val + 1) ⊆ lead k j.val := by
      intro i hi
      have h1 := hs1 hi
      have h2 : i ≠ j := fun h => hj (h ▸ hi)
      simp only [lead, Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
      have : i.val ≠ j.val := fun h => h2 (Fin.ext h)
      omega
    have h2 : rk D (j.val + 1) ≤ rk D j.val := by
      have := card_le_rank_of_det D hsub hd1
      rw [hc1] at this; exact this
    unfold inc at hinc
    omega

/-- The accepted indices before step `j` are `< j` (no symmetry needed). -/
theorem acc_subset_lead (D : Matrix (Fin k) (Fin k) (ZMod 2)) (j : ℕ) : acc D j ⊆ lead k j := by
  induction j with
  | zero => intro i hi; simp [acc] at hi
  | succ j ih =>
    show accStep D j (acc D j) ⊆ _
    unfold accStep
    split_ifs with h
    · exact h.choose_spec.2.1
    · intro i hi
      have := ih hi
      simp only [lead, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
      omega

theorem choose_congr' {α : Type*} {p q : α → Prop} (h : p = q) (hp : ∃ a, p a)
    (hq : ∃ a, q a) : hp.choose = hq.choose := by
  subst h; rfl

theorem accStep_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ}
    (h : AgreeOn (j + 1) D D') (I : Finset (Fin k)) : accStep D j I = accStep D' j I := by
  have hsub : ∀ S : Finset (Fin k), S ⊆ lead k (j + 1) →
      D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) =
        D'.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k) := by
    intro S hS
    ext a b
    exact h a b (mem_lead (hS a.2)) (mem_lead (hS b.2))
  have hiff : ∀ S : Finset (Fin k), (I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D (j + 1) ∧
      (D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0) ↔
      (I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D' (j + 1) ∧
      (D'.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0) := by
    intro S
    rw [rk_congr h]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rwa [← hsub S h2]⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, by rwa [hsub S h2]⟩
  have hP : (fun S : Finset (Fin k) => I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D (j + 1) ∧
      (D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0) =
      (fun S : Finset (Fin k) => I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D' (j + 1) ∧
      (D'.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0) :=
    funext fun S => propext (hiff S)
  unfold accStep
  by_cases hex : ∃ S : Finset (Fin k), I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D (j + 1) ∧
      (D.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0
  · have hex' : ∃ S : Finset (Fin k), I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D' (j + 1) ∧
        (D'.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0 := by
      obtain ⟨S, hS⟩ := hex; exact ⟨S, (hiff S).1 hS⟩
    rw [dif_pos hex, dif_pos hex']
    exact choose_congr' hP hex hex'
  · have hex' : ¬ ∃ S : Finset (Fin k), I ⊆ S ∧ S ⊆ lead k (j + 1) ∧ S.card = rk D' (j + 1) ∧
        (D'.submatrix (Subtype.val : S → Fin k) (Subtype.val : S → Fin k)).det ≠ 0 := by
      rintro ⟨S, hS⟩; exact hex ⟨S, (hiff S).2 hS⟩
    rw [dif_neg hex, dif_neg hex']

theorem acc_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {j : ℕ} (h : AgreeOn j D D') :
    acc D j = acc D' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show accStep D j (acc D j) = accStep D' j (acc D' j)
    rw [ih (h.mono (Nat.le_succ j))]
    exact accStep_congr h _

/-- Red accepted indices before step `j` (`true` = red). -/
noncomputable def redB (D : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Fin k → Bool) (j : ℕ) : Finset (Fin k) :=
  (acc D j).filter (fun i => c i = true)

/-- Blue accepted indices before step `j`. -/
noncomputable def blueB (D : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Fin k → Bool) (j : ℕ) : Finset (Fin k) :=
  (acc D j).filter (fun i => c i = false)

/-- Step `j` is a trial: `D[j, R] ∉ row span D[B, R]`. -/
def IsTrial (D : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Fin k → Bool) (j : Fin k) : Prop :=
  (fun r : redB D c j => D j r) ∉
    Submodule.span (ZMod 2) (Set.range (fun b : blueB D c j => fun r : redB D c j => D b r))

/-- A success: a trial at which `j` is accepted and colored blue. -/
def IsSucc (D : Matrix (Fin k) (Fin k) (ZMod 2)) (c : Fin k → Bool) (j : Fin k) : Prop :=
  IsTrial D c j ∧ j ∈ acc D (j.val + 1) ∧ c j = false

theorem isTrial_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {c c' : Fin k → Bool} {j : Fin k}
    (hD : AgreeOn j D D') (hrow : ∀ r : Fin k, r < j → D j r = D' j r)
    (hc : ∀ i : Fin k, i < j → c i = c' i) :
    IsTrial D c j ↔ IsTrial D' c' j := by
  have hacc : acc D j = acc D' j := acc_congr hD
  have hR : redB D c j = redB D' c' j := by
    unfold redB
    rw [hacc]
    apply Finset.filter_congr
    intro i hi
    rw [hc i (mem_lead (acc_subset_lead D' j hi))]
  have hB : blueB D c j = blueB D' c' j := by
    unfold blueB
    rw [hacc]
    apply Finset.filter_congr
    intro i hi
    rw [hc i (mem_lead (acc_subset_lead D' j hi))]
  have hlt : ∀ x : Fin k, (x ∈ redB D' c' j ∨ x ∈ blueB D' c' j) → x.val < j := by
    intro x hx
    rcases hx with hx | hx
    · exact mem_lead (acc_subset_lead D' j (Finset.mem_filter.1 hx).1)
    · exact mem_lead (acc_subset_lead D' j (Finset.mem_filter.1 hx).1)
  unfold IsTrial
  rw [hR, hB]
  have e1 : (fun r : ↥(redB D' c' j) => D j r) = (fun r : ↥(redB D' c' j) => D' j r) :=
    funext fun r => hrow r (hlt r (Or.inl r.2))
  have e2 : (fun b : ↥(blueB D' c' j) => fun r : ↥(redB D' c' j) => D b r) =
      (fun b : ↥(blueB D' c' j) => fun r : ↥(redB D' c' j) => D' b r) :=
    funext fun b => funext fun r => hD b r (hlt b (Or.inr b.2)) (hlt r (Or.inl r.2))
  rw [e1, e2]

theorem isSucc_congr {D D' : Matrix (Fin k) (Fin k) (ZMod 2)} {c c' : Fin k → Bool} {j : Fin k}
    (hD : AgreeOn (j.val + 1) D D') (hc : ∀ i : Fin k, i ≤ j → c i = c' i) :
    IsSucc D c j ↔ IsSucc D' c' j := by
  have ht : IsTrial D c j ↔ IsTrial D' c' j :=
    isTrial_congr (hD.mono (Nat.le_succ _)) (fun r hr => hD j r (Nat.lt_succ_self _)
      (Nat.lt_succ_of_lt hr)) (fun i hi => hc i hi.le)
  unfold IsSucc
  rw [ht, acc_congr hD, hc j le_rfl]

end CritFPTAS.Online
