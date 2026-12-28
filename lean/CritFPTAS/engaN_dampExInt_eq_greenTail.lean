import CritFPTAS.engaDefsDamp

/-!
# enga node `dampExInt_eq_greenTail` (Node D-TARGET: damp.md Lemma 1, per neighbour)

Frozen statement: `lean/CritFPTAS/DampQNodes.lean:40`, theorem
`CritFPTAS.DampQ.dampExInt_eq_greenTail` (v1); its type is `P_dampExInt_eq_greenTail`
(`engaDefsDamp.lean:457`). Proved here as `N.dampExInt_eq_greenTail : P_dampExInt_eq_greenTail`
and restated verbatim as `N.dampExInt_eq_greenTail_proof`. It assumes no other node.

Source (damp.md §4.1 Lemma 1, proof step 3): "The map to oriented simple cycles through `v` (with
successor `Y_1`) is bijective. Equivalently, it maps to simple paths `Y_1 → v` of length `ℓ−1 ≥ 2`
in `H`."

## Proof

* **Paths as vertex lists.** `dampPaths P v r w y E` is the finset of lists `[y, …, v]` that are
  simple `H`-paths (`Walks.pl P.GS y v`, `H = G[S]`), with `1 ≤ steps ≤ r`, second vertex `≠ w`,
  and no vertex other than `y` and `v` in `E`.
* **The generalized identity** (`dampExInt_dart`, induction on `r`): for a dart `(w, y)` with
  `H.Adj w y`, `y ∈ E` and `y ≠ v`,
  `exInt (dampInst P n v) j r (dart w y) E = Σ_{l ∈ dampPaths P v r w y E} d^{-(|l|-1)}`.
  - One letter (`dampExInt_succ`, by `rfl`): the summand of letter `ℓ` depends only on the slot
    `P.slots y (some w) ℓ` (`dampTerm_eq`): `0` on a missing slot or a slot outside `S` (dead),
    the absorbed value on `v`, `0` on a hit `z ∈ E`, and the continuation from `dart y z` with
    `E ++ [z]` otherwise.
  - Letters ↔ neighbours (`dampSlot_sum`): by `slot_adj`, `slot_inj`, `slot_cover` the slots in
    `S` are exactly the `H`-neighbours `z ≠ w` of `y` (`dampNb`), each once (the argument of
    `nbrList_spec`).
  - Paths split by their second vertex `z` (`Finset.sum_fiberwise_of_maps_to`): `z = v` gives the
    single path `[y, v]` (`dampPaths_fiber_self`) and the absorbed state has value `1`
    (`dampExInt_absorbed`; for `d = 0` both sides vanish); `z ∈ E` gives no path; otherwise
    `l ↦ l.tail` is a bijection onto `dampPaths P v r y z (E ++ [z])` (`dampPaths_fiber_sum`).
* **Specialization** (`dampPaths_start`): at `w = v`, `y = u`, `E = [u]`, `r = n - 1` the lists
  are exactly the simple paths `u → v` of length `≥ 2`. A path of length `1` has second vertex
  `v = w`. A simple `H`-path lies in `S`, so it has `≤ |S| ≤ n` vertices (`hS` is used here).
  Then `Walks.greenTail_eq_gw` turns the Green tail into the same list sum.

## Reuse

`CritFPTAS` root: `Walks.pl`, `Walks.mem_pl`, `Walks.wd`, `Walks.gw`, `Walks.greenTail_eq_gw`
(`WalksCycleA.lean`), `DirectedProblem.slot_adj`, `slot_inj`, `slot_cover`, `DirectedProblem.GS`;
`engaDefsDamp`/`DampQDefs`: `dampInst`, `dNext`, `dArr`, `dErs`, `dWt`, `dFin`; `EngADefs`:
`exInt`, `hit`. Mathlib/core: `Finset.sum_bij_ne_zero`, `Finset.sum_fiberwise_of_maps_to`,
`Finset.sum_nbij'`, `Rat.cast_sum`, `List.isChain_cons_cons`, `List.getLast?_cons_cons`,
`List.mem_of_getLast?`, `List.toFinset_card_of_nodup`.
-/

namespace CritFPTAS.DampQ.N

open CritFPTAS.EngA Finset

section Paths

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

/-! ### Slots in `S` and the neighbours of `y` -/

/-- The value of a slot: `0` for a missing slot or a vertex outside `S`, else `f z`. -/
noncomputable def dampOptF (S : Finset V) (f : V → ℝ) : Option V → ℝ
  | none => 0
  | some z => if z ∈ S then f z else 0

omit [Fintype V] in
theorem dampOptF_ne_zero {S : Finset V} {f : V → ℝ} {o : Option V} (h : dampOptF S f o ≠ 0) :
    ∃ z, o = some z ∧ z ∈ S ∧ f z ≠ 0 := by
  cases o with
  | none => exact (h rfl).elim
  | some z =>
    by_cases hz : z ∈ S
    · refine ⟨z, rfl, hz, ?_⟩
      simpa [dampOptF, hz] using h
    · simp [dampOptF, hz] at h

/-- The `H`-neighbours `z ≠ w` of `y`. -/
def dampNb (P : DirectedProblem V d) (w y : V) : Finset V :=
  univ.filter (fun z => P.GS.Adj y z ∧ z ≠ w)

theorem mem_dampNb {P : DirectedProblem V d} {w y z : V} :
    z ∈ dampNb P w y ↔ P.GS.Adj y z ∧ z ≠ w := by
  simp [dampNb]

/-- **Letters ↔ neighbours.** The letters from the dart `(w, y)` whose slot lies in `S` are in
bijection with the `H`-neighbours `z ≠ w` of `y` (`slot_adj`, `slot_inj`, `slot_cover`). -/
theorem dampSlot_sum (P : DirectedProblem V d) (w y : V) (hwy : P.GS.Adj w y) (f : V → ℝ) :
    ∑ ℓ : Fin d, dampOptF P.S f (P.slots y (some w) ℓ) = ∑ z ∈ dampNb P w y, f z := by
  refine Finset.sum_bij_ne_zero (fun ℓ _ _ => (P.slots y (some w) ℓ).getD w) ?_ ?_ ?_ ?_
  · intro ℓ _ hne
    obtain ⟨z, hz, hzS, -⟩ := dampOptF_ne_zero hne
    have hadj := P.slot_adj y (some w) ℓ z hz
    rw [hz, Option.getD_some, mem_dampNb]
    exact ⟨⟨hadj.1, hwy.2.2, hzS⟩, fun e => hadj.2 (by rw [e])⟩
  · intro ℓ₁ _ h₁ ℓ₂ _ h₂ he
    obtain ⟨z₁, e₁, -, -⟩ := dampOptF_ne_zero h₁
    obtain ⟨z₂, e₂, -, -⟩ := dampOptF_ne_zero h₂
    rw [e₁, e₂, Option.getD_some, Option.getD_some] at he
    subst he
    exact P.slot_inj y (some w) ℓ₁ ℓ₂ z₁ e₁ e₂
  · intro z hz hfz
    rw [mem_dampNb] at hz
    obtain ⟨ℓ, hℓ⟩ := P.slot_cover y (some w) z hz.1.2.2 hz.1.1
      (fun e => hz.2 (Option.some.inj e).symm) (fun e => by cases e)
      (fun x e => by cases e; exact hwy.1.symm)
    refine ⟨ℓ, mem_univ _, ?_, ?_⟩
    · rw [hℓ]; simpa [dampOptF, hz.1.2.2] using hfz
    · rw [hℓ, Option.getD_some]
  · intro ℓ _ hne
    obtain ⟨z, hz, hzS, -⟩ := dampOptF_ne_zero hne
    rw [hz, Option.getD_some]
    simp [dampOptF, hzS]

/-! ### The automaton -/

variable (P : DirectedProblem V d) (v : V)

omit [Fintype V] in
/-- One letter of `exInt` for the DAMP instance. -/
theorem dampExInt_succ (n j r : ℕ) (u : DSt V) (E : List V) :
    exInt (dampInst P n v) j (r + 1) u E =
      (∑ ℓ : Fin d, (if hit (dArr P v u ℓ) E then 0 else dWt P v j u ℓ) *
          exInt (dampInst P n v) (j + 1) r (dNext P v u ℓ) (E ++ dErs P v u ℓ)) / (d : ℚ) :=
  rfl

omit [Fintype V] in
/-- The absorbing state keeps weight `1` (for `d > 0`). -/
theorem dampExInt_absorbed (hd : 0 < d) (n : ℕ) :
    ∀ (r j : ℕ) (E : List V), exInt (dampInst P n v) j r .absorbed E = 1
  | 0, _, _ => rfl
  | r + 1, j, E => by
    rw [dampExInt_succ]
    simp only [dArr, hit, dWt, dNext, dErs, Bool.false_eq_true, if_false, List.append_nil,
      dampExInt_absorbed hd n r (j + 1) E, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp

/-- The continuation value after the slot `z` (from the dart `(·, y)`). -/
noncomputable def dampG (n j r : ℕ) (y : V) (E : List V) (z : V) : ℝ :=
  if z = v then (exInt (dampInst P n v) (j + 1) r .absorbed E : ℝ)
  else if z ∈ E then 0 else (exInt (dampInst P n v) (j + 1) r (.dart y z) (E ++ [z]) : ℝ)

omit [Fintype V] in
/-- The summand of one letter from the dart `(w, y)` is a function of its slot. -/
theorem dampTerm_eq (n j r : ℕ) (w y : V) (E : List V) (ℓ : Fin d) :
    (((if hit (dArr P v (.dart w y) ℓ) E then 0 else dWt P v j (.dart w y) ℓ) *
        exInt (dampInst P n v) (j + 1) r (dNext P v (.dart w y) ℓ)
          (E ++ dErs P v (.dart w y) ℓ) : ℚ) : ℝ) =
      dampOptF P.S (dampG P v n j r y E) (P.slots y (some w) ℓ) := by
  rcases h : P.slots y (some w) ℓ with _ | z
  · simp [dArr, dWt, dNext, dErs, h, hit, dampOptF]
  · by_cases hz : z ∈ P.S
    · by_cases hzv : z = v
      · subst hzv
        simp [dArr, dWt, dNext, dErs, h, hz, hit, dampOptF, dampG]
      · by_cases hzE : z ∈ E
        · simp [dArr, dNext, dErs, h, hz, hzv, hzE, hit, dampOptF, dampG]
        · simp [dArr, dWt, dNext, dErs, h, hz, hzv, hzE, hit, dampOptF, dampG]
    · simp [dArr, dWt, dNext, dErs, h, hz, hit, dampOptF]

/-! ### Paths as vertex lists -/

/-- The simple `H`-paths `[y, …, v]` counted from the dart `(w, y)` with forbidden list `E` and
`r` letters: `1 ≤ steps ≤ r`, second vertex `≠ w`, no vertex other than `y`, `v` in `E`. -/
noncomputable def dampPaths (r : ℕ) (w y : V) (E : List V) : Finset (List V) :=
  (Walks.pl P.GS y v).filter (fun l => l.length ≤ r + 1 ∧ 2 ≤ l.length ∧ l.getD 1 y ≠ w ∧
    ∀ t ∈ l, t ≠ y → t ≠ v → t ∉ E)

theorem mem_dampPaths {r : ℕ} {w y : V} {E : List V} {l : List V} :
    l ∈ dampPaths P v r w y E ↔
      (l.head? = some y ∧ l.getLast? = some v ∧ l.Nodup ∧ l.IsChain P.GS.Adj) ∧
        (l.length ≤ r + 1 ∧ 2 ≤ l.length ∧ l.getD 1 y ≠ w ∧ ∀ t ∈ l, t ≠ y → t ≠ v → t ∉ E) := by
  rw [dampPaths, mem_filter, Walks.mem_pl]

omit [Fintype V] [DecidableEq V] in
theorem damp_eq_cons_cons {l : List V} {y : V} (h1 : l.head? = some y) (h2 : 2 ≤ l.length) :
    ∃ a rest, l = y :: a :: rest := by
  rcases l with _ | ⟨b, _ | ⟨a, rest⟩⟩
  · simp at h1
  · simp at h2
  · simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    exact ⟨a, rest, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- In a list `a :: rest` with `rest ≠ []`, the last vertex lies in `rest`. -/
theorem damp_last_mem {a v : V} {rest : List V} (hr : rest ≠ [])
    (h : (a :: rest).getLast? = some v) : v ∈ rest := by
  rcases rest with _ | ⟨b, rest⟩
  · exact absurd rfl hr
  · rw [List.getLast?_cons_cons] at h
    exact List.mem_of_getLast? h

omit [Fintype V] in
/-- Every vertex of an `H`-chain with at least two vertices lies in `S`. -/
theorem damp_mem_S_of_chain : ∀ (l : List V) (a : V), List.IsChain P.GS.Adj (a :: l) → l ≠ [] →
    ∀ t ∈ a :: l, t ∈ P.S
  | [], _, _, h, _, _ => absurd rfl h
  | b :: l, a, hc, _, t, ht => by
    rw [List.isChain_cons_cons] at hc
    rcases List.mem_cons.1 ht with rfl | ht
    · exact hc.1.2.1
    · rcases l with _ | ⟨c, l⟩
      · rw [List.mem_singleton] at ht
        subst ht
        exact hc.1.2.2
      · exact damp_mem_S_of_chain (c :: l) b hc.2 (by simp) t ht

/-- The fibre of the second vertex `v`: the single path `[y, v]`. -/
theorem dampPaths_fiber_self (r : ℕ) (w y : V) (E : List V) (hyv : y ≠ v)
    (hv : v ∈ dampNb P w y) :
    (dampPaths P v (r + 1) w y E).filter (fun l => l.getD 1 y = v) = {[y, v]} := by
  rw [mem_dampNb] at hv
  ext l
  rw [mem_filter, mem_dampPaths, mem_singleton]
  constructor
  · rintro ⟨⟨⟨h1, h2, h3, -⟩, -, h6, -, -⟩, h9⟩
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h9
    subst h9
    rcases rest with _ | ⟨b, rest⟩
    · rfl
    · exfalso
      rw [List.getLast?_cons_cons] at h2
      have hmem := damp_last_mem (by simp) h2
      exact (List.nodup_cons.1 (List.nodup_cons.1 h3).2).1 hmem
  · rintro rfl
    refine ⟨⟨⟨rfl, rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp [hyv]
    · simpa using hv.1
    · simp
    · simp
    · simpa using hv.2
    · intro t ht h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact absurd rfl h1
      · exact absurd rfl h2
    · simp

/-- The fibre of a hit second vertex `z ∈ E` is empty. -/
theorem dampPaths_fiber_hit (r : ℕ) (w y z : V) (E : List V) (hyz : P.GS.Adj y z) (hzv : z ≠ v)
    (hzE : z ∈ E) : ∑ l ∈ (dampPaths P v (r + 1) w y E).filter (fun l => l.getD 1 y = z),
      Walks.wd d l = 0 := by
  refine Finset.sum_eq_zero fun l hl => ?_
  exfalso
  rw [mem_filter, mem_dampPaths] at hl
  obtain ⟨⟨⟨h1, -, -, -⟩, -, h6, -, h8⟩, h9⟩ := hl
  obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h9
  subst h9
  exact h8 a (by simp) (P.GS.ne_of_adj hyz).symm hzv hzE

/-- The fibre of a fresh second vertex `z ∉ E`, `z ≠ v`: `l ↦ l.tail` is a bijection onto the
paths from the dart `(y, z)` with `E ++ [z]`, and each step costs `d⁻¹`. -/
theorem dampPaths_fiber_sum (r : ℕ) (w y z : V) (E : List V) (hyE : y ∈ E) (hyv : y ≠ v)
    (hz : z ∈ dampNb P w y) (hzv : z ≠ v) (hzE : z ∉ E) :
    ∑ l ∈ (dampPaths P v (r + 1) w y E).filter (fun l => l.getD 1 y = z), Walks.wd d l =
      ∑ l ∈ dampPaths P v r y z (E ++ [z]), (d : ℝ)⁻¹ * Walks.wd d l := by
  rw [mem_dampNb] at hz
  have hyz : y ≠ z := P.GS.ne_of_adj hz.1
  refine Finset.sum_nbij' List.tail (List.cons y) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [mem_filter, mem_dampPaths] at hl
    rw [mem_dampPaths]
    obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5, h6, -, h8⟩, h9⟩ := hl
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h9
    subst h9
    have hrest : rest ≠ [] := by
      rintro rfl
      simp at h2
      exact hzv h2
    have hy : y ∉ a :: rest := (List.nodup_cons.1 h3).1
    simp only [List.tail_cons]
    refine ⟨⟨by simp, by rwa [List.getLast?_cons_cons] at h2, (List.nodup_cons.1 h3).2,
      (List.isChain_cons_cons.1 h4).2⟩, by simp at h5 ⊢; omega, ?_, ?_, ?_⟩
    · rcases rest with _ | ⟨b, rest⟩
      · exact absurd rfl hrest
      · simp
    · rcases rest with _ | ⟨b, rest⟩
      · exact absurd rfl hrest
      · simp only [List.getD_cons_succ, List.getD_cons_zero]
        intro e
        exact hy (by rw [← e]; simp)
    · intro t ht hta htv
      rw [List.mem_append, List.mem_singleton, not_or]
      refine ⟨h8 t (List.mem_cons_of_mem _ ht) ?_ htv, hta⟩
      rintro rfl
      exact hy ht
  · intro l hl
    rw [mem_dampPaths] at hl
    rw [mem_filter, mem_dampPaths]
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, -, h8⟩ := hl
    obtain ⟨b, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    have hy : y ∉ z :: b :: rest := by
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact hyz e
      · by_cases hyv' : y = v
        · exact hyv hyv'
        · have := h8 y (List.mem_cons_of_mem _ hm) hyz hyv
          exact this (List.mem_append_left _ hyE)
    refine ⟨⟨⟨by simp, by rwa [List.getLast?_cons_cons], List.nodup_cons.2 ⟨hy, h3⟩,
      List.isChain_cons_cons.2 ⟨hz.1, h4⟩⟩, by simp at h5 ⊢; omega, by simp, ?_, ?_⟩, ?_⟩
    · simpa using hz.2
    · intro t ht hty htv
      rcases List.mem_cons.1 ht with e | ht
      · exact absurd e hty
      · rcases List.mem_cons.1 ht with e | ht'
        · rw [e]; exact hzE
        · have hne : t ≠ z := by
            intro e
            exact (List.nodup_cons.1 h3).1 (e ▸ ht')
          have := h8 t ht hne htv
          exact fun hE => this (List.mem_append_left _ hE)
    · simp
  · intro l hl
    rw [mem_filter, mem_dampPaths] at hl
    obtain ⟨⟨⟨h1, -, -, -⟩, -, h6, -, -⟩, -⟩ := hl
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    rfl
  · intro l _
    rfl
  · intro l hl
    rw [mem_filter, mem_dampPaths] at hl
    obtain ⟨⟨⟨h1, -, -, -⟩, -, h6, -, -⟩, -⟩ := hl
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    simp only [Walks.wd, List.tail_cons, List.length_cons]
    rw [show rest.length + 1 + 1 - 1 = (rest.length + 1 - 1) + 1 by omega, pow_succ]
    ring

/-! ### The generalized identity -/

/-- **The generalized identity** (induction on `r`): from a dart `(w, y)` with `H.Adj w y`,
`y ∈ E` and `y ≠ v`, the exact integral of the DAMP automaton over `r` letters is the sum of
`d^{-steps}` over the simple `H`-paths `y → v` with `≤ r` steps, second vertex `≠ w`, avoiding
`E` off `y`. -/
theorem dampExInt_dart (n : ℕ) : ∀ (r j : ℕ) (w y : V) (E : List V), P.GS.Adj w y → y ∈ E →
    y ≠ v → (exInt (dampInst P n v) j r (.dart w y) E : ℝ) =
      ∑ l ∈ dampPaths P v r w y E, Walks.wd d l
  | 0, j, w, y, E, _, _, _ => by
    rw [show exInt (dampInst P n v) j 0 (.dart w y) E = 0 from rfl, Rat.cast_zero]
    refine (Finset.sum_eq_zero fun l hl => ?_).symm
    rw [mem_dampPaths] at hl
    omega
  | r + 1, j, w, y, E, hwy, hyE, hyv => by
    rw [dampExInt_succ, Rat.cast_div, Rat.cast_sum]
    simp only [dampTerm_eq]
    rw [dampSlot_sum P w y hwy, Rat.cast_natCast]
    have hmaps : ∀ l ∈ dampPaths P v (r + 1) w y E, l.getD 1 y ∈ dampNb P w y := by
      intro l hl
      rw [mem_dampPaths] at hl
      obtain ⟨⟨h1, -, -, h4⟩, -, h6, h7, -⟩ := hl
      obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h7 ⊢
      rw [mem_dampNb]
      exact ⟨(List.isChain_cons_cons.1 h4).1, h7⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    by_cases hzv : z = v
    · subst hzv
      rw [dampPaths_fiber_self P z r w y E hyv hz, Finset.sum_singleton]
      simp only [dampG, if_true, Walks.wd]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd; simp
      · rw [dampExInt_absorbed P z hd n r (j + 1) E]
        simp
    · by_cases hzE : z ∈ E
      · rw [dampPaths_fiber_hit P v r w y z E (mem_dampNb.1 hz).1 hzv hzE]
        simp [dampG, hzv, hzE]
      · rw [dampPaths_fiber_sum P v r w y z E hyE hyv hz hzv hzE, ← Finset.mul_sum]
        simp only [dampG, hzv, hzE, if_false]
        rw [dampExInt_dart n r (j + 1) y z (E ++ [z]) (mem_dampNb.1 hz).1 (by simp) hzv]
        ring

/-- **Specialization:** at the dart `(v, u)` with `E = [u]` and `n − 1` letters, the counted
paths are the simple `H`-paths `u → v` of length `≥ 2` (`|S| ≤ n` bounds every simple path). -/
theorem dampPaths_start (n : ℕ) (u : V) (hS : P.S.card ≤ n) :
    dampPaths P v (n - 1) v u [u] =
      (Walks.pl P.GS u v).filter (fun l => 2 ≤ l.length - 1) := by
  ext l
  rw [mem_dampPaths, mem_filter, Walks.mem_pl]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, -, h6, h7, -⟩
    refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 h6
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h7
    rcases rest with _ | ⟨b, rest⟩
    · simp at h2
      exact absurd h2 h7
    · simp
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    obtain ⟨a, rest, rfl⟩ := damp_eq_cons_cons h1 (by omega)
    have hrest : rest ≠ [] := by
      rintro rfl
      simp at h5
    have hS' : (u :: a :: rest).length ≤ P.S.card := by
      rw [← List.toFinset_card_of_nodup h3]
      refine Finset.card_le_card fun t ht => ?_
      exact damp_mem_S_of_chain P (a :: rest) u h4 (by simp) t (List.mem_toFinset.1 ht)
    refine ⟨⟨h1, h2, h3, h4⟩, by omega, by simp, ?_, ?_⟩
    · simp only [List.getD_cons_succ, List.getD_cons_zero]
      intro e
      subst e
      rw [List.getLast?_cons_cons] at h2
      exact (List.nodup_cons.1 (List.nodup_cons.1 h3).2).1 (damp_last_mem hrest h2)
    · intro t _ htu _
      simpa using htu

end Paths

/-- **Node D-TARGET** (`dampExInt_eq_greenTail`), as the statement proposition. -/
theorem dampExInt_eq_greenTail : P_dampExInt_eq_greenTail := by
  intro V _ _ d P n v u hS hu
  have huv : u ≠ v := (P.GS.ne_of_adj hu).symm
  rw [dampExInt_dart P v n (n - 1) 0 v u [u] hu (List.mem_singleton_self u) huv,
    Walks.greenTail_eq_gw, Walks.gw, dampPaths_start P v n u hS]

/-- **Node D-TARGET (damp.md Lemma 1, per neighbour).** damp.md §4.1 Lemma 1: "`R(v) = … =
(2d/(d+1)) D(v)`. In Lean form, `D(v) = ½ Σ_{u∼v} d^{-1} greenTail(H,d,2,u,v) = ((d+1)/(2d))R(v)`";
proof step 3: "The map to oriented simple cycles through `v` (with successor `Y_1`) is bijective.
Equivalently, it maps to simple paths `Y_1 → v` of length `ℓ−1 ≥ 2` in `H`." Here: the absorbed
mass of the DAMP automaton started at the dart `(v,u)` with `E = [u]`, after `n − 1` letters, is
the Green tail of simple `H`-paths `u → v` of length `≥ 2` (they have length `≤ |S| − 1 ≤ n − 1`).
(The frozen statement of `DampQNodes.lean:40`, verbatim.) -/
theorem dampExInt_eq_greenTail_proof {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (n : ℕ) (v u : V) (hS : P.S.card ≤ n)
    (hu : P.GS.Adj v u) :
    (exInt (dampInst P n v) 0 (n - 1) (.dart v u) [u] : ℝ) = Walks.greenTail P.GS d 2 u v :=
  dampExInt_eq_greenTail P n v u hS hu

end CritFPTAS.DampQ.N
