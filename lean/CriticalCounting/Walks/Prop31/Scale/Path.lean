import CriticalCounting.Walks.Prop31.Scale.Acc
import CriticalCounting.Walks.Prop31.Geom.Words
import CriticalCounting.HardCore.Walk.Bridge

/-!
# Walks/Prop31/Scale/Path: live words are simple paths; the interfaces I-51 and I-41

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4
(`paper/critical-counting-walks.tex`, "The estimate on erasures", "One scale"):

> We also use the fact, proved in Lemma 5.1, that a nominal path stopped before a repeat or death
> has `b(A) ≤ P₀` except on mass `e^{-L⁴}`.
>
> **Lemma 4.1 (Mixed erasures).** Fix `P`. Let `m ≤ 2(n+2)` independent words from fixed starts
> be internally live, with laws of density at most `e^{2L²}` against the nominal walk. Suppose each
> word has `b(A_j) ≤ P`, the expected lists satisfy `b(Σ_j E A_j) ≤ P`, and `D` contains the
> initial predecessors with `b(D) ≤ P`. [...] Then `Σ_{|Q|=R} E|∂_Q f_D(∅)|² ≤ P^R`.

Blueprint `B1-sec4.md` §3 (I-41, I-51) with review `R-B1-review.md` (MINOR 3, 5, 6).

## Results

* `nomW_drt`: L3's nominal chain `Geom.nomW` of a word whose darts are all present ends at the
  dart `drt … t`, its vertex list consists of the predecessor and the visited vertices, its list
  weight `Geom.nbW` is `nbhdList`, and it is `Nodup` when the vertices are pairwise distinct.
* `simpleAlive_of_live`: a word live from `⟨S, x, ι⟩` (with predecessor `q ∉ S`) is simple-alive
  in `insert q S` (L3's `Geom.SimpleAlive`), and `nbW (nomPath …) = nbhdList`.
* `I51 d`: the path bound in the form §4 uses, stated with L3's objects (`Geom.SimpleAlive`,
  `Geom.nomPath`, `Geom.nbW`, `green (Geom.onSet G S)`); **`i51 : 2 ≤ d → I51 d`** (discharged by
  L3's `pathBound_words_I51`, with `C₀ = max 2 (3 pathConst d + cmax d)`, `K₀ = 5`).
* `I41At d U ch Kh C₄ K₄`: Lemma 4.1 in the exact form §4 uses (B1 §3, I-41) for given constants,
  lists in L3's form; `I41 d U := ∀ ch Kh, 0 < ch → ∃ C₄ K₄, 0 < C₄ ∧ I41At d U ch Kh C₄ K₄`.
  A hypothesis (to be discharged by the lanes proving Lemma 4.1).

## Deviations
* `I51`, `I41` assume `PortInj P` (R-B1 MINOR 3; harmless: every directed query of the paper has it).
* `I51` quantifies over real `L` (as L3 proves it); `I41` over natural `L` (it is also the order `R`).
* `I41` allows absent directed sites (B1 P2; the reduction to the paper's lemma is R-B1 MINOR 5,
  for the lane proving Lemma 4.1).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Scale

open Finset CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Top
open CriticalCounting.HardCore.Walk CriticalCounting.HardCore.Geometry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- The (optional) vertex at position `i`. -/
abbrev vtx (β : Option (Dart V d)) {ℓ : ℕ} (v : Word d ℓ) (i : ℕ) : Option V :=
  (drt P β v i).map Prod.fst

lemma nbW_cons (a : V) (l : List V) (z : V) :
    Geom.nbW G (a :: l) z = indS (nbhd G a) z + Geom.nbW G l z := by
  unfold Geom.nbW indS
  simp only [List.countP_cons, decide_eq_true_eq, Nat.cast_add]
  split_ifs <;> simp [add_comm]

lemma nbW_nil (z : V) : Geom.nbW G [] z = 0 := by simp [Geom.nbW]

/-- L3's nominal chain of a word with all darts present. -/
theorem nomW_drt (x : V) (ι : Fin (d + 1)) (q : V) (hq : P.nbr x ι = some q) :
    ∀ (t : ℕ) (w : Word d t) (y : Dart V d), drt P (some (x, ι)) w t = some y →
    ∃ l, Geom.nomW P x ι q t w = some (y, l) ∧
      (∀ v, v ∈ l ↔ v = q ∨ ∃ i, i ≤ t ∧ vtx P (some (x, ι)) w i = some v) ∧
      (∀ z, Geom.nbW G l z = nbhdList P (x, ι) w z) ∧
      (∀ v ∈ l.take t, ∃ i, 1 ≤ i ∧ i ≤ t ∧ vtx P (some (x, ι)) w i = some v) ∧
      ((∀ i j, i ≤ t → j ≤ t → i ≠ j → vtx P (some (x, ι)) w i ≠ vtx P (some (x, ι)) w j) →
        (∀ i, i ≤ t → vtx P (some (x, ι)) w i ≠ some q) → l.Nodup) := by
  intro t
  induction t with
  | zero =>
    intro w y hy
    simp only [drt_zero, Option.some.injEq] at hy
    subst hy
    refine ⟨[x, q], rfl, fun v => ?_, fun z => ?_, by simp, fun hdist hq' => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, nonpos_iff_eq_zero, exists_eq_left,
        vtx, drt_zero, Option.map_some, Option.some.injEq]
      tauto
    · rw [nbW_cons, nbW_cons, nbW_nil]
      simp [nbhdList, hq, nbO]
      ring
    · have hxq : x ≠ q := fun h => hq' 0 le_rfl (by simp [vtx, h])
      simp [hxq]
  | succ t ih =>
    intro w y hy
    set k := w (Fin.last t)
    have hag : ∀ j, j ≤ t → drt P (some (x, ι)) w j = drt P (some (x, ι)) (Fin.init w) j :=
      fun j hj => drt_congr P _ j (by omega) hj fun _ _ _ _ => rfl
    have hvtx : ∀ j, j ≤ t → vtx P (some (x, ι)) w j = vtx P (some (x, ι)) (Fin.init w) j :=
      fun j hj => by simp only [vtx, hag j hj]
    have hsucc : drt P (some (x, ι)) w (t + 1) = nstep P (drt P (some (x, ι)) w t) k :=
      drt_succ P _ w (Nat.lt_succ_self t)
    rcases h0w : drt P (some (x, ι)) w t with _ | y₀
    · rw [hsucc, h0w] at hy; cases hy
    · have h0 : drt P (some (x, ι)) (Fin.init w) t = some y₀ := (hag t le_rfl) ▸ h0w
      obtain ⟨l₀, hl₀, hmem, hnb, htake, hnd⟩ := ih (Fin.init w) y₀ h0
      rw [hsucc, h0w] at hy
      simp only [nstep, Sample.nom, Option.map_eq_some_iff] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      have hvt : vtx P (some (x, ι)) w (t + 1) = some c := by
        simp only [vtx, hsucc, h0w]
        simp [nstep, Sample.nom, hc]
      refine ⟨c :: l₀, ?_, fun v => ?_, fun z => ?_, fun v hv => ?_, fun hdist hq' => ?_⟩
      · simp only [Geom.nomW, hl₀, Option.bind_some]
        rw [show w (Fin.last t) = k from rfl, hc]; rfl
      · rw [List.mem_cons, hmem]
        constructor
        · rintro (rfl | rfl | ⟨i, hi, hiv⟩)
          · exact Or.inr ⟨t + 1, le_rfl, hvt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨i, by omega, (hvtx i hi).trans hiv⟩
        · rintro (rfl | ⟨i, hi, hiv⟩)
          · exact Or.inr (Or.inl rfl)
          · rcases Nat.lt_or_ge i (t + 1) with h | h
            · exact Or.inr (Or.inr ⟨i, by omega, (hvtx i (by omega)).symm.trans hiv⟩)
            · obtain rfl : i = t + 1 := by omega
              rw [hvt] at hiv; exact Or.inl (Option.some.inj hiv).symm
      · rw [nbW_cons, hnb]
        simp only [nbhdList]
        rw [sum_range_succ _ (t + 1)]
        have : ∑ i ∈ range (t + 1), nbO G ((drt P (some (x, ι)) (Fin.init w) i).map Prod.fst) z =
            ∑ i ∈ range (t + 1), nbO G ((drt P (some (x, ι)) w i).map Prod.fst) z :=
          sum_congr rfl fun i hi => by rw [hag i (by simp at hi; omega)]
        rw [this]
        have hv' : (drt P (some (x, ι)) w (t + 1)).map Prod.fst = some c := hvt
        rw [hv']
        simp only [nbO]
        ring
      · rw [List.take_succ_cons, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact ⟨t + 1, by omega, le_rfl, hvt⟩
        · obtain ⟨i, h1, h2, h3⟩ := htake v hv
          exact ⟨i, h1, by omega, (hvtx i h2).trans h3⟩
      · refine List.nodup_cons.2 ⟨fun hc' => ?_, hnd (fun i j hi hj hij => ?_) (fun i hi => ?_)⟩
        · rcases (hmem c).1 hc' with rfl | ⟨i, hi, hiv⟩
          · exact hq' (t + 1) le_rfl hvt
          · exact hdist i (t + 1) (by omega) le_rfl (by omega) ((hvtx i hi).trans (hiv.trans hvt.symm))
        · rw [← hvtx i hi, ← hvtx j hj]; exact hdist i j (by omega) (by omega) hij
        · rw [← hvtx i hi]; exact hq' i (by omega)

/-- Vertices of a live word are pairwise distinct (each arrival avoids all earlier erasures, and
each departure erases its own vertex). -/
lemma Live.vtx_ne {S : Finset V} {β : Option (Dart V d)} {t : ℕ} {w : Word d t}
    (h : Live P S β w) {i j : ℕ} (hij : i < j) (hj : j ≤ t)
    (hi : (vtx P β w i).isSome) : vtx P β w i ≠ vtx P β w j := by
  obtain ⟨y, hy, -, hyE⟩ := h (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hy hyE
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hi
  intro he
  rw [he, vtx, hy] at hz
  simp only [Option.map_some, Option.some.injEq] at hz
  apply hyE
  rw [mem_erUp]
  refine ⟨i, hij, ?_⟩
  rw [stepEr_of_lt P β w (by omega)]
  rcases hd : drt P β w i with _ | b
  · simp [vtx, hd] at hi
  · have : (vtx P β w i) = some b.1 := by simp [vtx, hd]
    rw [he, vtx, hy] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [this]
    exact mem_er_self P b _

/-- A word live from `⟨S, x, ι⟩`, with the predecessor `q ∉ S` and `x ∈ S`, is simple-alive in
`insert q S`, and its L3 list weight is `nbhdList`. -/
theorem simpleAlive_of_live {S : Finset V} {x : V} {ι : Fin (d + 1)} {q : V}
    (hq : P.nbr x ι = some q) (hx : x ∈ S) (hqS : q ∉ S) {t : ℕ} {w : Word d t}
    (hw : Live P S (some (x, ι)) w) :
    Geom.SimpleAlive P x ι q (insert q S) t w ∧
      ∀ z, Geom.nbW G (Geom.nomPath P x ι q t w) z = nbhdList P (x, ι) w z := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (Live.drt_isSome P hw t)
  obtain ⟨l, hl, hmem, hnb, htake, hnd⟩ := nomW_drt P x ι q hq t w y hy
  have hpath : Geom.nomPath P x ι q t w = l := by simp [Geom.nomPath, hl]
  -- every vertex at a position `≤ t` lies in `S`
  have hinS : ∀ i, i ≤ t → ∃ v, vtx P (some (x, ι)) w i = some v ∧ v ∈ S := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact ⟨x, rfl, hx⟩
    · obtain ⟨b, hb, hbS, -⟩ := hw (i - 1) (by omega)
      rw [show i - 1 + 1 = i by omega] at hb
      exact ⟨b.1, by simp [vtx, hb], hbS⟩
  refine ⟨⟨by rw [hl]; rfl, ?_, ?_⟩, fun z => by rw [hpath, hnb]⟩
  · rw [hpath]
    refine hnd (fun i j hi hj hij => ?_) (fun i hi h => ?_)
    · obtain ⟨vi, hvi, -⟩ := hinS i hi
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact Live.vtx_ne P hw h hj (by rw [hvi]; rfl)
      · obtain ⟨vj, hvj, -⟩ := hinS j hj
        exact (Live.vtx_ne P hw h hi (by rw [hvj]; rfl)).symm
    · obtain ⟨v, hv, hvS⟩ := hinS i hi
      rw [hv, Option.some.injEq] at h
      exact hqS (h ▸ hvS)
  · rw [hpath]
    intro v hv
    obtain ⟨i, -, hi, hiv⟩ := htake v hv
    obtain ⟨v', hv', hv'S⟩ := hinS i hi
    rw [hiv, Option.some.injEq] at hv'
    exact mem_insert_of_mem (hv' ▸ hv'S)

/-- On words with all darts present, L3's list weight is `nbhdList`. -/
lemma nbW_nomPath_eq {x : V} {ι : Fin (d + 1)} {q : V} (hq : P.nbr x ι = some q) {t : ℕ}
    {w : Word d t} (hw : (drt P (some (x, ι)) w t).isSome) (z : V) :
    Geom.nbW G (Geom.nomPath P x ι q t w) z = nbhdList P (x, ι) w z := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hw
  obtain ⟨l, hl, -, hnb, -⟩ := nomW_drt P x ι q hq t w y hy
  have hpath : Geom.nomPath P x ι q t w = l := by simp [Geom.nomPath, hl]
  rw [hpath, hnb]

/-! ### The interfaces -/

open scoped Classical in
/-- **I-51** (B1 §3, with R-B1 MINOR 3, 6): the path bound of Lemma 5.1 in the form §4 uses,
stated with L3's objects: the uniform mass of the simple-alive words whose list `A` has
`b_S(A) > C₀ L^{K₀}` is at most `e^{-L⁴}`. -/
def I51 (d : ℕ) : Prop :=
  ∃ (C₀ : ℝ) (K₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (P : PortNumbering G d), PortInj P →
    ∀ (x : V) (ι : Fin (d + 1)) (q : V) (S : Finset V), P.nbr x ι = some q → x ∈ S →
    ∀ L : ℝ, C₀ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L → ∀ t : ℕ,
      ((d : ℝ) ^ t)⁻¹ * ((univ.filter fun w : Fin t → Fin d =>
        Geom.SimpleAlive P x ι q S t w ∧ ∃ y ∈ S, C₀ * L ^ K₀ <
          ∑ z, green (Geom.onSet G S) d y z * Geom.nbW G (Geom.nomPath P x ι q t w) z).card : ℝ) ≤
        Real.exp (-(L ^ 4))

/-- **I-51 holds** (L3's `pathBound_words_I51`). -/
theorem i51 (hd : 2 ≤ d) : I51 d := by
  classical
  refine ⟨max 2 (3 * Geom.pathConst d + Geom.cmax d), 5, ?_⟩
  intro V _ _ G _ P hP x ι q S hq hx L hL t
  have hlog : 0 ≤ Real.log ((Fintype.card V : ℝ) + 2) :=
    Real.log_nonneg (by have := (Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _); linarith)
  have hL2 : 2 + Real.log ((Fintype.card V : ℝ) + 2) ≤ L :=
    le_trans (by linarith [le_max_left (2 : ℝ) (3 * Geom.pathConst d + Geom.cmax d)]) hL
  have hL0 : 0 ≤ L := by linarith
  have h := Geom.pathBound_words_I51 (P := P) (x := x) (ι := ι) (q := q) hd
    (degree_le_of_portNumbering P) hP hq hx hL2 t
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Nat.cast_le.2 (card_le_card fun w hw => ?_)
  rw [mem_filter] at hw ⊢
  obtain ⟨-, hSA, y, hyS, hy⟩ := hw
  refine ⟨mem_univ _, hSA, y, hyS, lt_of_le_of_lt ?_ hy⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **I-41** (B1 §3): Lemma 4.1 (Mixed erasures) in the exact form §4 uses.  For every hypothesis
polynomial `ch L^{Kh}` there are `C₄ > 0, K₄` such that for every instance with injective ports,
every current set `S`, every `L ≥ C₄ + log(n+2)`, every family of `m ≤ 2(n+2)` independent words
(law `ρ`, a product of probability vectors on `Word d (ℓ j)`; start darts `σ j` with predecessors
`q j`; `ℓ j ≥ 1`) which on the support are internally live from `⟨S \ {q j}, σ j⟩` with start in
`S \ {q j}`, have density `≤ e^{2L²}` against the nominal walk, lists with `b_S ≤ ch L^{Kh}`, and
expected lists with `b_S(Σ_j E A_j) ≤ ch L^{Kh}`; for every `D ∋ q j` with `b_S(D) ≤ ch L^{Kh}`,
every `d` directed sites (absent, or `(c_i, X_i)` with `|X_i| ≤ d` and a neighbour of `c_i` in
`X_i`), and every `f` analytic on `U` and bounded by one there:
`Σ_{|Q| = L} E |Σ_{I ⊆ Q} (−1)^{|Q∖I|} f(ϒ(D ∪ ⋃_{j ∈ I} wErase_j))|² ≤ (C₄ L^{K₄})^L`.
`I41At d U ch Kh C₄ K₄` is this statement for given constants. -/
def I41At (d : ℕ) (U : Set (Fin d → ℂ)) (ch : ℝ) (Kh : ℕ) (C₄ : ℝ) (K₄ : ℕ) : Prop :=
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : PortNumbering G d), PortInj P →
    ∀ (S : Finset V) (L : ℕ), C₄ + Real.log ((Fintype.card V : ℝ) + 2) ≤ L →
    ∀ (m : ℕ), m ≤ 2 * (Fintype.card V + 2) →
    ∀ (ℓ : Fin m → ℕ) (σ : Fin m → Dart V d) (q : Fin m → V)
      (ρ : Anova.PW (fun j => Word d (ℓ j))),
      (∀ j, P.nbr (σ j).1 (σ j).2 = some (q j)) → (∀ j, 1 ≤ ℓ j) →
      (∀ j v, ρ.p j v ≠ 0 → (σ j).1 ∈ S ∧ (σ j).1 ≠ q j ∧
          (P.runF ⟨S.erase (q j), (σ j).1, (σ j).2⟩ (ℓ j) v).isSome) →
      (∀ j v, ρ.p j v ≤ Real.exp (2 * (L : ℝ) ^ 2) * ((d : ℝ)⁻¹) ^ (ℓ j)) →
      (∀ j v, ρ.p j v ≠ 0 → AccLe G d S
        (Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v)) (ch * (L : ℝ) ^ Kh)) →
      AccLe G d S (fun z => ∑ j, ∑ v, ρ.p j v *
        Geom.nbW G (Geom.nomPath P (σ j).1 (σ j).2 (q j) (ℓ j) v) z) (ch * (L : ℝ) ^ Kh) →
    ∀ (D : Finset V), (∀ j, q j ∈ D) → AccLe G d S (indS D) (ch * (L : ℝ) ^ Kh) →
    ∀ (site : Fin d → Option (V × Finset V)),
      (∀ i c X, site i = some (c, X) → X.card ≤ d ∧ ∃ y ∈ X, G.Adj c y) →
    ∀ f : (Fin d → ℂ) → ℂ, DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ 1) →
      ∑ Q ∈ powersetCard L (univ : Finset (Fin m)),
        ρ.E (fun ω => Complex.normSq (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card *
          f (ofRealVec (siteAng G S site (D ∪ I.biUnion fun j => wErase P (some (σ j)) (ω j)))))) ≤
        (C₄ * (L : ℝ) ^ K₄) ^ L

/-- **I-41** (B1 §3): for every hypothesis polynomial `ch L^{Kh}` (`ch > 0`) there are `C₄ > 0`,
`K₄` with `I41At d U ch Kh C₄ K₄`. -/
def I41 (d : ℕ) (U : Set (Fin d → ℂ)) : Prop :=
  ∀ (ch : ℝ) (Kh : ℕ), 0 < ch → ∃ (C₄ : ℝ) (K₄ : ℕ), 0 < C₄ ∧ I41At d U ch Kh C₄ K₄

end CriticalCounting.Walks.Prop31.Scale
