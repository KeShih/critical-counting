import CritFPTAS.ConcreteCA1Defs
import CritFPTAS.ConcreteCA1L_K
import CritFPTAS.SCWordsFinal

/-!
# CA-1 node W4: the working system of a word, its formal configurations, `hW4` and the leaf terms

Node W4 of `reports/CA1-DEFS-plan.md` (§1 row 5, §2 N5; decision P-5 / coordinator Q2 of ~21:20). Source
`proof/words.md` §2 (`words.md:36–51`). Sorry-free; definitions and proved sanity lemmas only.

* `WorkSys V d` / `workSys P w s m D`: the working interval of `m` pivots `v_s, …, v_{s+m−1}` of the slot path
  of `w`, as the formal path system of `SC.Words.Cat` (`words.md:36`) with deleted set `D`, together with the
  map `site` sending each formal site to the true vertex it stands for: pivot `(i, 0) ↦ v_{s+i}`, side leaf
  `(i, j)` (`1 ≤ j ≤ d − 1`) `↦` the `j`-th forward neighbour `r_{s+i}(·)` other than the chosen slot
  `J_{s+i}` (`words.md:13`), left leaf `(0, d) ↦ v_{s−1}`, right leaf `(m−1, d+1) ↦ v_{s+m}`. The slot path is
  read off the letters by the slot recursion of `DirectedProblem.slots` (`slotSt`), not by `bbOf`.
* The two pin patterns of `words.md:50–51`: `pinLeaf i j` (pin the parent vacant, omit the leaf) and `pinFwd d m`
  (pin the last pivot vacant, omit all its forward leaves).
* `embedSet` / `embedCat`: a true configuration `σ ⊆ V` read as a formal configuration (`CatΩ d m D`); it is a
  formal independent set whenever the site map carries formal edges to true edges (`EdgeOK`), which holds for
  every `workSys` (`workSys_edgeOK`): "All assignments of the actual spins used here are feasible on the formal
  graph" (`words.md:47`). `liftCat` is the converse direction (formal configuration with a fixed exterior).
* `hW4 d m D W v := Cat.w4dec d m D (w4L d) W v` (SigCheck signature): the root block decomposition of the
  root Poisson solution `Cat.w4Solve` (`SCWordsCat.lean:147`), i.e. `h = ∫ e^{t𝓛}W dt` with the block solves
  (`words.md:43–45`; decision Q2).
* `projLeaf d m D W x`: the leaf term `f_x` of `words.md:47` ("the difference of `h_x` at vacant and occupied
  `x` with parent vacant, and using zero at an occupied parent").
-/

noncomputable section

namespace CritFPTAS.ConcreteCA1.L

open Finset
open CritFPTAS.SC.Words

/-! ## 1. The slot path of a word (oldest first) -/

section SlotPath

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The chosen slot `J_i` of the move `v_i → v_{i+1}` of `w` (oldest first; `proof/words.md:13`); `none` past `t`. -/
def chosenJ {t : ℕ} (w : Word d t) (i : ℕ) : Option (Fin d) :=
  if h : i < t then some ((w ⟨t - 1 - i, by omega⟩).1 (w ⟨t - 1 - i, by omega⟩).2) else none

/-- The slot-path state `(v_i, arrival of v_i)` by the slot recursion (`Process.lean:24`; `proof/words.md:13`). -/
def slotSt (P : DirectedProblem V d) {t : ℕ} (w : Word d t) : ℕ → Option (V × Option V)
  | 0 => some (P.root, none)
  | i + 1 => (slotSt P w i).bind fun st =>
      (chosenJ w i).bind fun J => (P.slots st.1 st.2 J).map fun u => (u, some st.1)

/-- The pivot `v_i` of the slot path (`proof/words.md:13`). -/
def slotVtx (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) : Option V :=
  (slotSt P w i).map Prod.fst

/-- The arrival vertex `v_{i−1}` of `v_i` (`none` at the root; `Process.lean:24`). -/
def slotPred (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) : Option V :=
  (slotSt P w i).bind Prod.snd

/-- The forward neighbour `r_i(j)` of `v_i`, missing slots `none` (`proof/words.md:13`). -/
def fwdNb (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (i : ℕ) (j : Fin d) : Option V :=
  (slotSt P w i).bind fun st => P.slots st.1 st.2 j

/-- The `k`-th forward slot other than the chosen `J` (`k < d − 1`; the side slots, `proof/words.md:7`). -/
def sideIdx (J : Fin d) (k : ℕ) : Option (Fin d) :=
  if h : (if k < J.val then k else k + 1) < d then some ⟨_, h⟩ else none

theorem slotSt_succ_some {P : DirectedProblem V d} {t : ℕ} {w : Word d t} {i : ℕ} {st : V × Option V}
    (h : slotSt P w (i + 1) = some st) :
    ∃ b q J, slotSt P w i = some (b, q) ∧ P.slots b q J = some st.1 ∧ st.2 = some b := by
  simp only [slotSt] at h
  rcases hs : slotSt P w i with _ | ⟨b, q⟩
  · rw [hs] at h; simp at h
  rw [hs] at h
  rcases hJ : chosenJ w i with _ | J
  · rw [hJ] at h; simp at h
  rw [hJ] at h
  rcases hu : P.slots b q J with _ | u
  · simp [hu] at h
  simp [hu] at h
  subst h
  exact ⟨b, q, J, rfl, hu, rfl⟩

/-- Consecutive pivots of the slot path are adjacent (`DirectedProblem.slot_adj`). -/
theorem slotVtx_adj {P : DirectedProblem V d} {t : ℕ} {w : Word d t} {i : ℕ} {a u : V}
    (ha : slotVtx P w i = some a) (hu : slotVtx P w (i + 1) = some u) : P.G.Adj a u := by
  unfold slotVtx at ha hu
  rcases hs : slotSt P w (i + 1) with _ | st
  · rw [hs] at hu; simp at hu
  rw [hs] at hu
  obtain ⟨b, q, J, hb, hsl, -⟩ := slotSt_succ_some hs
  rw [hb] at ha
  simp only [Option.map_some, Option.some.injEq] at ha hu
  subst ha; subst hu
  exact (P.slot_adj _ _ _ _ hsl).1

/-- The arrival vertex is adjacent to the pivot. -/
theorem slotPred_adj {P : DirectedProblem V d} {t : ℕ} {w : Word d t} {i : ℕ} {a b : V}
    (ha : slotVtx P w i = some a) (hb : slotPred P w i = some b) : P.G.Adj b a := by
  unfold slotVtx at ha
  unfold slotPred at hb
  cases i with
  | zero => simp [slotSt] at hb
  | succ i =>
    rcases hs : slotSt P w (i + 1) with _ | st
    · rw [hs] at ha; simp at ha
    rw [hs] at ha hb
    obtain ⟨b', q, J, -, hsl, h2⟩ := slotSt_succ_some hs
    simp only [Option.map_some, Option.some.injEq, Option.bind_some] at ha hb
    rw [h2] at hb
    cases hb
    subst ha
    exact (P.slot_adj _ _ _ _ hsl).1

/-- A forward neighbour is adjacent to its pivot. -/
theorem fwdNb_adj {P : DirectedProblem V d} {t : ℕ} {w : Word d t} {i : ℕ} {j : Fin d} {a u : V}
    (ha : slotVtx P w i = some a) (hu : fwdNb P w i j = some u) : P.G.Adj a u := by
  unfold slotVtx at ha
  unfold fwdNb at hu
  rcases hs : slotSt P w i with _ | st
  · rw [hs] at ha; simp at ha
  rw [hs] at ha hu
  simp only [Option.map_some, Option.some.injEq, Option.bind_some] at ha hu
  subst ha
  exact (P.slot_adj _ _ _ _ hu).1

end SlotPath

/-! ## 2. The working system -/

/-- A working system (`proof/words.md:36`): `m` pivots, deleted set `D`, and the true vertex of each formal site. -/
structure WorkSys (V : Type) (d : ℕ) where
  m : ℕ
  D : Finset (ℕ × ℕ)
  site : ℕ × ℕ → Option V

section Work

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- The site map of the interval `v_s … v_{s+m−1}`: pivots, side leaves, end leaves (`proof/words.md:36`). -/
def siteOf (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m : ℕ) (z : ℕ × ℕ) : Option V :=
  if z.1 < m then
    if z.2 = 0 then slotVtx P w (s + z.1)
    else if z.2 < d then
      (chosenJ w (s + z.1)).bind fun J => (sideIdx J (z.2 - 1)).bind (fwdNb P w (s + z.1))
    else if z.2 = d ∧ z.1 = 0 then slotPred P w s
    else if z.2 = d + 1 ∧ z.1 + 1 = m then slotVtx P w (s + z.1 + 1)
    else none
  else none

/-- **The working system** of `m` pivots from `v_s` on the slot path of `w`, deleted set `D` (`proof/words.md:36`). -/
def workSys (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m : ℕ) (D : Finset (ℕ × ℕ)) :
    WorkSys V d :=
  ⟨m, D, siteOf P w s m⟩

/-- Pin case 1: parent pivot `i` vacant, side leaf `(i, j)` omitted (`proof/words.md:50`). -/
def pinLeaf (i j : ℕ) : Finset (ℕ × ℕ) := {(i, 0), (i, j)}

/-- Pin case 2: last pivot `m − 1` vacant, all its `d` forward leaves omitted (`proof/words.md:51`). -/
def pinFwd (d m : ℕ) : Finset (ℕ × ℕ) :=
  insert (m - 1, 0) (insert (m - 1, d + 1) ((Ico 1 d).image fun j => (m - 1, j)))

/-- Formal edges go to true edges under the site map (`proof/words.md:47`: assignments feasible on the formal graph). -/
def WorkSys.EdgeOK (S : WorkSys V d) (G : SimpleGraph V) : Prop :=
  ∀ z z', (Cat.catGraph d S.m).Adj z z' → ∀ u u', S.site z = some u → S.site z' = some u' → G.Adj u u'

/-- Occupation of an optional true vertex in `σ` (missing sites vacant, `proof/words.md:13`). -/
def occAt (σ : Finset V) : Option V → Bool
  | some u => decide (u ∈ σ)
  | none => false

/-- The formal occupied set of a true configuration `σ` (`proof/words.md:47`). -/
def WorkSys.embedSet (S : WorkSys V d) (σ : Finset V) : Finset (ℕ × ℕ) :=
  (Cat.catFree d S.m S.D).filter fun z => occAt σ (S.site z) = true

/-- `embedSet` of an independent `σ` is a formal configuration, under `EdgeOK`. -/
theorem WorkSys.embedSet_mem {S : WorkSys V d} {G : SimpleGraph V} [DecidableRel G.Adj] (hE : S.EdgeOK G)
    {σ : Finset V} (hσ : IsIndep G σ) :
    S.embedSet σ ∈ indepSets (Cat.catGraph d S.m) (Cat.catFree d S.m S.D) := by
  rw [SCAn.Poisson.mem_indepSets_iff]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro z hz z' hz' hadj
  simp only [WorkSys.embedSet, mem_filter] at hz hz'
  rcases h1 : S.site z with _ | u
  · rw [h1] at hz; simp [occAt] at hz
  rcases h2 : S.site z' with _ | u'
  · rw [h2] at hz'; simp [occAt] at hz'
  rw [h1] at hz; rw [h2] at hz'
  simp only [occAt, decide_eq_true_eq] at hz hz'
  exact hσ u hz.2 u' hz'.2 (hE z z' hadj u u' h1 h2)

/-- **`embedCat`**: a true independent configuration as a configuration of `CatΩ d m D` (`proof/words.md:47`). -/
def WorkSys.embedCat (S : WorkSys V d) (G : SimpleGraph V) [DecidableRel G.Adj] (hE : S.EdgeOK G)
    (σ : Finset V) (hσ : IsIndep G σ) : Cat.CatΩ d S.m S.D :=
  ⟨S.embedSet σ, WorkSys.embedSet_mem hE hσ⟩

/-- A formal function read at the true spins `σ` (zero off the configuration space, `SCAn.Poisson.gExt`). -/
def WorkSys.readCat (S : WorkSys V d) (h : Cat.CatΩ d S.m S.D → ℝ) (σ : Finset V) : ℝ :=
  SCAn.Poisson.gExt (Cat.catGraph d S.m) h (S.embedSet σ)

theorem WorkSys.readCat_eq (S : WorkSys V d) {G : SimpleGraph V} [DecidableRel G.Adj] (hE : S.EdgeOK G)
    (h : Cat.CatΩ d S.m S.D → ℝ) (σ : Finset V) (hσ : IsIndep G σ) :
    S.readCat h σ = h (S.embedCat G hE σ hσ) := by
  unfold WorkSys.readCat SCAn.Poisson.gExt WorkSys.embedCat
  rw [dif_pos (WorkSys.embedSet_mem hE hσ)]

/-- The true vertices of a set of formal sites. -/
def WorkSys.img (S : WorkSys V d) (A : Finset (ℕ × ℕ)) : Finset V :=
  A.biUnion fun z => (S.site z).toFinset

/-- **`liftCat`**: a formal configuration with the true exterior `σ0` kept, as a true configuration. -/
def WorkSys.liftCat (S : WorkSys V d) (σ0 : Finset V) (I : Cat.CatΩ d S.m S.D) : Finset V :=
  (σ0 \ S.img (Cat.catFree d S.m S.D)) ∪ S.img I.1

/-- The clean-interval condition: every free site has a true vertex, and distinct free sites distinct ones. -/
def WorkSys.Inj (S : WorkSys V d) : Prop :=
  (∀ z ∈ Cat.catFree d S.m S.D, (S.site z).isSome) ∧
    ∀ z ∈ Cat.catFree d S.m S.D, ∀ z' ∈ Cat.catFree d S.m S.D, ∀ u,
      S.site z = some u → S.site z' = some u → z = z'

/-- On a clean interval, reading a lifted configuration returns it (`embedSet ∘ liftCat = id`). -/
theorem WorkSys.embedSet_liftCat {S : WorkSys V d} (hS : S.Inj) (σ0 : Finset V) (I : Cat.CatΩ d S.m S.D) :
    S.embedSet (S.liftCat σ0 I) = I.1 := by
  have hIsub : I.1 ⊆ Cat.catFree d S.m S.D := ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).1
  ext z
  simp only [WorkSys.embedSet, mem_filter]
  constructor
  · rintro ⟨hz, hocc⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hS.1 z hz)
    rw [hu] at hocc
    simp only [occAt, decide_eq_true_eq, WorkSys.liftCat, mem_union, mem_sdiff] at hocc
    rcases hocc with ⟨-, hn⟩ | hI
    · exfalso; apply hn
      simp only [WorkSys.img, mem_biUnion]
      exact ⟨z, hz, by simp [hu]⟩
    · simp only [WorkSys.img, mem_biUnion] at hI
      obtain ⟨z', hz', hu'⟩ := hI
      have hu'' : S.site z' = some u := by
        rcases h : S.site z' with _ | v
        · rw [h] at hu'; simp at hu'
        · rw [h] at hu'; simp at hu'; rw [hu']
      have := hS.2 z hz z' (hIsub hz') u hu hu''
      rw [this]; exact hz'
  · intro hz
    refine ⟨hIsub hz, ?_⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hS.1 z (hIsub hz))
    rw [hu]
    simp only [occAt, decide_eq_true_eq, WorkSys.liftCat, mem_union]
    right
    simp only [WorkSys.img, mem_biUnion]
    exact ⟨z, hz, by simp [hu]⟩

/-- The pivot sites of `workSys` are the pivots of the slot path (`proof/words.md:36`). -/
theorem workSys_site_pivot (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m D) {i : ℕ} (hi : i < m) :
    (workSys P w s m D).site (i, 0) = slotVtx P w (s + i) := by
  simp [workSys, siteOf, hi]

/-- The right end leaf of `workSys` is the next pivot `v_{s+m}` (`proof/words.md:36`). -/
theorem workSys_site_right (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m D) (hm : 0 < m) :
    (workSys P w s m D).site (m - 1, d + 1) = slotVtx P w (s + m) := by
  have h1 : m - 1 + 1 = m := by omega
  simp [workSys, siteOf, show m - 1 < m by omega, h1]
  congr 1; omega

/-- One direction of a formal edge goes to a true edge (helper of `workSys_edgeOK`). -/
theorem siteOf_rel_adj (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m : ℕ) {z z' : ℕ × ℕ}
    (hne : z ≠ z') (hr : Cat.catRel d m z z') {u u' : V} (hu : siteOf P w s m z = some u)
    (hu' : siteOf P w s m z' = some u') : P.G.Adj u u' := by
  obtain ⟨hz2, hz1, hcase⟩ := hr
  have hsz : siteOf P w s m z = slotVtx P w (s + z.1) := by simp [siteOf, hz1, hz2]
  rw [hsz] at hu
  rcases hcase with ⟨h2, h1, hlt⟩ | ⟨h1, h2a, h2b⟩ | ⟨h0, rfl⟩ | ⟨hm, rfl⟩
  · have : siteOf P w s m z' = slotVtx P w (s + z.1 + 1) := by
      unfold siteOf; rw [if_pos hlt, if_pos h2, h1, ← Nat.add_assoc]
    rw [this] at hu'
    exact slotVtx_adj hu hu'
  · have hne0 : z'.2 ≠ 0 := by omega
    have : siteOf P w s m z' =
        (chosenJ w (s + z.1)).bind fun J => (sideIdx J (z'.2 - 1)).bind (fwdNb P w (s + z.1)) := by
      unfold siteOf; rw [if_pos (show z'.1 < m by omega), if_neg hne0, if_pos h2b, h1]
    rw [this] at hu'
    rcases hJ : chosenJ w (s + z.1) with _ | J
    · rw [hJ] at hu'; simp at hu'
    rw [hJ] at hu'
    rcases hk : sideIdx J (z'.2 - 1) with _ | k
    · simp [hk] at hu'
    simp only [Option.bind_some, hk] at hu'
    exact fwdNb_adj hu hu'
  · have hd0 : d ≠ 0 := by
      rintro rfl
      apply hne
      ext <;> simp [h0, hz2]
    have : siteOf P w s m (0, d) = slotPred P w s := by
      simp [siteOf, show (0 : ℕ) < m by omega, hd0]
    rw [this] at hu'
    rw [h0, Nat.add_zero] at hu
    exact (slotPred_adj hu hu').symm
  · have : siteOf P w s m (z.1, d + 1) = slotVtx P w (s + z.1 + 1) := by
      simp [siteOf, hz1, hm]
    rw [this] at hu'
    exact slotVtx_adj hu hu'

/-- **Non-vacuity of `embedCat`**: every `workSys` carries formal edges to true edges (`proof/words.md:47`). -/
theorem workSys_edgeOK (P : DirectedProblem V d) {t : ℕ} (w : Word d t) (s m : ℕ) (D : Finset (ℕ × ℕ)) :
    (workSys P w s m D).EdgeOK P.G := by
  intro z z' hadj u u' hu hu'
  have h := hadj
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, hr | hr⟩ := h
  · exact siteOf_rel_adj P w s m hne hr hu hu'
  · exact (siteOf_rel_adj P w s m (Ne.symm hne) hr hu' hu).symm

end Work

/-! ## 3. `hW4`: the root (W4) decomposition (decision Q2) -/

/-- **`hW4`**: `h_v` of (W4), the root block decomposition of `Cat.w4Solve` at `L = w4L d` (`SCWordsCat.lean:147`; `proof/words.md:45`). -/
def hW4 (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (v : ℕ × ℕ) :
    Cat.CatΩ d m D → ℝ :=
  Cat.w4dec d m D (w4L d) W v

/-- (W4-1) `W = Σ_{v unfixed} (I − P_v) h_v` for mean-zero `W` (`proof/words.md:38`; `w4_uniform` at `w4L d`). -/
theorem hW4_decomp {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ)
    (hW : Cat.MeanZero d m D W) :
    W = ∑ v ∈ Cat.catFree d m D, (hW4 d m D W v - Cat.catP d m D v (hW4 d m D W v)) :=
  ((w4C_spec hd).2 m D W hW).1

/-- (W4-2) `‖h_v‖ ≤ w4C d · ‖W‖`, uniform in `m` and `D` (`proof/words.md:39`). -/
theorem hW4_bound {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ)
    (hW : Cat.MeanZero d m D W) (v : ℕ × ℕ) : ‖hW4 d m D W v‖ ≤ w4C d * ‖W‖ :=
  ((w4C_spec hd).2 m D W hW).2 v

/-- (W4-3) `hW4 0 = 0` (linearity at `0`). -/
theorem hW4_zero (d m : ℕ) (D : Finset (ℕ × ℕ)) (v : ℕ × ℕ) : hW4 d m D 0 v = 0 := by
  simp [hW4, Cat.w4dec, Cat.w4Solve]

/-- (W4-4) `hW4` is the block solve `h_v = Σ_{B ∋ v} g_B((I − P_B)h)` of `h = Cat.w4Solve W` (`proof/words.md:45`). -/
theorem hW4_canonical (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (v : ℕ × ℕ) :
    hW4 d m D W v =
      ∑ a ∈ (Cat.blkIdx m (w4L d)).filter (fun a => v ∈ Cat.blkSites d m (w4L d) a),
        Cat.blkSolve d m D (w4L d) a
          (Cat.w4Solve d m D (w4L d) W - Cat.catPB d m D (w4L d) a (Cat.w4Solve d m D (w4L d) W)) :=
  rfl

/-- With block length `0` the decomposition is identically zero (no block contains a site). -/
theorem w4dec_zero_len (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (v : ℕ × ℕ) :
    Cat.w4dec d m D 0 W v = 0 := by
  unfold Cat.w4dec
  rw [Finset.sum_eq_zero]
  intro a ha
  simp only [mem_filter, Cat.blkSites] at ha
  omega

/-- `1 ≤ w4L d`: otherwise (W4-1) would force a nonzero mean-zero function on one pivot to vanish. -/
theorem one_le_w4L {d : ℕ} (hd : 2 ≤ d) : 1 ≤ w4L d := by
  by_contra hL
  have hL0 : w4L d = 0 := by omega
  -- the one-pivot system with nothing deleted, and its two configurations `∅`, `{(0,0)}`
  have h00 : ((0 : ℕ), (0 : ℕ)) ∈ Cat.catFree d 1 ∅ := by
    simp [Cat.catFree, Cat.catSites]; omega
  have hmemA : (∅ : Finset (ℕ × ℕ)) ∈ indepSets (Cat.catGraph d 1) (Cat.catFree d 1 ∅) := by
    rw [SCAn.Poisson.mem_indepSets_iff]; exact ⟨empty_subset _, by simp [IsIndep]⟩
  have hmemB : ({(0, 0)} : Finset (ℕ × ℕ)) ∈ indepSets (Cat.catGraph d 1) (Cat.catFree d 1 ∅) := by
    rw [SCAn.Poisson.mem_indepSets_iff]
    refine ⟨singleton_subset_iff.mpr h00, ?_⟩
    intro x hx y hy
    rw [mem_singleton] at hx hy
    subst hx; subst hy
    exact (Cat.catGraph d 1).irrefl
  set A : Cat.CatΩ d 1 ∅ := ⟨∅, hmemA⟩
  set B : Cat.CatΩ d 1 ∅ := ⟨{(0, 0)}, hmemB⟩
  have hAB : A ≠ B := by
    intro h
    have := congrArg Subtype.val h
    exact (Finset.singleton_nonempty _).ne_empty this.symm
  have hμ : ∀ I, 0 < Cat.catWt d 1 ∅ I := fun I =>
    SCAn.Poisson.hcWt_pos (Cat.catGraph d 1) (fun v _ => Cat.catLam_pos hd v) I
  let W : Cat.CatΩ d 1 ∅ → ℝ := fun I =>
    if I = A then (Cat.catWt d 1 ∅ A)⁻¹ else if I = B then -(Cat.catWt d 1 ∅ B)⁻¹ else 0
  have hW : Cat.MeanZero d 1 ∅ W := by
    unfold Cat.MeanZero
    rw [Fintype.sum_eq_add A B hAB]
    · have e1 : W A = (Cat.catWt d 1 ∅ A)⁻¹ := by simp [W]
      have e2 : W B = -(Cat.catWt d 1 ∅ B)⁻¹ := by simp [W, hAB.symm]
      rw [e1, e2, mul_inv_cancel₀ (hμ A).ne', mul_neg, mul_inv_cancel₀ (hμ B).ne']
      ring
    · intro I ⟨h1, h2⟩
      simp [W, h1, h2]
  have hdec := ((w4C_spec hd).2 1 ∅ W hW).1
  rw [hL0] at hdec
  simp only [w4dec_zero_len, map_zero, sub_zero, Finset.sum_const_zero] at hdec
  have hA := congrFun hdec A
  simp only [W, if_pos rfl, Pi.zero_apply] at hA
  exact (inv_ne_zero (hμ A).ne') hA

/-- (W4-4′) the solver of `hW4` is the Poisson solution `−𝓛 h = W` of mean-zero `W` (`proof/words.md:43`; `w4_inv`). -/
theorem hW4_poisson {d : ℕ} (hd : 2 ≤ d) (m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ)
    (hW : Cat.MeanZero d m D W) :
    SCAn.Poisson.poissonOp (Cat.catWt d m D) (Cat.blkAgree d m D (w4L d)) (Cat.blkIdx m (w4L d))
      (Cat.w4Solve d m D (w4L d) W) = W :=
  w4_inv hd (one_le_w4L hd) m D W hW

/-! ## 4. The leaf term `f_x` (`proof/words.md:47`) -/

/-- **`projLeaf`**: `f_x = h_x(x vacant) − h_x(x occupied)` at a vacant parent, `0` at an occupied parent (`proof/words.md:47`). -/
def projLeaf (d m : ℕ) (D : Finset (ℕ × ℕ)) (W : Cat.CatΩ d m D → ℝ) (x : ℕ × ℕ) :
    Cat.CatΩ d m D → ℝ := fun I =>
  if (x.1, 0) ∈ I.1 then 0
  else SCAn.Poisson.gExt (Cat.catGraph d m) (hW4 d m D W x) (I.1.erase x) -
    SCAn.Poisson.gExt (Cat.catGraph d m) (hW4 d m D W x) (insert x I.1)

/-- Every non-pivot site of the formal path is adjacent to its parent pivot `(x.1, 0)`. -/
theorem catGraph_adj_parent {d m : ℕ} {x : ℕ × ℕ} (hx : x ∈ Cat.catSites d m) (hleaf : x.2 ≠ 0) :
    (Cat.catGraph d m).Adj (x.1, 0) x := by
  simp only [Cat.catGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hleaf (by rw [← h]), Or.inl ?_⟩
  obtain ⟨x1, x2⟩ := x
  simp only [Cat.catSites, mem_union, mem_product, mem_range] at hx
  simp only at hleaf
  unfold Cat.catRel
  rcases hx with ⟨h1, h2⟩ | h
  · exact ⟨rfl, h1, Or.inr (Or.inl ⟨rfl, show 1 ≤ x2 by omega, h2⟩)⟩
  · split_ifs at h with hm
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, hm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      · exact ⟨rfl, show m - 1 < m by omega,
          Or.inr (Or.inr (Or.inr ⟨show m - 1 + 1 = m by omega, rfl⟩))⟩
    · simp at h

/-- The leaf term of (W4): `(I − P_x)h_x = Y_{u,x} f_x` at a free leaf `x` (`proof/words.md:47`; `catP_leaf`). -/
theorem projLeaf_term {d m : ℕ} (hd : 2 ≤ d) {D : Finset (ℕ × ℕ)} (W : Cat.CatΩ d m D → ℝ) {x : ℕ × ℕ}
    (hx : x ∈ Cat.catFree d m D) (hleaf : x.2 ≠ 0) (I : Cat.CatΩ d m D) :
    hW4 d m D W x I - Cat.catP d m D x (hW4 d m D W x) I =
      yInc d (if (x.1, 0) ∈ I.1 then 1 else 0) (if x ∈ I.1 then 1 else 0) * projLeaf d m D W x I := by
  rw [catP_leaf hd hx hleaf]
  unfold projLeaf
  by_cases hp : (x.1, 0) ∈ I.1
  · have hxI : x ∉ I.1 := by
      intro hxI
      have hind := ((SCAn.Poisson.mem_indepSets_iff _).1 I.2).2
      exact hind _ hp _ hxI (catGraph_adj_parent (mem_sdiff.mp hx).1 hleaf)
    simp [hp, hxI, yInc]
  · simp [hp]

/-- The leaf term omits the leaf: it only reads `I ∖ {x}` (`proof/words.md:47`: "`f_x` omits the leaf `x`"). -/
theorem projLeaf_omits {d m : ℕ} {D : Finset (ℕ × ℕ)} (W : Cat.CatΩ d m D → ℝ) {x : ℕ × ℕ} (hleaf : x.2 ≠ 0)
    (I J : Cat.CatΩ d m D) (hIJ : I.1.erase x = J.1.erase x) :
    projLeaf d m D W x I = projLeaf d m D W x J := by
  have hpx : ((x.1, 0) : ℕ × ℕ) ≠ x := fun h => hleaf (by rw [← h])
  have hpar : (x.1, 0) ∈ I.1 ↔ (x.1, 0) ∈ J.1 := by
    have := congrArg (fun s : Finset (ℕ × ℕ) => (x.1, 0) ∈ s) hIJ
    simpa [mem_erase, hpx] using this
  have key : ∀ s : Finset (ℕ × ℕ), insert x s = insert x (s.erase x) := fun s => by
    ext y; by_cases hy : y = x <;> simp [hy]
  have hins : insert x I.1 = insert x J.1 := by
    rw [key I.1, hIJ, ← key J.1]
  unfold projLeaf
  by_cases hp : (x.1, 0) ∈ I.1
  · rw [if_pos hp, if_pos (hpar.mp hp)]
  · rw [if_neg hp, if_neg (fun h => hp (hpar.mpr h)), hIJ, hins]

/-- A zero-extended function is bounded by its sup norm. -/
theorem abs_gExt_le {d m : ℕ} {D : Finset (ℕ × ℕ)} (h : Cat.CatΩ d m D → ℝ) (J : Finset (ℕ × ℕ)) :
    |SCAn.Poisson.gExt (Cat.catGraph d m) h J| ≤ ‖h‖ := by
  unfold SCAn.Poisson.gExt
  split_ifs with hJ
  · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h _
  · simp

/-- The leaf term is bounded by `2 w4C d ‖W‖` (`proof/words.md:47`: "It is bounded by `C‖W‖_∞`"). -/
theorem projLeaf_bound {d m : ℕ} (hd : 2 ≤ d) {D : Finset (ℕ × ℕ)} (W : Cat.CatΩ d m D → ℝ)
    (hW : Cat.MeanZero d m D W) (x : ℕ × ℕ) :
    ‖projLeaf d m D W x‖ ≤ 2 * w4C d * ‖W‖ := by
  have hb := hW4_bound hd m D W hW x
  have h0 : 0 ≤ 2 * w4C d * ‖W‖ := by
    have := w4C_nonneg d; positivity
  refine (pi_norm_le_iff_of_nonneg h0).mpr fun I => ?_
  rw [Real.norm_eq_abs]
  unfold projLeaf
  split_ifs
  · simpa using h0
  · calc _ ≤ |SCAn.Poisson.gExt (Cat.catGraph d m) (hW4 d m D W x) (I.1.erase x)| +
          |SCAn.Poisson.gExt (Cat.catGraph d m) (hW4 d m D W x) (insert x I.1)| := abs_sub _ _
      _ ≤ ‖hW4 d m D W x‖ + ‖hW4 d m D W x‖ := add_le_add (abs_gExt_le _ _) (abs_gExt_le _ _)
      _ ≤ 2 * w4C d * ‖W‖ := by linarith

end CritFPTAS.ConcreteCA1.L
