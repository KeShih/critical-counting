import CritFPTAS.SCPhi2Read

/-!
# D6 round 3: the permanent set, obstacle tests on records, validity v3, the formal optional lists
and Φ v3 (`SCPhi3Valid`)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  Versioned definitions **alongside**
v1 (`SCPhiPlace`) and v2 (`SCPhi2Place`, `SCPhi2Read`), which are never edited; every v2 object
that survives is reused unchanged (`ValidR2`, `OptShape`, `univ2`, `padIv`, `PhiIn2.*`).  This module
is **sorry-free**.

## Changes applied (PROBE3-SYNTHESIS §4.1; W3X-VERDICT §§3.4–3.6, §5.2)

* **D3-1 (V4) self-loops, narrow form** (W3X §3.4 F1: "for every row `r` of record `i` with
  `r.tgt = some a`, require `∃ j ∈ R` with `(π j).tmark = a` and (`j ≠ i` ∨ `r`'s declared set is
  `i`'s own preceding-stretch set)").  v2 already dropped `j ≠ i` (clause 4 of `ValidR2`).  v3 adds
  the narrow clause `SelfNarrow`: a row whose arrow targets the record's **own** mark is a stretch
  demand into the preceding stretch of its own terminal word (`RowX.out = OutK.dstr tmark`, the v2
  arrow datum coupled to `RowD.tgt` by `RowCouple`), and the record has a nonempty preceding stretch
  (`cover.md:60`: "such a self-hit, if any, is strictly back into the stretch"; `cover.md:32`: the
  stretch is a separate declared set).  Judgment call J3-1 (design log §9): the own-stretch set is
  identified through the v2 arrow datum `OutK.dstr`, not through `RowD.decl`, which codes the
  receiving *constituent* (statement review of d6phi2, §13.1 HIGH-1 (a)).
* **D3-2 obstacle tests on records** (W3X §3.5 F2 / X-3′), **option (b)** (judgment call J3-2: option
  (a) needs empty compulsory walls of weight exactly one, no row, no tie name and no cost power; the
  v2 record weight `wFun` carries the D6-VALS input `val` and the cost power `X 3 ^ cost`, whose κ3 of
  an empty wall is `tmark + ℓ₀ − first ∈ {0, 1}`, and compulsory inclusion would change Φ's placement
  sum and the A2 class table, which this delta cannot check; so option (b)): for records that are
  not walls, (V0) `Disjoint pad obs` and (V3′) `Disjoint forb (wall marks)`; for wall records the
  **wall-core clause** `WallCore`.  `obs = X_Π := ⋃_{o∈Π} padIv(g,o,o)` (`obsOf`).  The non-vacuity
  lemma (a decorated wall, a wall-terminated stretch and a free piece at gap exactly `g`) is the
  frozen node `obs_nonvacuous` (`d6phi3Nodes`).
* **D3-3 C2′** (W3X §3.6, X-2): `optForm3` applies the end-sentinel filter to the **padded span**
  only (`pad ⊆ Ioo 0 t`), with windows `⊆ range (t+1)`.
* **D3-4 𝒪^form** (W3X §5.2 item 4, R-X1′ = R-X1 + M7 + F1): `optFormI` = `optForm3` filtered by the
  **item-internal** clauses only (`ItemInternal`): own pads, own (B22) tests, consecutive stretch
  marks, one issuance per time, distinct outputs within a cycle, ids / word locality / `ConvRows`
  and the receiving-row coupling, own filters, and arrow closure **with own-stretch self-targets**.
  Not `ValidR2` wholesale.
* **D3-5 Π, obs, X, Del** (W3X §5.2 items 1–3, 8, 10): `PermOf`/`permD` (the two ends, the interior
  pivots with a missing slot, **all** participants of identifications, the terminal included),
  `obsOf`, `Xobs` (obs ∪ the enlargements of the required records), `Del3` (**exactly** the invalid
  items of `optFormI`, `mem_Del3`), and **no** separate exceptional-star deletion (the star test is
  the gap rule against Π, W3X §3.2 Lemma S: `ItemValid` has no star clause).  The PRED-X statement on
  these objects is `PredX3` (a statement for SC-B25 to freeze; nothing is claimed here).
* **Φ v3** (`PhiIn3`, `phiPoly`, `phi`, `phiCoef`, the PD data `pdMk`/`pdCore`, `issued`): the v2
  formulas with validity `ValidR3` and the obstacle set `obsOf g Π` of the path.

Reused (exact names): `SC.Phi.IRec2`, `RowX`, `OutK`, `ValidR2`, `OptShape`, `univ2`, `arr2`,
`rowsOf`, `ConvRows`, `IRec2.rids`, `IRec2.words`, `IRec2.key`, `NameKey.padPos`, `ForbidsKey`,
`UnivGen`, `PhiIn2` and its `pieceSet`, `nameSet`, `wFun`, `a20Law`, `pieceSetR`, `nameSetR`,
`xImpKey`, `wRet` (`SCPhi2Place`, `SCPhi2Read`); `padIv`, `ell0`, `IRec.pad/marks/forb/wins/supp/
tgts/first`, `PermForbR`, `ForbidsR`, `PhiIn.evalAt/expUZ/setE1`, `siteSet` (v1); `Vals2.pathVtx`,
`Vals2.mkIn` (`SCPhi2Vals`); `AH.PlacementData`, `AH.PlacementData.candidates` (M2); the identification
of `Probe3W3X.PX.PG.ident` and the permanent set `PG.PiPart` (W3X probe, re-typed on the D6 path:
SC-B25 ports `PG.lemmaS`, `PG.card_PiPart_le` to these objects).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. The permanent set Π (D3-5) -/

section Perm

variable {V : Type} [Fintype V] [DecidableEq V]

/-- **An identification of path positions beyond the natural path incidences** (`words.md:15`:
"all participants in identifications of pivots or leaves beyond the natural path incidences";
W3X §3.1: "An identification is an edge at lag ≥ 2 or a common neighbour other than the natural
middle at lag 2"; the probe's `PG.ident`): `i ≠ j`, and either the pivots `v_i`, `v_j` are adjacent at
lag `≥ 2`, or they have a common neighbour that is not the natural middle vertex of a lag-2 pair. -/
def identP (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (i j : ℕ) : Prop :=
  i ≠ j ∧ (((i + 2 ≤ j ∨ j + 2 ≤ i) ∧ G.Adj (v i) (v j)) ∨
    ∃ x, G.Adj (v i) x ∧ G.Adj (v j) x ∧
      ¬ ((j = i + 2 ∧ x = v (i + 1)) ∨ (i = j + 2 ∧ x = v (j + 1))))

instance identP.dec (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (i j : ℕ) :
    Decidable (identP G v i j) := by
  unfold identP; infer_instance

/-- **The permanent set of a path** `v_0 … v_t` in `G` with the interior missing-slot set `miss`
(`words.md:15`: "Treat the ends, pivots with missing slots, and all participants in identifications
of pivots or leaves beyond the natural path incidences as permanent obstacles. Include the terminal
in testing identifications"; W3X §5.2 item 1: "Π: Ends ∪ missing slots ∪ **all** participants (both
ends, terminal included). It is never supp R^obs"): the two ends `0`, `t`, the missing-slot
positions, and every position `i ≤ t` taking part in an identification with some `j ≤ t`. -/
def PermOf (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (miss : Finset ℕ) (t : ℕ) :
    Finset ℕ :=
  {0, t} ∪ miss ∪ (Finset.range (t + 1)).filter fun i : ℕ =>
    ((Finset.range (t + 1)).filter (identP G v i)).Nonempty

variable {t : ℕ}

/-- **The interior pivots with a missing slot** on the bare path of `w` (`words.md:13`: "missing
spins are zero"; `pivots.md:3`: "spin zero for a dummy"): positions `1 ≤ i ≤ t − 1` some forward slot
of whose pivot (with predecessor `v_{i−1}`) is a dummy (`DirectedProblem.slots … = none`). -/
def missD (P : DirectedProblem V d) (w : Word d t) : Finset ℕ :=
  (Icc 1 (t - 1)).filter fun i => ∃ j : Fin d,
    P.slots (Vals2.pathVtx P w i) (some (Vals2.pathVtx P w (i - 1))) j = none

/-- **The permanent set Π of the bare path of `w`** (D3-5): `PermOf` on the problem graph, the path
vertices `Vals2.pathVtx` and the missing-slot set `missD`. -/
def permD (P : DirectedProblem V d) (w : Word d t) : Finset ℕ :=
  PermOf P.G (Vals2.pathVtx P w) (missD P w) t

theorem ends_mem_PermOf (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V) (miss : Finset ℕ)
    (t : ℕ) : 0 ∈ PermOf G v miss t ∧ t ∈ PermOf G v miss t := by
  unfold PermOf
  exact ⟨by simp, by simp⟩

/-- Both participants of an identification are permanent (**proved**; W3X §3.2: "Π must contain both
ends"). -/
theorem mem_PermOf_of_ident (G : SimpleGraph V) [DecidableRel G.Adj] (v : ℕ → V)
    (miss : Finset ℕ) {i j : ℕ} (hi : i ≤ t) (hj : j ≤ t) (h : identP G v i j) :
    i ∈ PermOf G v miss t := by
  unfold PermOf
  exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (by omega),
    ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩⟩⟩)

end Perm

/-! ## 2. The obstacle set and the wall marks (D3-2, D3-5) -/

/-- **`obs = X_Π`** (W3X §5.2 item 2: "obs := ⋃_{o∈Π} padIv(g,o,o), with ℓ₀ = 1 … The same obs is
used in validity and in X"): the union of the padded spans of the permanent sites. -/
def obsOf (g : ℕ) (Pi : Finset ℕ) : Finset ℕ := Pi.biUnion fun o => padIv g o o

/-- **The wall marks** of the permanent obstacles (`cover.md:22`: "Inactive permanent sites remain
individual fixed marks with no star cost"; W3X-lean §3.4 note on X-2: "With one mark per obstacle"):
every permanent site is its own fixed mark (judgment call J3-3: the site itself, never also its
predecessor pin, so that the (g₀,+) alternative of X-2 stays valid). -/
def wallMk (Pi : Finset ℕ) : Finset ℕ := Pi

/-- A permanent site lies in its own padded obstacle (**proved**; needs `g ≥ 1`). -/
theorem mem_obsOf_self {g o : ℕ} (hg : 1 ≤ g) {Pi : Finset ℕ} (ho : o ∈ Pi) : o ∈ obsOf g Pi := by
  unfold obsOf padIv ell0
  exact mem_biUnion.mpr ⟨o, ho, mem_Icc.mpr ⟨Nat.sub_le _ _, by omega⟩⟩

/-! ## 3. Validity version 3 (D3-1, D3-2 option (b)) -/

/-- **(V4) narrow form for self-targets** (D3-1; W3X §3.4 F1 repair): a row of record `i` whose arrow
targets the record's **own** mark is a stretch demand into the preceding stretch of its own terminal
word, and that stretch is nonempty (`cover.md:60`: "such a self-hit, if any, is strictly back into the
stretch"; `cover.md:50`: "A loop can occur through the preceding stretch"; `cover.md:32`: "For a
nonempty preceding stretch use a **separate** set"). -/
def SelfNarrow {ι : Type*} (π : ι → IRec2 d) (R : Finset ι) : Prop :=
  ∀ i ∈ R, ∀ q ∈ (π i).base.rows.zip (π i).rx, q.1.tgt = some (π i).base.tmark →
    q.2.out = OutK.dstr (π i).base.tmark ∧ (π i).base.str ≠ []

/-- **The wall-core clause** (D3-2 option (b); W3X §3.5: "For wall records, require that the part
before the wall core is obs-free and that the wall core is exactly an obstacle run with attachments
at recorded offsets"), for a wall record whose terminal span `[s, e]` is its core:
1. the core starts and ends at permanent sites, `s ≤ e`;
2. it is one obstacle run: consecutive permanent sites inside it are at gap `< g` (`words.md:17`:
   "merging at gaps smaller than `g`");
3. it is maximal: no permanent site lies outside it within merging distance on either side;
4. the part before the core is obs-free: every stretch member's padded span misses `obs`
   (the gap rule of the stretch's own words against every permanent obstacle);
5. no permanent site lies in the filled stretch before the core (`cover.md:11`: a permanent site
   would be the next mark).
The attachment offsets are the D6a obstacle item's `att` (`Item.ob a b att`), recorded by the
generator (owner D6-UNIV; `FromFinal` keeps `a`, `b` only). -/
def WallCore (K : PhiConst2) (Pi : Finset ℕ) (I : IRec2 d) : Prop :=
  I.base.term.s ∈ Pi ∧ I.base.term.e ∈ Pi ∧ I.base.term.s ≤ I.base.term.e ∧
    (∀ o ∈ Pi, I.base.term.s ≤ o → o < I.base.term.e →
      ∃ o' ∈ Pi, o < o' ∧ o' ≤ o + K.g ∧ o' ≤ I.base.term.e) ∧
    (∀ o ∈ Pi, ¬ (o < I.base.term.s ∧ I.base.term.s ≤ o + K.g)) ∧
    (∀ o ∈ Pi, ¬ (I.base.term.e < o ∧ o ≤ I.base.term.e + K.g)) ∧
    (∀ r ∈ I.base.str, Disjoint (padIv K.g r.s r.e) (obsOf K.g Pi)) ∧
    (∀ o ∈ Pi, ¬ (I.base.first ≤ o ∧ o < I.base.term.s))

/-- **The obstacle tests on records** (D3-2 option (b); W3X §3.5 X-3′ (b): "Add, for records with
`tkind ≠ .wall`: (V0) `Disjoint pad obs` and (V3′) `Disjoint forb (wallMarks obs)`. For wall records,
require …" `WallCore`), against the permanent set `Π` with `obs = obsOf g Π`. -/
def ObsTests {ι : Type*} (K : PhiConst2) (Pi : Finset ℕ) (π : ι → IRec2 d) (R : Finset ι) :
    Prop :=
  ∀ i ∈ R, ((π i).base.tkind ≠ OKind.wall →
      Disjoint ((π i).base.pad K.toV1) (obsOf K.g Pi) ∧ Disjoint (π i).base.forb (wallMk Pi)) ∧
    ((π i).base.tkind = OKind.wall → WallCore K Pi (π i))

/-- **Validity of a recorded configuration, version 3**: `ValidR2` (unchanged), the narrow
self-target clause (D3-1) and the obstacle tests against `Π` (D3-2). -/
def ValidR3 {ι : Type*} (K : PhiConst2) (π : ι → IRec2 d) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (R : Finset ι) : Prop :=
  ValidR2 K π filt R ∧ SelfNarrow π R ∧ ObsTests K Pi π R

/-- **Validity of a placement `(R, D)`, version 3** (W-D (L2), with `ValidR3`; the implicit part as in
v2, with permanent forbiddance against `obs = obsOf g Π`). -/
def PValidR3 {ι κ : Type*} (K : PhiConst2) (π : ι → IRec2 d) (ρ : κ → IRec2 d)
    (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ) (R : Finset ι) (D : Finset κ) : Prop :=
  ValidR3 K π filt Pi R ∧
    ((D : Set κ).Pairwise fun a b => Disjoint ((ρ a).base.pad K.toV1) ((ρ b).base.pad K.toV1)) ∧
    ∀ a ∈ D, ¬ (PermForbR K.toV1 (obsOf K.g Pi) (ρ a).base ∨
      ∃ i ∈ R, ForbidsR K.toV1 (π i).base (ρ a).base)

/-- v3 validity implies v2 validity (**proved**; never weaker than v2). -/
theorem ValidR3.toV2 {ι : Type*} {K : PhiConst2} {π : ι → IRec2 d}
    {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ} {R : Finset ι} (h : ValidR3 K π filt Pi R) :
    ValidR2 K π filt R := h.1

/-- **D3-1, lemma form** (**proved**): in a v3-valid configuration, a self-target's declared set is
the record's own (nonempty) preceding stretch. -/
theorem ValidR3.selfTarget {ι : Type*} {K : PhiConst2} {π : ι → IRec2 d}
    {filt : IRec2 d → IRec2 d → Prop} {Pi : Finset ℕ} {R : Finset ι} (h : ValidR3 K π filt Pi R)
    {i : ι} (hi : i ∈ R) {q : RowD × RowX d} (hq : q ∈ (π i).base.rows.zip (π i).rx)
    (ht : q.1.tgt = some (π i).base.tmark) :
    q.2.out = OutK.dstr (π i).base.tmark ∧ (π i).base.str ≠ [] :=
  h.2.1 i hi q hq ht

/-! ## 4. The formal optional list with C2′ (D3-3) -/

open Classical in
/-- **The formal optional list, version 3** (D3-3, W3X §3.6 C2′: "apply the sentinel filter to the
padded span only, with windows ⊆ range(t+1)"): all optional-item shapes (`OptShape`, v2) of records
of the universe whose **padded spans** avoid the end sentinels `0` and `t` and whose (B22) windows lie
in `[0, t]`.  No validity test. -/
noncomputable def optForm3 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) : Finset (Finset (IRec2 d)) :=
  (univ2 K Gn t).powerset.filter fun C =>
    OptShape C ∧ ∀ I ∈ C, I.base.pad K.toV1 ⊆ Ioo 0 t ∧ I.base.wins ⊆ range (t + 1)

/-! ## 5. 𝒪^form: the item-internal clauses (D3-4) -/

/-- **The item-internal tests of an optional item** (D3-4; W3X §5.2 item 4 (R-X1′): "Filter
`optForm2` by the *item-internal* clauses: own pad-disjointness, own-mark (B22) tests, consecutive
stretch marks, one issuance per time, distinct outputs within a cycle, `rids`/`ConvRows`, own filters
(`filt I J` along own arrows, `filt I I`), and arrow closure **with own-stretch self-targets
allowed**"; derivation A §3.3 row 10: "All are functions of the item's description, its translation
and its own trajectories"):
1. own pads pairwise disjoint (`placement.md:49`);
2. own (B22) alternatives forbid no own mark (`placement.md:59`);
3. consecutive stretch marks: each record's stretch pivots precede its terminal mark in order, and no
   other record of the item has a mark between its first position and its terminal mark;
4. one issuance per time: distinct records have distinct marks;
5. distinct outputs within a cycle: two matrix rows of the item with the same output are one row;
6. INV-0 ids within and across records, word locality, the arrow conventions `ConvRows` of the
   item's rows, and the coupling clauses 11–12 of `ValidR2` restricted to the item (a receiving row
   lies in the record whose mark is the target; wall demands exactly at walls);
7. own filters: `filt I J` along own arrows and `filt I I`;
8. **arrow closure** with own-stretch self-targets (M7 + F1): every arrow target of a row is the mark
   of another record of the item, or the record's own mark with the narrow form of D3-1. -/
def ItemInternal (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop) (C : Finset (IRec2 d)) :
    Prop :=
  (∀ I ∈ C, ∀ J ∈ C, I ≠ J → Disjoint (I.base.pad K.toV1) (J.base.pad K.toV1)) ∧
  (∀ I ∈ C, ∀ J ∈ C, Disjoint J.base.marks I.base.forb) ∧
  (∀ I ∈ C, (I.base.strPiv ++ [I.base.tmark]).Pairwise (· < ·) ∧
    ∀ J ∈ C, J ≠ I → ∀ m ∈ J.base.marks, ¬ (I.base.first ≤ m ∧ m ≤ I.base.tmark)) ∧
  (∀ I ∈ C, ∀ J ∈ C, I.base.tmark = J.base.tmark → I = J) ∧
  (∀ I ∈ C, ∀ J ∈ C, ∀ q ∈ I.base.rows.zip I.rx, ∀ q' ∈ J.base.rows.zip J.rx,
    q.1.ch = RowCh.mat → q'.1.ch = RowCh.mat → q.1.matIO.isSome →
      q.1.matIO.map Prod.fst = q'.1.matIO.map Prod.fst → q.2.rid = q'.2.rid) ∧
  ((∀ I ∈ C, I.rids.Nodup) ∧
    (∀ I ∈ C, ∀ J ∈ C, I ≠ J → Disjoint I.rids.toFinset J.rids.toFinset) ∧
    (∀ I ∈ C, ∀ J ∈ C, I ≠ J → Disjoint I.words J.words) ∧
    (∀ I ∈ C, ∀ q ∈ I.base.rows.zip I.rx, ∀ r' : ℕ, q.2.rcv = some r' →
      ∃ J ∈ C, r' ∈ J.rids ∧ q.1.tgt = some J.base.tmark) ∧
    (∀ I ∈ C, ∀ q ∈ I.base.rows.zip I.rx, ∀ J ∈ C, q.1.tgt = some J.base.tmark →
      (q.2.out = OutK.wall ↔ J.base.tkind = OKind.wall)) ∧
    ConvRows (rowsOf id C)) ∧
  (∀ I ∈ C, ∀ J ∈ C, (I = J ∨ arr2 I J) → filt I J) ∧
  (∀ I ∈ C, ∀ q ∈ I.base.rows.zip I.rx, ∀ a : ℕ, q.1.tgt = some a →
    (∃ J ∈ C, J ≠ I ∧ J.base.tmark = a) ∨
      (a = I.base.tmark ∧ q.2.out = OutK.dstr I.base.tmark ∧ I.base.str ≠ []))

open Classical in
/-- **𝒪^form, version 3** (D3-4): the formal optional list `optForm3` filtered by the item-internal
clauses only (never by `ValidR2` wholesale, never by a test against other items, obstacles, Π or the
required records). -/
noncomputable def optFormI (K : PhiConst2) (Gn : UnivGen d) (t : ℕ)
    (filt : IRec2 d → IRec2 d → Prop) : Finset (Finset (IRec2 d)) :=
  (optForm3 K Gn t).filter (ItemInternal K filt)

/-! ## 6. X and Del (D3-5) -/

/-- **The enlargement of a required record** (W3X §3.1: "enl(R) = padded spans ∪ filled stretches ∪
marks ∪ (B22) windows of both signs ∪ arrow targets ∪ attachments and separated spans"): the v1 support
(padded span, which contains the filled stretch, the windows of both signs, the arrow targets) and the
marks.  Attachments and separated spans of an interval record lie in its padded span (the record is
the whole interval). -/
def enl (K : PhiConst2) (I : IRec2 d) : Finset ℕ := I.base.supp K.toV1 ∪ I.base.marks

/-- **X** (W3X §5.2 item 3: "X := obs ∪ ⋃_R enl(R)"): the padded permanent obstacles and the
enlargements of the required records `O_*`. -/
def Xobs (K : PhiConst2) (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Finset ℕ :=
  obsOf K.g Pi ∪ Ostar.biUnion (enl K)

/-- The support `S_C` of an item: the union of the v1 supports of its records. -/
def suppItem (K : PhiConst2) (C : Finset (IRec2 d)) : Finset ℕ :=
  C.biUnion fun I => I.base.supp K.toV1

/-- **Validity of an optional item in the actual term** (W-L §4.3; W3X §3.3 test list, matched
against D6 clauses): `C` is disjoint from the required records, the joint family `O_* ∪ C` is
`ValidR3` against `Π` (gap rule against Π and the star test through Π: (V0) and `WallCore`; required
conflicts: (V1); wall marks: (V3′); required marks and windows both ways: (V3); permanent sites in a
stretch: (V0)), and no required arrow lands on a mark of `C` ("Thit": "no required arrow on own
marks", `combination.md:30`).  **No separate exceptional-star test** (W3X §3.2, X-5). -/
def ItemValid (K : PhiConst2) (filt : IRec2 d → IRec2 d → Prop) (Pi : Finset ℕ)
    (Ostar C : Finset (IRec2 d)) : Prop :=
  Disjoint C Ostar ∧ ValidR3 K id filt Pi (Ostar ∪ C) ∧
    ∀ R ∈ Ostar, ∀ I ∈ C, I.base.tmark ∉ R.base.tgts

open Classical in
/-- The deletion of a list by a validity predicate: **exactly** its invalid members. -/
noncomputable def DelOf {α : Type*} (L : Finset α) (valid : α → Prop) : Finset α :=
  L.filter fun C => ¬ valid C

/-- **Del** (W3X §5.2 item 8: "Exactly the invalid formal items. Valid items meeting X are kept"):
the items of `𝒪^form` that are not valid optional items of the actual term. -/
noncomputable def Del3 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Finset (Finset (IRec2 d)) :=
  DelOf (optFormI K Gn t filt) (ItemValid K filt Pi Ostar)

/-- **Del is exactly the invalid items** (**proved**). -/
theorem mem_Del3 {K : PhiConst2} {Gn : UnivGen d} {t : ℕ} {filt : IRec2 d → IRec2 d → Prop}
    {Pi : Finset ℕ} {Ostar C : Finset (IRec2 d)} :
    C ∈ Del3 K Gn t filt Pi Ostar ↔ C ∈ optFormI K Gn t filt ∧ ¬ ItemValid K filt Pi Ostar C := by
  classical
  unfold Del3 DelOf
  exact mem_filter

/-- **The PRED-X statement on the D6 v3 objects** (W3X §5.1 SC-B25.PREDX: "for the D6 term set:
`∀ C ∈ 𝒪^form, ¬Valid C → S_C ∩ X ≠ ∅`"): a **statement** for SC-B25 to freeze (owner SC-B25; no claim
here). -/
def PredX3 (K : PhiConst2) (Gn : UnivGen d) (t : ℕ) (filt : IRec2 d → IRec2 d → Prop)
    (Pi : Finset ℕ) (Ostar : Finset (IRec2 d)) : Prop :=
  ∀ C ∈ optFormI K Gn t filt, ¬ ItemValid K filt Pi Ostar C →
    (suppItem K C ∩ Xobs K Pi Ostar).Nonempty

/-! ## 7. Φ version 3 -/

/-- **The input bundle of Φ v3** (data only): the v2 bundle and the permanent set `Π` of the path.
Φ v3 reads the obstacles **only** as `obsOf g (perm p)` (the v2 field `toIn2.obs` is not read). -/
structure PhiIn3 (d : ℕ) (Pth : Type) where
  toIn2 : PhiIn2 d Pth
  perm : Pth → Finset ℕ

namespace PhiIn3

variable {Pth : Type} (K : PhiConst2) (In : PhiIn3 d Pth)

/-- The obstacle set of the path (`obs = X_Π`). -/
def obs3 (p : Pth) : Finset ℕ := obsOf K.g (In.perm p)

open Classical in
/-- **The placement sum, version 3** (v2 `phiPoly` with `PValidR3`). -/
noncomputable def phiPoly (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (v : ℂ) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ R ∈ (In.toIn2.pieceSet K t).powerset, ∑ D ∈ (In.toIn2.nameSet K t).powerset,
    if PValidR3 K id id (In.toIn2.filt p η) (In.perm p) R D then
      (∏ I ∈ R, In.toIn2.wFun K p I η a v) * ∏ J ∈ D, In.toIn2.wFun K p J η a v
    else 0

/-- **Φ, version 3** (W-L §4.5 in placement form; v2 `phi` with `PValidR3`). -/
noncomputable def phi (t : ℕ) (ext : ℝ) (p : Pth) (u : Fin 3 → ℂ) (z v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
    MvPolynomial.aeval (PhiIn.evalAt u z v) (In.phiPoly K t p η a v) ∂In.toIn2.μH

/-- **`[u^α z^k] Φ` v3 as a function of `v`** (M2's `Φv`). -/
noncomputable def phiCoef (t : ℕ) (ext : ℝ) (p : Pth) (α : ℕ × ℕ × ℕ) (k : ℕ) (v : ℂ) : ℂ :=
  (ext : ℂ) * ∫ η, ∑ a : In.toIn2.A20H K, (In.toIn2.a20Law K a : ℂ) *
    AddMonoidAlgebra.coeff (PhiIn.setE1 (In.phiPoly K t p η a v)) (PhiIn.expUZ α k) ∂In.toIn2.μH

/-- **The PD data v3** (v2 `pdMk` with `ValidR3` and the obstacle set `obsOf g Π`), with the readout
parts as arguments. -/
noncomputable def pdMk (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) (WK : ℕ)
    (Wp : Fin WK → ℝ) (Wv : Fin WK → ℂ)
    (Q : (Fin (t + 1) → ℂ) → ({n // n ∈ In.toIn2.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ)
    (Sched : Type) [Fintype Sched] (schedLaw : Sched → ℝ)
    (S : Sched → ({n // n ∈ In.toIn2.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) where
  Piece := {x // x ∈ In.toIn2.pieceSetR K t}
  Name := {n // n ∈ In.toIn2.nameSetR K t}
  Site := Fin (t + 1)
  supp := fun x => siteSet t (x.1.1.base.supp K.toV1)
  pad := fun n => siteSet t n.1.padPos
  csupp := fun n => siteSet t n.1.padPos
  valid := fun R => ValidR3 K (fun x : {x // x ∈ In.toIn2.pieceSetR K t} => x.1.1)
    (In.toIn2.filt p η) (In.perm p) R
  wrec := fun R => ∏ x ∈ R, In.toIn2.wRet K p x.1.1 x.1.2 η a
  xImp := fun n => In.toIn2.xImpKey K t p η a n.1
  forbids := fun x n => ForbidsKey K x.1.1.base n.1
  permForb := fun n => ¬ Disjoint n.1.padPos (In.obs3 K p)
  Pl := Finset {x // x ∈ In.toIn2.pieceSetR K t} × Finset {n // n ∈ In.toIn2.nameSetR K t}
  split := id
  wPl := fun 𝔭 => (∏ x ∈ 𝔭.1, In.toIn2.wRet K p x.1.1 x.1.2 η a) *
    ∏ n ∈ 𝔭.2, In.toIn2.xImpKey K t p η a n.1
  PValid := fun 𝔭 => ValidR3 K (fun x : {x // x ∈ In.toIn2.pieceSetR K t} => x.1.1)
      (In.toIn2.filt p η) (In.perm p) 𝔭.1 ∧
    ((𝔭.2 : Set {n // n ∈ In.toIn2.nameSetR K t}).Pairwise
      fun n n' => Disjoint n.1.padPos n'.1.padPos) ∧
    ∀ n ∈ 𝔭.2, ¬ (¬ Disjoint n.1.padPos (In.obs3 K p) ∨ ∃ x ∈ 𝔭.1, ForbidsKey K x.1.1.base n.1)
  m := 2
  WK := WK
  Wp := Wp
  Wv := Wv
  Q := Q
  Sched := Sched
  schedLaw := schedLaw
  S := S

/-- The core PD data v3 (readout parts trivial). -/
noncomputable def pdCore (t : ℕ) (p : Pth) (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) :=
  In.pdMk K t p η a 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) Unit (fun _ => 1) (fun _ _ => 1)

open Classical in
/-- **The issued clusters v3** (v2 `issued` with the v3 PD data and `obs = X_Π`). -/
noncomputable def issued (certEv : Pth → In.toIn2.Hid → ℕ → ℕ → Prop) (t : ℕ) (p : Pth)
    (η : In.toIn2.Hid) (a : In.toIn2.A20H K) :
    Finset (Finset (In.pdCore K t p η a).Piece × Finset (In.pdCore K t p η a).Name) :=
  (In.pdCore K t p η a).candidates.filter fun c =>
    (∃ x ∈ c.1, x.1.1.base.Certified certEv p η) ∨
      (c.1 = ∅ ∧ ∀ n ∈ c.2, ¬ Disjoint n.1.padPos (In.obs3 K p))

end PhiIn3

/-- **The input bundle of Φ v3 filled by the definitional nodes**: the v2 bundle `Vals2.mkIn` with
its obstacle argument **set to** `obs = obsOf g Π` (so the v2 field agrees with Φ v3's), and the
permanent set `Π = permD P w` of the bare path. -/
noncomputable def mkIn3 {V : Type} [Fintype V] [DecidableEq V] {m t : ℕ} {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid2.HidIdx V d)
    (Gn : UnivGen d) (Vl : Vals2.Vals d m t (Hid2.Hid0 X) Tag) :
    PhiIn3 d (Word d t × (Fin t → Fin m)) where
  toIn2 := Vals2.mkIn K P X Gn Vl fun p => obsOf K.g (permD P p.1)
  perm := fun p => permD P p.1

end CritFPTAS.SC.Phi
