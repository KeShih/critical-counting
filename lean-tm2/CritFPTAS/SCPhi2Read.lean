import CritFPTAS.SCPhi2Vals
import CritFPTAS.AHHit

/-!
# D6 round 2: D7 v2 — names refined by `k`, the PD data v2, and D7-Q (success, hits, request
kinds) (`SCPhi2Read`)

Obligation `d6phi2`.  Design log: `reports/SCPHI2-design.md` §4 (D7, D7-Q).  Versioned definitions
alongside v1 `SCPhiRead` (never edited).

## Changes applied

* **D2-10** (A6/A4 §2.6: "`packets.md:108` makes a name `a = (physical terminal site, numerical
  shape, type)` … The frozen `AHRDModel.Name` carries a single `nShape = (k, l, G)` … So D7 must
  refine names at least by `k`"): a readout name v2 is a **key** `NameKey` = (terminal site,
  numerical shape = padded start, padded length, offset and the stretch marks; type; refined by `k`
  and `l`), and the implicit weight of a name is the **sum** over the implicit records with that key
  (`xImpKey`).  Every record of a key has the same padded span, marks, kind and shape, so the
  supports, forbiddance and `nShape` of a name are functions of its key (`padKey`, `ForbidsKey`).
  The extra (R10) correction count of the refinement is routed to B6/A10/RD14 (PROBE2-SYNTHESIS §4.1).
* **D2-8** guard: the kind of a name is the v1 `nk` of a non-wall record (names are never walls,
  `PhiIn2.nameSet_not_wall`).
* **D7-Q** (v1 §6.3: "the request strings per kind, the success predicates, registers and corrections,
  the pathwise product `Q_b`, and the realization of `S`, `D`, `Q` on `readTable`"): here the
  success predicates are **typed** on the letter–priority prefix through the departure, the hidden
  data and the readout data (`packets.md:7`: "a predicate of the returned labels, current letter and
  hidden variables"); a **hit** is defined from them (`packets.md:15`: "call it a hit if all success
  predicates hold"), so M2's field `hitsucc` is a theorem (`hitb_succ`); one request table per kind
  is v1's `trialKind` (reused).  The pathwise product `Q_b` and the realization `yS, yD, MQ, hitQ`
  on `readTable` stay typed D7-Q inputs (owner D7-Q / RD11; design log §6, sizes §8).

Reused: v1 `IRec.padStart`, `padLen`, `offS`, `nk`, `kDeg`, `lCont`, `Gst`, `marks`, `pad`, `forb`,
`tgts`, `toSite`, `siteSet`, `PhiIn.tcoef`, `trialKind`, `wK/wP/wV` (`SCPhiRead`); `AH.PlacementData`,
`AH.SchedInterval`, `AH.firstPiece` (root).
-/

namespace CritFPTAS.SC.Phi

open Finset

variable {d : ℕ}

/-! ## 1. Names refined by `k` (D2-10): `NameKey` is defined in `SCPhi2Place` -/

/-- The padded span of a record is the padded positions of its key (**proved**). -/
theorem IRec2.pad_eq_key (K : PhiConst2) (I : IRec2 d) (hf : 1 ≤ I.base.first) :
    I.base.pad K.toV1 = (I.key K).padPos := by
  unfold IRec.pad padIv NameKey.padPos IRec2.key IRec.padLen IRec.padStart ell0
  ext x
  simp only [mem_Icc, mem_Ico]
  omega

/-- **A recorded piece forbids a name key** (v1 `ForbidsR` on the key: padded supports meet, a mark
lies in a forbidden window, or the terminal site is an arrow target). -/
def ForbidsKey (K : PhiConst2) (I : IRec d) (n : NameKey d) : Prop :=
  ¬ Disjoint n.padPos (I.pad K.toV1) ∨ ¬ Disjoint n.markSet I.forb ∨ n.site ∈ I.tgts

/-! ## 2. The retained form and the PD data v2 -/

namespace PhiIn2

variable {Pth : Type} (K : PhiConst2) (In : PhiIn2 d Pth)

/-- The retained recorded pieces at horizon `t` (v1 `pieceSetR` over v2 records). -/
noncomputable def pieceSetR (t : ℕ) : Finset (IRec2 d × ℕ) := by
  classical exact ((In.pieceSet K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc) ×ˢ range (K.Hc + 1)

/-- The retained implicit records at horizon `t`. -/
noncomputable def nameRecR (t : ℕ) : Finset (IRec2 d) := by
  classical exact (In.nameSet K t).filter fun I => I.base.cost K.toV1 ≤ K.Hc

/-- **The retained names v2** (D2-10): the keys of the retained implicit records. -/
noncomputable def nameSetR (t : ℕ) : Finset (NameKey d) := by
  classical exact (In.nameRecR K t).image (IRec2.key K)

/-- The retained weight of a v2 record at Taylor order `β` (v1 `wRet`). -/
noncomputable def wRet (p : Pth) (I : IRec2 d) (β : ℕ) (η : In.Hid) (a : In.A20H K) :
    MvPolynomial (Fin 6) ℂ :=
  MvPolynomial.C (PhiIn.sgnC I.base.sgn * PhiIn.tcoef β (In.val p I η) * In.a20Fac K p I η a) *
    PhiIn.monoU I.base.udeg * MvPolynomial.X 3 ^ I.base.cost K.toV1 * MvPolynomial.X 4 ^ β *
      MvPolynomial.X 5 ^ I.base.aux

open Classical in
/-- **The implicit weight of a name key** (D2-10): the sum of the static (`β = 0`) weights of the
retained implicit records with that key. -/
noncomputable def xImpKey (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) (n : NameKey d) :
    MvPolynomial (Fin 6) ℂ :=
  ∑ I ∈ (In.nameRecR K t).filter (fun I => I.key K = n), In.wRet K p I 0 η a

/-- **The PD data v2** at horizon `t`, path `p`, hidden data `(η, a)` (v1 `pdMk` with v2 records,
`ValidR2`, and name keys), with the readout parts as arguments. -/
noncomputable def pdMk (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) (WK : ℕ) (Wp : Fin WK → ℝ)
    (Wv : Fin WK → ℂ)
    (Q : (Fin (t + 1) → ℂ) → ({n // n ∈ In.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ)
    (Sched : Type) [Fintype Sched] (schedLaw : Sched → ℝ)
    (S : Sched → ({n // n ∈ In.nameSetR K t} → ℂ) → MvPolynomial (Fin 6) ℂ) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) where
  Piece := {x // x ∈ In.pieceSetR K t}
  Name := {n // n ∈ In.nameSetR K t}
  Site := Fin (t + 1)
  supp := fun x => siteSet t (x.1.1.base.supp K.toV1)
  pad := fun n => siteSet t n.1.padPos
  csupp := fun n => siteSet t n.1.padPos
  valid := fun R => ValidR2 K (fun x : {x // x ∈ In.pieceSetR K t} => x.1.1) (In.filt p η) R
  wrec := fun R => ∏ x ∈ R, In.wRet K p x.1.1 x.1.2 η a
  xImp := fun n => In.xImpKey K t p η a n.1
  forbids := fun x n => ForbidsKey K x.1.1.base n.1
  permForb := fun n => ¬ Disjoint n.1.padPos (In.obs p)
  Pl := Finset {x // x ∈ In.pieceSetR K t} × Finset {n // n ∈ In.nameSetR K t}
  split := id
  wPl := fun 𝔭 => (∏ x ∈ 𝔭.1, In.wRet K p x.1.1 x.1.2 η a) * ∏ n ∈ 𝔭.2, In.xImpKey K t p η a n.1
  PValid := fun 𝔭 => ValidR2 K (fun x : {x // x ∈ In.pieceSetR K t} => x.1.1) (In.filt p η) 𝔭.1 ∧
    ((𝔭.2 : Set {n // n ∈ In.nameSetR K t}).Pairwise fun n n' => Disjoint n.1.padPos n'.1.padPos) ∧
    ∀ n ∈ 𝔭.2, ¬ (¬ Disjoint n.1.padPos (In.obs p) ∨ ∃ x ∈ 𝔭.1, ForbidsKey K x.1.1.base n.1)
  m := 2
  WK := WK
  Wp := Wp
  Wv := Wv
  Q := Q
  Sched := Sched
  schedLaw := schedLaw
  S := S

/-- The core PD data v2 (readout parts trivial; defines the candidate clusters). -/
noncomputable def pdCore (t : ℕ) (p : Pth) (η : In.Hid) (a : In.A20H K) :
    AH.PlacementData (MvPolynomial (Fin 6) ℂ) :=
  In.pdMk K t p η a 1 (fun _ => 1) (fun _ => 1) (fun _ _ => 1) Unit (fun _ => 1) (fun _ _ => 1)

open Classical in
/-- **The issued clusters v2** (v1 `issued` over v2 records): candidate clusters containing a
certified record, or consisting of permanently forbidden corrections only. -/
noncomputable def issued (certEv : Pth → In.Hid → ℕ → ℕ → Prop) (t : ℕ) (p : Pth) (η : In.Hid)
    (a : In.A20H K) :
    Finset (Finset (In.pdCore K t p η a).Piece × Finset (In.pdCore K t p η a).Name) :=
  (In.pdCore K t p η a).candidates.filter fun c =>
    (∃ x ∈ c.1, x.1.1.base.Certified certEv p η) ∨
      (c.1 = ∅ ∧ ∀ n ∈ c.2, ¬ Disjoint n.1.padPos (In.obs p))

end PhiIn2

/-! ## 3. D7-Q: success predicates, hits, request kinds -/

namespace D7Q

variable {m t : ℕ}

/-- **The success predicate of a request, typed** (`packets.md:7`: "A request is declared successful
by a predicate of the returned labels, current letter and hidden variables"): at departure `j`,
request trial `i` and string `s`, it reads the hidden data of Φ, the readout hidden data, and the
letter–priority prefix **through** `j` only (`Vals2.lpPre w ρ (j+1)`); the returned labels are
answers of the public table along that prefix. -/
def succ {Hd RH : Type} (succP : Hd → RH → List (Letter d × Fin m) → Fin (4 + 4) →
      List (Fin (d + 2)) → Prop)
    (w : Word d t) (ρ : Fin t → Fin m) (η : Hd) (h : RH) (j : Fin t) (i : Fin (4 + 4))
    (s : List (Fin (d + 2))) : Prop :=
  succP η h (Vals2.lpPre w ρ ((j : ℕ) + 1)) i s

/-- **A hit** (`packets.md:15`: "Read their tuples jointly and call it a hit if all success predicates
hold"): some trial carries a nonempty first request piece, every nonempty first piece is successful,
and **every** nonempty request piece of every trial (the separator-delimited pieces of its string,
`List.splitOn` at the separator `d+1`; RD6: "choose one request, sum the rest") is successful
(statement review LOW-4: v0 tested the first piece only).  The first-piece clause is stated
separately so that M2's `hitsucc` is immediate (`hitb_succ`). -/
def hitb {Hd RH : Type} (succP : Hd → RH → List (Letter d × Fin m) → Fin (4 + 4) →
      List (Fin (d + 2)) → Prop)
    (Qlen : ℕ) (w : Word d t) (ρ : Fin t → Fin m) (η : Hd) (h : RH) (j : Fin t)
    (x : Fin (4 + 4) → AH.ReqLab Qlen d) : Prop :=
  (∃ i, AH.firstPiece (List.ofFn (x i).2) ≠ []) ∧
    (∀ i, AH.firstPiece (List.ofFn (x i).2) ≠ [] →
      succ succP w ρ η h j i (AH.firstPiece (List.ofFn (x i).2))) ∧
    ∀ i, ∀ s ∈ (List.ofFn (x i).2).splitOn (Fin.last (d + 1)), s ≠ [] → succ succP w ρ η h j i s

/-- **M2's `hitsucc` holds by definition** (**proved**): a hit has, at some request trial, a nonempty
successful first request piece. -/
theorem hitb_succ {Hd RH : Type} (succP : Hd → RH → List (Letter d × Fin m) → Fin (4 + 4) →
      List (Fin (d + 2)) → Prop)
    {Qlen : ℕ} {w : Word d t} {ρ : Fin t → Fin m} {η : Hd} {h : RH} {j : Fin t}
    {x : Fin (4 + 4) → AH.ReqLab Qlen d} (hx : hitb succP Qlen w ρ η h j x) :
    ∃ i, AH.firstPiece (List.ofFn (x i).2) ≠ [] ∧
      succ succP w ρ η h j i (AH.firstPiece (List.ofFn (x i).2)) := by
  obtain ⟨⟨i, hi⟩, hall, -⟩ := hx
  exact ⟨i, hi, hall i hi⟩

/-- The success predicate is a function of the prefix through `j` (**proved**, by typing). -/
theorem succ_locl {Hd RH : Type} (succP : Hd → RH → List (Letter d × Fin m) → Fin (4 + 4) →
      List (Fin (d + 2)) → Prop)
    {w w' : Word d t} {ρ ρ' : Fin t → Fin m} (η : Hd) (h : RH) (j : Fin t)
    (hw : ∀ k : Fin t, (k : ℕ) < (j : ℕ) + 1 →
      AH.letterAt w k = AH.letterAt w' k ∧ ρ (Fin.rev k) = ρ' (Fin.rev k))
    (i : Fin (4 + 4)) (s : List (Fin (d + 2))) :
    succ succP w ρ η h j i s ↔ succ succP w' ρ' η h j i s := by
  unfold succ; rw [Vals2.lpPre_congr hw]

end D7Q

end CritFPTAS.SC.Phi
