import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D0
import CritFPTAS.CA1V2_D1
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D5

/-!
# CA-1 v2, D6. Forecast rows and the static comparison

CA1V2-design §3.3. The tape enumerates the common row addresses before the
status draw. An incidence looks up its original slot, including for a direct
pin. Only the auxiliary level family fills spare roles and books unit costs.

The frame follows ConcreteCA1L_ROWS, ConcreteCA1S2RowsPlacement and
ConcreteCA1S2RowsFill, with D0's multiplicity and the two endpoint guards.
The tests in levels §4.3 use the same graph labels for all continuations.
-/

noncomputable section
namespace CritFPTAS.CA1V2J

open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

variable {d t : ℕ}

namespace D6

open ConcreteD SCLevels SCLevelsN1518
open ConcreteC (vEnc vDec)

abbrev Index (d t : ℕ) := Idx13 d t 1 (D0.roles d)
abbrev Window (d t : ℕ) := Fin (t+1) × Fin (t+2) × Fin (t+2+1) × Fin (D0.roles d)
abbrev Label (d : ℕ) := ℕ × Fin d
abbrev Rep (x : Instc d) := RowRep x.V d x.t 1 (D0.roles d)

variable (x : Instc d)

/-! ## A single original tree at each root

Use the least finite presentation passing P1 at the very constant used by
D0. Existence follows by encoding the finite restriction of a P1 cut.
Values of the label function outside the used tree are immaterial.
-/

abbrev Code (d : ℕ) := List (Wd d) × List (Wd d) × List (Wd d × ℕ)

def lookup (u : x.V) (a : Wd d) : List (Wd d × ℕ) → x.V
  | [] => u
  | (b,n) :: rs => if a = b then vDec x.P n else lookup u a rs

def decode (u : x.V) (n : ℕ) : SCCutsPre.Cut x.V d :=
  let c := (Encodable.decode n : Option (Code d)).getD ([],[],[])
  ⟨c.1.toFinset, c.2.1.toFinset, fun a => lookup x u a c.2.2⟩

def originalWeight (u : x.V) := SCCutsPre.V0c x.P.GS d u
def originalDepth (u : x.V) := SCTransport.rIdx d (originalWeight x u)

def Accept (hd : 2 ≤ d) (u : x.V) (n : ℕ) : Prop :=
  SCCutsPre.IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u none
    (originalDepth x u) (originalWeight x u) (decode x u n)

private theorem lookup_map (u : x.V) (f : Wd d → x.V) (a : Wd d)
    (ls : List (Wd d)) (ha : a ∈ ls) :
    lookup x u a (ls.map fun b => (b, vEnc (f b))) = f a := by
  induction ls with
  | nil => cases ha
  | cons b ls ih =>
    rw [List.map_cons, lookup]
    by_cases h : a = b
    · rw [if_pos h, h, ConcreteC.vDec_vEnc]
    · rw [if_neg h]
      exact ih ((List.mem_cons.mp ha).resolve_left h)

theorem exists_code (hd : 2 ≤ d) (u : x.V) : ∃ n, Accept x hd u n := by
  obtain ⟨T,hT,_⟩ := (SCCutsPre.p1 hd).choose_spec x.V x.P.GS x.P.GS_degree_le u none
    (fun _ h => by cases h) (originalWeight x u) le_rfl (min_le_left _ _)
  let tab := (T.S ∪ T.P).toList.map fun b => (b, vEnc (T.lab b))
  let c : Code d := (T.S.toList,T.P.toList,tab)
  refine ⟨Encodable.encode c, ?_⟩
  unfold Accept decode
  rw [Encodable.encodek]
  simp only [c, Option.getD_some, toList_toFinset]
  let T' : SCCutsPre.Cut x.V d := ⟨T.S,T.P,fun a => lookup x u a tab⟩
  have eq : SCCutsPre.CutEq d T T' :=
    ⟨rfl,rfl,fun a ha => (lookup_map x u T.lab a _ (mem_toList.mpr ha)).symm⟩
  refine ⟨SCCutsPivot.N.cut_piv_aux.isCut_of_cutEq hT.cut eq, ?_, hT.bal, hT.depth, hT.mass⟩
  intro a ha
  change x.P.GS.dist u (T'.lab a) = a.length
  rw [← eq.2.2 a ha]
  exact hT.geod a ha

def pin (u : x.V) : SCCutsPre.Cut x.V d := ⟨∅,{[]},fun _ => u⟩

open Classical in
def original (u : x.V) : SCCutsPre.Cut x.V d :=
  if hd : 2 ≤ d then decode x u (Nat.find (exists_code x hd u)) else pin x u

theorem original_spec (hd : 2 ≤ d) (u : x.V) :
    SCCutsPre.IsAdmCut x.P.GS d x.P.GS 4 (SCCutsPre.p1 hd).choose u none
      (originalDepth x u) (originalWeight x u) (original x u) ∧
    SCCutsPre.UniqGeod d x.P.GS u (original x u) := by
  classical
  rw [original, dif_pos hd]
  have h := Nat.find_spec (exists_code x hd u)
  exact ⟨h,SCCutsPre.uniqGeod_of_isGeod le_rfl h.cut h.geod⟩

def forward (v u : x.V) := SCCutsPre.fwdPart d (original x u) v

/-! ## Incidence addresses and placement -/

def atFin (n k : ℕ) : Option (Fin n) := if h : k < n then some ⟨k,h⟩ else none

/-- The ordinary leaf lives at its own offset in the terminal word.
A stopped direction keeps its own issuing pivot, even in a stretch. -/
def index (I : IRec2 d) (q : D4.Inc d) : Option (Index d x.t) := do
  let k ← q.1.slot
  match q.2.nm with
  | none => return .inr (← atFin (x.t+1) q.1.pos, ← atFin d k)
  | some a =>
    let u := I.base.term
    let r := D4.roleNo a.role * (d+2) + k
    return .inl (← atFin (x.t+1) u.s, ← atFin (x.t+2) u.span,
      ← atFin (x.t+2+1) (q.1.pos - u.s), ← atFin (D0.roles d) r)

variable (w : Word d x.t)

abbrev vertex := SCB25.bareVtx x.P w

def previous (j : ℕ) : Option x.V :=
  if j = 0 then none else some (vertex x w (j-1))

abbrev departure := AH.slotChron w

theorem no_departure : departure x w x.t = none := dif_neg (lt_irrefl _)

def realSide (j : ℕ) (k : Fin d) : Prop :=
  (trace x w j).isSome ∧ departure x w j ≠ some k ∧
  ∃ u, D4.slotRoot x w j k = some u ∧ previous x w j ≠ some u ∧ trace x w (j+1) ≠ some u

open Classical in
def sides (j : ℕ) : Finset (Fin d) := univ.filter (realSide x w j)

/-- A vacant slot cannot borrow another physical leaf. -/
def request (p : Window d x.t) : Option (Label d) :=
  let j := p.1.val + p.2.2.1.val
  let r := p.2.2.2.val
  if j < x.t ∧ p.2.2.1.val < p.2.1.val ∧ 0 < r / (d+2) then
    (atFin d (r % (d+2))).bind fun k => if k ∈ sides x w j then some (j,k) else none
  else none

/-- Fill only with a real side at this offset. With no such side the
auxiliary alternative is missing and the required family stays empty. -/
def fill (p : Window d x.t) : Option (Label d) :=
  let j := p.1.val + p.2.2.1.val
  (request x w p).orElse fun _ =>
    ((List.finRange d).find? fun k => decide (k ∈ sides x w j)).map (j, ·)

theorem fill_empty (p : Window d x.t)
    (h : sides x w (p.1.val + p.2.2.1.val) = ∅) : fill x w p = none := by
  simp [fill, request, h]

/-- The issuer sees its closed star on arrival. This includes the incoming
vertex even though the forward slots leave it out. -/
def star (j : ℕ) : Finset x.V :=
  let v := vertex x w j
  insert v (x.P.GS.neighborFinset v ∪ (previous x w j).toFinset)

/-! ## Simultaneous N2 comparisons -/

/-- Use the slots of departures in the interval. Its right boundary is an
arrival. No designation outside the interval is needed for a physical leaf. -/
def counterparts (i : Index d x.t) (a : Label d) : Finset (Label d) :=
  (((Ico i.st (i.st+i.len)) ×ˢ univ).filter fun c : Label d =>
    c.2 ∈ sides x w c.1).erase a

/-- Include both outer path pins. The other side leaves in the stars are
already compared as roots in the counterpart sum. -/
def protect (i : Index d x.t) : Finset x.V :=
  ((Icc (i.st-1) (i.st+i.len)).filter (· ≤ x.t)).image (vertex x w)

def tree (a : Label d) : SCCutsPre.Cut x.V d :=
  let v := vertex x w a.1
  match D4.slotRoot x w a.1 a.2 with
  | none => pin x v
  | some u => forward x v u

open Classical in
def comparisons (i : Index d x.t) (a : Label d) (b : Wd d) : ℕ :=
  let u := (tree x w a).lab b
  (∑ c ∈ counterparts x w i a,
    let T := tree x w c
    ((insert [] T.S).filter fun e =>
      e.length ≤ b.length ∧ (u = T.lab e ∨ x.P.GS.Adj u (T.lab e))).card) +
    if u ∈ protect x w i then 1 else 0

def markSum (i : Index d x.t) (a : Label d) : ℝ :=
  ∑ b ∈ (tree x w a).S, (comparisons x w i a b : ℝ) * ((d : ℝ)⁻¹) ^ (2*b.length)

def marked (i : Index d x.t) (a : Label d) : Finset x.V :=
  let T := tree x w a
  (T.S.filter (fun b => 0 < comparisons x w i a b)).image T.lab

theorem markSum_nonneg (i : Index d x.t) (a : Label d) : 0 ≤ markSum x w i a :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _)

/-- N2 is evaluated before any booking. Only a side window pays marks. -/
def weight (i : Index d x.t) (l : Option (Label d)) : ℝ :=
  match l with
  | none => 1
  | some a =>
    match D4.slotRoot x w a.1 a.2 with
    | none => 1
    | some u =>
      match i with
      | .inl _ => min 1 (originalWeight x u + markSum x w i a)
      | .inr _ => originalWeight x u

open Classical in
def cut (i : Index d x.t) (l : Option (Label d)) : SCCutsPre.Cut x.V d :=
  match l with
  | none => pin x (vertex x w i.st)
  | some a =>
    let v := vertex x w a.1
    let W := weight x w i l
    if W = 1 then pin x ((D4.slotRoot x w a.1 a.2).getD v)
    else match i with
      | .inr _ => tree x w a
      | .inl _ =>
        SCCutsPre.N.cut_bal_aux.balCut d (some v)
          (truncCut (SCCutsPre.N.cut_ext_aux.stopAt (tree x w a) (marked x w i a))
            (SCTransport.rIdx d W))

def physical : Index d x.t → Option (Label d)
  | .inl p => request x w p
  | .inr q => some (q.1.val,q.2)

def placed : Index d x.t → Option (Label d)
  | .inl p => fill x w p
  | .inr q => some (q.1.val,q.2)

open Classical in
def book : Index d x.t → Option (Label d)
  | .inl p =>
    if weight x w (.inl p) (fill x w p) = 1 then none else fill x w p
  | .inr q => some (q.1.val,q.2)

theorem book_weight (i : Index d x.t) :
    weight x w i (book x w i) = weight x w i (placed x w i) := by
  cases i with
  | inr q => rfl
  | inl p =>
    simp only [book, placed]
    split
    · rename_i h
      rw [h]
      rfl
    · rfl

theorem book_active (i : Index d x.t) (h : weight x w i (placed x w i) ≠ 1) :
    book x w i = placed x w i := by
  cases i with
  | inr q => rfl
  | inl p => exact if_neg h

theorem physical_placed (i : Index d x.t) (a : Label d)
    (h : physical x w i = some a) : placed x w i = some a := by
  cases i with
  | inr q => exact h
  | inl p =>
    change request x w p = some a at h
    simp [placed, fill, h]

/-! ## The common discrete environment

The two encodings here are exactly the pairs in D5.rdEnc and D5.emEnc.
The status coordinates do not contain a depth, a time, or a window.
-/

open ConcreteCA1.L (codeAT codeR0T codeRho0T)

def keys : Finset (Hid3.StKey x.V d 1) := by
  classical
  exact univ.filter fun k =>
    let e := k.2.1
    let q := k.2.2.2.1
    e.2 = k.1 ∧ (x.P.G.Adj e.1 e.2 ∨ e = (x.P.root,x.P.root)) ∧ x.P.G.Adj q.1 q.2

def issuer (a : ℕ) := vDec x.P a.unpair.1
def charge (a : ℕ) := max 1 a.unpair.2.unpair.1

def addresses (h : ℕ) : Finset ℕ :=
  (univ : Finset x.V).biUnion fun v =>
    (Icc 1 h).biUnion fun l =>
      (range (codeAT d ^ l)).image fun b => Nat.pair (vEnc v) (Nat.pair l b)

open Classical in
def emitters (a : ℕ) : Finset ℕ :=
  ((univ.filter fun z : x.V =>
      x.P.GS.edist (issuer x a) z ≤ ((codeR0T d * charge a : ℕ) : ℕ∞)) ×ˢ
    range (codeRho0T d)).image fun z => Nat.pair (vEnc z.1) z.2

def hidden (L : Plan d) (p : Par) : Hid3.HidIdx3 x.V d where
  Ccopy := 1
  keys := keys x
  copyD := fun _ _ => 0
  Ard := addresses x (horizon L p x)
  JZ := emitters x
  ℓZ := charge
  rdIss := issuer x
  emIss := issuer x

/-- Pull a status table back to the issuing dart and the terminal dart.
The same read is used on every guessed tree and every promoted truncation. -/
abbrev Status (x : Instc d) := x.V → Option x.V → Fin d → x.V → x.V → Bool

def statusOf (X : Hid3.HidIdx3 x.V d) (s : X.toV2.St → Bool) : Status x :=
  fun v pre k z a =>
    match X.stOfD v (pre.getD x.P.root,v) k (z,a) with
    | some key => s key
    | none => false

def promote (s : Status x) : Option (Label d) → x.V → x.V → Bool
  | none => fun _ _ => false
  | some a => s (vertex x w a.1) (previous x w a.1) a.2

/-- The window cutoff of levels §4.3 is separate from the terminal
depth multiplier of the tree-pair bound. -/
def shortScale (L : Plan d) :=
  L.Cm + (if hd : 2 ≤ d then 8 * (D0.neighbourGap hd + D0.firstTest hd + d + 1) else 0)

def short (L : Plan d) (i : Index d x.t) (l : Option (Label d)) : Bool :=
  match i,l with
  | .inl _,some a => decide (D4.depth x w a.1 a.2 ≤ shortScale L * (1 + i.len))
  | _,_ => false

abbrev Selection (d t : ℕ) := Index d t → Option (Label d)

def frame (l : Selection d x.t) (s : Status x) : LvRows x.V d (Index d x.t) where
  pos i := ((l i).map Prod.fst).getD i.st
  T i := cut x w i (l i)
  y _ := []
  W i := weight x w i (l i)
  pm i := promote x w s (l i)


/-! ## First retained level

At short slabs the component threshold is one. At regular slabs run the
test on the whole graph. Restricting the candidate labels to a particular
path here would allow a later departure to change a directional baseline.
-/

abbrev Site (x : Instc d) := x.V × Option x.V × Fin d
abbrev Candidate (x : Instc d) := Site x × Fin 3

def site (a : Label d) : Site x := (vertex x w a.1,previous x w a.1,a.2)

def center (b : Site x) : x.V := (x.P.slots b.1 b.2.1 b.2.2).getD b.1

def incoming (b : Site x) : Prop :=
  match b.2.1 with
  | none => b.1 = x.P.root
  | some v => x.P.GS.Adj v b.1

def slab (b : Site x) : ℕ := SCCutsPre.dyScale (originalDepth x (center x b))

open Classical in
def potential (G : LabGeom) (r : ℕ) : Finset (Candidate x) :=
  univ.filter fun a =>
    let b := a.1
    let u := center x b
    incoming x b ∧ x.P.GS.Adj b.1 u ∧ b.2.1 ≠ some u ∧
      r < originalDepth x u ∧ G.Cstar * r ≤ slab x b

def graphFrame (s : Status x) : LvRows x.V d (Site x) where
  pos _ := 0
  T b := forward x b.1 (center x b)
  y _ := []
  W b := originalWeight x (center x b)
  pm b := s b.1 b.2.1 b.2.2

/-- The three nested changes share the terminal statuses. Each comparison
has its own list, with common slab, sign and proximity conventions. -/
def graphLabels (s : Status x) (G : LabGeom) (r : ℕ) :
    LabLevel x.V d ↥(potential x G r) where
  lst a := a.val.2.val
  slab a := slab x a.val.1
  sh _ := false
  ctr a := center x a.val.1
  aPre a := a.val.1.1
  T₁ a := (rowPair (graphFrame x s) r a.val).1
  T₂ a := (rowPair (graphFrame x s) r a.val).2
  sgn a := rowSign a.val.2

def graphTest (s : Status x) (G : LabGeom) (b : Site x) (σ : x.V → Bool)
    (r : ℕ) (threshold : ℝ) : Prop :=
  let M := graphLabels x s G r
  ∃ (k : Fin 3) (h : (b,k) ∈ potential x G r),
    isRetained (M.prox x.P.GS G.K0 r) (M.mR G.c0 r) threshold
      (M.S x.P.GS) ⟨(b,k),h⟩ σ

def testAt (hd : 2 ≤ d) (l : Selection d x.t) (s : Status x)
    (i : Index d x.t) (σ : x.V → Bool) (r : ℕ) : Prop :=
  let G := D0.geometry hd
  let threshold := Real.exp (-(D0.markLoss hd) * r)
  let σ' := ConcreteD4.restrictS4 x.P.S σ
  match l i with
  | none => False
  | some a =>
    let b := site x w a
    if slab x b < G.Cstar * r then
      ∃ k : Fin 3, threshold < |rowS x.P.GS (vertex x w) (frame x w l s) r (i,k) σ'|
    else graphTest x s G b σ' r threshold

open Classical in
def firstIn (N R : ℕ) (test : ℕ → Prop) : ℕ :=
  (insert R ((Ico N R).filter test)).min' (insert_nonempty _ _)

def first (hd : 2 ≤ d) (l : Selection d x.t) (s : Status x)
    (i : Index d x.t) (σ : x.V → Bool) : ℕ :=
  firstIn (D0.firstTest hd) ((frame x w l s).R i) (testAt x w hd l s i σ)

open Classical in
def represent (L : Plan d) (l : Selection d x.t) (s : Status x) : Rep x where
  F := frame x w l s
  ell i σ := if hd : 2 ≤ d then first x w hd l s i σ else (frame x w l s).R i
  short i := short x w L i (l i)
  stat i := decide (weight x w i (l i) = 1)

/-- Use the physical row for all deformation terms and the booked row
for the comparison. Their live side slots have the same cut and test. -/
def actual (L : Plan d) (s : Status x) := represent x w L (physical x w) s
def auxiliary (L : Plan d) (s : Status x) := represent x w L (book x w) s

theorem first_le (hd : 2 ≤ d) (l : Selection d x.t) (s : Status x)
    (i : Index d x.t) (σ : x.V → Bool) :
    first x w hd l s i σ ≤ (frame x w l s).R i := by
  unfold first firstIn
  exact min'_le _ _ (mem_insert_self _ _)

/-- The first test has no spin dependence outside the operating domain. -/
theorem ell_on_S (L : Plan d) (l : Selection d x.t) (s : Status x) :
    ConcreteD4.EllOnS4 x.P (represent x w L l s) := by
  intro i _ _ σ
  have he : ConcreteD4.restrictS4 x.P.S (ConcreteD4.restrictS4 x.P.S σ) =
      ConcreteD4.restrictS4 x.P.S σ := by
    funext u
    simp [ConcreteD4.restrictS4]
  have ht (hd : 2 ≤ d) : testAt x w hd l s i (ConcreteD4.restrictS4 x.P.S σ) =
      testAt x w hd l s i σ := by
    funext r
    simp only [testAt, he]
  unfold ellC
  by_cases hd : 2 ≤ d
  · simp only [represent, dif_pos hd, first, ht]
  · simp only [represent, dif_neg hd]

theorem gate_iff (hd : 2 ≤ d) (L : Plan d) (l : Selection d x.t) (s : Status x)
    (i : Index d x.t) (σ : x.V → Bool) {r : ℕ} (hr : r < (frame x w l s).R i) :
    ellC (represent x w L l s) i σ ≤ r ↔
      ∃ j, D0.firstTest hd ≤ j ∧ j ≤ r ∧ testAt x w hd l s i σ j := by
  classical
  simp only [ellC, represent, dif_pos hd, min_eq_left (first_le x w hd l s i σ)]
  let R := (frame x w l s).R i
  let A := insert R ((Ico (D0.firstTest hd) R).filter (testAt x w hd l s i σ))
  have hA : A.Nonempty := insert_nonempty _ _
  constructor
  · intro h
    have hm := min'_mem A hA
    have hne : A.min' hA ≠ R := (lt_of_le_of_lt h hr).ne
    have ha := mem_filter.mp ((mem_insert.mp hm).resolve_left hne)
    exact ⟨_,(mem_Ico.mp ha.1).1,h,ha.2⟩
  · rintro ⟨j,hn,hj,ht⟩
    exact le_trans (min'_le A j (mem_insert_of_mem
      (mem_filter.mpr ⟨mem_Ico.mpr ⟨hn,hj.trans_lt hr⟩,ht⟩))) hj


/-- A change elsewhere in the table cannot affect the test at this slot. -/
theorem first_congr (hd : 2 ≤ d) {l l' : Selection d x.t} (s : Status x)
    (i : Index d x.t) (h : l i = l' i) (σ : x.V → Bool) :
    first x w hd l s i σ = first x w hd l' s i σ := by
  have ht : testAt x w hd l s i σ = testAt x w hd l' s i σ := by
    funext r
    simp only [testAt, rowS, LvRows.apre, frame, h]
  simp only [first, ht, LvRows.R, frame, h]

theorem book_eq (i : Index d x.t) (a : Label d) (h : physical x w i = some a)
    (hw : weight x w i (physical x w i) ≠ 1) : physical x w i = book x w i := by
  have e := h.trans (physical_placed x w i a h).symm
  rw [e] at hw
  exact e.trans (book_active x w i hw).symm

theorem common_level (L : Plan d) (s : Status x) (i : Index d x.t)
    (h : physical x w i = book x w i) (σ : x.V → Bool) :
    ellC (actual x w L s) i σ = ellC (auxiliary x w L s) i σ := by
  by_cases hd : 2 ≤ d
  · simp only [ellC, actual, auxiliary, represent, dif_pos hd, first_congr x w hd s i h,
      LvRows.R, frame, h]
  · simp only [ellC, actual, auxiliary, represent, dif_neg hd, LvRows.R, frame, h]

/-! ## Physical forecasts

The direct pin uses the explicit spin. At a nonempty original tree the
operating sample is the redraw, including at a promoted terminal. Ordinary
short rows have no implicit baseline. Directional rows have no short branch.
-/

structure Draw (x : Instc d) where
  spin : Finset x.V
  redraw : Finset x.V
  status : Status x

def draw (X : Hid3.HidIdx3 x.V d) (η : Hid2.Hid0 X.toV2) : Draw x :=
  ⟨η.1,η.2.1,statusOf x X η.2.2.1⟩

def direct (σ : Finset x.V) (a : Label d) : ℝ :=
  match D4.slotRoot x w a.1 a.2 with
  | none => SCStops.pD d
  | some u => SCStops.pD d - if u ∈ σ then 1 else 0

def cap (L : Plan d) (rp : Rep x) (i : Index d x.t) : ℕ :=
  Geo3.rhoN4 x.P.GS (vertex x w) (rp.F.R i) L.Cm L.Cp x.t (rp.F.pos i)

def atDepth (L : Plan d) (η : Draw x) (i : Index d x.t) (r : ℕ) : ℝ :=
  let rp := actual x w L η.status
  match physical x w i with
  | none => 0
  | some a =>
    if rp.stat i then direct x w η.spin a
    else SCStops.pD d - rowT x.P.GS (vertex x w) rp.F i r (bv η.redraw)

def forecast (L : Plan d) (η : Draw x) (i : Index d x.t) : ℝ :=
  atDepth x w L η i (cap x w L (actual x w L η.status) i)

def explicitJ (rp : Rep x) (i : Index d x.t) : Bool :=
  match i with
  | .inl _ => rp.flat i
  | .inr _ => false

def baseline (L : Plan d) (η : Draw x) (i : Index d x.t) : ℝ :=
  let rp := actual x w L η.status
  if explicitJ x rp i then 0
  else atDepth x w L η i (ellC rp i (bv η.redraw))

def shortJ (L : Plan d) (η : Draw x) (i : Index d x.t) : ℝ :=
  if explicitJ x (actual x w L η.status) i then forecast x w L η i else 0

def incrementA (L : Plan d) (η : Draw x) (i : Index d x.t) (r : ℕ) : ℝ :=
  let rp := actual x w L η.status
  if rp.flat i then 0
  else rowA x.P.GS (vertex x w) L.Cm rp.F r (ellC rp) i (bv η.redraw)

def incrementE (L : Plan d) (η : Draw x) (i : Index d x.t) (r : ℕ) : ℝ :=
  let rp := actual x w L η.status
  if rp.flat i then 0
  else rowE x.P.GS (vertex x w) x.t L.Cm L.Cp rp.F r i (bv η.redraw)

/-- Directional values are available on arrival, before the designation.
The terminal has an arrival but no departure. -/
def Bsl (L : Plan d) (η : Draw x) (j : ℕ) (k : Fin d) : ℂ :=
  if hj : j < x.t+1 then (baseline x w L η (.inr (⟨j,hj⟩,k)) : ℂ) else 0

open Classical in
def Wenv (L : Plan d) (η : Draw x) (j m : ℕ) : ℝ :=
  let rows := (rowsV d x.t 1 (D0.roles d)).filter fun i =>
    0 < i.len ∧ j ≤ i.st ∧ i.st + i.len ≤ j + m
  (rows.sup fun i => Real.toNNReal |baseline x w L η i| : NNReal)

def eligible (rp : Rep x) (σ : Finset x.V) (i : Index d x.t) (r budget : ℕ) : Prop :=
  i ∈ rowsL rp ∧ rp.short i = false ∧ ellC rp i (bv σ) ≤ r ∧
    r < rp.F.R i ∧ r + i.len ≤ budget

/-- The disjoint even channel in the static certificates. -/
def rowEvent (i : Index d t) (r : ℕ) : Event :=
  ⟨0,i.st+i.off,r,i.len,2 * Nat.pair (Encodable.encode i) r⟩

def events (L : Plan d) (η : Draw x) : Finset (ℕ × ℕ) :=
  ConcreteD4.D7.evRows (actual x w L η.status) (bv η.redraw)

theorem eligible_event (L : Plan d) (η : Draw x) (i : Index d x.t) (r budget : ℕ)
    (h : eligible x (actual x w L η.status) η.redraw i r budget) :
    (Nat.pair (Encodable.encode i) r, (rowEvent i r).radius) ∈ events x w L η ∧
      (rowEvent i r).radius ≤ budget := by
  obtain ⟨hi,hs,he,hr,hb⟩ := h
  refine ⟨mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,hs⟩,?_⟩,hb⟩
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr hr,he⟩,rfl⟩


/-! ## The tuned comparison

The A20 atom and the other random tables do not select the slots.
Factoring through a status projection lets the same comparison be read
both on the tuned environment and in the ConcreteD adapters.
-/

abbrev Grid (L : Plan d) (p : Par) (x : Instc d) := tune L p x (M20 L p x)
abbrev Env (L : Plan d) (p : Par) (x : Instc d) :=
  SCB26.PhiEnv (Grid L p x) (hidden x L p).toV2

abbrev Data13 (x : Instc d) (St : Type) :=
  RD13L.FcData d x.t (Finset x.V) St (Index d x.t)

variable {St : Type}

def readStatus (L : Plan d) (p : Par) (τ : Env L p x) : Status x :=
  statusOf x (hidden x L p) τ.1

def fullWith (L : Plan d) (read : St → Status x) : Data13 x St where
  rows _ _ := rowsV d x.t 1 (D0.roles d)
  st _ _ i := i.st
  len _ _ i := i.len
  R w τ i :=
    let rp := auxiliary x w L (read τ)
    if rp.flat i then 0 else rp.F.R i
  fv w σ τ := fvR x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ
  Bv w σ τ := bvR x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ
  A w σ τ := aR x.P L.Cm w (auxiliary x w L (read τ)) σ
  E w σ τ := eR x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ
  W w σ τ := wR x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ
  Bs w σ τ := bsR x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ

/-- Both comparison entries are Bv. The full telescope remains available
for the estimate before the nonnegative sum is dropped. -/
def staticWith (L : Plan d) (read : St → Status x) : Data13 x St :=
  let D := fullWith x L read
  { D with
    R := fun _ _ _ => 0
    fv := D.Bv
    A := fun _ _ _ _ _ => 0
    E := fun _ _ _ _ _ => 0
    W := fun w σ τ => ConcreteD.Adv.wStat x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ
    Bs := fun w σ τ => ConcreteD.Adv.bsStat x.P L.Cm L.Cp w (auxiliary x w L (read τ)) σ }

def fullRows (L : Plan d) (p : Par) (x : Instc d) : Data13 x (Env L p x) :=
  fullWith x L (readStatus x L p)

def comparison (L : Plan d) (p : Par) (x : Instc d) : Data13 x (Env L p x) :=
  staticWith x L (readStatus x L p)

section Adapter
variable {m : ℕ} {K : PhiConst2} (L : Plan d) (A : InstA m K x.P x.t)

def rep (w : Word d x.t) (dat : StopsDat A.K A.X.toV2) (_ : AtomA A) : Rep x :=
  auxiliary x w L (statusOf x A.X dat.1)

theorem fullWith_eq :
    fullWith x L (fun τ : St13 A => statusOf x A.X τ.1.1) =
      ofRows A L.Cm L.Cp (rep x L A) := rfl

theorem staticWith_eq :
    staticWith x L (fun τ : St13 A => statusOf x A.X τ.1.1) =
      ConcreteD.Adv.ofStatic A L.Cm L.Cp (rep x L A) := rfl

end Adapter

theorem n16 (L : Plan d) (p : Par) : (comparison L p x).N16 x.P := by
  intro w _ σ τ i _
  simp only [comparison, staticWith, RD13L.rowTel, range_zero, sum_empty,
    add_zero, Nat.not_lt_zero, false_implies, forall_const, and_self]

theorem score_le (L : Plan d) (p : Par) (κ b : ℝ) (σ : Finset x.V) (τ : Env L p x) :
    (comparison L p x).score κ b w σ τ ≤ (fullRows L p x).score κ b w σ τ :=
  sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_left (ConcreteD.Adv.smaller _ _ _ _ _) (Real.exp_pos _).le

theorem window_cover (L : Plan d) (p : Par) : (comparison L p x).WCover x.P 1 := by
  intro w _ σ τ j _ m _
  simp only [comparison, staticWith, fullWith, ConcreteD.Adv.wStat, one_mul]
  convert ConcreteD.Adv.sup_sq_le_sum _
    (fun i => bvR x.P L.Cm L.Cp w (auxiliary x w L (readStatus x L p τ)) σ i) using 2
  congr

theorem slot_cover (L : Plan d) (p : Par) (Z : Word d x.t → ℝ) :
    (comparison L p x).BCover x.P 1 0 Z := by
  intro w _ σ τ
  have hfilt :
      ((comparison L p x).rows w τ).filter (fun i => (comparison L p x).len w τ i = 0) =
        (univ : Finset (Fin (x.t+1) × Fin d)).image Sum.inr := by
    ext i
    rw [mem_filter, mem_image]
    cases i with
    | inl a =>
      simp only [comparison, staticWith, fullWith, rowsV, mem_filter, mem_univ, true_and,
        Idx13.valid, Idx13.len, reduceCtorEq, and_false, exists_false, iff_false]
      rintro ⟨⟨h, _⟩, h0⟩
      omega
    | inr q => simp [comparison, staticWith, fullWith, rowsV, Idx13.valid, Idx13.len]
  simp only [bslSumW, one_mul, zero_mul, add_zero]
  refine le_of_eq ?_
  rw [hfilt, sum_image (fun _ _ _ _ h => Sum.inr.inj h), Fintype.sum_prod_type,
    Finset.sum_range]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  simp only [comparison, staticWith, fullWith, ConcreteD.Adv.bsStat, j.isLt, ↓reduceDIte,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]


/-! ## Internal tapes

The address contains the chronological slot prefix, ending at arrival
for a direction. It includes the true leaf offset, irrespective of the
last processing position. Record the requested, filled and booked slots
separately. These are internal addresses, before D9's physical projection.
-/

def rowKey (i : Index d x.t) : Tape :=
  let role := match i with
    | .inl q => q.2.2.2.val
    | .inr q => q.2.val
  let pre := Vals2.slotPre w (min x.t (i.st+i.len))
  [Encodable.encode i, i.st, i.len, i.off, role, pre.length] ++
    pre.map (fun k => (k.map Fin.val).getD d)

open Classical in
def describe (L : Plan d) (i : Index d x.t) (l : Option (Label d)) : Tape :=
  let W := weight x w i l
  let j := (l.map Prod.fst).getD i.st
  let k := (l.map fun a => a.2.val).getD d
  let u := l.bind fun a => D4.slotRoot x w a.1 a.2
  let R := (u.map (originalDepth x)).getD 0
  [j,k,vEnc (vertex x w j),Encodable.encode ((previous x w j).map vEnc),
    Encodable.encode (u.map vEnc),R,SCTransport.rIdx d W,(decide (W = 1)).toNat,
    (short x w L i l).toNat]

def tape (L : Plan d) (p : Par) (i : Index d x.t) : Tape :=
  rowKey x w i ++ [(Grid L p x).Hc,(Grid L p x).M20,horizon L p x,L.Cm,L.Cp] ++
    describe x w L i (physical x w i) ++ describe x w L i (placed x w i) ++
    describe x w L i (book x w i)

theorem tape_injective (L : Plan d) (p : Par) : Function.Injective (tape x w L p) := by
  intro i j h
  have he := congrArg List.head? h
  simp only [tape, rowKey, List.cons_append, List.head?_cons, Option.some.injEq] at he
  exact Encodable.encode_injective he

end D6

/-- A:490. Enumerate once, independently of spins, statuses and atoms. -/
def rows (L : Plan d) (p : Par) (x : Instc d) : Word d x.t → List Tape :=
  fun w => (ConcreteD.rowsV d x.t 1 (D0.roles d)).toList.map (D6.tape x w L p)

namespace D6
open ConcreteD SCLevels

variable (x : Instc d) (w : Word d x.t)

theorem mem_rows (L : Plan d) (p : Par) (i : Index d x.t) :
    tape x w L p i ∈ rows L p x w ↔ i.valid := by
  rw [rows, List.mem_map]
  simp only [mem_toList, rowsV, mem_filter, mem_univ, true_and, (tape_injective x w L p).eq_iff,
    exists_eq_right]

theorem rows_nodup (L : Plan d) (p : Par) : (rows L p x w).Nodup :=
  List.Nodup.map (tape_injective x w L p) (Finset.nodup_toList _)

/-! ## Agreement on the comparison domain -/

private theorem reverse_path {V : Type} [Fintype V] [DecidableEq V]
    (P : DirectedProblem V d) (u : Word d t) (b : BareState V)
    (hb : P.bareRun u = some b) :
    (SCGreen.barePath P u).reverse = (List.range (t+1)).map (SCB25.bareVtx P u) := by
  induction t generalizing b with
  | zero => simp [SCGreen.barePath, List.range_succ, SCB25.bareVtx_zero]
  | succ t ih =>
    have hbind : (P.bareRun (Fin.tail u)).bind (fun b₀ => P.bareStep b₀ (u 0)) = some b := hb
    obtain ⟨b₀,h₀,_⟩ := Option.bind_eq_some_iff.mp hbind
    have hp : SCGreen.barePath P u = b.cur :: SCGreen.barePath P (Fin.tail u) := by
      simp only [SCGreen.barePath,hb]
    have he : SCB25.bareVtx P u (t+1) = b.cur := by
      rw [SCB25.bareVtx, dif_pos le_rfl, SCB25.wordPref_self, hb]
    rw [hp, List.reverse_cons, ih _ _ h₀, List.range_succ (n := t+1), List.map_append,
      List.map_singleton, he]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj' : j ≤ t := Nat.le_of_lt_succ (List.mem_range.mp hj)
    have hpre : SCB25.wordPref u j (by omega) = SCB25.wordPref (Fin.tail u) j hj' := by
      funext i
      simp only [SCB25.wordPref, Fin.tail]
      congr 1
      ext
      dsimp
      omega
    unfold SCB25.bareVtx
    rw [dif_pos hj', dif_pos (by omega : j ≤ t+1), hpre]

theorem vertex_eq (hw : (x.P.bareRun w).isSome) : vertex x w = bbOf x.P w := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hw
  funext j
  rw [bbOf, reverse_path _ _ _ hb, List.getD_eq_getElem?_getD]
  by_cases hj : j ≤ x.t
  · simp [vertex, Nat.lt_succ_of_le hj]
  · simp [vertex, SCB25.bareVtx, hj, Nat.not_lt.mpr (Nat.lt_of_not_ge hj)]

theorem direct_bound (hd : 2 ≤ d) (σ : Finset x.V) (a : Label d) :
    |direct x w σ a| ≤ 1 := by
  have h : 1 ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hp : SCStops.pD d ≤ 1 := one_div_le_one_div_of_le zero_lt_one h |>.trans (by norm_num)
  have h0 : 0 ≤ SCStops.pD d := by unfold SCStops.pD; positivity
  unfold direct
  split
  · exact (abs_of_nonneg h0).le.trans hp
  · split_ifs <;> rw [abs_le] <;> constructor <;> linarith


/-- Unit prices dominate the physical direct pins. All other nonzero
baselines read exactly the same promotion table and retained level. -/
theorem baseline_le (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (η : Draw x) (i : Index d x.t) :
    |baseline x w L η i| ≤ |bvR x.P L.Cm L.Cp w (auxiliary x w L η.status) η.redraw i| := by
  classical
  let A := actual x w L η.status
  let B := auxiliary x w L η.status
  by_cases hj : explicitJ x A i = true
  · rw [baseline, if_pos hj, abs_zero]
    exact abs_nonneg _
  rw [baseline, if_neg hj, atDepth]
  cases hl : physical x w i with
  | none => exact (abs_zero.le.trans (abs_nonneg _))
  | some a =>
    dsimp only
    have hwgt : weight x w i (book x w i) = weight x w i (physical x w i) := by
      rw [book_weight, physical_placed x w i a hl, hl]
    have hs : B.stat i = A.stat i := by
      simp only [B, A, actual, auxiliary, represent, hwgt]
    by_cases hu : A.stat i = true
    · have hb := hs.trans hu
      have hf : B.flat i = true := by simp [RowRep.flat,hb]
      rw [if_pos hu, bvR, if_pos hf, fvR, if_pos hb, abs_one]
      exact direct_bound x w hd η.spin a
    have hne : weight x w i (physical x w i) ≠ 1 := by
      intro h
      exact hu (decide_eq_true h)
    have eq := book_eq x w i a hl hne
    have hshort : B.short i = A.short i := by
      simp only [B, A, actual, auxiliary, represent, eq]
    have hf : B.flat i ≠ true := by
      rw [RowRep.flat, hs, hshort]
      change A.flat i ≠ true
      cases i with
      | inl p => exact hj
      | inr q => simpa [A, actual, represent, RowRep.flat, short] using hu
    rw [if_neg hu, bvR, if_neg hf, common_level x w L η.status i eq, vertex_eq x w hw]
    exact le_of_eq (by
      simp only [rowT, LvRows.apre, actual, auxiliary, represent, frame, eq])

theorem envelope_le (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (η : Draw x) (j m : ℕ) :
    Wenv x w L η j m ≤ ConcreteD.Adv.wStat x.P L.Cm L.Cp w
      (auxiliary x w L η.status) η.redraw j m := by
  classical
  apply NNReal.coe_le_coe.mpr
  refine Finset.sup_le fun i hi => ?_
  obtain ⟨hv,_,hj,hm⟩ := mem_filter.mp hi
  exact Finset.le_sup_of_le (mem_filter.mpr ⟨hv,hj,hm⟩)
    (Real.toNNReal_mono (baseline_le x w hd hw L η i))

theorem slot_le (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (L : Plan d) (η : Draw x) (j : ℕ) (k : Fin d) :
    ‖Bsl x w L η j k‖ ≤ ‖ConcreteD.Adv.bsStat x.P L.Cm L.Cp w
      (auxiliary x w L η.status) η.redraw j k‖ := by
  unfold Bsl ConcreteD.Adv.bsStat
  split
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact baseline_le x w hd hw L η _
  · exact le_rfl


/-! The following projections are before adjoining independent atoms. -/

abbrev Sample (L : Plan d) (p : Par) (x : Instc d) :=
  Hid2.Hid (Grid L p x) (hidden x L p).toV2

variable (L : Plan d) (p : Par)

def observed (η : Sample L p x) : Draw x :=
  draw x (hidden x L p) (Hid2.drop (Grid L p x) (hidden x L p).toV2 η)

def environment : Sample L p x → Env L p x :=
  SCB26.phiEnv (Grid L p x) (hidden x L p).toV2

theorem wdom (hd : 2 ≤ d) :
    (comparison L p x).WDom x.P (fun η : Sample L p x => η.2.1) (environment x L p)
      (fun u η => Wenv x u L (observed x L p η)) := by
  intro u hu η b _
  unfold winSumW
  refine sum_le_sum fun j _ => sum_le_sum fun m _ =>
    mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _)
    (envelope_le x u hd hu L (observed x L p η) j m) 2

theorem bdom (hd : 2 ≤ d) :
    (comparison L p x).BDom x.P (fun η : Sample L p x => η.2.1) (environment x L p)
      (fun u η => Bsl x u L (observed x L p η)) := by
  intro u hu η
  unfold bslSumW
  exact sum_le_sum fun j _ => sum_le_sum fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (slot_le x u hd hu L (observed x L p η) j k) 2

open MeasureTheory in
private theorem measurable_status {β : Type} [MeasurableSpace β] (K : PhiConst2)
    (X : Hid2.HidIdx x.V d) (f : Finset x.V → (X.St → Bool) → β) :
    Measurable (fun η : Hid2.Hid K X => f η.2.1 η.2.2.1) := by
  have h : Measurable fun η : Hid2.Hid K X => (η.2.1,η.2.2.1) :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  exact (measurable_of_finite (Function.uncurry f)).comp h

open MeasureTheory in
theorem comparison_measurable :
    (∀ j m, Measurable (fun η : Sample L p x =>
      (comparison L p x).W w η.2.1 (environment x L p η) j m)) ∧
    (∀ j k, Measurable (fun η : Sample L p x =>
      (comparison L p x).Bs w η.2.1 (environment x L p η) j k)) := by
  let X := hidden x L p
  constructor
  · intro j m
    exact measurable_status x (Grid L p x) X.toV2 (fun σ s =>
      ConcreteD.Adv.wStat x.P L.Cm L.Cp w
        (auxiliary x w L (statusOf x X s)) σ j m)
  · intro j k
    exact measurable_status x (Grid L p x) X.toV2 (fun σ s =>
      ConcreteD.Adv.bsStat x.P L.Cm L.Cp w
        (auxiliary x w L (statusOf x X s)) σ j k)

end D6
end CritFPTAS.CA1V2J
end
