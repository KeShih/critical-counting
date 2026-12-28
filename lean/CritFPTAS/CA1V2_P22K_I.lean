import CritFPTAS.CA1V2_P22

/-!
# CA-1 v2, P22K. Frozen sub-interface for `Each.registers`

Target: the hypothesis `h_registers` of `CA1V2_Asm.lean` (CA1V2JSelected.lean:104–116,200).
Plan and truth assessment: `reports/P22K-plan.md`.

The record side of `P22.placementComparison` is split at the dictionary row.
`RecordSum.reportSum` reads every selected report from the *first realizing row*
of the private table, which in general is a live word `v ≠ w`. Replacing that row
by the actual word itself gives `selfSum`. The pieces are:

* `PieceA1a` (fibre jets): two live rows realizing the same report have the same
  specialized jet sum.
* `PieceA1b` (forward issuance): a realizing row whose demands pass on the actual
  path forces an actual occurrence of the report.
* `PieceA2` (self factorization): `selfSum` agrees with the recorded expansion
  `P22.expected` modulo the retained ideal.
* `PieceB` (schedule side): `P22.sweepComparison`.

`registers_of_pieces` proves the exact `h_registers` statement from the four
pieces. `rowTransport_of` proves the per-instance row transport from A1a and A1b,
and `reportSum_eq_self` replaces the dictionary rows by the actual word.
No piece is assumed inside a definition. Every hypothesis is named here.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-! ## The actual word as its own dictionary row -/

/-- All occurrences of the actual word with this report, in list order. -/
def selfRealized (g : D11.Context x) (s : Code d) : List (Dictionary.Report L p x) :=
  (D11.matching L p x w g s).map (Prod.mk w)

open Classical in
/-- `Dictionary.selectedReports` with the first realizing row replaced by `w`. -/
def selfSelected (g : D11.Context x) (b : Trial) (s : Code d) :
    List (Dictionary.Report L p x) :=
  if D11.hit L p x u.fixed g b s ∧ D11.canonical s ∧ D11.pieces s = [s] then
    selfRealized L p x w g s else []

/-- `RecordSum.reports` with `selfSelected`. -/
def selfReports (j : Fin x.t) (b : Trial) (G : P22.Label p x → D11.Context x) :
    List (RecordSum.Weight L p x) :=
  if trialKind b = .rcd then
    RecordSum.zeroChoice :: (univ : Finset (P22.Label p x)).toList.flatMap fun a =>
      (selfSelected L p x w u (G a) b (List.ofFn a.2)).map
        (RecordSum.fromReport Q L p x w ρ u j)
  else [RecordSum.zeroChoice]

def selfRows (j : Fin x.t) (b : Trial) : List (List (RecordSum.Weight L p x)) :=
  match P22.frame p x w j b with
  | none => []
  | some (_,G) => [selfReports Q L p x w ρ u j b G]

def selfTable (js : List (Fin x.t)) : List (List (RecordSum.Weight L p x)) :=
  js.flatMap fun j => (List.finRange (4+4)).flatMap (selfRows Q L p x w ρ u j)

/-- `RecordSum.reportSum` with every selected report read on the actual word. -/
def selfSum (T : D11.Signs L p x) : RPol :=
  ((D4.product (selfTable Q L p x w ρ u (List.finRange x.t).reverse)).map fun rs =>
    RecordSum.observe (RecordSum.keep L p x T) (RecordSum.merge rs)).sum

/-! ## The pieces at one instance -/

/-- A1a at one instance. Any two live realizing rows of a selected single-piece
report have the same specialized jet sum, at every fixed base and every priority
table. The report is the snapshot of the actual word `w` at its clock. -/
def FibreJets : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ v : Word d x.t, x.P.live v →
      D11.matching L p x v (Reports.snap x w n hn s) s ≠ [] →
      D11.matching L p x w (Reports.snap x w n hn s) s ≠ [] →
    ∀ f : D11.Priorities x m,
      AH.setE1 ((D11.matching L p x v (Reports.snap x w n hn s) s).map fun q =>
          piece Q L p x v (fun i => f (depKey x.P v i)) q.parts u.fixed).sum =
        AH.setE1 ((D11.matching L p x w (Reports.snap x w n hn s) s).map fun r =>
          piece Q L p x w (fun i => f (depKey x.P w i)) r.parts u.fixed).sum

/-- A1b at one instance. An occurrence of a live realizing row whose demands
pass on the actual word forces an actual occurrence of the same report. -/
def Forward : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ v : Word d x.t, x.P.live v →
    ∀ q ∈ D11.matching L p x v (Reports.snap x w n hn s) s,
      Dictionary.verdict L p x w v q ≠ 0 →
      D11.matching L p x w (Reports.snap x w n hn s) s ≠ []

/-- Row transport at one instance: for every continuation test, the first
realizing row and the actual word give the same tested sum. -/
def RowTransport : Prop :=
  ∀ (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial), trialKind b = .rcd →
    s.length ≤ cutL p.CQ x.n x.s →
    D11.hit L p x u.fixed (Reports.snap x w n hn s) b s = true →
    D11.canonical s → D11.pieces s = [s] →
    ∀ (f : D11.Priorities x m) (K : Dictionary.Check L p x),
      ((Dictionary.realized L p x (Reports.snap x w n hn s) s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
      ((selfRealized L p x w (Reports.snap x w n hn s) s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum

/-- A2 at one instance and one physical negative set. -/
def SelfFactor (T : D11.Signs L p x) : Prop :=
  selfSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) ∈
    rd5i_I (H p x - D11.signCost L p x T)

/-! ## The four pieces at the selected design (binders of `CA1V2_Asm.h_registers`) -/

/-- A1a: fibre jet transport between live realizing rows. -/
def PieceA1a : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
      FibreJets Q (plan hd Q ε h) p x w u

/-- A1b: forward issuance of a realized report on the actual word. -/
def PieceA1b : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ u : Trace.Base (plan hd Q ε h) p x,
      Forward (plan hd Q ε h) p x w u

/-- A2: the reports of the actual word reproduce the recorded expansion. -/
def PieceA2 : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      SelfFactor Q (plan hd Q ε h) p x w ρ u T

/-- B: the schedule side, unchanged from `P22.sweepComparison`. -/
def PieceB : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x)
      (T : D11.Signs (plan hd Q ε h) p x),
      T ⊆ chosen (plan hd Q ε h) p x w univ →
      D11.signCost (plan hd Q ε h) p x T ≤ H p x →
      (T : Set (D7.SignAddr (plan hd Q ε h) p x)).Pairwise
        (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)) →
      sweepComparison Q (plan hd Q ε h) p x w ρ u T

/-! ## Reductions -/

section Transport
variable {Q L p x w u}

private theorem identifiers_eq {v v' : Word d x.t} {r q : D11.Record L p x}
    (e : Dictionary.Same L p x v v' r q) :
    Dictionary.identifiers L p x v r = Dictionary.identifiers L p x v' q := by
  unfold Dictionary.identifiers Dictionary.addresses
  rw [Multiset.coe_eq_coe.mpr (Dictionary.Same.ids_perm L p x v v' e), e.demands]

private theorem verdict_eq_one {v v' : Word d x.t} {r q : D11.Record L p x}
    (e : Dictionary.Same L p x v v' r q) :
    Dictionary.verdict L p x v v' q = 1 :=
  Dictionary.Same.resolve L p x v v' e

/-- The first realizing row, when it exists. -/
private theorem realized_cases (g : D11.Context x) (s : Code d) :
    Dictionary.realized L p x g s = [] ∨
      ∃ v, x.P.live v ∧ D11.matching L p x v g s ≠ [] ∧
        Dictionary.realized L p x g s = (D11.matching L p x v g s).map (Prod.mk v) := by
  classical
  unfold Dictionary.realized
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i v rs he
    have hm := List.mem_of_find?_eq_some he
    have hp := List.find?_some he
    obtain ⟨z,hz,hz'⟩ := List.mem_map.mp hm
    cases hz'
    refine Or.inr ⟨v,(mem_filter.mp (mem_toList.mp hz)).2,?_,rfl⟩
    intro hr
    rw [hr] at hp
    simp at hp

private theorem realized_nonempty (hw : x.P.live w) (g : D11.Context x) (s : Code d)
    (hm : D11.matching L p x w g s ≠ []) : Dictionary.realized L p x g s ≠ [] := by
  classical
  unfold Dictionary.realized
  dsimp only
  split
  · rename_i he
    have hw' : w ∈ D11.liveWords x := by
      unfold D11.liveWords
      exact mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hw⟩)
    have h := List.find?_eq_none.mp he (w,D11.matching L p x w g s)
      (List.mem_map.mpr ⟨w,hw',rfl⟩)
    exact absurd (List.isEmpty_iff.mp (by simpa only [Bool.not_eq_true',Bool.not_eq_false] using h)) hm
  · rename_i v rs he
    have hp : rs ≠ [] := by
      have h := List.find?_some he
      intro hr
      rw [hr] at h
      simp at h
    intro hnil
    exact hp (List.map_eq_nil_iff.mp hnil)

/-- Row transport from fibre jets and forward issuance. -/
theorem rowTransport_of (hw : x.P.live w) (hA : FibreJets Q L p x w u)
    (hB : Forward L p x w u) : RowTransport Q L p x w u := by
  classical
  intro n hn s b hb hl hh hc hp f K
  set g := Reports.snap x w n hn s with hg
  by_cases hm : D11.matching L p x w g s = []
  · have hr : ((selfRealized L p x w g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum = 0 := by
      simp [selfRealized,hm]
    rw [hr]
    rcases realized_cases (L := L) (p := p) (x := x) g s with he|⟨v,hv,_,he⟩
    · simp [he]
    rw [he,List.map_map]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    have hv0 : Dictionary.verdict L p x w v q = 0 := by
      by_contra hne
      exact (hB n hn s b hb hl hh hc hp v hv q hq hne) hm
    simp [Dictionary.pay,hv0]
  · obtain ⟨r₀,hr₀⟩ := List.exists_mem_of_ne_nil _ hm
    rcases realized_cases (L := L) (p := p) (x := x) g s with he|⟨v,hv,hvm,he⟩
    · exact absurd he (realized_nonempty hw g s hm)
    let κ := K (Dictionary.identifiers L p x w r₀) r₀.neg.toList
    have hleft : ((Dictionary.realized L p x g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
        AH.setE1 ((D11.matching L p x v g s).map fun q =>
          piece Q L p x v (fun i => f (depKey x.P v i)) q.parts u.fixed).sum * κ := by
      rw [he,List.map_map,map_list_sum,List.map_map,← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro q hq
      have e := Dictionary.same_of_matching L p x w v hw hv g s r₀ q hr₀ hq
      simp only [Function.comp_apply,Dictionary.pay,verdict_eq_one e,map_one,mul_one,κ,
        ← identifiers_eq e,e.neg]
    have hright : ((selfRealized L p x w g s).map fun a =>
        Dictionary.pay Q L p x w u f a *
          K (Dictionary.identifiers L p x a.1 a.2) a.2.neg.toList).sum =
        AH.setE1 ((D11.matching L p x w g s).map fun r =>
          piece Q L p x w (fun i => f (depKey x.P w i)) r.parts u.fixed).sum * κ := by
      rw [selfRealized,List.map_map,map_list_sum,List.map_map,← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro r hr
      have e := Dictionary.same_of_matching L p x w w hw hw g s r₀ r hr₀ hr
      simp only [Function.comp_apply,Dictionary.pay,verdict_eq_one e,map_one,mul_one,κ,
        ← identifiers_eq e,e.neg]
    rw [hleft,hright,hA n hn s b hb hl hh hc hp v hv hvm hm f]

end Transport

section Fold
variable {L p x}

private theorem fold_append (A B : List (List (RecordSum.Weight L p x)))
    (K : Dictionary.Check L p x) :
    RecordSum.fold (A ++ B) K = RecordSum.fold A (RecordSum.fold B K) := by
  simp [RecordSum.fold,List.foldr_append]

private theorem fold_flatMap {α : Type} (l : List α)
    (f g : α → List (List (RecordSum.Weight L p x)))
    (h : ∀ a ∈ l, ∀ K, RecordSum.fold (f a) K = RecordSum.fold (g a) K)
    (K : Dictionary.Check L p x) :
    RecordSum.fold (l.flatMap f) K = RecordSum.fold (l.flatMap g) K := by
  induction l generalizing K with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,fold_append,fold_append,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),h a List.mem_cons_self]

end Fold

section Rows
variable {Q L p x w ρ u}

private theorem select_eq (hT : RowTransport Q L p x w u) (n : ℕ) (hn : n ≤ x.t)
    (s : Code d) (hl : s.length ≤ cutL p.CQ x.n x.s) (b : Trial) (hb : trialKind b = .rcd)
    (j : Fin x.t) (K : Dictionary.Check L p x) :
    ((Dictionary.selectedReports L p x u (Reports.snap x w n hn s) b s).map
        (RecordSum.fromReport Q L p x w ρ u j) |>.map (RecordSum.observe K)).sum =
      ((selfSelected L p x w u (Reports.snap x w n hn s) b s).map
        (RecordSum.fromReport Q L p x w ρ u j) |>.map (RecordSum.observe K)).sum := by
  classical
  unfold Dictionary.selectedReports selfSelected
  split
  · rename_i h
    rw [List.map_map,List.map_map]
    simpa only [Function.comp_def,RecordSum.observe,RecordSum.fromReport] using
      hT n hn s b hb hl h.1 h.2.1 h.2.2 (D11.byKey x w ρ j) K
  · rfl

private theorem push_eq (hw : x.P.live w) (hT : RowTransport Q L p x w u)
    (j : Fin x.t) (b : Trial) {v : x.V} {G : P22.Label p x → D11.Context x}
    (hf : P22.frame p x w j b = some (v,G)) (K : Dictionary.Check L p x) :
    RecordSum.push (RecordSum.reports Q L p x w ρ u j b G) K =
      RecordSum.push (selfReports Q L p x w ρ u j b G) K := by
  funext ids neg
  unfold RecordSum.push RecordSum.reports selfReports
  split
  · rename_i hb
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    refine congrArg₂ (· + ·) rfl ?_
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    simp only [List.flatMap_def,List.sum_flatten,List.map_map,Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    have hG := (Reports.frame_report p x w hw j b hf a).2
    have hl : (List.ofFn a.2).length ≤ cutL p.CQ x.n x.s := by
      rw [List.length_ofFn]
      exact Nat.le_of_lt_succ a.1.isLt
    have h := select_eq (ρ := ρ) hT _ (Reports.time_le x j b) (List.ofFn a.2) hl b hb j
      (fun js ns => K (ids+js) (neg++ns))
    rw [← hG] at h
    simpa only [List.map_map,Function.comp_def] using h
  · rfl

/-- Replacing every dictionary row by the actual word leaves the report sum unchanged. -/
theorem reportSum_eq_self (hw : x.P.live w) (hT : RowTransport Q L p x w u)
    (T : D11.Signs L p x) :
    RecordSum.reportSum Q L p x w ρ u T = selfSum Q L p x w ρ u T := by
  have key : ∀ K, RecordSum.fold (RecordSum.table Q L p x w ρ u (List.finRange x.t).reverse) K =
      RecordSum.fold (selfTable Q L p x w ρ u (List.finRange x.t).reverse) K := by
    intro K
    unfold RecordSum.table selfTable
    apply fold_flatMap
    intro j _ K'
    apply fold_flatMap
    intro b _ K''
    unfold RecordSum.rows selfRows
    cases hf : P22.frame p x w j b with
    | none => rfl
    | some z =>
      obtain ⟨v,G⟩ := z
      simp only [RecordSum.fold,List.foldr_cons,List.foldr_nil]
      exact push_eq hw hT j b hf _
  have h := congrFun (congrFun (key (RecordSum.keep L p x T)) 0) []
  rw [RecordSum.fold_initial,RecordSum.fold_initial] at h
  exact h

end Rows

section Assembly
variable {Q L p x w ρ u}

/-- The record side from row transport and self factorization. -/
theorem placement_of (hw : x.P.live w) (hT : RowTransport Q L p x w u)
    (T : D11.Signs L p x) (hc : D11.signCost L p x T ≤ H p x)
    (hF : SelfFactor Q L p x w ρ u T) :
    placementComparison Q L p x w ρ u T := by
  unfold placementComparison
  have ht := RecordSum.tail Q L p x w ρ u hw T hc
  rw [reportSum_eq_self hw hT T] at ht
  have he : RecordSum.retained Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T) =
      -(selfSum Q L p x w ρ u T - RecordSum.retained Q L p x w ρ u T) +
        (selfSum Q L p x w ρ u T - AH.setE1 (expected Q L p x w ρ u T)) := by ring
  rw [he]
  exact add_mem (neg_mem ht) hF

end Assembly

/-- **Assembly.** The four pieces give the exact `h_registers` hypothesis of
`CA1V2_Asm.lean`. -/
theorem registers_of_pieces (hA : PieceA1a) (hF : PieceA1b) (hS : PieceA2) (hB : PieceB) :
    ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
      (p : Par) (x : Instc d), OK (plan hd Q ε h).K ε p x →
        let D := make hd Q ε h p x
        Exchange D (middle D (aux hd Q ε h p x)) (readSum D) := by
  intro d m hd Q ε h p x hx
  exact exchange_of_families hd Q ε h p x hx fun w hw ρ u T hs hc hd' =>
    ⟨hB hd Q ε h p x hx w hw ρ u T hs hc hd',
      placement_of hw (rowTransport_of hw (hA hd Q ε h p x hx w hw u) (hF hd Q ε h p x hx w hw u))
        T hc (hS hd Q ε h p x hx w hw ρ u T hs hc hd')⟩

#print axioms rowTransport_of
#print axioms reportSum_eq_self
#print axioms placement_of
#print axioms registers_of_pieces

end CritFPTAS.CA1V2J.P22.K
end
