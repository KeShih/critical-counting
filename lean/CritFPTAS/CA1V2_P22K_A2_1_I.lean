import CritFPTAS.CA1V2_P22K_A2_I

/-!
# CA-1 v2, P22K-A2_1. Frozen third level of `A2_1` (issuance completeness)

Target: `P22.K.A2.A2_1` of `CA1V2_P22K_A2_I.lean` (plan: `reports/P22K-A2-plan.md` §§3, 5).

`Issued` asks four things of a retained record of the actual word with nonzero
specialized jet. Two of them hold for every frame code and every issuing view and are
proved here: the code is canonical and single-piece (C), and the `D10.attempt`
preconditions hold (D). The rest is split in two pieces.

* `CodeFits` (B): the record has a frame code of length at most `cutL p.CQ x.n x.s`.
* `Certified` (V, E, F): at its issuing clock the actual word has a payable ticket whose
  stamp is reported on every bare word extending the issuing view (`Recurs`).

`a2_1_of_pieces : CodeFits → Certified → A2_1` is proved here, and so is the converse
`pieces_of_a2_1`. The split is therefore tight. Every record trial has the same tests,
so `Certified` is stated at the single record trial `rcdTrial`.
No piece is assumed inside a definition. Every hypothesis is named here.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.S1
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)

/-! ## The issuing view and its certificates -/

/-- The record trial of the real block. -/
def rcdTrial : Trial := ⟨3, by decide⟩

/-- `D10.view` of the actual word at an arbitrary clock `n`, for the string `s` on trial `b`. -/
def issueView (n : ℕ) (s : Code d) (b : Trial) : D10.View x.V d :=
  ⟨n, D6.vertex x w n, b, s,
    (D10.facts x w n).filter fun z => z.1 ∈ D10.asks x (D6.vertex x w n) s⟩

/-- The stamp of the ticket `c` is reported on every bare word extending the view `V`. -/
def Recurs (V : D10.View x.V d) (a : D6.Draw x) (c : D10.Ticket x.V) : Prop :=
  ∀ w' : Word d x.t, D10.extendsView x V w' →
    D10.stamp x V.site V.code c ∈ D10.reports L p x V a w'

/-- A certificate of the actual word at clock `n`, for the string `s` with required set `U`:
a ticket of the actual draw, payable on the record trial, whose stamp recurs. -/
def Certificate (n : ℕ) (s : Code d) (U : Finset x.V) (c : D10.Ticket x.V) : Prop :=
  c ∈ D10.tickets L p x w (D10.observe L p x u.fixed) ∧
    D10.payable L x (D6.vertex x w n) rcdTrial s U c ∧
    Recurs L p x (issueView x w n s rcdTrial) (D10.observe L p x u.fixed) c

/-! ## The two pieces at the selected design (binders of `A2_1`) -/

/-- (B) A retained record with nonzero specialized jet has a frame code within the cutoff. -/
def CodeFits : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x),
    ∀ r ∈ D11.records (plan hd Q ε h) p x w, Retained (plan hd Q ε h) p x r →
      AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 →
      ∃ s : Code d, D11.recordCode (plan hd Q ε h) p x w r = some s ∧
        s.length ≤ cutL p.CQ x.n x.s

/-- (V, E, F) A retained record with nonzero specialized jet and a code within the cutoff
has a certificate at its issuing clock. -/
def Certified : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : Trace.Base (plan hd Q ε h) p x),
    ∀ r ∈ D11.records (plan hd Q ε h) p x w, Retained (plan hd Q ε h) p x r →
      AH.setE1 (piece Q (plan hd Q ε h) p x w ρ r.parts u.fixed) ≠ 0 →
      ∀ s : Code d, D11.recordCode (plan hd Q ε h) p x w r = some s →
        s.length ≤ cutL p.CQ x.n x.s →
      ∃ c : D10.Ticket x.V, Certificate (plan hd Q ε h) p x w u
        (clock (plan hd Q ε h) p x w r) s (D11.required (plan hd Q ε h) p x w r.parts r.neg) c

/-! ## (C) Frame codes are canonical single pieces -/

section Shape

theorem bounce_sep (hd : 1 ≤ d) (v : x.V) (b : Bool) :
    Fin.last (d+1) ∉ D10.bounce x v b := by
  have hk : D10.bitPort (d := d) b ≠ Fin.last (d+1) := by
    intro e
    have h1 : b.toNat = d + 1 := congrArg Fin.val e
    cases b
    · simp at h1
    · simp at h1
      omega
  simp only [D10.bounce]
  split
  · simpa using hk.symm
  · next y _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨hk.symm, fun e => ?_⟩
    have h1 : d + 1 = D5.port x y v % (d+1) := congrArg Fin.val e
    have h2 : D5.port x y v % (d+1) < d + 1 := Nat.mod_lt _ (by omega)
    omega

theorem contour_sep (hd : 1 ≤ d) (v : x.V) (data : D5.Bits) (walk : Code d)
    (hw : Fin.last (d+1) ∉ walk) : Fin.last (d+1) ∉ D10.contour x v data walk := by
  unfold D10.contour
  rw [List.mem_append, not_or]
  refine ⟨fun h => ?_, hw⟩
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp h
  exact bounce_sep x hd v b hb

theorem contour_ne_nil (v : x.V) (data : D5.Bits) (walk : Code d) :
    D10.contour x v data walk ≠ [] := by
  unfold D10.contour
  have h : D10.bounce x v true ≠ [] := by
    simp only [D10.bounce]
    split <;> simp
  intro e
  rw [List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at e
  exact h (e.1 true (by simp))

variable {L p x w} in
/-- Every frame code of a record is nonempty and separator-free. -/
theorem code_shape (hd : 1 ≤ d) {r : D11.Record L p x} {s : Code d}
    (hc : D11.recordCode L p x w r = some s) : s ≠ [] ∧ Fin.last (d+1) ∉ s := by
  unfold D11.recordCode at hc
  obtain ⟨walk, hwalk, _, hs⟩ := P22.Contour.frame_header p x _ hc
  have hm : Fin.last (d+1) ∉ walk := by
    unfold D11.planWalk at hwalk
    exact (of_decide_eq_true (List.mem_filter.mp (List.argmin_mem hwalk)).2).1
  rw [hs]
  exact ⟨contour_ne_nil x _ _ _, contour_sep x hd _ _ _ hm⟩

theorem pieces_single {s : Code d} (h : Fin.last (d+1) ∉ s) : D11.pieces s = [s] :=
  List.splitOn_eq_singleton h

theorem canonical_single {s : Code d} (hne : s ≠ []) (h : Fin.last (d+1) ∉ s) :
    D11.canonical s := by
  unfold D11.canonical
  rw [pieces_single h]
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · simpa using hne.symm
  · simp
  · simp

theorem firstPiece_single {s : Code d} (h : Fin.last (d+1) ∉ s) : AH.firstPiece s = s := by
  unfold AH.firstPiece
  apply List.takeWhile_eq_self_iff.mpr
  intro a ha
  have : a ≠ Fin.last (d+1) := fun e => h (e ▸ ha)
  simpa using this

variable {L p x} in
theorem hit_single (η : Ω L p x) (g : D11.Context x) (b : Trial) {s : Code d}
    (hne : s ≠ []) (h : Fin.last (d+1) ∉ s) :
    D11.hit L p x η g b s = D11.success L p x η g b s := by
  unfold D11.hit
  rw [firstPiece_single h, pieces_single h]
  cases s with
  | nil => exact (hne rfl).elim
  | cons a s =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil,
      Bool.and_true, Bool.false_or, Bool.and_self]

end Shape

/-! ## (D) The issuing view of the actual word -/

section View

private theorem asks_here (v : x.V) (s : Code d) : v ∈ D10.asks x v s := by
  unfold D10.asks
  split <;> simp [AH.decode]

private theorem asks_sub (v : x.V) (s : Code d) {y : x.V} (hy : y ∈ D10.asks x v s) :
    y ∈ AH.decode x.P v s := by
  unfold D10.asks at hy
  split at hy
  · exact List.mem_toFinset.mp hy
  · exact List.mem_toFinset.mp (mem_inter.mp hy).1

theorem slot_raw (i : ℕ) :
    (P22.Reports.raw x w i).2.2.map (fun ℓ : Letter d => ℓ.1 ℓ.2) = slotChron w i := by
  unfold P22.Reports.raw slotChron
  dsimp only
  split <;> rfl

/-- The replayed context of the actual word at clock `n` sees exactly `issueView`. -/
theorem snap_view (hw : x.P.live w) (n : ℕ) (hn : n ≤ x.t) (s : Code d) (b : Trial) :
    D11.view x (P22.Reports.snap x w n hn s) b s = issueView x w n s b := by
  have e : P22.Reports.snap x w n hn s = ⟨n, D6.vertex x w n, D6.previous x w n,
      (P22.Reports.raw x w n).2.2, (AH.decode x.P (D6.vertex x w n) s).map fun v =>
        (v, x.P.pastType (SCB25.wordPref w n hn) v)⟩ := rfl
  rw [e]
  unfold D11.view D10.fromReport issueView
  dsimp only
  congr 1
  apply Finset.ext
  intro z
  simp only [Finset.mem_insert, Finset.mem_filter, List.mem_toFinset,
    List.mem_filterMap, List.mem_map, Option.map_eq_some_iff, D10.facts, Finset.mem_image,
    mem_range]
  constructor
  · rintro (rfl | ⟨⟨_, ⟨v, hv, rfl⟩, a, ha, rfl⟩, hz⟩)
    · refine ⟨⟨n, by omega, ?_⟩, asks_here x _ _⟩
      simp only [D10.fact, slot_raw]
    · obtain ⟨i, hi, he⟩ := (P22.Reports.past x w hw n hn v a).mp ha
      refine ⟨⟨i, by omega, ?_⟩, hz⟩
      have h1 : D6.vertex x w i = v := congrArg Prod.fst he
      have h2 : D6.previous x w i = a.1 := congrArg (fun q => q.2.1) he
      have h3 := congrArg (fun q => q.2.2.map (fun ℓ : Letter d => ℓ.1 ℓ.2)) he
      simp only [slot_raw, Option.map_some] at h3
      simp only [D10.fact, h1, h2, h3]
  · rintro ⟨⟨i, hi, rfl⟩, hz⟩
    by_cases e : i = n
    · subst i
      left
      simp only [D10.fact, slot_raw]
    have hi' : i < n := by omega
    have hi'' : i < x.t := by omega
    let a : MoveType x.V d := (D6.previous x w i, w (Fin.rev ⟨i, hi''⟩))
    have ha := (P22.Reports.past x w hw n hn (D6.vertex x w i) a).mpr
      ⟨i, hi', by simp only [P22.Reports.raw, dif_pos hi'']; rfl⟩
    right
    refine ⟨⟨_, ⟨_, asks_sub x _ _ hz, rfl⟩, a, ha, ?_⟩, hz⟩
    have h3 := slot_raw x w i
    simp only [P22.Reports.raw, dif_pos hi'', Option.map_some] at h3
    simp only [D10.fact, a, ← h3]

theorem issue_site (n : ℕ) (s : Code d) (b : Trial) :
    (issueView x w n s b).site ∈ D10.required x (issueView x w n s b) := by
  unfold D10.required issueView
  refine mem_image.mpr ⟨D10.fact x w n, mem_filter.mpr ⟨?_, asks_here x _ _⟩, rfl⟩
  exact mem_image.mpr ⟨n, mem_range.mpr (Nat.lt_succ_self n), rfl⟩

theorem issue_supports (n : ℕ) (s : Code d) (b : Trial) :
    D10.required x (issueView x w n s b) ⊆ D10.supports x (issueView x w n s b) := by
  intro y hy
  unfold D10.required issueView at hy
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
  exact List.mem_toFinset.mpr (asks_sub x _ _ (mem_filter.mp hz).2)

theorem issue_extends (hw : (x.P.bareRun w).isSome) (n : ℕ) (s : Code d) (b : Trial) :
    D10.extendsView x (issueView x w n s b) w :=
  ⟨hw, rfl, filter_subset _ _⟩

variable {L p x w} in
/-- On a nonempty separator-free string, the hit at the replayed context is the
nonemptiness of the tests of the issuing view. -/
theorem hit_iff (hw : x.P.live w) (η : Ω L p x) (n : ℕ) (hn : n ≤ x.t) (b : Trial)
    {s : Code d} (hne : s ≠ []) (hl : Fin.last (d+1) ∉ s) :
    D11.hit L p x η (P22.Reports.snap x w n hn s) b s = true ↔
      (D10.tests L p x (issueView x w n s b) (D10.observe L p x η)).Nonempty := by
  rw [hit_single η _ b hne hl, D11.success, snap_view x w hw n hn s b]
  unfold D10.attempt
  rw [if_pos ⟨hne, hl, issue_site x w n s b, issue_supports x w n s b⟩, Option.isSome_map]
  rw [List.isSome_head?, Ne, Finset.toList_eq_nil, ← Ne, ← Finset.nonempty_iff_ne_empty]

/-- The required set of the issuing view of a coded record is its required set. -/
theorem required_issue (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {r : D11.Record L p x} (hr : r ∈ D11.records L p x w) {s : Code d}
    (hc : D11.recordCode L p x w r = some s) (b : Trial) :
    D10.required x (issueView x w (clock L p x w r) s b) =
      D11.required L p x w r.parts r.neg := by
  classical
  let U := D11.required L p x w r.parts r.neg
  have hp := P22.Contour.required_sub p x L w r.parts r.neg
  have hu := (P22.Contour.issuer_mem x w hw _ hp
    (P22.Contour.record_nonempty p x L w hg hw r hr)).2
  have ha : D10.asks x (D6.vertex x w (clock L p x w r)) s = U := by
    unfold D11.recordCode at hc
    exact (P22.Contour.frame_asks p x _ hd hc).trans (insert_eq_of_mem hu)
  unfold D10.required issueView
  rw [ha]
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hz).2
  · intro hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hp hy)
    have hh := Finset.le_sup (f := D11.atSite x w) hy
    rw [show U.sup (D11.atSite x w) = clock L p x w r from rfl,
      show D11.atSite x w (D6.vertex x w i) = i from
        P22.atSite_vertex x w hw ⟨i, mem_range.mp hi⟩] at hh
    exact mem_image.mpr ⟨D10.fact x w i, mem_filter.mpr ⟨mem_image.mpr
      ⟨i, mem_range.mpr (Nat.lt_succ_of_le hh), rfl⟩, hy⟩, rfl⟩

end View

/-! ## Tests from certificates and back -/

section Tests

variable {L p x w}

theorem stamp_mem_reports {V : D10.View x.V d} {a : D6.Draw x} {c : D10.Ticket x.V}
    (hc : c ∈ D10.tickets L p x w a)
    (hp : D10.payable L x V.site V.trial V.code (D10.required x V) c) :
    D10.stamp x V.site V.code c ∈ D10.reports L p x V a w := by
  classical
  unfold D10.reports D10.offers
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, List.mem_map.mpr
    ⟨c, List.mem_filter.mpr ⟨hc, decide_eq_true hp⟩, rfl⟩, rfl⟩)

theorem tests_of_certificate {V : D10.View x.V d} {a : D6.Draw x} {c : D10.Ticket x.V}
    (hw : D10.extendsView x V w) (hc : c ∈ D10.tickets L p x w a)
    (hp : D10.payable L x V.site V.trial V.code (D10.required x V) c)
    (hr : Recurs L p x V a c) : (D10.tests L p x V a).Nonempty := by
  classical
  refine ⟨D10.stamp x V.site V.code c, ?_⟩
  unfold D10.tests
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hw⟩,
    stamp_mem_reports hc hp⟩, fun w' hw' => hr w' (mem_filter.mp hw').2⟩

theorem certificate_of_tests {V : D10.View x.V d} {a : D6.Draw x}
    (hw : D10.extendsView x V w) {r : Tape} (hr : r ∈ D10.tests L p x V a) :
    ∃ c ∈ D10.tickets L p x w a,
      D10.payable L x V.site V.trial V.code (D10.required x V) c ∧ Recurs L p x V a c := by
  classical
  unfold D10.tests at hr
  have hall := (mem_filter.mp hr).2
  have hm : r ∈ D10.reports L p x V a w := hall w (mem_filter.mpr ⟨mem_univ _, hw⟩)
  unfold D10.reports D10.offers at hm
  obtain ⟨z, hz, hzr⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
  obtain ⟨hct, hcp⟩ := List.mem_filter.mp hc
  refine ⟨c, hct, of_decide_eq_true hcp, fun w' hw' => ?_⟩
  have h' := hall w' (mem_filter.mpr ⟨mem_univ _, hw'⟩)
  simp only at hzr
  rw [hzr]
  exact h'

end Tests

/-! ## Record trials are interchangeable -/

section Trials

variable {L p x w}

theorem serves_rcd {b : Trial} (hb : trialKind b = .rcd) (c : D10.Ticket x.V) (v : x.V) :
    D10.serves x b c v := by
  unfold D10.serves
  rw [hb]
  trivial

theorem payable_rcd {b b' : Trial} (hb : trialKind b = .rcd) (hb' : trialKind b' = .rcd)
    (v : x.V) (s : Code d) (U : Finset x.V) (c : D10.Ticket x.V) :
    D10.payable L x v b s U c ↔ D10.payable L x v b' s U c := by
  unfold D10.payable
  exact ⟨fun h => ⟨serves_rcd hb' c v, h.2⟩, fun h => ⟨serves_rcd hb c v, h.2⟩⟩

theorem reports_rcd {b b' : Trial} (hb : trialKind b = .rcd) (hb' : trialKind b' = .rcd)
    (n : ℕ) (v : x.V) (s : Code d) (S : Finset (D10.Fact x.V d)) (a : D6.Draw x)
    (w' : Word d x.t) :
    D10.reports L p x ⟨n, v, b, s, S⟩ a w' = D10.reports L p x ⟨n, v, b', s, S⟩ a w' := by
  classical
  unfold D10.reports D10.offers
  congr 3
  apply List.filter_congr
  intro c _
  exact decide_eq_decide.mpr (payable_rcd hb hb' v s _ c)

theorem recurs_rcd {b b' : Trial} (hb : trialKind b = .rcd) (hb' : trialKind b' = .rcd)
    (n : ℕ) (s : Code d) (a : D6.Draw x) (c : D10.Ticket x.V) :
    Recurs L p x (issueView x w n s b) a c ↔ Recurs L p x (issueView x w n s b') a c := by
  unfold Recurs issueView
  constructor
  · intro h w' hw'
    rw [← reports_rcd hb hb']
    exact h w' hw'
  · intro h w' hw'
    rw [reports_rcd hb hb']
    exact h w' hw'

end Trials

/-! ## Assembly -/

theorem rcdTrial_kind : trialKind rcdTrial = .rcd := rfl

variable {Q L p x w ρ u} in
/-- At one instance: a coded record within the cutoff with a certificate is issued. -/
theorem issued_of (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {r : D11.Record L p x} (hr : r ∈ D11.records L p x w) {s : Code d}
    (hc : D11.recordCode L p x w r = some s) (hl : s.length ≤ cutL p.CQ x.n x.s)
    {c : D10.Ticket x.V}
    (hC : Certificate L p x w u (clock L p x w r) s (D11.required L p x w r.parts r.neg) c) :
    Issued L p x w u r := by
  obtain ⟨hne, hsep⟩ := code_shape (L := L) (p := p) (x := x) (w := w) (by omega) hc
  refine ⟨s, hc, hl, canonical_single hne hsep, pieces_single hsep, fun hn b hb => ?_⟩
  obtain ⟨hct, hpay, hrec⟩ := hC
  rw [hit_iff hw u.fixed _ hn b hne hsep]
  have hreq := required_issue L p x w hd hg hw hr hc b
  apply tests_of_certificate (issue_extends x w ((SC.KID.bare_path_simple x.P w).1 hw) _ s b) hct
  · change D10.payable L x (D6.vertex x w (clock L p x w r)) b s
      (D10.required x (issueView x w (clock L p x w r) s b)) c
    rw [hreq]
    exact (payable_rcd rcdTrial_kind hb _ _ _ c).mp hpay
  · exact (recurs_rcd rcdTrial_kind hb _ s _ c).mp hrec

variable {Q L p x w ρ u} in
/-- At one instance: an issued coded record has a certificate. -/
theorem certificate_of_issued (hd : 2 ≤ d) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    {r : D11.Record L p x} (hr : r ∈ D11.records L p x w) (hI : Issued L p x w u r)
    {s : Code d} (hc : D11.recordCode L p x w r = some s) :
    ∃ c, Certificate L p x w u (clock L p x w r) s (D11.required L p x w r.parts r.neg) c := by
  obtain ⟨s', hc', _, _, _, hhit⟩ := hI
  have es : s' = s := Option.some.inj (hc'.symm.trans hc)
  subst es
  obtain ⟨hne, hsep⟩ := code_shape (L := L) (p := p) (x := x) (w := w) (by omega) hc
  have hp := P22.Contour.required_sub p x L w r.parts r.neg
  have hn := (P22.Contour.issuer_mem x w hw _ hp
    (P22.Contour.record_nonempty p x L w hg hw r hr)).1
  have ht := (hit_iff hw u.fixed _ hn rcdTrial hne hsep).mp (hhit hn rcdTrial rcdTrial_kind)
  obtain ⟨tp, htp⟩ := ht
  obtain ⟨c, hct, hpay, hrec⟩ := certificate_of_tests
    (issue_extends x w ((SC.KID.bare_path_simple x.P w).1 hw) _ s' rcdTrial) htp
  refine ⟨c, hct, ?_, hrec⟩
  have hreq := required_issue L p x w hd hg hw hr hc rcdTrial
  change D10.payable L x (D6.vertex x w (clock L p x w r)) rcdTrial s'
    (D10.required x (issueView x w (clock L p x w r) s' rcdTrial)) c at hpay
  rwa [hreq] at hpay

theorem plan_g (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    1 ≤ (plan hd Q ε h).block.g :=
  le_trans (by decide : 1 ≤ 6) (le_max_left _ _)

/-- **Assembly.** The code bound and the certificates give issuance completeness. -/
theorem a2_1_of_pieces (hB : CodeFits) (hV : Certified) : A2_1 := by
  intro d m hd Q ε h p x hx w hw ρ u r hr hret hv
  obtain ⟨s, hc, hl⟩ := hB hd Q ε h p x hx w hw ρ u r hr hret hv
  obtain ⟨c, hC⟩ := hV hd Q ε h p x hx w hw ρ u r hr hret hv s hc hl
  exact issued_of hd (plan_g hd Q ε h) hw hr hc hl hC

/-- **Tightness.** `A2_1` gives both pieces back. -/
theorem pieces_of_a2_1 (hA : A2_1) : CodeFits ∧ Certified := by
  constructor
  · intro d m hd Q ε h p x hx w hw ρ u r hr hret hv
    obtain ⟨s, hc, hl, _⟩ := hA hd Q ε h p x hx w hw ρ u r hr hret hv
    exact ⟨s, hc, hl⟩
  · intro d m hd Q ε h p x hx w hw ρ u r hr hret hv s hc _
    exact certificate_of_issued hd (plan_g hd Q ε h) hw hr
      (hA hd Q ε h p x hx w hw ρ u r hr hret hv) hc

theorem a2_1_iff : A2_1 ↔ CodeFits ∧ Certified :=
  ⟨pieces_of_a2_1, fun h => a2_1_of_pieces h.1 h.2⟩

#print axioms code_shape
#print axioms snap_view
#print axioms hit_iff
#print axioms required_issue
#print axioms tests_of_certificate
#print axioms certificate_of_tests
#print axioms issued_of
#print axioms certificate_of_issued
#print axioms a2_1_of_pieces
#print axioms pieces_of_a2_1
#print axioms a2_1_iff

end CritFPTAS.CA1V2J.P22.K.A2.S1
end
