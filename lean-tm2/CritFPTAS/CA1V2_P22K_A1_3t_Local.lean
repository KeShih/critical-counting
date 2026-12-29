import CritFPTAS.CA1V2_P22K_A1_2_Window
import CritFPTAS.CA1V2_P22_Locality
import CritFPTAS.CA1V2_P21_Extraction
import CritFPTAS.CA1V2_P7_Frontier

/-!
# CA-1 v2, P22K-A1_3t. Local permanent blockers are determined by the report

Status report: `scratch/p7k-status/P22-A1_3t.md`.

The risk named for `A1_3t` is that the local permanent blockers of a part (the field
`JetTwin.blockers`) might depend on path data outside the part. They do not, in both
directions between two words whose fibres at one report are both nonempty:

* `verdict_one`: every record of one fibre has verdict one on the other word
  (`Dictionary.same_of_matching`, `Dictionary.Same.resolve`);
* `margin_window`: the window `[lo, hi]` of a part lies in the margin of its record;
* `blocked_window`: on that window, membership in `{0, t} ∪ permanents` transports at the
  anchored offset (`Dictionary.permanent`, `window_raw`, `left_edge`, `right_edge`);
* `blockers_of_part`: the local blockers of a part of a placement are `{0, t} ∪ permanents`
  restricted to `[first, last]` (`layout_of_split`, `Extraction.shape`, `blockers_restrict`);
* `blockers_twin`: hence a part of the other word on the shifted span has exactly the shifted
  local blockers, which is the field `JetTwin.blockers`.

All with the three standard axioms. No piece is assumed inside a definition.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.T3
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Fibres
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- A record of one fibre has verdict one on the word of the other fibre. -/
theorem verdict_one {a b : Word d x.t} (ha : x.P.live a) (hb : x.P.live b)
    {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s) :
    Dictionary.verdict L p x b a q = 1 := by
  unfold Dictionary.verdict
  exact Dictionary.Same.resolve L p x b a
    (Dictionary.same_of_matching L p x b a hb ha g s r q hr hq)

/-- The window of a part lies in the margin of its record. -/
theorem margin_window (hg : 1 ≤ L.block.g) {a : Word d x.t} {q : D11.Record L p x}
    (hq : q ∈ D11.records L p x a) {I : CA2.Part d x.t} (hI : I ∈ q.parts) {τ : ℕ}
    (h1 : I.recd.base.first - (L.block.g + 3) ≤ τ)
    (h2 : τ ≤ min x.t (I.recd.base.last + 2 * L.block.g + 1)) :
    τ ∈ D11.margin L p x a q.parts q.neg := by
  classical
  have hwf := wf4_of_records L p x hg hq hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt : I.recd.base.last ≤ x.t := hwf.last_le hg
  let i := max (I.recd.base.first - 1) (min τ (min x.t (I.recd.base.last + L.block.g - 1)))
  have hi1 : I.recd.base.first - 1 ≤ i := le_max_left _ _
  have hi2 : i ≤ min x.t (I.recd.base.last + L.block.g - 1) := by
    apply max_le _ (min_le_right _ _)
    apply le_min <;> omega
  have hcore : i ∈ D11.core L p x a q.parts q.neg := by
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
          mem_range.mpr (Nat.lt_succ_of_le (hi2.trans (min_le_left _ _)))⟩))⟩))
    simp only [IRec.pad,padIv,mem_Icc,ell0]
    change _ ∧ i ≤ I.recd.base.last + L.block.g - 1
    exact ⟨hi1,hi2.trans (min_le_right _ _)⟩
  have hband : τ ∈ D11.band x.t i (L.block.g + 2) := by
    simp only [D11.band,mem_Icc]
    constructor <;> omega
  exact mem_biUnion.mpr ⟨i,hcore,hband⟩

/-- On the window of an anchored part, permanence transports at the anchored offset. -/
theorem perm_window (hg : 1 ≤ L.block.g) {a b : Word d x.t} (ha : x.P.live a)
    (hb : x.P.live b) {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {k : ℕ} (hk : Anchored x a b I k) {τ : ℕ}
    (h1 : I.recd.base.first - (L.block.g + 3) ≤ τ)
    (h2 : τ ≤ min x.t (I.recd.base.last + 2 * L.block.g + 1)) :
    τ ∈ permanents x.P a ↔ τ + k ∈ permanents x.P b := by
  obtain ⟨hτ,hraw⟩ := window_raw L p x hg ha hb hq hr hI hk h1 h2
  have hm := margin_window L p x hg (records_of_matching L p x hq) hI h1 h2
  have hv : Dictionary.verdict L p x b a q ≠ 0 := by
    rw [verdict_one L p x ha hb hq hr]
    exact one_ne_zero
  exact Dictionary.permanent L p x b a hb ha q (agrees_pair L p x ha hq hr) hv τ hm (τ + k) hτ
    (congrArg Prod.fst hraw)

/-- The same with the two sentinels, i.e. the blocker set of `D2.beginReplay`. -/
theorem blocked_window (hg : 1 ≤ L.block.g) {a b : Word d x.t} (ha : x.P.live a)
    (hb : x.P.live b) {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {k : ℕ} (hk : Anchored x a b I k) {τ : ℕ}
    (h1 : I.recd.base.first - (L.block.g + 3) ≤ τ)
    (h2 : τ ≤ min x.t (I.recd.base.last + 2 * L.block.g + 1)) :
    τ ∈ insert 0 (insert x.t (permanents x.P a)) ↔
      τ + k ∈ insert 0 (insert x.t (permanents x.P b)) := by
  obtain ⟨hτ,hraw⟩ := window_raw L p x hg ha hb hq hr hI hk h1 h2
  have h0 := Dictionary.left_edge x b a hraw
  have ht := Dictionary.right_edge x b a hraw
  have hτt : τ ≤ x.t := h2.trans (min_le_left _ _)
  have hp := perm_window L p x hg ha hb hq hr hI hk h1 h2
  simp only [mem_insert]
  exact or_congr h0 (or_congr (by omega) hp)

end Fibres

/-! ## The local blockers of a part of a placement -/

section Blockers
variable {d : ℕ}

theorem blockers_perform (g : ℕ) (P : Finset ℕ) {t : ℕ} (a : CA2.Replay d t)
    (q : List (P21.Path.Choice d)) :
    D4.blockers (P21.Path.perform g P a q) = D4.blockers a := by
  have hb : (P21.Path.perform g P a q).boundary = a.boundary := by
    induction q generalizing a with
    | nil => rfl
    | cons z q ih => exact ih (D3.advance g P a z.1 z.2)
  unfold D4.blockers
  rw [hb]

variable (L : Plan d) (p : Par) (x : Instc d)

theorem blockers_replayAt (P : Finset ℕ) (i : P21.Path.Index d x.t) :
    D4.blockers (P21.Path.replayAt L p x P i) = insert 0 (insert x.t P) := by
  unfold P21.Path.replayAt
  rw [blockers_perform]
  exact P7.blockers_start _ _ _ _

/-- **Local blockers of a part.** The blockers of a part of a placement are the sentinels and
permanent sites of its word inside its span `[first, last]`. -/
theorem blockers_of_part {a : Word d x.t} {c : List (CA2.Part d x.t)}
    (hc : c ∈ D8.placements L p x a) {I : CA2.Part d x.t} (hI : I ∈ c) :
    D4.blockers I.hist = (insert 0 (insert x.t (permanents x.P a))).filter
      (fun i => D4.inside (I.recd.base.first, I.recd.base.last) i) := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,hcomp⟩ := (P21.Occurrence.placed_mem L p x a).mp hz
  obtain ⟨bs,_,hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x a) hidx hsp
  have hImem : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R
      (P21.Path.replayAt L p x (permanents x.P a) z.1)) := by
    rw [← hlay]
    exact List.mem_map_of_mem hI
  obtain ⟨B,_,hBI⟩ := List.mem_map.mp hImem
  obtain ⟨hdec,_⟩ := hcomp.resolve_left (List.ne_nil_of_mem hI)
  obtain ⟨hfirst,hlast,-⟩ := P21.Extraction.shape hdec hI hBI.symm
  rw [← hBI,P7.blockers_restrict,blockers_replayAt]
  have hspan : B.span = (I.recd.base.first,I.recd.base.last) := by
    rw [hfirst,hlast]
  rw [hspan]

/-- **Twin blockers.** A part of the other fibre on the shifted span has exactly the shifted
local blockers. This is the field `JetTwin.blockers` for genuine twins. -/
theorem blockers_twin (hg : 1 ≤ L.block.g) {a b : Word d x.t} (ha : x.P.live a)
    (hb : x.P.live b) {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I J : CA2.Part d x.t} (hI : I ∈ q.parts) (hJ : J ∈ r.parts) {k : ℕ}
    (hk : Anchored x a b I k)
    (hf : J.recd.base.first = I.recd.base.first + k)
    (hl : J.recd.base.last = I.recd.base.last + k) :
    D4.blockers J.hist = (D4.blockers I.hist).image (· + k) := by
  have hwf := wf4_of_records L p x hg (records_of_matching L p x hq) hI
  have hlt : I.recd.base.last ≤ x.t := hwf.last_le hg
  have win : ∀ τ, I.recd.base.first ≤ τ → τ ≤ I.recd.base.last →
      (τ ∈ insert 0 (insert x.t (permanents x.P a)) ↔
        τ + k ∈ insert 0 (insert x.t (permanents x.P b))) := fun τ h₁ h₂ =>
    blocked_window L p x hg ha hb hq hr hI hk (by omega) (le_min (by omega) (by omega))
  rw [blockers_of_part L p x (placement_of_records L p x (records_of_matching L p x hr)) hJ,
    blockers_of_part L p x (placement_of_records L p x (records_of_matching L p x hq)) hI,
    hf,hl]
  ext j
  simp only [mem_filter,mem_image,D4.inside,decide_eq_true_eq]
  constructor
  · rintro ⟨hjP,h₁,h₂⟩
    refine ⟨j - k,⟨?_,by omega,by omega⟩,by omega⟩
    have e := (win (j - k) (by omega) (by omega)).mpr
    rw [show j - k + k = j by omega] at e
    exact e hjP
  · rintro ⟨i,⟨hiP,h₁,h₂⟩,rfl⟩
    exact ⟨(win i h₁ h₂).mp hiP,by omega,by omega⟩

end Blockers

#print axioms verdict_one
#print axioms margin_window
#print axioms perm_window
#print axioms blocked_window
#print axioms blockers_of_part
#print axioms blockers_twin

end CritFPTAS.CA1V2J.P22.K.A1.P2.T3
end
