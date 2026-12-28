import CritFPTAS.CA1V2_P22K_A2_2_Reads
import CritFPTAS.CA1V2_P22K_A1_1_cx
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order
import CritFPTAS.CA1V2_P22K_A2_2b1_cx_Moves

/-!
# P22K-A2_2b1. From joint occurrences to families of connected records

Sources: words.md:142, packets.md:35–43,121, P22K-A2-plan.md §4.

`CX.WallOnly` asks for deletion of one block when all terminals are
walls and at least one other block remains. `CX.wallOnly_of_path` reduces this to
`CX.WallPath`, the construction of a completed route for the masked recipe whose
final grouping omits the deleted block. `CX.change_mask` supplies all source,
fixed-span and boundary identities without assumptions on the new route.
`CX.wallPath_of_script` splits this route construction into `CX.WallMoves`
and `CX.WallGroup`. It applies `CX.initial_words` and `CX.initial_paid` to the
masked start and uses `Back.run_prefixes` to execute the retained events.
`CX.projected_tests` proves both tests by projecting a route and identifying
the remaining wall slices from paid sites, stretches and attachments.

`CX.deleteWall_of_wallOnly` strips the free blocks and reinserts the retained ones.
The frontier tapes and joined obstacles can change. `CX.Survives.hist` compares
traces and tables using the surviving events. `CX.represent` produces actual
record positions for each component, and `CX.assemble` verifies both family tests
and the jet. `CX.multi_forward` recovers the original occurrence from the family
using `W2.placed_canon_toFinset_injective`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22
namespace CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21 P16
open P16.altAgy.W2
open private P21.altAgy.foldRun_of_perform from CritFPTAS.CA1V2_P21_Replay
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

section Group
open P21.Path P21.Slice P21.Transport

/-- The same D2 data and the same ordered origins and events, with new exterior neighbours. -/
def Survives (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (i j : Path.Index d x.t) (C : D4.Block d) : Prop :=
  let a := replayAt L p x (permanents x.P w) i
  let b := replayAt L p x (permanents x.P w) j
  changeTape b (D4.restrictTo L.block.g p.R a C) = D4.restrictTo L.block.g p.R b C ∧
  ((SourceCut.code i).filter (Path.internal C.span.1 C.span.2)).map
      (fun z => (z.1.s,z.2.1.flatMap D3.eventTape)) =
    ((SourceCut.code j).filter (Path.internal C.span.1 C.span.2)).map
      (fun z => (z.1.s,z.2.1.flatMap D3.eventTape))

/-- Restrict a grouped history, before choosing any row assignments. -/
def Restricts (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (i : Path.Index d x.t) (bs : List (D4.Block d)) : Prop :=
  ∃ j : Grouped L p x (permanents x.P w) bs, ∀ C ∈ bs, Survives L p x w i j.val C

/-- One wall deletion in words.md:142. Only an existence statement about D2–D4. -/
def DeleteWall : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (U V : List (D4.Block d)) (B : D4.Block d),
    D4.kind B.terminal = .wall → U ++ V ≠ [] →
    ∀ i : Grouped (plan hd Q ε h) p x (permanents x.P w) (U ++ B :: V),
      Restricts (plan hd Q ε h) p x w i.val (U ++ V)

variable {i j k : Path.Index d x.t} {C : D4.Block d}

theorem Survives.trans (h : Survives L p x w i j C) (g : Survives L p x w j k C) :
    Survives L p x w i k C := by
  refine ⟨?_,h.2.trans g.2⟩
  have e := g.1
  rw [← h.1,twice] at e
  exact e

theorem Survives.symm (h : Survives L p x w i j C) : Survives L p x w j i C := by
  refine ⟨?_,h.2.symm⟩
  rw [← h.1,twice,change_restrict]

private theorem cut_exterior (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (i : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (hcut : Slice.Cut L p x (permanents x.P w) B i.val j k)
    (C : D4.Block d) (hC : C ∈ U ++ V) :
    Survives L p x w i.val j C := by
  have hpw := (pairwise_of_grouped hd L p x hr hg w i).1
  obtain ⟨_,hright,hleft⟩ := List.pairwise_append.mp hpw
  have hdis : Disjoint (Icc C.span.1 C.span.2) (Icc B.span.1 B.span.2) := by
    apply disjoint_left.mpr
    intro n hn hm
    rw [mem_Icc] at hn hm
    rcases List.mem_append.mp hC with h|h
    · have := hleft C h B List.mem_cons_self
      omega
    · have := (List.pairwise_cons.mp hright).1 C h
      omega
  refine ⟨Transport.exterior hcut hdis,?_⟩
  rw [← hcut.project.external_eq,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro z _
  symm
  rw [Bool.and_eq_left_iff_imp]
  intro hz
  simp only [Path.internal,D4.inside,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not] at hz ⊢
  exact fun h => disjoint_left.mp hdis (mem_Icc.mpr hz) (mem_Icc.mpr h)

/-- Non-wall deletion uses the existing free-block cut. -/
theorem drop_free (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (hk : D4.kind B.terminal ≠ .wall)
    (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) :
    Restricts L p x w i.val (U ++ V) := by
  obtain ⟨l,v,_,j,k,hcut⟩ := Slice.extract_group hd hg hr i.property.1 hk i.property.2
  exact ⟨⟨j.val.val,j.val.property.1,Slice.strip_group j⟩,cut_exterior hd hr hg i hcut⟩

/-- The same isolated free history can be inserted against a new exterior.
Only the original grouping and the order of the selected blocks are needed. -/
theorem restore_one (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {U V bs : List (D4.Block d)} {B : D4.Block d}
    (i : Grouped L p x (permanents x.P w) bs)
    (hs : (U ++ B :: V).Sublist bs) (hk : D4.kind B.terminal ≠ .wall)
    (hj : Restricts L p x w i.val (U ++ V)) :
    Restricts L p x w i.val (U ++ B :: V) := by
  obtain ⟨W,Z,rfl⟩ := List.append_of_mem (hs.subset (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨l,v,reg,_,k,hcut⟩ := Slice.extract_group hd hg hr i.property.1 hk i.property.2
  have clear : Transport.Clear L.block.g x.t (permanents x.P w) B := by
    intro n hn
    have hwest := reg.zone.west
    have heast := reg.zone.bound
    simp only [P3.Cut.blockers,mem_insert] at hn
    rcases hn with rfl|rfl|hn
    · omega
    · omega
    · have := reg.barriers n hn
      omega
  have hpw := (pairwise_of_grouped hd L p x hr hg w i).1.sublist hs
  obtain ⟨_,hv,hu⟩ := List.pairwise_append.mp hpw
  have fits : Gap.Fits L.block.g (permanents x.P w) U B V :=
    ⟨fun n hn => clear n (by simp [P3.Cut.blockers,hn]),
      fun C hc => hu C hc B List.mem_cons_self,(List.pairwise_cons.mp hv).1⟩
  obtain ⟨e,he⟩ := Gap.factor_fits hd hr hg hk fits
  obtain ⟨j,hj⟩ := hj
  let gk : Grouped L p x ∅ [B] := ⟨k.val.val,k.val.property.1,Slice.single_group k⟩
  obtain ⟨u,hu⟩ := e.surjective (j,gk)
  have hcut' : Slice.Cut L p x (permanents x.P w) B u.val j.val k.val.val := by
    simpa only [hu] using he u
  have ext := cut_exterior hd hr hg u hcut'
  refine ⟨u,fun C hc => ?_⟩
  by_cases heq : C = B
  · subst C
    have h1 := Transport.internal hcut clear
    have h2 := Transport.internal hcut' clear
    refine ⟨?_,?_⟩
    case refine_2 => rw [hcut.project.internal_eq,hcut'.project.internal_eq]
    have hh := congrArg (changeTape (replayAt L p x (permanents x.P w) u.val))
      (h1.trans h2.symm)
    rw [twice,twice,change_restrict] at hh
    exact hh
  · have hc' : C ∈ U ++ V := by simpa [heq] using hc
    exact (hj C hc').trans (ext C hc').symm

private def isWall (B : D4.Block d) := decide (D4.kind B.terminal = .wall)

private theorem strip_free (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (pre bs : List (D4.Block d)) (i : Grouped L p x (permanents x.P w) (pre ++ bs)) :
    Restricts L p x w i.val (pre ++ bs.filter isWall) := by
  induction bs generalizing pre with
  | nil => exact ⟨i,fun _ _ => ⟨change_restrict ..,rfl⟩⟩
  | cons B bs ih =>
    by_cases hk : D4.kind B.terminal = .wall
    · revert i
      have step (l : List (D4.Block d)) : pre ++ B :: l = (pre ++ [B]) ++ l := by simp
      rw [List.filter_cons,if_pos (by simp [isWall,hk] : isWall B = true),step bs,step (bs.filter isWall)]
      exact ih (pre ++ [B])
    · obtain ⟨j,hj⟩ := drop_free hd hr hg hk i
      obtain ⟨k,hk'⟩ := ih pre j
      have hsub : (pre ++ bs.filter isWall).Sublist (pre ++ bs) :=
        List.filter_sublist.append_left pre
      rw [List.filter_cons,if_neg (by simp [isWall,hk] : ¬ isWall B = true)]
      exact ⟨k,fun C hc => (hj C (hsub.subset hc)).trans (hk' C hc)⟩

private theorem restore_free (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs : List (D4.Block d)} (i : Grouped L p x (permanents x.P w) bs)
    (pre ds : List (D4.Block d)) (hs : (pre ++ ds).Sublist bs)
    (hj : Restricts L p x w i.val (pre ++ ds.filter isWall)) :
    Restricts L p x w i.val (pre ++ ds) := by
  induction ds generalizing pre with
  | nil => exact hj
  | cons B ds ih =>
    by_cases hk : D4.kind B.terminal = .wall
    · have hh := ih (pre ++ [B]) (by simpa using hs) (by simpa [isWall,hk] using hj)
      simpa using hh
    · have hs' : (pre ++ ds).Sublist bs := ((List.sublist_cons_self B ds).append_left pre).trans hs
      exact restore_one hd hr hg i hs hk (ih pre hs' (by simpa [isWall,hk] using hj))

section Mask
open D2
open private SourceCut.lift_span from CritFPTAS.CA1V2_P21_Source

variable {U V : List (D4.Block d)} {B : D4.Block d}

private theorem away (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) (hc : C ∈ U ++ V) :
    C.span.2 + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < C.span.1 := by
  obtain ⟨_,hv,hu⟩ := List.pairwise_append.mp (pairwise_of_grouped hd L p x hr hg w i).1
  rcases List.mem_append.mp hc with h|h
  · exact Or.inl (hu C h B List.mem_cons_self)
  · exact Or.inr ((List.pairwise_cons.mp hv).1 C h)

/-- Each source site is inside a final block, before any decoration is chosen. -/
theorem source_covered (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs : List (D4.Block d)} (i : Grouped L p x (permanents x.P w) bs)
    (n : ℕ) (hn : n ∈ D2.support p.R i.val.1.src) :
    ∃ C ∈ bs, C.span.1 ≤ n ∧ n ≤ C.span.2 := by
  simpa only [Back.owns,D4.inside,decide_eq_true_eq] using
    (Back.grouped_confined hd Q hr hg i n hn)

/-- Removing one block cannot divide a consecutive segment of the source support. -/
theorem block_coherent (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) :
    SourceCut.Coherent (D4.inside B.span) (D2.support p.R i.val.1.src) := by
  have hgap (n : ℕ) (hn : n ∈ D2.support p.R i.val.1.src) :
      n + L.block.g < B.span.1 ∨ B.span.1 ≤ n ∧ n ≤ B.span.2 ∨ B.span.2 + L.block.g < n := by
    obtain ⟨C,hc,h₁,h₂⟩ := source_covered hd Q hr hg i n hn
    by_cases e : C = B
    · subst C; exact Or.inr (Or.inl ⟨h₁,h₂⟩)
    have := away hd hr hg i (show C ∈ U ++ V by simpa [e] using hc)
    omega
  intro a b hab hs
  unfold D4.inside
  apply decide_eq_decide.mpr
  constructor
  · intro h'
    by_contra hbad
    have := hgap (B.span.2 + 1) (hs (mem_Icc.mpr ⟨by omega,by omega⟩))
    omega
  · intro h'
    by_contra hbad
    have := hgap (B.span.1 - 1) (hs (mem_Icc.mpr ⟨by omega,by omega⟩))
    omega

private theorem fixed_mask {g t : ℕ} {S : Finset ℕ} (P : Finset ℕ)
    (hg : 1 ≤ g) (ht : ∀ n ∈ S, n ≤ t)
    (hgap : C.span.2 + g < B.span.1 ∨ B.span.2 + g < C.span.1)
    (f : D2.Span → Bool) (hf : ∀ z, f z → D4.enclosed C.span z) :
    (fixedSpans g t P S).filter f =
      (fixedSpans g t P (S.filter (fun n => SourceCut.compl (D4.inside B.span) n))).filter f := by
  let X := S.filter (fun n => SourceCut.compl (D4.inside B.span) n)
  let Y := S.filter (fun n => D4.inside B.span n)
  have he : X ∪ Y = S := by
    ext n
    by_cases h : D4.inside B.span n <;> simp [X,Y,SourceCut.compl,h]
  have hfar : ∀ n ∈ Y, n + g < C.span.1 ∨ C.span.2 + g < n := by
    intro n hn
    have := of_decide_eq_true (mem_filter.mp hn).2
    omega
  have h := Back.fixed_local (U := X) (V := Y) P C hg (fun n hn => ht _ (mem_filter.mp hn).1)
    (fun n hn => ht _ (mem_filter.mp hn).1) hfar f hf
  rw [he] at h
  exact h

/-- A masked recipe automatically has the same local source, fixed spans and
boundary data in every retained block, regardless of its subsequent route. -/
theorem change_mask (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i : Grouped L p x (permanents x.P w) (U ++ B :: V))
    (hc : C ∈ U ++ V)
    (hm : j.1 = SourceCut.mask (SourceCut.compl (D4.inside B.span)) i.val.1) :
    let a := replayAt L p x (permanents x.P w) i.val
    let b := replayAt L p x (permanents x.P w) j
    changeTape b (D4.restrictTo L.block.g p.R a C) = D4.restrictTo L.block.g p.R b C := by
  let P := permanents x.P w
  let S := P3.Cut.blockers x.t P
  let a := replayAt L p x P i.val
  let b := replayAt L p x P j
  have hgap := away hd hr hg i hc
  have hsrc : D4.restrictSource b.src C.span = D4.restrictSource a.src C.span := by
    dsimp only [a,b]
    rw [Slice.source_eq,Slice.source_eq,hm]
    apply SourceCut.restrict_mask
    intro n hn
    rw [mem_Icc] at hn
    simp only [SourceCut.compl,D4.inside,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  have hb (k : Path.Index d x.t) : D4.blockers (replayAt L p x P k) = S := by
    have he : (replayAt L p x P k).boundary = (D2.beginReplay L.block.g p.R P k.1.src).boundary :=
      (SourceCut.perform_data ..).2.2.1
    rw [← show D4.blockers (D2.beginReplay L.block.g p.R P k.1.src) = S from
      P23.blockers_start _ _ _ _]
    simp only [D4.blockers,he]
  have hf (k : Path.Index d x.t) : (replayAt L p x P k).fixed =
      fixedSpans L.block.g x.t S (D2.support p.R k.1.src) := (SourceCut.perform_data ..).2.1
  let f := fun z => D4.enclosed C.span z &&
    !decide (Disjoint (D2.support p.R (D4.restrictSource a.src C.span)) (Icc z.1 z.2))
  have hv := ((Path.mem_indices L p x P).mp i.property.1).1
  have hf' : a.fixed.filter f = b.fixed.filter f := by
    dsimp only [a,b]
    rw [hf,hf,hm,SourceCut.support_mask hv (SourceCut.Coherent.neg (block_coherent hd Q hr hg i))]
    exact fixed_mask S (by omega) (P3.support_bound hv.mem) hgap f
      (fun z hz => by simp only [f,Bool.and_eq_true] at hz; exact hz.1)
  dsimp only
  simp only [changeTape,span_restrict]
  simp only [D4.restrictTo]
  rw [hsrc,hb i.val,hb j,hf']

open private P3.freeSpans P3.work_words from CritFPTAS.CA1V2_P3_Initial

/-- A span containing a retained site cannot run up to the deletion, even
when the two sentinels are added to the support before taking spans. -/
private theorem span_mask {g t : ℕ} {S D : Finset ℕ} {z : Span} {n : ℕ}
    (hg : 1 ≤ g) (bord : B.span.1 ≤ B.span.2) (ht : ∀ n ∈ S, n ≤ t) (hd : ∀ n ∈ D, n = 0 ∨ n = t)
    (gap : ∀ i ∈ S, SourceCut.compl (D4.inside B.span) i →
      i + g < B.span.1 ∨ B.span.2 + g < i)
    (hn : n ∈ S) (ho : SourceCut.compl (D4.inside B.span) n) (hz : n ∈ Icc z.1 z.2)
    (h : z ∈ spans g t (S.filter (fun k => SourceCut.compl (D4.inside B.span) k) ∪ D)) :
    z ∈ spans g t (S ∪ D) ∧ ∀ k ∈ Icc z.1 z.2, SourceCut.compl (D4.inside B.span) k := by
  let X := S.filter (fun k => SourceCut.compl (D4.inside B.span) k) ∪ D
  let Y := S.filter (fun k => D4.inside B.span k)
  have he : S ∪ D = X ∪ Y := by
    ext k
    by_cases hk : D4.inside B.span k <;> simp [X,Y,SourceCut.compl,hk,or_comm]
  have hx : ∀ k ∈ X, k ≤ t := by
    intro k h
    rcases mem_union.mp h with h | h
    · exact ht k (mem_filter.mp h).1
    · have := hd k h
      omega
  have hy : ∀ k ∈ Y, k ≤ t := fun k h => ht k (mem_filter.mp h).1
  have hi := P3.mem_spans.mp h
  obtain ⟨hl,hr⟩ := hi.ends hx
  have hzt := hx _ hr
  rw [mem_Icc] at hz
  have far : (z.2 < B.span.1 ∧ (B.span.1 ≤ t → z.2 + g < B.span.1)) ∨
      B.span.2 + g < z.1 := by
    rcases gap n hn ho with he | he
    · left
      by_cases hbt : B.span.1 ≤ t
      · have split (k) (hk : k ∈ X) : k + g < B.span.1 ∨ B.span.1 ≤ k := by
          rcases mem_union.mp hk with hk | hk
          · have := gap _ (mem_filter.mp hk).1 (mem_filter.mp hk).2
            omega
          · have := hd _ hk
            omega
        have hc : z.2 < B.span.1 := by
          by_contra! hge
          have hh := hi.fill (mem_Icc.mpr (show z.1 ≤ B.span.1 - 1 ∧ B.span.1 - 1 ≤ z.2 by omega))
          obtain ⟨_,a,ha,b,hb,h₁,h₂,h₃⟩ := mem_filter.mp hh
          have := split _ ha
          have := split _ hb
          omega
        have := split _ hr
        omega
      · omega
    · right
      have split (k) (hk : k ∈ X) : k ≤ B.span.2 ∨ B.span.2 + g < k := by
        rcases mem_union.mp hk with hk | hk
        · have := gap _ (mem_filter.mp hk).1 (mem_filter.mp hk).2
          omega
        · have := hd _ hk
          omega
      have hc : B.span.2 < z.1 := by
        by_contra! hle
        have hh := hi.fill (mem_Icc.mpr (show z.1 ≤ B.span.2 + 1 ∧ B.span.2 + 1 ≤ z.2 by omega))
        obtain ⟨_,a,ha,b,hb,h₁,h₂,h₃⟩ := mem_filter.mp hh
        have := split _ ha
        have := split _ hb
        omega
      have := split _ hl
      omega
  constructor
  · rw [he]
    apply SourceCut.lift_span hg hx hy h
    intro k hk hnear
    have := hy _ hk
    have := of_decide_eq_true (mem_filter.mp hk).2
    unfold InEnl at hnear
    omega
  · intro k hk
    rw [mem_Icc] at hk
    simp only [SourceCut.compl,D4.inside,Bool.not_eq_true',decide_eq_false_iff_not]
    omega

private theorem source_gap (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) :
    ∀ n ∈ support p.R i.val.1.src, SourceCut.compl (D4.inside B.span) n →
      n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n := by
  intro n hn hout
  obtain ⟨C,hc,h₁,h₂⟩ := source_covered hd Q hr hg i n hn
  have hne : C ≠ B := by
    rintro rfl
    simp [SourceCut.compl,D4.inside,h₁,h₂] at hout
  have := away hd hr hg i (show C ∈ U ++ V by simpa [hne] using hc)
  omega

/-- The initial free words of the masked source are precisely the old free
words outside the deleted block, in their original order, with the same states. -/
theorem initial_words (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) :
    let P := permanents x.P w
    let outside := SourceCut.compl (D4.inside B.span)
    let r := SourceCut.mask outside i.val.1
    words (CA1V2J.start L p x P r.src).work =
      (words (CA1V2J.start L p x P i.val.1.src).work).filter fun v => outside v.s := by
  intro P out r
  let S := support p.R i.val.1.src
  let X := S.filter (fun k => out k)
  let M := insert 0 (insert x.t P)
  have hv := ((Path.mem_indices L p x P).mp i.property.1).1
  have hco : SourceCut.Coherent out S := SourceCut.Coherent.neg (block_coherent hd Q hr hg i)
  have ht : ∀ n ∈ S, n ≤ x.t := P3.support_bound hv.mem
  have hx : ∀ n ∈ X, n ≤ x.t := fun n hn => ht n (mem_filter.mp hn).1
  have hm : ∀ n ∈ M, n ≤ x.t := by
    intro n hn
    rcases mem_insert.mp hn with rfl|hn
    · omega
    rcases mem_insert.mp hn with rfl|hn
    · exact le_rfl
    exact P3.perm_bound x w n hn
  have ord := (pairwise_of_grouped hd L p x hr hg w i).2 B (by simp)
  have main (z) (hz : z ∈ spans L.block.g x.t X) :
      z ∈ spans L.block.g x.t S ∧ ∀ k ∈ Icc z.1 z.2, out k := by
    have hi := P3.mem_spans.mp hz
    obtain ⟨hs,ho⟩ := mem_filter.mp (hi.ends hx).1
    simpa only [union_empty] using span_mask (D := ∅) (z := z) (by omega : 1 ≤ L.block.g)
      ord ht (by simp) (source_gap hd Q hr hg i) hs ho (mem_Icc.mpr ⟨le_rfl,hi.ord⟩)
      (by simpa only [union_empty] using hz)
  have eq : P3.freeSpans L.block.g x.t M X =
      (P3.freeSpans L.block.g x.t M S).filter fun z => out z.1 := by
    have sorted (A : Finset ℕ) :
        (P3.freeSpans L.block.g x.t M A).Pairwise (fun a b => a.1 < b.1) := by
      have h : (spans L.block.g x.t (A ∪ M)).Pairwise (fun a b => a.1 < b.1) := by
        unfold spans
        rw [List.pairwise_map]
        exact (runStarts _).sortedLT_sort.pairwise
      exact h.filter _
    apply list_eq_of_pairwise_lt_toFinset_eq Prod.fst (sorted _) ((sorted _).filter _)
    ext z
    simp only [List.mem_toFinset,P3.freeSpans,List.mem_filter,decide_eq_true_eq,
      P3.free_iff (by omega : 1 ≤ L.block.g) hx hm,P3.free_iff (by omega : 1 ≤ L.block.g) ht hm]
    constructor
    · rintro ⟨hz,hw⟩
      exact ⟨⟨(main z hz).1,hw⟩,(mem_filter.mp ((P3.mem_spans.mp hz).ends hx).1).2⟩
    · rintro ⟨⟨hz,hw⟩,ho⟩
      have hi := P3.mem_spans.mp hz
      have hn : z.1 ∈ X := mem_filter.mpr ⟨(hi.ends ht).1,ho⟩
      obtain ⟨a,ha,hza⟩ := P3.Cut.containing_span hn (hx _ hn) L.block.g
      have he := hi.unique (P3.mem_spans.mp (main a ha).1) (mem_Icc.mpr ⟨le_rfl,hi.ord⟩) hza
      exact ⟨by simpa only [he] using ha,hw⟩
  have hs : support p.R r.src = X := SourceCut.support_mask hv hco
  change words ((spans L.block.g x.t (support p.R r.src ∪ M)).map (item p.R r.src M)) =
    (words ((spans L.block.g x.t (S ∪ M)).map (item p.R i.val.1.src M))).filter _
  rw [P3.work_words,P3.work_words,hs,List.filter_map]
  change _ = ((P3.freeSpans L.block.g x.t M S).filter fun z => out z.1).map _
  rw [← eq]
  apply List.map_congr_left
  intro z hz
  have hh := List.mem_filter.mp hz
  have hi := ((P3.free_iff (by omega : 1 ≤ L.block.g) hx hm).mp
    ⟨hh.1,of_decide_eq_true hh.2⟩).1
  exact SourceCut.mask_word hv hco (P3.mem_spans.mp hi).ord (main z hi).2

/-- To update the paid wall list one can keep the old fixed spans and
activate just the ones meeting retained support. This retains their witnesses. -/
theorem initial_paid (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (i : Grouped L p x (permanents x.P w) (U ++ B :: V)) :
    let P := permanents x.P w
    let outside := SourceCut.compl (D4.inside B.span)
    let r := SourceCut.mask outside i.val.1
    let X := (support p.R i.val.1.src).filter (fun k => outside k)
    (CA1V2J.start L p x P r.src).walls =
      paidWalls L.block.g x.t (P3.Cut.blockers x.t P) X (CA1V2J.start L p x P i.val.1.src).fixed := by
  intro P out r X
  let S := support p.R i.val.1.src
  let M := P3.Cut.blockers x.t P
  let g := L.block.g
  have hv := ((Path.mem_indices L p x P).mp i.property.1).1
  have ht : ∀ n ∈ S, n ≤ x.t := P3.support_bound hv.mem
  have hco : SourceCut.Coherent out S := SourceCut.Coherent.neg (block_coherent hd Q hr hg i)
  have hs : support p.R r.src = X := SourceCut.support_mask hv hco
  have ord := (pairwise_of_grouped hd L p x hr hg w i).2 B (by simp)
  have lift (z : Span) (n : ℕ) (hn : n ∈ X) (hz : n ∈ Icc z.1 z.2)
      (h : z ∈ spans g x.t (insert 0 (insert x.t X))) :
      z ∈ spans g x.t (insert 0 (insert x.t S)) := by
    have e (A : Finset ℕ) : insert 0 (insert x.t A) = A ∪ {0,x.t} := by
      ext j; simp only [mem_insert,mem_union,mem_singleton]; tauto
    rw [e] at h ⊢
    exact (span_mask (D := {0,x.t}) (by omega : 1 ≤ L.block.g) ord ht
      (by simp) (source_gap hd Q hr hg i) (mem_filter.mp hn).1 (mem_filter.mp hn).2 hz h).1
  have key (z : Span) (hd : ¬ Disjoint X (Icc z.1 z.2)) :
      z ∈ fixedSpans g x.t M X ↔ z ∈ fixedSpans g x.t M S := by
    obtain ⟨n,hn,hz⟩ := not_disjoint_iff.mp hd
    simp only [fixedSpans,List.mem_filter]
    refine and_congr_left' ⟨lift z n hn hz,fun h => ?_⟩
    have h' : n ∈ insert 0 (insert x.t X) := mem_insert_of_mem (mem_insert_of_mem hn)
    obtain ⟨a,ha,hna⟩ := P3.Cut.containing_span h' (ht n (mem_filter.mp hn).1) g
    have he := (P3.mem_spans.mp h).unique (P3.mem_spans.mp (lift _ _ hn hna ha)) hz hna
    simpa only [he] using ha
  change paidWalls g x.t M (support p.R r.src) (fixedSpans g x.t M (support p.R r.src)) =
    paidWalls g x.t M X (fixedSpans g x.t M S)
  rw [hs]
  unfold paidWalls
  apply congrArg (spans g x.t)
  ext n
  simp only [mem_biUnion,List.mem_toFinset]
  apply exists_congr
  intro z
  by_cases hd : Disjoint X (Icc z.1 z.2)
  · simp [hd]
  · rw [key z hd]

end Mask

/-- Pure wall case. All non-wall blocks are eliminated before this operation. -/
def WallOnly : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (U V : List (D4.Block d)) (B : D4.Block d),
    D4.kind B.terminal = .wall → (∀ C ∈ U ++ V, D4.kind C.terminal = .wall) → U ++ V ≠ [] →
    ∀ i : Grouped (plan hd Q ε h) p x (permanents x.P w) (U ++ B :: V),
      Restricts (plan hd Q ε h) p x w i.val (U ++ V)

section WallPath

/-- For all-wall lists the concrete outstanding construction can be posed entirely
in terms of routes. The new branch indices and frontier data are unrestricted. -/
def WallPath : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (U V : List (D4.Block d)) (B : D4.Block d),
    D4.kind B.terminal = .wall → (∀ C ∈ U ++ V, D4.kind C.terminal = .wall) → U ++ V ≠ [] →
    ∀ i : Grouped (plan hd Q ε h) p x (permanents x.P w) (U ++ B :: V),
      let L := plan hd Q ε h
      let P := permanents x.P w
      let r := SourceCut.mask (SourceCut.compl (D4.inside B.span)) i.val.1
      ∃ (q : List (Path.Choice d)) (ys : List (Item d)),
        Path.Route L.block.g (CA1V2J.start L p x P r.src).work q ys ∧ unfinishedAny ys = false ∧
        U ++ V ∈ D4.group L.block.g (replayAt L p x P (r,q)) ys [] ∧
        ∀ C ∈ U ++ V,
          (i.val.2.filter fun z => D4.inside C.span z.1.word.s).map
            (fun z => (z.1.word.s,z.1.events)) =
          (q.filter fun z => D4.inside C.span z.1.word.s).map
            (fun z => (z.1.word.s,z.1.events))

private theorem stamp_keys {t : ℕ} (i : Path.Index d t) (C : D4.Block d) :
    ((SourceCut.code i).filter (Path.internal C.span.1 C.span.2)).map
        (fun z => (z.1.s,z.2.1.flatMap D3.eventTape)) =
      ((i.2.filter fun z => D4.inside C.span z.1.word.s).map
        (fun z => (z.1.word.s,z.1.events))).map fun z => (z.1,z.2.flatMap D3.eventTape) := by
  rw [SourceCut.code,List.filter_map,List.map_map,List.map_map]
  rfl

theorem wallOnly_of_path (path : WallPath) : WallOnly := by
  intro d m hd Q ε h p x hx w hw U V B hk hall hn i
  let L := plan hd Q ε h
  let P := permanents x.P w
  let r := SourceCut.mask (SourceCut.compl (D4.inside B.span)) i.val.1
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨q,ys,hq,hy,hgroup,hkeys⟩ := path hd Q ε h p x hx w hw U V B hk hall hn i
  have hv := ((Path.mem_indices L p x P).mp i.property.1).1
  have hq' : (r,q) ∈ Path.indices L p x P :=
    (Path.mem_indices L p x P).mpr ⟨SourceCut.mask_valid _ hv,ys,hq,hy⟩
  have hwork : (replayAt L p x P (r,q)).work = ys := hq.work P
  refine ⟨⟨(r,q),hq',?_⟩,fun C hc => ⟨change_mask hd Q hr hg i hc rfl,?_⟩⟩
  · dsimp only
    rw [hwork]
    exact hgroup
  · rw [stamp_keys,stamp_keys,hkeys C hc]
end WallPath

section Script

/-- The local D3 obligation. Check the next retained event at each prefix of
the old script with the deleted block's moves removed. -/
def WallMoves : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (U V : List (D4.Block d)) (B : D4.Block d),
    D4.kind B.terminal = .wall → (∀ C ∈ U ++ V, D4.kind C.terminal = .wall) → U ++ V ≠ [] →
    ∀ i : Grouped (plan hd Q ε h) p x (permanents x.P w) (U ++ B :: V),
      let L := plan hd Q ε h
      let P := permanents x.P w
      let out := SourceCut.compl (D4.inside B.span)
      let a := CA1V2J.start L p x P i.val.1.src
      let b := CA1V2J.start L p x P (SourceCut.mask out i.val.1).src
      words b.work = (words a.work).filter (fun v => out v.s) →
      Back.Prefixes L.block.g b.work ((Back.scriptOf i.val.2).filter fun k => out k.1)

/-- The D4 obligation after executing that script. Start with the original
fixed spans meeting surviving support, and update paid walls by the new moves.
No source or recipe comparisons enter this grouping test. -/
def WallGroup : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x →
    ∀ w : Word d x.t, x.P.live w → ∀ (U V : List (D4.Block d)) (B : D4.Block d),
    D4.kind B.terminal = .wall → (∀ C ∈ U ++ V, D4.kind C.terminal = .wall) → U ++ V ≠ [] →
    ∀ i : Grouped (plan hd Q ε h) p x (permanents x.P w) (U ++ B :: V),
      let L := plan hd Q ε h
      let P := permanents x.P w
      let out := SourceCut.compl (D4.inside B.span)
      let a := CA1V2J.start L p x P i.val.1.src
      let b := CA1V2J.start L p x P (SourceCut.mask out i.val.1).src
      words b.work = (words a.work).filter (fun v => out v.s) →
      let X := (D2.support p.R i.val.1.src).filter (fun k => out k)
      let paid := D2.paidWalls L.block.g x.t (P3.Cut.blockers x.t P) X a.fixed
      ∀ q ys, Route L.block.g b.work q ys →
        Back.scriptOf q = (Back.scriptOf i.val.2).filter (fun k => out k.1) →
        U ++ V ∈ D4.group L.block.g
          {a with walls := (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) paid} ys []

theorem wallPath_of_script (moves : WallMoves) (group : WallGroup) : WallPath := by
  intro d m hd Q ε h p x hx w hw U V B hk hall hn i
  let L := plan hd Q ε h
  let P := permanents x.P w
  let out := SourceCut.compl (D4.inside B.span)
  let r := SourceCut.mask out i.val.1
  let a := CA1V2J.start L p x P i.val.1.src
  let b := CA1V2J.start L p x P r.src
  let X := (D2.support p.R i.val.1.src).filter (fun k => out k)
  let paid := D2.paidWalls L.block.g x.t (P3.Cut.blockers x.t P) X a.fixed
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hv : r.Valid := SourceCut.mask_valid _ ((Path.mem_indices L p x P).mp i.property.1).1
  have hp : ∀ n ∈ insert 0 (insert x.t P), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|hP)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n hP
  have hs : Path.Sound L.block.g b.work :=
    ⟨hg,x.t+1,_,P3.initial_ok hv.mem hr (by omega) hp (by simp) (by simp),.refl⟩
  have hwds := initial_words hd Q hr hg i
  obtain ⟨q,ys,hq,he⟩ := Back.run_prefixes hs _
    (moves hd Q ε h p x hx w hw U V B hk hall hn i hwds)
  have hgroup := group hd Q ε h p x hx w hw U V B hk hall hn i hwds q ys hq he
  let c := {a with walls := (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) paid}
  have hc : (replayAt L p x P (r,q)).walls = c.walls := by
    have heq : b.walls = paid := initial_paid hd Q hr hg i
    exact (SourceCut.perform_data L.block.g P b q).2.2.2.trans
      (congrArg (fun v => (q.map Path.stamp).foldl (SourceCut.wallStep L.block.g x.t) v) heq)
  refine ⟨q,ys,hq,Back.finish hgroup,?_,?_⟩
  · rw [SourceCut.group_congr L.block.g hc]
    exact hgroup
  · intro C hC
    change Back.keys C i.val.2 = Back.keys C q
    rw [Back.keys_eq,Back.keys_eq,he,List.filter_filter]
    apply List.filter_congr
    intro k _
    symm
    rw [Bool.and_eq_left_iff_imp]
    intro h'
    have := away hd hr hg i hC
    simp only [Back.select,D4.inside,SourceCut.compl,Bool.not_eq_true',decide_eq_true_eq,
      decide_eq_false_iff_not] at h' ⊢
    omega

open private P16.altAgy.W2.route_append_iff from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp
open SC.Phi.N.lemmaB_inj_aux

/-- A geometric sufficient condition for the conclusion of `WallMoves`.
Pair each reachable prefix with the prefix of the old path just before
the same surviving move. A joined obstacle needs only its inward endpoint. -/
theorem prefixes_of_frontier (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {bs : List (D4.Block d)} (i : Grouped L p x (permanents x.P w) bs)
    {out : ℕ → Bool} {zs : List (Item d)}
    (test : ∀ u z v, i.val.2 = u ++ z :: v → out z.1.word.s →
      ∀ xs, Route L.block.g (CA1V2J.start L p x (permanents x.P w) i.val.1.src).work u xs →
      z ∈ (D3.moves L.block.g xs).zipIdx →
      ∀ q ys, Route L.block.g zs q ys →
        (Back.scriptOf u).filter (fun k => out k.1) = Back.scriptOf q →
        ∃ pre l r post, focus ys = some (pre,l,z.1.word,r,post) ∧
          (l.hi = z.1.left.hi ∨ jLE z.1.events = false ∧ l.hi + L.block.g < z.1.result.lo) ∧
          (r.lo = z.1.right.lo ∨ jRE z.1.events = false ∧ z.1.result.hi + L.block.g < r.lo)) :
    Back.Prefixes L.block.g zs ((Back.scriptOf i.val.2).filter fun k => out k.1) := by
  intro q ys k tail hq he
  let P := permanents x.P w
  obtain ⟨hv,_,hrun,_⟩ := (Path.mem_indices L p x P).mp i.property.1
  have hp : ∀ n ∈ insert 0 (insert x.t P), n ≤ x.t := by
    simp only [mem_insert]
    rintro n (rfl|rfl|hP)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact P3.perm_bound x w n hP
  have hs : Path.Sound L.block.g (CA1V2J.start L p x P i.val.1.src).work :=
    ⟨hg,x.t+1,_,P3.initial_ok hv.mem hr (by omega) hp (by simp) (by simp),.refl⟩
  obtain ⟨a,b,hab,ha,hb⟩ := List.filter_eq_append_iff.mp he
  obtain ⟨c,e,rfl,hc,hk,_⟩ := List.filter_eq_cons_iff.mp hb
  rw [← List.append_assoc] at hab
  obtain ⟨u,s,hus,hu,hsv⟩ := List.map_eq_append_iff.mp hab
  obtain ⟨z,v,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp hsv
  rw [hus] at hrun
  obtain ⟨xs,hxs,hsuf⟩ := (P16.altAgy.W2.route_append_iff).mp hrun
  cases hsuf with
  | cons hz _ =>
    have hcut : (Back.scriptOf u).filter (fun k => out k.1) = Back.scriptOf q := by
      have hc' : c.filter (fun k => out k.1) = [] := List.filter_eq_nil_iff.mpr hc
      rw [show Back.scriptOf u = a ++ c from hu,List.filter_append,ha,hc',List.append_nil]
    obtain ⟨pre,l,r,post,hf,hl,hr'⟩ := test u z v hus hk xs hxs hz q ys hq hcut
    exact Back.enabled_of_frontier hd (hxs.sound hs) hz hf hl hr'

/-- The projected route witnesses legality at every retained prefix. -/
theorem wallMoves : WallMoves := by
  intro d m hd Q ε h p x hx w hw U V B hk hall hn i _ _ _ _ _ hwords
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact (projected_tests hd Q hr hg hk hall i hwords (initial_paid hd Q hr hg i)).1

/-- Routes with the projected events have the same final wall grouping. -/
theorem wallGroup : WallGroup := by
  intro d m hd Q ε h p x hx w hw U V B hk hall hn i _ _ _ _ _ hwords
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (plan hd Q ε h).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  exact (projected_tests hd Q hr hg hk hall i hwords (initial_paid hd Q hr hg i)).2

end Script

theorem deleteWall_of_wallOnly (wall : WallOnly) : DeleteWall := by
  intro d m hd Q ε h p x hx w hw U V B hk _ i
  let L := plan hd Q ε h
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hs : (U ++ V).Sublist (U ++ B :: V) :=
    (List.sublist_cons_self B V).append_left U
  have hrest : Restricts L p x w i.val ((U ++ V).filter isWall) := by
    have hz := strip_free hd hr hg (w := w) [] (U ++ B :: V) i
    have eh : (U ++ B :: V).filter isWall =
        U.filter isWall ++ B :: V.filter isWall := by simp [isWall,hk]
    change Restricts L p x w i.val ((U ++ B :: V).filter isWall) at hz
    rw [eh] at hz
    obtain ⟨j,hj⟩ := hz
    rw [List.filter_append]
    by_cases he : U.filter isWall ++ V.filter isWall = []
    · rw [he]
      obtain ⟨e⟩ := empty_grouped_unique hd Q ε h p x hx w hw
      exact ⟨e.default,by simp⟩
    have hall : ∀ C ∈ U.filter isWall ++ V.filter isWall, D4.kind C.terminal = .wall := by
      intro C hc
      rw [← List.filter_append] at hc
      exact of_decide_eq_true (List.mem_filter.mp hc).2
    obtain ⟨k,hk'⟩ := wall hd Q ε h p x hx w hw _ _ B hk hall he j
    have hsub := (List.sublist_cons_self B (V.filter isWall)).append_left (U.filter isWall)
    exact ⟨k,fun C hc => (hj C (hsub.subset hc)).trans (hk' C hc)⟩
  exact restore_free hd hr hg i [] (U ++ V) hs hrest

section Selected
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
include hx hw

theorem drop_one (wall : DeleteWall)
    {U V : List (D4.Block d)} {B : D4.Block d}
    (i : Grouped L₀ p x P₀ (U ++ B :: V)) :
    Restricts L₀ p x w i.val (U ++ V) := by
  by_cases he : U ++ V = []
  · rw [he]
    obtain ⟨e⟩ := empty_grouped_unique hd Q ε h p x hx w hw
    exact ⟨e.default,by simp⟩
  by_cases hk : D4.kind B.terminal = .wall
  · exact wall hd Q ε h p x hx w hw U V B hk he i
  exact drop_free hd hx.1 (le_trans (by decide : 2 ≤ 6) (le_max_left _ _)) hk i

/-- Keep an arbitrary sublist. The prefix consists of blocks already retained. -/
theorem sub_group (wall : DeleteWall) {bs ds : List (D4.Block d)} (hs : ds.Sublist bs)
    (pre : List (D4.Block d)) (i : Grouped L₀ p x P₀ (pre ++ bs)) :
    Restricts L₀ p x w i.val (pre ++ ds) := by
  induction hs generalizing pre with
  | slnil => exact ⟨i,fun C _ => ⟨change_restrict ..,rfl⟩⟩
  | @cons ds bs B hs ih =>
    obtain ⟨j,hj⟩ := drop_one hd Q ε h p x hx w hw wall i
    obtain ⟨k,hk⟩ := ih pre j
    exact ⟨k,fun C hc => (hj C ((hs.append_left pre).subset hc)).trans (hk C hc)⟩
  | @cons_cons ds bs B hs ih =>
    have step (l : List (D4.Block d)) : pre ++ B :: l = (pre ++ [B]) ++ l := by simp
    revert i
    rw [step bs,step ds]
    exact ih (pre ++ [B])
end Selected

private theorem key_formula (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (C : D4.Block d) (i : Path.Index d x.t) :
    ((D4.restrictTo L.block.g p.R (replayAt L p x (permanents x.P w) i) C).steps.map
        fun s => (s.origin,D4.events s)) =
      ((SourceCut.code i).filter (internal C.span.1 C.span.2)).map
        (fun z => (z.1.s,z.2.1.flatMap D3.eventTape)) := by
  simp only [D4.restrictTo,replayAt,perform_steps]
  have h0 : (CA1V2J.start L p x (permanents x.P w) i.1.src).steps = [] := rfl
  rw [h0,List.nil_append,SourceCut.code,List.filter_map,List.filter_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp_apply,P7.record_events]
  rfl

section LockStep
open P21.altAgy
open private A1.blank A1.same_word A1.read_move A1.result_blank from CritFPTAS.CA1V2_P22K_A1_1_cx
open private P16.altAgy.W2.trace_move_eq_of_stepRel from CritFPTAS.CA1V2_P16_alt_agy_W2Blocks

-- A1.compare_moves, with only its event hypothesis (the P21_Replay import variant).
open SC.Phi.N.lemmaB_inj_aux D3 in
private theorem compare_events {g : ℕ} (hd : 2 ≤ d) {xs ys : List (Item d)} {s s' : Step}
    {a b : Move d} (hw : xs.map A1.blank = ys.map A1.blank) (hs : D4.events s = D4.events s')
    (ha : D4.localMove g xs s = some a) (hb : D4.localMove g ys s' = some b) :
    a.work.map A1.blank = b.work.map A1.blank ∧ StepRel a b := by
  obtain ⟨fa,ea,na⟩ := A1.read_move ha
  obtain ⟨fb,eb,nb⟩ := A1.read_move hb
  rw [hw,fb] at fa
  simp only [Option.some.injEq,Prod.mk.injEq] at fa
  obtain ⟨hp,hl,hv,hr,hq⟩ := fa
  have he : b.events = a.events := P7.events_injective hd (eb.trans (hs.symm.trans ea.symm))
  rw [hv,he] at nb
  have hy := A1.result_blank hl hr nb na
  refine ⟨?_,hv,he,fun _ v => (A1.same_word hl v).symm,
    fun _ v => (A1.same_word hr v).symm,fun v => (A1.same_word hy v).symm⟩
  simp only [Move.work,wrap,he,List.map_append,apply_ite (List.map A1.blank),
    List.map_cons,hp,hl,hr,hy,hq]

/-- The A1 lock-step also synchronises the trace list used by ReplayScale. The two
frontiers may differ, even when a join consumes an obstacle. -/
private theorem trace_sim (hd : 2 ≤ d) (g : ℕ) {ss ts : List CA2.Step}
    (hs : List.Forall₂ (fun s t => D4.events s = D4.events t) ss ts) :
    ∀ {l l' a b : D3.Layer d}, l.work.map A1.blank = l'.work.map A1.blank → LayerEq l l' →
      ss.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l = some a →
      ts.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) l' = some b →
      ∀ r : ReplayScale.Trace d, LayerEq a b ∧ r.run g l.work ss = r.run g l'.work ts := by
  induction hs with
  | nil =>
    intro l l' a b _ hl h h' _
    rw [← Option.some.inj h,← Option.some.inj h']
    exact ⟨hl,rfl⟩
  | cons he _ ih =>
    intro l l' a b hw hl h h' r
    simp only [List.foldlM_cons,Option.bind_eq_bind] at h h'
    obtain ⟨l₁,h₁,hr⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨l₂,h₂,hr'⟩ := Option.bind_eq_some_iff.mp h'
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp h₁
    obtain ⟨q',hq',rfl⟩ := Option.map_eq_some_iff.mp h₂
    obtain ⟨hw',hm⟩ := compare_events hd hw he hq hq'
    have hl' := layerEq_applyMove (z₁ := (q,0)) (z₂ := (q,0)) hl rfl (StepRel.refl q) hm
    have applyMove_work (v : D3.Layer d) (m : D3.Move d) : (v.applyMove m).work = m.work := by
      unfold D3.Layer.applyMove
      cases m.result <;> rfl
    have ht := P16.altAgy.W2.trace_move_eq_of_stepRel r
      (z₁ := (q,0)) (z₂ := (q,0)) rfl (StepRel.refl q) hm
    have hh := ih (by rw [applyMove_work,applyMove_work]; exact hw') hl' hr hr' (r.move q')
    rw [applyMove_work,applyMove_work] at hh
    simp only [ReplayScale.Trace.run,hq,hq',ht]
    exact hh

private theorem event_pairs {ss ts : List CA2.Step}
    (he : (ss.map fun s => (s.origin,D4.events s)) =
      (ts.map fun t => (t.origin,D4.events t))) :
    List.Forall₂ (fun s t => D4.events s = D4.events t) ss ts := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp_all
  | cons s ss ih =>
    cases ts with
    | nil => simp at he
    | cons t ts =>
      simp only [List.map_cons,List.cons.injEq,Prod.mk.injEq] at he
      exact .cons he.1.2 (ih he.2)

/-- Version of W2.histEquiv_of_foldRuns using only the event blocks.
The joint move's result and the obstacles attached to a join need not be preserved. -/
private theorem hist_events {t : ℕ} (hd : 2 ≤ d) {h₁ h₂ : CA2.Replay d t}
    {l₀₁ l₀₂ l₁ l₂ : D3.Layer d} {ms₁ ms₂ : List (D3.Move d)}
    (hsrc : h₁.src = h₂.src) (hwork : h₁.work = h₂.work)
    (hfix : h₁.fixed = h₂.fixed) (hbnd : h₁.boundary = h₂.boundary)
    (hw1 : l₀₁.work = (D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src).work)
    (hw2 : l₀₂.work = (D2.beginReplay L.block.g p.R (D4.blockers h₂) h₂.src).work)
    (hf₁ : FoldRun L.block.g l₀₁ h₁.steps ms₁ l₁)
    (hf₂ : FoldRun L.block.g l₀₂ h₂.steps ms₂ l₂)
    (he : List.Forall₂ (fun s t => D4.events s = D4.events t) h₁.steps h₂.steps) :
    HistEquiv L p h₁ h₂ := by
  have hbl : D4.blockers h₁ = D4.blockers h₂ := by simp [D4.blockers, hbnd]
  let b := D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src
  let l₀ : D3.Layer d :=
    { work := b.work
      free := fun u => D9.spinTable h₁.src (u.s, u.e) (D3.keptSides u.st) (D3.keptForward u.st)
      frozen := h₁.fixed.map fun z => (z, D9.spinTable h₁.src z [] []) }
  have hw2' : l₀.work = l₀₂.work := by
    change (D2.beginReplay L.block.g p.R (D4.blockers h₁) h₁.src).work = l₀₂.work
    rw [hw2, hbl, hsrc]
  obtain ⟨k₁, hfk₁, _⟩ := foldRun_reseed hf₁ l₀ hw1.symm
  obtain ⟨k₂, hfk₂, _⟩ := foldRun_reseed hf₂ l₀ hw2'
  have hlay₁ : D9.layer L p h₁ = some k₁ := hfk₁.foldlM
  have hlay₂ : D9.layer L p h₂ = some k₂ := by
    unfold D9.layer
    dsimp only
    rw [← hbl, ← hsrc, ← hfix]
    exact hfk₂.foldlM
  obtain ⟨hleq,htr⟩ := trace_sim hd _ he rfl (LayerEq.refl _) hfk₁.foldlM hfk₂.foldlM
    ⟨fun v => [(v.s,v.e)],h₁.fixed⟩
  have hsp : ReplayScale.spans L p h₁ = ReplayScale.spans L p h₂ := by
    unfold ReplayScale.spans
    dsimp only
    rw [← hbl, ← hsrc, ← hfix]
    change (ReplayScale.Trace.run L.block.g ⟨fun v => [(v.s, v.e)], h₁.fixed⟩ l₀.work h₁.steps).output h₁ =
      (ReplayScale.Trace.run L.block.g ⟨fun v => [(v.s, v.e)], h₁.fixed⟩ l₀.work h₂.steps).output h₂
    rw [htr]
    unfold ReplayScale.Trace.output
    rw [hwork]
  refine ⟨hsrc, hwork, hfix, ?_, hsp⟩
  rw [hlay₁, hlay₂]
  exact hleq

end LockStep

theorem Survives.hist (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) (ρ : Fin x.t → Fin m) {bs ds : List (D4.Block d)}
    (gi : Grouped L p x (permanents x.P w) bs) (gj : Grouped L p x (permanents x.P w) ds)
    (hci : C ∈ bs) (hcj : C ∈ ds) (hs : Survives L p x w gi.val gj.val C) :
    HistEquiv L p
      (D4.restrictTo L.block.g p.R (replayAt L p x (permanents x.P w) gi.val) C)
      (D4.restrictTo L.block.g p.R (replayAt L p x (permanents x.P w) gj.val) C) := by
  let P := permanents x.P w
  let a := replayAt L p x P gi.val
  let b := replayAt L p x P gj.val
  have ha : a ∈ finals L p x P := Slice.final_mem gi.property.1
  have hb : b ∈ finals L p x P := Slice.final_mem gj.property.1
  obtain ⟨la,hla,_⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) ha
  obtain ⟨lb,hlb,_⟩ := P3.layer_replay Q L p x w ρ (rounds L p x P) hb
  have A := P7.Shuffle.allocate hd hr hg Q ρ ha hla gi.property.2
  have B := P7.Shuffle.allocate hd hr hg Q ρ hb hlb gj.property.2
  obtain ⟨hsi,_,hri,_⟩ := (Path.mem_indices L p x P).mp gi.property.1
  obtain ⟨hsj,_,hrj,_⟩ := (Path.mem_indices L p x P).mp gj.property.1
  obtain ⟨_,_,hf₁,_,_⟩ := P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ A.sorted hci
    hsi hri (A.covers_work hd hr hg ha gi.property.2)
  obtain ⟨_,_,hf₂,_,_⟩ := P21.altAgy.foldRun_of_perform hd Q L p x hr hg w ρ B.sorted hcj
    hsj hrj (B.covers_work hd hr hg hb gj.property.2)
  refine hist_events hd ?_ rfl ?_ ?_ rfl rfl hf₁ hf₂ (event_pairs ?_)
  · rw [← hs.1]; rfl
  · rw [← hs.1]; rfl
  · rw [← hs.1]; rfl
  · rw [key_formula,key_formula]
    exact hs.2

end Group

section Project
open Classical
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
include hx hw

/-- A projection of the grouped history supplies a standalone placement with the same
local observables, even though its individual steps may have different neighbours. -/
theorem project (wall : DeleteWall) (ρ : Fin x.t → Fin m)
    {idx : Path.Index d x.t} {c : D11.Parts x}
    (hp : (idx,c) ∈ Occurrence.placed L₀ p x w) (sel : Part d x.t → Bool)
    (hdj : Disjoint (Fibre.footprint L₀ (c.filter sel))
      (Fibre.footprint L₀ (c.filter fun I => !sel I))) :
    ∃ a : CA2.Replay d x.t, (c.filter sel).map (Transport.part a) ∈ D8.placements L₀ p x w ∧
      ∀ I ∈ c.filter sel, PartEquiv L₀ p I (Transport.part a I) ∧
        canonPart L₀ p I = canonPart L₀ p (Transport.part a I) := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨⟨hi,hs⟩,hc⟩ := (Occurrence.placed_mem L₀ p x w).mp hp
  obtain ⟨bs,hbs,hl⟩ := Occurrence.layout_of_split (P3.perm_bound x w) hi hs
  let i : Slice.Grouped L₀ p x P₀ bs := ⟨idx,hi,hbs⟩
  have ⟨hpw,ho⟩ := pairwise_of_grouped hd L₀ p x hr hg w i
  have hn := nodup_of_pairwise_lt hpw ho
  have hlen : c.length = bs.length := by simpa only [List.length_map] using congrArg List.length hl
  let ds := blocksOf sel c bs
  have hsub : ds.Sublist bs := by
    unfold ds
    rw [← (blocksOf_filter_eq (Q := sel) hlen hn).1]
    exact List.filter_sublist
  obtain ⟨j,hj⟩ := sub_group hd Q ε h p x hx w hw wall hsub [] i
  let a := Path.replayAt L₀ p x P₀ i.val
  let b := Path.replayAt L₀ p x P₀ j.val
  have hl' : Occurrence.Layout L₀ p a ds (c.filter sel) := layout_blocksOf sel hl
  have he : ∀ C ∈ ds, HistEquiv L₀ p (D4.restrictTo (L₀).block.g p.R a C)
      (D4.restrictTo (L₀).block.g p.R b C) :=
    fun C hC => Survives.hist hd Q hr hg ρ i j (hsub.subset hC) hC (hj C hC)
  obtain ⟨_,hlb⟩ := forall2_partEquiv_map (b := b) hl' (fun C hC => ⟨(hj C hC).1,he C hC⟩)
  have hc' := ((compatible_split_iff (by omega : 1 ≤ (L₀).block.g) c sel hdj
    (fun _ hI => inPad_of_placed hr hg hp hI)).mp hc).1
  have hcb := Transport.compatible_map L₀ p x w b hc'
  refine ⟨b,?_,?_⟩
  · rw [← Occurrence.placed_map]
    exact List.mem_map.mpr ⟨(j.val,_),(Occurrence.placed_mem L₀ p x w).mpr
      ⟨⟨j.property.1,Occurrence.split_of_compatible hd hr hg j hlb hcb⟩,hcb⟩,rfl⟩
  intro I hI
  have hm : I.hist ∈ ds.map (D4.restrictTo (L₀).block.g p.R a) := by
    rw [← hl']
    exact List.mem_map_of_mem hI
  obtain ⟨C,hC,hCI⟩ := List.mem_map.mp hm
  have hct := (hj C hC).1
  have hpe := PartEquiv.of_changeTape hCI.symm hct (he C hC)
  refine ⟨hpe,?_⟩
  have hkeys : (I.hist.steps.map fun s => (s.origin,D4.events s)) =
      ((Transport.part b I).hist.steps.map fun s => (s.origin,D4.events s)) := by
    change _ = ((Transport.changeTape b I.hist).steps.map _)
    rw [← hCI,hct,key_formula,key_formula]
    exact (hj C hC).2
  unfold canonPart
  rw [hkeys,hpe.hist.spans]
  rfl
end Project

theorem jet_eq (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (η : Ω L p x)
    (a : CA2.Replay d x.t) (I : Part d x.t) (he : PartEquiv L p I (Transport.part a I)) :
    jet Q L p x w ρ η (Transport.part a I) = jet Q L p x w ρ η I := by
  have hs : D8.scalar L p x w η Q ρ I = D8.scalar L p x w η Q ρ (Transport.part a I) := by
    funext v
    unfold D8.scalar
    rw [ReplayScale.replay,ReplayScale.replay,he.replay_eq η false,he.coverFactor_eq η]
    unfold ReplayScale.weight
    rw [he.hist.spans]
    rfl
  unfold jet
  rw [hs]
  rfl

section Geometry
open private P16.altAgy.W2.block_bounds_of_group P16.altAgy.W2.mem_product_forall
  from CritFPTAS.CA1V2_P16_alt_agy_W2Decor

/-- Extract the terminal bounds from the proof of W2.inPad_of_placed. In particular
the extra terminal site inserted by Fibre.sites already belongs to the padded interval. -/
private theorem terminal_bounds {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} {c : List (Part d x.t)}
    (hpl : (idx, c) ∈ P21.Occurrence.placed L p x w) {I : Part d x.t} (hI : I ∈ c) :
    I.recd.base.first ≤ I.recd.base.term.s ∧ I.recd.base.term.s ≤ I.recd.base.last ∧
    I.recd.base.last ≤ x.t := by
  obtain ⟨⟨hidx, hsp⟩, hcomp⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  have hne : c ≠ [] := fun he => by simp [he] at hI
  obtain ⟨hc, hv⟩ := hcomp.resolve_left hne
  let P := permanents x.P w
  let a := P21.Path.replayAt L p x P idx
  obtain ⟨bs, hbs, hlay⟩ := P21.Occurrence.layout_of_split (P3.perm_bound x w) hidx hsp
  have hImem : I.hist ∈ bs.map (D4.restrictTo L.block.g p.R a) := by
    rw [← hlay]; exact List.mem_map_of_mem hI
  obtain ⟨B, hB, hBI⟩ := List.mem_map.mp hImem
  obtain ⟨hfirst, hlast, _, _, _, _⟩ := P21.Extraction.shape hc hI hBI.symm
  have ha_mem : a ∈ P3.layer L p x w (rounds L p x P) := P21.Slice.final_mem hidx
  have ha_inv := (P3.layer_valid p x L w hr hg ha_mem).1
  obtain ⟨_, _, hterm⟩ := P16.altAgy.W2.block_bounds_of_group a a.work []
    (P3.separated ha_inv.gap ha_inv.lohi) ha_inv.lohi
    (fun u hu => (ha_inv.pos u hu).2) (by simp) (by simp) (by simp) hbs B hB
  have hterm_s : I.recd.base.term.s = B.terminal.lo := by
    obtain ⟨fs, hfs, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨wired, hwire, h2⟩ := List.mem_filterMap.mp h1
    dsimp only at h2
    split at h2
    · cases h2
      obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hI
      obtain ⟨F, hF, hGF⟩ := P16.altAgy.W2.mem_product_forall hwire G hG
      obtain ⟨h', _, hFh⟩ := P16.altAgy.W2.mem_product_forall hfs F hF
      obtain ⟨qs, _, hGeq⟩ := List.mem_map.mp hGF
      obtain ⟨slot, _, hF1⟩ := List.mem_flatMap.mp hFh
      obtain ⟨front, _, hF2⟩ := List.mem_flatMap.mp hF1
      obtain ⟨back, _, hFeq⟩ := List.mem_map.mp hF2
      have hheq : h' = D4.restrictTo L.block.g p.R a B := by
        have : (D4.emit L x w (D4.matrix wired) G).hist = h' := by
          show G.hist = h'; rw [← hGeq, ← hFeq]
        exact this.symm.trans hBI.symm
      have ht_eq : D4.terminal h' = B.terminal := by
        rw [hheq]; simp [D4.terminal, D4.restrictTo, D4.Block.work]
      show G.recd.base.term.s = B.terminal.lo
      rw [← hGeq, ← hFeq]
      change (D4.termRec p.R h'.src (D4.terminal h')).s = B.terminal.lo
      rw [ht_eq]
      cases B.terminal <;> rfl
    · simp at h2
  refine ⟨?_,?_,(hv.1 I hI).1.last_le (by omega : 1 ≤ L.block.g)⟩
  · rw [hfirst, hterm_s]; exact hterm.1
  · rw [hlast, hterm_s]; exact hterm.2

open Components
variable {idx : Path.Index d x.t} {c : D11.Parts x} {T : D11.Signs L p x}
  {F : Finset (Block L p x c)} {B : Block L p x c}

private theorem site_mem (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hp : (idx,c) ∈ Occurrence.placed L p x w) {I : Part d x.t} (hi : I ∈ c)
    {n : Fin (x.t + 1)} (hn : n ∈ Fibre.sites L I) :
    D6.vertex x w n.val ∈ partSites L p x w I := by
  refine mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _
    (mem_union_right _ (mem_inter.mpr ⟨mem_union_left _ ?_, mem_range.mpr n.isLt⟩)))))
  rcases mem_insert.mp hn with rfl | hn
  · obtain ⟨hl,hu,ht⟩ := terminal_bounds hr hg hp hi
    refine mem_union_left _ (mem_union_left _ ?_)
    change min x.t I.recd.base.term.s ∈ padIv L.block.g I.recd.base.first I.recd.base.last
    rw [min_eq_right (hu.trans ht)]
    exact mem_pad_of_Icc (by omega) hl hu
  · exact (mem_filter.mp hn).2

private theorem in_marks (B : Block L p x c) {i : Fin c.length} (hi : i ∈ B.1) :
    partSites L p x w (c.get i) ⊆ D11.marks L p x w (sub L p x c B) := by
  rw [marks_eq]
  exact fun _ hv => mem_biUnion.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ hi),hv⟩

/-- Select by physical marks, then return to chronological lists. -/
theorem selector (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hp : (idx,c) ∈ Occurrence.placed L p x w) (hc : c ∈ recorded L p x w)
    (hF : Partition L p x w c T F) (hb : B ∈ F) :
    ∃ sel : Part d x.t → Bool, c.filter sel = (sub L p x c B).parts ∧
      Disjoint (Fibre.footprint L (c.filter sel)) (Fibre.footprint L (c.filter fun I => !sel I)) := by
  classical
  let sel := fun I => decide (partSites L p x w I ⊆ D11.marks L p x w (sub L p x c B))
  have cover (i : Fin c.length) : ∃ D ∈ F, i ∈ D.1 :=
    mem_biUnion.mp (by rw [fst_cover L p x w c T hF]; exact mem_univ i : i ∈ F.biUnion Prod.fst)
  have hsel (i : Fin c.length) : sel (c.get i) = true ↔ i ∈ B.1 := by
    unfold sel
    rw [decide_eq_true_eq]
    refine ⟨fun hs => ?_,in_marks B⟩
    obtain ⟨D,hd,hi⟩ := cover i
    by_contra hn
    have hn' : B ≠ D := fun e => hn (e.symm ▸ hi)
    obtain ⟨v,hv⟩ := part_nonempty L p x w c (by omega) hc i
    exact disjoint_left.mp (disjoint_marks L p x w c T hF hb hd hn') (hs hv) (in_marks D hi hv)
  refine ⟨sel,?_,disjoint_left.mpr ?_⟩
  · conv_lhs => rw [← List.map_get_finRange c,List.filter_map]
    unfold sub
    congr 1
    apply List.filter_congr
    intro i _
    change sel (c.get i) = decide (i ∈ B.1)
    rw [Bool.eq_iff_iff,hsel,decide_eq_true_eq]
  intro n h₁ h₂
  obtain ⟨I,hi,hni⟩ := (mem_footprint_iff ..).mp h₁
  obtain ⟨J,hj,hnj⟩ := (mem_footprint_iff ..).mp h₂
  obtain ⟨hi,si⟩ := List.mem_filter.mp hi
  obtain ⟨hj,sj⟩ := List.mem_filter.mp hj
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hj
  obtain ⟨D,hd,hdj⟩ := cover j
  have hne : B ≠ D := by
    rintro rfl
    simp only [(hsel j).mpr hdj,Bool.not_true,Bool.false_eq_true] at sj
  exact disjoint_left.mp (disjoint_marks L p x w c T hF hb hd hne)
    (in_marks B ((hsel i).mp si) (site_mem hr hg hp (List.get_mem c i) hni))
    (in_marks D hdj (site_mem hr hg hp (List.get_mem c j) hnj))

end Geometry

section Record
open Components Classical

variable {c : D11.Parts x} {T : D11.Signs L p x}
  {F : Finset (Block L p x c)} {B : Block L p x c}

private theorem footprints_change (a : CA2.Replay d x.t) :
    D11.footprints L p x w (c.map (Transport.part a)) T = D11.footprints L p x w c T := by
  unfold D11.footprints
  dsimp only
  rw [List.map_map]
  rfl

private theorem subsets_change (a : CA2.Replay d x.t) :
    D11.subsets L p x w (c.map (Transport.part a)) = D11.subsets L p x w c := by
  have e : D9.forbidden L p x w (c.map (Transport.part a)) = D9.forbidden L p x w c := by
    funext n
    simp [D9.forbidden,Transport.part]
  unfold D11.subsets D11.signs corrections
  simp only [e]

private theorem grade_change (a : CA2.Replay d x.t) :
    D8.zGrade (c.map (Transport.part a)) = D8.zGrade c := by
  rw [D8.zGrade,List.map_map]; rfl

theorem re_record (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ affordable L p x w c)
    (hF : Partition L p x w c T F) (hb : B ∈ F) (a : CA2.Replay d x.t)
    (hp : (sub L p x c B).parts.map (Transport.part a) ∈ D8.placements L p x w) :
    (⟨(sub L p x c B).parts.map (Transport.part a),B.2⟩ : D11.Record L p x) ∈
      D11.records L p x w := by
  obtain ⟨hs,hcost⟩ := mem_filter.mp ht
  have hle := (sub_cost L p x w c T (by omega) hw hc hs hF hb).trans hcost
  have hz : D8.zGrade (sub L p x c B).parts ≤ H p x := (Nat.le_add_right _ _).trans hle
  have hrec : (sub L p x c B).parts.map (Transport.part a) ∈ recorded L p x w := by
    refine List.mem_filter.mpr ⟨hp,decide_eq_true ⟨by rwa [grade_change],?_⟩⟩
    simpa [D9.allRecorded,Transport.part] using allRecorded L p x w c T hc hF hb
  have hcor := correction_subsets L p x w c T hw (Dictionary.marks_in_pad L p x hr hg) hs hF hb
  refine List.mem_flatMap.mpr ⟨_,hrec,List.mem_filterMap.mpr ⟨B.2,mem_toList.mpr ?_,?_⟩⟩
  · rwa [subsets_change]
  · exact if_pos (by rw [footprints_change]; exact sub_connected L p x w c T hF B hb)
end Record

section Ids
open Dictionary
open private CritFPTAS.CA1V2J.P22.K.A22.readAddr_val from CritFPTAS.CA1V2_P22K_A2_2_Reads
open private P22.desc_data from CritFPTAS.CA1V2_P22_Windows

/-- The vertex in a read key belongs to the required row band. -/
private theorem read_mark (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : D11.Record L p x} (hrec : r ∈ D11.records L p x w)
    {n : D7.ReadAddr L p x} (hn : some n ∈ dependencies L p x w r) :
    ConcreteC.vDec x.P (Nat.unpair n.val).1 ∈ D11.marks L p x w r := by
  obtain ⟨a,ha,hzn⟩ := List.mem_map.mp hn
  have he := CritFPTAS.CA1V2J.P22.K.A22.readAddr_val hzn
  obtain ⟨I,hi,ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨q,hq,ha⟩ := List.mem_filterMap.mp ha
  split at ha
  · cases ha
    have ht := row_pos L p x w hr hg _ (Contour.record_data p x L w r hrec).1 I hi q hq
    rw [he,D5.rdEnc,D5.address,Nat.unpair_pair,ConcreteC.vDec_vEnc]
    apply required_marks L p x w r
    change D6.vertex x w q.1.pos ∈ _
    refine mem_union_left _ (mem_image_of_mem _ (mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨I,hi,List.mem_flatMap.mpr
        ⟨q.1,(List.of_mem_zip hq).1,mem_toList.mpr ?_⟩⟩))))
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · cases ha

private theorem address_mark (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r : D11.Record L p x} (hrec : r ∈ D11.records L p x w)
    {n : D7.Descriptor L p x} (hn : n ∈ addresses L p x w r) :
    n.1 ∈ D11.marks L p x w r := by
  obtain ⟨⟨a,b⟩,ha,h⟩ := List.mem_filterMap.mp hn
  obtain ⟨i,hi,hv,hm⟩ := demand_band L p x w hr hg r hrec a b ha
  rw [← (P22.desc_data L p x a n h).1,hv]
  exact required_marks L p x w r (hm (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega,by omega⟩)))

/-- The two extra identifier kinds have a location in the mark set too. -/
theorem ids_disjoint (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r s : D11.Record L p x} (hrc : r ∈ D11.records L p x w) (hsc : s ∈ D11.records L p x w)
    (hd : Disjoint (D11.marks L p x w r) (D11.marks L p x w s)) (hn : Disjoint r.neg s.neg) :
    Disjoint (identifiers L p x w r) (identifiers L p x w s) := by
  refine Multiset.disjoint_left.mpr ?_
  rintro (v|a|n|j) h k <;> simp [identifiers,idsOf,readIds,Trace.fullId] at h k
  · exact disjoint_left.mp hd h k
  · exact disjoint_left.mp hn h k
  · exact disjoint_left.mp hd (read_mark hr hg hrc h) (read_mark hr hg hsc k)
  · exact disjoint_left.mp hd (address_mark hr hg hrc h) (address_mark hr hg hsc k)

private theorem sum_nodup {α β : Type} (s : Finset α) (f : α → Multiset β)
    (hn : ∀ i ∈ s, (f i).Nodup)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (∑ i ∈ s, f i).Nodup := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,Multiset.nodup_add]
    refine ⟨hn i (mem_insert_self ..),ih (fun j hj => hn j (mem_insert_of_mem hj))
      (fun j hj k hk => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)),?_⟩
    refine Multiset.disjoint_left.mpr fun {a} ha h => ?_
    obtain ⟨j,hj,hj'⟩ := Multiset.mem_sum.mp h
    exact Multiset.disjoint_left.mp
      (hd i (mem_insert_self ..) j (mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm) ha hj'
end Ids

section Family
open Components Classical

variable {c : D11.Parts x} {T : D11.Signs L p x} {F : Finset (Block L p x c)}

theorem multi_card (hF : Partition L p x w c T F) (hm : Multi L p x w c T) : 2 ≤ F.card := by
  have h₁ := fst_cover L p x w c T hF
  have h₂ := snd_cover L p x w c T hF
  by_contra! hn
  rcases Nat.eq_zero_or_pos F.card with he|he
  · rw [card_eq_zero.mp he] at h₁ h₂
    refine hm.2 ⟨?_,by simpa using h₂.symm⟩
    cases c with
    | nil => rfl
    | cons I c =>
      have : (⟨0,by simp⟩ : Fin (I::c).length) ∈ (∅ : Finset (Fin (I::c).length)) := by
        rw [biUnion_empty] at h₁
        rw [h₁]
        exact mem_univ _
      simp at this
  · obtain ⟨B,rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
    rw [singleton_biUnion] at h₁ h₂
    have hsub : (sub L p x c B).parts = c := by simp [sub,h₁]
    have hc := sub_connected L p x w c T hF B (mem_singleton_self B)
    rw [hsub,h₂] at hc
    exact hm.1 hc

abbrev Idx (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) :=
  Fin (D11.records L p x w).length

def localSet (L : Plan d) (p : Par) (x : Instc d) (c : D11.Parts x) :=
  (c.map (canonPart L p)).toFinset

def recovered (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (S : Finset (Idx L p x w)) :=
  S.biUnion fun i => localSet L p x ((D11.records L p x w).get i).parts

/-- Properties of a standalone representative used in family assembly. -/
structure Represents (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (ρ : Fin x.t → Fin m) (u : Trace.Base L p x) (c : D11.Parts x)
    (B : Block L p x c) (r : D11.Record L p x) : Prop where
  neg : r.neg = B.2
  marks : D11.marks L p x w r = D11.marks L p x w (sub L p x c B)
  cost : D8.zGrade r.parts = D8.zGrade (sub L p x c B).parts
  keys : localSet L p x r.parts = localSet L p x (sub L p x c B).parts
  value : piece Q L p x w ρ r.parts u.fixed = piece Q L p x w ρ (sub L p x c B).parts u.fixed

section Selected
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
include hx hw

theorem represent (wall : DeleteWall) (ρ : Fin x.t → Fin m) (u : Trace.Base L₀ p x)
    {c : D11.Parts x} {T : D11.Signs L₀ p x} {F : Finset (Block L₀ p x c)}
    {idx : Path.Index d x.t} (hp : (idx,c) ∈ Occurrence.placed L₀ p x w)
    (hc : c ∈ recorded L₀ p x w) (ht : T ∈ affordable L₀ p x w c)
    (hF : Partition L₀ p x w c T F) (B : ↥F) :
    ∃ j : Idx L₀ p x w, Represents Q L₀ p x w ρ u c B.val ((D11.records L₀ p x w).get j) := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨sel,he,hdj⟩ := selector hr hg hp hc hF B.property
  obtain ⟨a,hp',hh⟩ := project hd Q ε h p x hx w hw wall ρ hp sel hdj
  rw [he] at hp' hh
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (re_record hr hg hw hc ht hF B.property a hp')
  refine ⟨j,?_⟩
  rw [hj]
  refine ⟨rfl,?_,grade_change a,?_,?_⟩
  · unfold D11.marks
    dsimp only
    rw [footprints_change]
    rfl
  · unfold localSet
    dsimp only
    rw [List.map_map]
    exact congrArg List.toFinset (List.map_congr_left fun I hI => (hh I hI).2.symm)
  · unfold piece
    dsimp only
    rw [List.map_map]
    exact congrArg List.prod (List.map_congr_left fun I hI => jet_eq Q ρ u.fixed a I (hh I hI).1)
end Selected

/-- The canonical local records of all components recover exactly the joint ones. -/
private theorem local_union (hF : Partition L p x w c T F) :
    (F.biUnion fun B => localSet L p x (sub L p x c B).parts) = localSet L p x c := by
  ext a
  simp only [mem_biUnion,localSet,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨B,_,I,hI,rfl⟩
    exact ⟨I,(sublist L p x c B).subset hI,rfl⟩
  · rintro ⟨I,hI,rfl⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
    have hi : i ∈ F.biUnion Prod.fst := by rw [fst_cover L p x w c T hF]; exact mem_univ _
    obtain ⟨B,hb,hi⟩ := mem_biUnion.mp hi
    exact ⟨B,hb,_,(mem_sub L p x c B _).mpr ⟨i,hi,rfl⟩,rfl⟩

private theorem union_subtype {α β : Type} [DecidableEq β] (F : Finset α) (f : α → Finset β) :
    (univ.biUnion fun i : ↥F => f i.val) = F.biUnion f := by
  ext v
  simp

theorem assemble (Q : Quadrature d m) (ρ : Fin x.t → Fin m) (u : Trace.Base L p x)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hw : x.P.live w)
    (hc : c ∈ recorded L p x w) (ht : T ∈ affordable L p x w c)
    (hm : Multi L p x w c T) (hF : Partition L p x w c T F)
    (hrep : ∀ B : ↥F, ∃ j : Idx L p x w,
      Represents Q L p x w ρ u c B.val ((D11.records L p x w).get j)) :
    ∃ S : Fam L p x w T, recovered L p x w S.val = localSet L p x c ∧
      famJet Q L p x w ρ u S.val = AH.setE1 (piece Q L p x w ρ c u.fixed) := by
  choose j hj using hrep
  let r := fun B : ↥F => (D11.records L p x w).get (j B)
  let S := univ.image j
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨hs,hcost⟩ := mem_filter.mp ht
  have hmd (B D : ↥F) (hne : B ≠ D) :
      Disjoint (D11.marks L p x w (r B)) (D11.marks L p x w (r D)) := by
    unfold r
    rw [(hj B).marks,(hj D).marks]
    exact disjoint_marks L p x w c T hF B.property D.property (fun e => hne (Subtype.ext e))
  have hinj : Function.Injective j := by
    intro B D he
    by_contra hn
    have hdis := hmd B D hn
    unfold r at hdis
    rw [he,disjoint_self,(hj D).marks] at hdis
    have hn' := required_nonempty L p x w c T hg' hw hc hs hF D.property
    exact (hn'.mono (Dictionary.required_marks L p x w (sub L p x c D.val))).ne_empty hdis
  have hcard : 2 ≤ S.card := by
    unfold S
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe]
    exact multi_card hF hm
  have hkeep : famKeep L p x w T S := by
    constructor
    · unfold S
      rw [sum_image hinj.injOn]
      apply sum_nodup
      · intro B _
        exact ids_nodup hw (reads_nodup hr hg hw) _ (List.get_mem _ _)
      · intro B _ D _ hne
        apply ids_disjoint hr hg (List.get_mem _ _) (List.get_mem _ _) (hmd B D hne)
        rw [(hj B).neg,(hj D).neg]
        exact snd_disjoint L p x w c T hw hs hF B.property D.property
          (fun e => hne (Subtype.ext e))
    · unfold S
      rw [image_biUnion]
      simp_rw [fun B => (hj B).neg]
      exact (union_subtype F Prod.snd).trans (snd_cover L p x w c T hF)
  have hfit : famFit L p x w T S := by
    unfold famFit S
    rw [sum_image hinj.injOn]
    simp_rw [fun B => (hj B).cost]
    rw [sum_coe_sort F (fun B => D8.zGrade (sub L p x c B).parts)]
    unfold D8.zGrade
    rw [← sum_parts L p x w c T Part.cost hg' hc hF]
    exact hcost
  refine ⟨⟨S,hcard,hkeep,hfit⟩,?_,?_⟩
  · change recovered L p x w (univ.image j) = _
    unfold recovered
    rw [image_biUnion]
    simp_rw [fun B => (hj B).keys]
    exact (union_subtype F (fun B => localSet L p x (sub L p x c B).parts)).trans (local_union hF)
  · change famJet Q L p x w ρ u (univ.image j) = _
    unfold famJet
    rw [prod_image hinj.injOn]
    simp_rw [fun B => (hj B).value]
    rw [← map_prod,prod_coe_sort F (fun B => piece Q L p x w ρ (sub L p x c B).parts u.fixed)]
    exact congrArg AH.setE1 (prod_parts L p x w c T (jet Q L p x w ρ u.fixed) hg' hc hF).symm
end Family

section Injection
open Components Classical
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) (w : Word d x.t) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
include hx hw

theorem multi_forward (wall : DeleteWall) (ρ : Fin x.t → Fin m) (u : Trace.Base L₀ p x)
    (T : D11.Signs L₀ p x) : MultiFwd Q L₀ p x w ρ u T := by
  have hr : 1 ≤ p.R := hx.1
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨e,he⟩ := Occurrence.recorded_positions L₀ p x w hr hg
  let z : Fin (recorded L₀ p x w).length → Placed hd Q ε h p x w :=
    fun k => ⟨(e k).val,(List.mem_filter.mp (e k).property).1⟩
  have hz (k : Fin (recorded L₀ p x w).length) :
      (z k).val.2 = (recorded L₀ p x w).get k := he k
  have toFamily (k : Occ L₀ p x w T) :
      ∃ S : Fam L₀ p x w T, recovered L₀ p x w S.val = localSet L₀ p x (z k.val).val.2 ∧
        famJet Q L₀ p x w ρ u S.val =
          AH.setE1 (piece Q L₀ p x w ρ ((recorded L₀ p x w).get k.val) u.fixed) := by
    let c := (recorded L₀ p x w).get k.val
    have hp : ((z k.val).val.1,c) ∈ Occurrence.placed L₀ p x w := by
      unfold c
      rw [← hz]
      exact (z k.val).property
    have hc : c ∈ recorded L₀ p x w := List.get_mem _ _
    obtain ⟨F,hF⟩ := exists_partition L₀ p x w c T
    rw [hz]
    exact assemble Q ρ u hr hg hw hc k.property.1 k.property.2 hF
      (represent hd Q ε h p x hx w hw wall ρ u hp hc k.property.1 hF)
  choose φ hφ using toFamily
  refine ⟨φ,?_,fun k => (hφ k).2⟩
  intro k l heq
  have hkeys := (hφ k).1.symm.trans ((congrArg (fun S : Fam L₀ p x w T =>
    recovered L₀ p x w S.val) heq).trans (hφ l).1)
  have hkl : z k.val = z l.val := placed_canon_toFinset_injective hd Q ε h p x w hx hkeys
  exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun y : Placed hd Q ε h p x w => y.val) hkl)))

end Injection
end CX

/-- P22K-A2_2b1 reduced to one wall deletion in the grouped history. -/
theorem a2_2b1_of_wall_cx (wall : CX.WallOnly) : A2_2b1 := by
  intro d m hd Q ε h p x hx w hw ρ u T _ _ _
  exact CX.multi_forward hd Q ε h p x hx w hw (CX.deleteWall_of_wallOnly wall) ρ u T

/-- Assembly from the D3 prefix and D4 grouping tests. -/
theorem a2_2b1_of_script_cx (moves : CX.WallMoves) (group : CX.WallGroup) : A2_2b1 :=
  a2_2b1_of_wall_cx (CX.wallOnly_of_path (CX.wallPath_of_script moves group))

/-- Inject joint occurrences into families of connected records. -/
theorem a2_2b1_proof_cx : A2_2b1 :=
  a2_2b1_of_script_cx CX.wallMoves CX.wallGroup

end CritFPTAS.CA1V2J.P22.K.A22
