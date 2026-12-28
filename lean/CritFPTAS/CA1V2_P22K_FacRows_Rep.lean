import CritFPTAS.CA1V2_P22K_FacRows_Ctx

/-!
# CA-1 v2, P22K-A1_2, `FacRows`. The D6 representation at the shifted index

Status report: `scratch/p7k-status/P22-FacRows.md`.

The D6 index of the twin row is the index of the source row with its start moved by `k`
(`index_shift`). At the two indices the physical label, the original cut, the N2 weight, the
short flag and the promotion table agree (`Sync`, from the P7 transport lemmas
`P7.sideSlot_spec`, `P7.Aligned.comparisons`, `P7.same_cut`, `P7.Neighbors.same_root`);
hence so do every field of `D6.actual` except the position, which moves by `k`, the
forecasts `D6.atDepth`, the retained levels `ellC`, `D8.first`, and the slot data of
`D8.slot` (`Sync.*`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.FR
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
open D10 (Trial Code)
open ConcreteD SCLevels
open private P7.named_position P7.success_trace from CritFPTAS.CA1V2_P7_Window
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ## The shifted index -/

/-- Move a start time by `k` (clamped, the clamp is never used). -/
def stShift (k : ℕ) {t : ℕ} (s : Fin (t+1)) : Fin (t+1) :=
  if h : s.val + k < t + 1 then ⟨s.val + k, h⟩ else s

/-- Move the start of a D6 index by `k`. -/
def idxShift (k : ℕ) {t : ℕ} : D6.Index d t → D6.Index d t
  | .inl z => .inl (stShift k z.1, z.2)
  | .inr z => .inr (stShift k z.1, z.2)

theorem stShift_val (k : ℕ) {t : ℕ} (s : Fin (t+1)) (h : s.val + k ≤ t) :
    (stShift k s).val = s.val + k := by
  unfold stShift; rw [dif_pos (by omega)]

private theorem atFin_some {n m : ℕ} (h : m < n) : D6.atFin n m = some ⟨m, h⟩ := by
  unfold D6.atFin; rw [dif_pos h]

private theorem atFin_none {n m : ℕ} (h : ¬ m < n) : D6.atFin n m = none := by
  unfold D6.atFin; rw [dif_neg h]

/-- The physical origin of an index. -/
def origin (x : Instc d) (w : Word d x.t) (i : D6.Index d x.t) : ℕ :=
  ((D6.physical x w i).map Prod.fst).getD i.st

namespace Ctx
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} (C : Ctx L p x a b I J k q r)
include C

/-- **The index of the twin row.** -/
theorem index_shift :
    D6.index x J.recd r = (D6.index x I.recd q).map (idxShift k) := by
  have hp := C.pos_le
  have hp' := C.center.1
  unfold D6.index
  rw [C.slot, C.nm, C.pos]
  cases hsl : q.1.slot with
  | none => rfl
  | some sl =>
    cases hn : q.2.nm with
    | none =>
      simp only [Option.map_none]
      simp [D6.atFin, show q.1.pos < x.t + 1 by omega, show q.1.pos + k < x.t + 1 by omega]
      split_ifs <;> simp [idxShift, stShift, show q.1.pos + k < x.t + 1 by omega]
    | some nm =>
      have hnm : q.2.nm.isSome := by rw [hn]; rfl
      obtain ⟨h1, h2, h3⟩ := C.named hnm
      simp only [Option.map_some]
      rw [C.start, C.span, show q.1.pos + k - (I.recd.base.term.s + k) =
        q.1.pos - I.recd.base.term.s by omega]
      have hr : D4.roleNo (nameShift k nm).role = D4.roleNo nm.role := rfl
      rw [hr]
      simp [D6.atFin, show I.recd.base.term.s < x.t + 1 by omega,
        show I.recd.base.term.s + k < x.t + 1 by omega]
      split_ifs <;> simp [idxShift, stShift, show I.recd.base.term.s + k < x.t + 1 by omega]

end Ctx

/-! ## Synchronized indices -/

/-- The data of the D6 representation that agree at the two indices. -/
structure Sync {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
    {k : ℕ} {q r : D4.Inc d} (C : Ctx L p x a b I J k q r) (i j : D6.Index d x.t) where
  hi : D6.index x I.recd q = some i
  hj : D6.index x J.recd r = some j
  lab : Option (Fin d)
  left : D6.physical x a i = lab.map (q.1.pos, ·)
  right : D6.physical x b j = lab.map (q.1.pos + k, ·)
  olo : I.recd.base.first - 1 ≤ origin x a i
  ohi : origin x a i ≤ q.1.pos
  moved : origin x b j = origin x a i + k
  cut : D6.cut x a i (D6.physical x a i) = D6.cut x b j (D6.physical x b j)
  weight : D6.weight x a i (D6.physical x a i) = D6.weight x b j (D6.physical x b j)
  short : D6.short x a L i (D6.physical x a i) = D6.short x b L j (D6.physical x b j)
  kind : i.isLeft = j.isLeft
  len : i.isLeft → i.len = I.recd.base.term.span

namespace Ctx
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} (C : Ctx L p x a b I J k q r)
include C

/-- The P7 alignment of the two named requests. -/
theorem align {i j : D6.Index d x.t} (hi : D6.index x I.recd q = some i)
    (hj : D6.index x J.recd r = some j) (hn : q.2.nm.isSome) :
    P7.Aligned x ⟨a, I.recd, q, i⟩ ⟨b, J.recd, r, j⟩ := by
  obtain ⟨h1, h2, h3⟩ := C.named hn
  have hf := C.loc.term
  have he : I.recd.base.term.e = I.recd.base.last := rfl
  have ht := C.loc.last
  have hs := C.start
  have he' := C.finish
  have ep := C.pos
  have hpi := C.pos_in
  have hlo := C.lo_le_first
  have hhi := C.last_le_hi
  have hg := C.g1
  have hp' := C.center.1
  have hn' : r.2.nm.isSome := by rw [C.nm_isSome]; exact hn
  have hb : J.recd.base.term.e ≤ x.t := C.locB.last
  have hle : J.recd.base.term.s ≤ J.recd.base.term.e := by omega
  refine ⟨?_, C.bareA, C.bareB, P7.fits x _ hi hn (h1.trans h2), P7.fits x _ hj hn' hle, ?_⟩
  · refine ⟨h1, h2, ht, ?_, ?_, hb, ?_, ?_, ?_⟩
    all_goals simp only [P7.lo, P7.pivot, P7.lastPos]
    all_goals try omega
    intro n hn
    rw [hs, show I.recd.base.term.s + k + n = I.recd.base.term.s + n + k by omega]
    exact (C.vtx (by omega) (by omega)).symm
  · constructor
    · simp only [P7.lo]
      rw [hs]
      exact (C.prev (by omega) (by omega) (by omega)).symm
    · simp only [P7.lastPos]
      rw [he']
      by_cases hl : I.recd.base.term.e + 1 ≤ x.t
      · rw [P7.success_trace x a C.bareA _ hl,
          P7.success_trace x b C.bareB _ (show I.recd.base.term.e + k + 1 ≤ x.t by
            have := (C.wide hl (by omega) (by omega)).1; omega),
          show I.recd.base.term.e + k + 1 = I.recd.base.term.e + 1 + k by omega,
          C.vtx (by omega) (by omega)]
      · simp [trace, hl, show ¬ I.recd.base.term.e + k + 1 ≤ x.t by omega]

/-- **The synchronization of the two indices.** -/
theorem sync {i : D6.Index d x.t} (hi : D6.index x I.recd q = some i) :
    Nonempty (Sync C i (idxShift k i)) := by
  classical
  have hj : D6.index x J.recd r = some (idxShift k i) := by rw [C.index_shift, hi]; rfl
  let A : D8.Request x := ⟨a, I.recd, q, i⟩
  let B : D8.Request x := ⟨b, J.recd, r, idxShift k i⟩
  have hpl := C.pos_le
  have hp' := C.center.1
  have hpi := C.pos_in
  have hlo := C.lo_le_first
  have hhi := C.last_le_hi
  have hg := C.g1
  have hloc := C.loc.rows q C.hq
  have hnb : P7.Neighbors x a b q.1.pos (q.1.pos + k) := C.nbr hpi.1 hpi.2 hpl
  have hroot := P7.Neighbors.same_root x hnb
  by_cases hn : q.2.nm.isSome
  · -- a named row: an ordinary index
    have hn' : r.2.nm.isSome := by rw [C.nm_isSome]; exact hn
    have hal := C.align hi hj hn
    obtain ⟨h1, h2, h3⟩ := C.named hn
    have ht' : q.1.pos + k < x.t := (Dictionary.right_edge x b a C.center.2).mp h3
    have he : P7.sideSlot x A = P7.sideSlot x B := by
      have hs := P7.Neighbors.same_sides x hnb C.bareA C.bareB h3.le ht'.le
      have hrf : P7.roleField r = P7.roleField q := by
        simp only [P7.roleField, C.role]
      simp only [A, B, P7.sideSlot, P7.pivot, hrf, C.slot, C.pos, hs]
    have ha : D6.physical x a i = (P7.sideSlot x A).map (q.1.pos, ·) :=
      P7.sideSlot_spec x A hi hn h1 h2 h3
    have hb : D6.physical x b (idxShift k i) = (P7.sideSlot x A).map (q.1.pos + k, ·) := by
      rw [he, ← C.pos]
      exact P7.sideSlot_spec x B hj hn' hal.leftB hal.rightB
        (show r.1.pos < x.t by rw [C.pos]; exact ht')
    obtain ⟨u, hu, us, ul, _⟩ := P7.ordinary_index x A hi hn
    obtain ⟨v, hv, vs, vl, _⟩ := P7.ordinary_index x B hj hn'
    change i = .inl u at hu
    change idxShift k i = .inl v at hv
    change u.1.val = I.recd.base.term.s at us
    change v.1.val = J.recd.base.term.s at vs
    change u.2.1.val = I.recd.base.term.span at ul
    change v.2.1.val = J.recd.base.term.span at vl
    have hf := C.loc.term
    have hor : D6.vertex x a I.recd.base.term.s = D6.vertex x b J.recd.base.term.s := by
      rw [C.start]; exact (C.vtx (by omega) (by omega)).symm
    refine ⟨⟨hi, hj, P7.sideSlot x A, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · unfold origin; rw [ha, hu]; simp only [Idx13.st, us]
      cases P7.sideSlot x A <;> simp <;> omega
    · unfold origin; rw [ha, hu]; simp only [Idx13.st, us]
      cases P7.sideSlot x A <;> simp [h1]
    · unfold origin; rw [ha, hb, hv, hu]; simp only [Idx13.st, us, vs, C.start]
      cases P7.sideSlot x A <;> rfl
    · rw [ha, hb]
      cases hsl : P7.sideSlot x A with
      | none =>
        rw [hv, hu]
        simp only [Option.map_none, D6.cut, Idx13.st, us, vs, hor]
      | some s =>
        have hcut := P7.same_cut x (a := A) (b := B) hu hv (by
            simp only [A, B, P7.pivot]; rw [C.pos]; exact hnb)
          (P7.Aligned.comparisons x hal s)
        simp only [A, B, P7.sideLabel, P7.pivot, C.pos] at hcut
        exact hcut
    · rw [ha, hb]
      cases hsl : P7.sideSlot x A with
      | none => rfl
      | some s =>
        have ht := P7.side_tree x hnb s
        have hc : ∀ y, D6.comparisons x a i (q.1.pos, s) y =
            D6.comparisons x b (idxShift k i) (q.1.pos + k, s) y := by
          intro y
          have := P7.Aligned.comparisons x hal s y
          simp only [P7.sideLabel, P7.pivot, C.pos] at this
          exact this
        rw [hv, hu] at hc ⊢
        simp only [Option.map_some, D6.weight, hroot, D6.markSum, ht, hc]
    · rw [ha, hb, hv, hu]
      cases P7.sideSlot x A <;> simp [D6.short, D4.depth, hroot, Idx13.len, ul, vl, C.span]
    · rw [hv, hu]; rfl
    · rw [hu]; exact fun _ => ul
  · -- a directional row
    have hn0 : q.2.nm = none := by simpa using hn
    have hn1 : r.2.nm = none := by rw [C.nm, hn0]; rfl
    obtain ⟨u, s, hu, us, hs⟩ := P7.directional_index x A hi hn0
    obtain ⟨v, t, hv, vs, ht⟩ := P7.directional_index x B hj hn1
    change i = .inr (u, s) at hu
    change idxShift k i = .inr (v, t) at hv
    change u.val = q.1.pos at us
    change v.val = r.1.pos at vs
    have hst : s = t := Fin.ext (hs.trans ((congrArg (fun z => z.getD d) C.slot.symm).trans ht.symm))
    subst t
    rw [C.pos] at vs
    refine ⟨⟨hi, hj, some s, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hu]; simp [D6.physical, us]
    · rw [hv]; simp [D6.physical, vs]
    · unfold origin; rw [hu]; simp [D6.physical, us]; omega
    · unfold origin; rw [hu]; simp [D6.physical, us]
    · unfold origin; rw [hv, hu]; simp [D6.physical, us, vs]
    · rw [hv, hu]; simp only [D6.physical]; rw [us, vs]
      have hw : D6.weight x a (.inr (u, s)) (some (q.1.pos, s)) =
          D6.weight x b (.inr (v, s)) (some (q.1.pos + k, s)) := by
        simp only [D6.weight, hroot]
      have ht : D6.tree x a (q.1.pos, s) = D6.tree x b (q.1.pos + k, s) := P7.side_tree x hnb s
      dsimp only [D6.cut]
      rw [hw, ht, hroot s, hnb.here]
    · rw [hv, hu]; simp only [D6.physical]; rw [us, vs]
      simp [D6.weight, hroot]
    · rw [hv, hu]; simp [D6.short]
    · rw [hv, hu]; rfl
    · rw [hu]; intro h; simp at h

end Ctx

namespace Sync
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} {C : Ctx L p x a b I J k q r} {i j : D6.Index d x.t}
  (S : Sync C i j)
include S

theorem org_in : Ctx.LO L I q ≤ origin x a i ∧ origin x a i + 1 ≤ Ctx.HI L I q := by
  have h1 := S.olo
  have h2 := S.ohi
  have := C.lo_le_first
  have := C.pos_in
  constructor <;> omega

theorem org_le : origin x a i ≤ x.t := S.ohi.trans C.pos_le

theorem org_v : D6.vertex x b (origin x b j) = D6.vertex x a (origin x a i) := by
  rw [S.moved]; exact C.vtx S.org_in.1 (by have := S.org_in.2; omega)

theorem pm (s : D6.Status x) :
    D6.promote x b s (D6.physical x b j) = D6.promote x a s (D6.physical x a i) := by
  have hpi := C.pos_in
  rw [S.left, S.right]
  cases S.lab with
  | none => rfl
  | some l =>
    simp only [Option.map_some, D6.promote]
    rw [C.vtx hpi.1 (by omega), C.prev hpi.1 (by omega) C.pos_le]

theorem site (l : Fin d) :
    D6.site x b (q.1.pos + k, l) = D6.site x a (q.1.pos, l) := by
  have hpi := C.pos_in
  simp only [D6.site]
  rw [C.vtx hpi.1 (by omega), C.prev hpi.1 (by omega) C.pos_le]

theorem frame_pos (l : D6.Selection d x.t) (hl : l = D6.physical x a) (l' : D6.Selection d x.t)
    (hl' : l' = D6.physical x b) (s : D6.Status x) :
    (D6.frame x b l' s).pos j = (D6.frame x a l s).pos i + k := by
  subst hl hl'
  exact S.moved

theorem R (s : D6.Status x) :
    (D6.actual x b L s).F.R j = (D6.actual x a L s).F.R i :=
  congrArg (SCTransport.rIdx d) S.weight.symm

theorem stat (s : D6.Status x) :
    (D6.actual x b L s).stat j = (D6.actual x a L s).stat i := by
  simp only [D6.actual, D6.represent, S.weight]

theorem sh (s : D6.Status x) :
    (D6.actual x b L s).short j = (D6.actual x a L s).short i := S.short.symm

theorem flat (s : D6.Status x) :
    (D6.actual x b L s).flat j = (D6.actual x a L s).flat i := by
  simp only [RowRep.flat, S.stat, S.sh]

theorem expl (s : D6.Status x) :
    D6.explicitJ x (D6.actual x b L s) j = D6.explicitJ x (D6.actual x a L s) i := by
  have he (w : Word d x.t) (u : D6.Index d x.t) :
      D6.explicitJ x (D6.actual x w L s) u = (u.isLeft && (D6.actual x w L s).flat u) := by
    cases u <;> rfl
  rw [he, he, S.kind, S.flat]

theorem posF (s : D6.Status x) :
    (D6.actual x b L s).F.pos j = (D6.actual x a L s).F.pos i + k := S.moved

theorem vF (s : D6.Status x) :
    D6.vertex x b ((D6.actual x b L s).F.pos j) = D6.vertex x a ((D6.actual x a L s).F.pos i) :=
  S.org_v

theorem TF (s : D6.Status x) : (D6.actual x b L s).F.T j = (D6.actual x a L s).F.T i :=
  S.cut.symm

theorem pmF (s : D6.Status x) : (D6.actual x b L s).F.pm j = (D6.actual x a L s).F.pm i :=
  S.pm s

theorem yF (s : D6.Status x) : (D6.actual x b L s).F.y j = (D6.actual x a L s).F.y i := rfl

theorem WF (s : D6.Status x) : (D6.actual x b L s).F.W j = (D6.actual x a L s).F.W i :=
  S.weight.symm

theorem rowS_eq (s : D6.Status x) (n : ℕ) (z : Fin 3) (σ : x.V → Bool) :
    rowS x.P.GS (D6.vertex x b) (D6.actual x b L s).F n (j, z) σ =
      rowS x.P.GS (D6.vertex x a) (D6.actual x a L s).F n (i, z) σ := by
  simp only [rowS, LvRows.apre, S.vF, S.TF, S.pmF, S.yF]

theorem rowS_y (s : D6.Status x) (y : Wd d) (n : ℕ) (z : Fin 3) (σ : x.V → Bool) :
    rowS x.P.GS (D6.vertex x b) { (D6.actual x b L s).F with y := fun _ => y } n (j, z) σ =
      rowS x.P.GS (D6.vertex x a) { (D6.actual x a L s).F with y := fun _ => y } n (i, z) σ := by
  simp only [rowS, LvRows.apre]
  rw [S.vF, S.TF, S.pmF]

theorem depth (y : D6.Draw x) (n : ℕ) :
    D6.atDepth x b L y j n = D6.atDepth x a L y i n := by
  have hpi := C.pos_in
  simp only [D6.atDepth, S.stat, rowT, LvRows.apre, S.vF, S.TF, S.pmF, S.yF, S.left, S.right]
  cases S.lab with
  | none => rfl
  | some l =>
    simp only [Option.map_some, D6.direct]
    rw [C.root hpi.1 (by omega) C.pos_le]

theorem testAt (hd : 2 ≤ d) (s : D6.Status x) (σ : x.V → Bool) :
    D6.testAt x b hd (D6.physical x b) s j σ = D6.testAt x a hd (D6.physical x a) s i σ := by
  funext n
  have he := S.rowS_eq s n
  change ∀ z σ', rowS x.P.GS (D6.vertex x b) (D6.frame x b (D6.physical x b) s) n (j, z) σ' =
    rowS x.P.GS (D6.vertex x a) (D6.frame x a (D6.physical x a) s) n (i, z) σ' at he
  simp only [D6.testAt, he, S.left, S.right]
  cases S.lab with
  | none => rfl
  | some l => simp only [Option.map_some, S.site l]

theorem ell (s : D6.Status x) (σ : x.V → Bool) :
    ellC (D6.actual x b L s) j σ = ellC (D6.actual x a L s) i σ := by
  have hr : (D6.frame x b (D6.physical x b) s).R j =
      (D6.frame x a (D6.physical x a) s).R i := S.R s
  unfold ellC
  by_cases hd : 2 ≤ d
  · simp only [D6.actual, D6.represent, dif_pos hd, D6.first, S.testAt hd, hr]
  · simp only [D6.actual, D6.represent, dif_neg hd, hr]

theorem first (η : Ω L p x) (g R reach : ℕ) :
    D8.first L p x b η j g R reach = D8.first L p x a η i g R reach := by
  have ht (hd : 2 ≤ d) : D8.retained L p x b η hd j reach =
      D8.retained L p x a η hd i reach := by
    funext n
    simp only [D8.retained, S.TF, S.left, S.right]
    cases S.lab with
    | none => rfl
    | some l =>
      simp only [Option.map_some, S.site l]
      congr 1
      ext
      simp only [S.rowS_y]
  simp only [D8.first, ht]

theorem status (η : Ω L p x) : D8.status L p x b η j = D8.status L p x a η i := by
  simp only [D8.status, S.pm]

end Sync

end CritFPTAS.CA1V2J.P22.K.A1.P2.FR
end
