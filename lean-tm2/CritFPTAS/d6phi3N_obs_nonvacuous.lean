import CritFPTAS.d6phi3Defs

/-!
# Node proof `obs_nonvacuous` (d6phi3; frozen statement in `d6phi3Nodes`, sha256 in the design log)

Proves the frozen node **OBS-NONVACUOUS** (D3-2) verbatim in namespace `CritFPTAS.SC.Phi.N3`.
Imports only the sorry-free `d6phi3Defs`.

The witness, for `g = K.g ≥ 1` (`d = 3`):
* the permanent set `Π = {0, 2g+2, 3g+3, 5g+5}` (the two ends `0` and `t = 5g+5` included), so
  `obs = [0, g−1] ∪ [2g+1, 3g+1] ∪ [3g+2, 4g+2] ∪ [5g+4, 6g+4]`;
* `W`: a **decorated wall** (`dec = 1`) with core `[2g+2, 2g+2]` (mark `2g+2`) terminating a
  one-member **stretch** (a stopped `D` word at `g+1`, gap `g` from the start sentinel and from the
  core; one stopped-scalar row); its padded span `[g, 3g+1]` meets `obs` (it contains the core);
* `F`: a free `D` word at `4g+4`, at gap exactly `g` after the unselected permanent site `3g+3` (a
  fixed wall, `packets.md:86`), with one non-static forecast row; padded span `[4g+3, 5g+3]`;
* `F′`: the same free word at `4g+3`, padded span `[4g+2, 5g+2]`, which meets `obs` at `4g+2`; it is
  disjoint from `W`'s padded span, so `{W, F′}` is `ValidR2` but not `ValidR3`.

No row has an arrow, so the arrow conventions hold by `convRows_of_noOut`.

Reused (exact names): `convRows_of_noOut`, `mem_rowsOf`, `mem_obsOf_self` (this obligation);
`padIv`, `ell0`, `IRec.pad/forb/tgts/implicitShape/rowWord`, `WF2`, `RowCouple`, `ValidR2`,
`legsEdgeCount` (v1/v2).
-/

namespace CritFPTAS.SC.Phi.N3

open Finset

namespace ObsNV

variable (g : ℕ)

/-- The stretch member: a stopped `D` word at `g+1`. -/
def wStr : Rec 3 := ⟨g + 1, g + 1, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The wall core `[2g+2, 2g+2]`. -/
def wTerm : Rec 3 := ⟨2 * g + 2, 2 * g + 2, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

/-- The stretch member's row: a stopped scalar at `g+1`. -/
def wRow : RowD :=
  { pos := g + 1, ch := .stop, term := .static, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := none }

/-- The decorated wall record (base). -/
def wBase : IRec 3 :=
  ⟨[wStr g], [g + 1], wTerm g, .wall, 2 * g + 2, 0, [wRow g], 1, (0, 0, 0), 0, false⟩

def wX : RowX 3 := ⟨0, g + 1, false, .none, none, none, none, []⟩

/-- **The decorated wall `W`.** -/
def W : IRec2 3 := ⟨wBase g, [wX g]⟩

variable (f : ℕ)

/-- The free word's forecast row (a non-static term, so the record is not implicit-shaped). -/
def fRow : RowD :=
  { pos := f, ch := .fore, term := .n16A 1, alt := none, traj := 0, rho := 0, qry := 0,
    tgt := none }

def fTerm : Rec 3 := ⟨f, f, 0, 0, 0, 0, 0, 0, 0, 0, [], []⟩

def fBase : IRec 3 := ⟨[], [], fTerm f, .D, f, 0, [fRow f], 0, (0, 0, 0), 0, false⟩

def fX : RowX 3 := ⟨1, f, false, .none, none, none, none, []⟩

/-- **A free `D` word at `f`.** -/
def Fr : IRec2 3 := ⟨fBase f, [fX f]⟩

/-- The permanent set. -/
def PiW : Finset ℕ := {0, 2 * g + 2, 3 * g + 3, 5 * g + 5}

theorem mem_obs {x : ℕ} :
    x ∈ obsOf g (PiW g) ↔ ∃ o ∈ PiW g, o - 1 ≤ x ∧ x ≤ o + g - 1 := by
  unfold obsOf padIv ell0
  simp only [mem_biUnion, mem_Icc]

theorem mem_PiW {o : ℕ} : o ∈ PiW g ↔ o = 0 ∨ o = 2 * g + 2 ∨ o = 3 * g + 3 ∨ o = 5 * g + 5 := by
  simp [PiW]

theorem W_pad (K : PhiConst2) : (W K.g).base.pad K.toV1 = Icc K.g (3 * K.g + 1) := by
  unfold IRec.pad padIv ell0
  show Icc (K.g + 1 - 1) (2 * K.g + 2 + K.g - 1) = _
  congr 1
  omega

theorem Fr_pad (K : PhiConst2) (f : ℕ) : (Fr f).base.pad K.toV1 = Icc (f - 1) (f + K.g - 1) := rfl

theorem W_forb : (W g).base.forb = ∅ := by
  simp [IRec.forb, W, wBase, wRow, RowD.forbWin]

theorem Fr_forb : (Fr f).base.forb = ∅ := by
  simp [IRec.forb, Fr, fBase, fRow, RowD.forbWin]

theorem W_tgts : (W g).base.tgts = ∅ := by
  simp [IRec.tgts, W, wBase, wRow]

theorem Fr_tgts : (Fr f).base.tgts = ∅ := by
  simp [IRec.tgts, Fr, fBase, fRow]

theorem W_wins : (W g).base.wins = ∅ := by
  simp [IRec.wins, W, wBase, wRow, RowD.suppWin]

theorem Fr_wins : (Fr f).base.wins = ∅ := by
  simp [IRec.wins, Fr, fBase, fRow, RowD.suppWin]

theorem W_implicit : (W g).base.implicitShape = false := by
  simp [IRec.implicitShape, W, wBase]

theorem Fr_implicit : (Fr f).base.implicitShape = false := by
  simp [IRec.implicitShape, Fr, fBase, fRow, RowD.isStatic]

theorem W_rowWord : (wBase g).rowWord (wRow g) = g + 1 := by
  simp [IRec.rowWord, wBase, wRow, wStr]

theorem Fr_rowWord : (fBase f).rowWord (fRow f) = f := by
  simp [IRec.rowWord, fBase]

theorem W_ne_Fr : W g ≠ Fr f := by
  intro h
  have := congrArg (fun I : IRec2 3 => I.base.tkind) h
  simp [W, wBase, Fr, fBase] at this

theorem W_wf (K : PhiConst2) (t : ℕ) (ht : 3 * K.g + 1 ≤ t) : WF2 K t (W K.g) := by
  refine ⟨rfl, by simp [IRec.first, W, wBase, wStr, ell0], by
    simp [IRec.first, IRec.last, W, wBase, wStr, wTerm]; omega, ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [W, wBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rfl
  · intro p hp hrd
    simp only [W, wBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    subst hp
    simp [wX] at hrd
  · intro h
    exact absurd h (by simp [W_implicit])
  · intro x hx
    simp only [IRec.supp, W_pad, W_wins, W_tgts, Finset.union_empty, Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  · intro q hq
    simp only [W, wBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    subst hq
    refine ⟨by simp [wX, wRow], by simp [wX, wRow], by simp [wX, wRow], by simp [wX], by simp [wX],
      by simp [wX], ?_⟩
    exact (W_rowWord K.g).symm
  · intro x hx y hy
    simp only [W, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [hx, hy]

theorem Fr_wf (K : PhiConst2) (t f : ℕ) (hf : 1 ≤ f) (ht : f + K.g ≤ t + 1) : WF2 K t (Fr f) := by
  refine ⟨rfl, by simpa [IRec.first, Fr, fBase, fTerm, ell0] using hf, by
    simp [IRec.first, IRec.last, Fr, fBase, fTerm], ?_, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [Fr, fBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    rfl
  · intro p hp hrd
    simp only [Fr, fBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    subst hp
    simp [fX] at hrd
  · intro h
    exact absurd h (by simp [Fr_implicit])
  · intro x hx
    simp only [IRec.supp, Fr_pad, Fr_wins, Fr_tgts, Finset.union_empty, Finset.mem_Icc] at hx
    rw [Finset.mem_range]
    omega
  · intro q hq
    simp only [Fr, fBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    subst hq
    refine ⟨by simp [fX, fRow], by simp [fX, fRow], by simp [fX, fRow], by simp [fX], by simp [fX],
      by simp [fX], ?_⟩
    exact (Fr_rowWord f).symm
  · intro x hx y hy
    simp only [Fr, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rw [hx, hy]

/-- **`ValidR2` of the pair `{W, F_f}`** for any free word at `f` whose padded span lies after the
wall's. -/
theorem pair_valid2 (K : PhiConst2) (f : ℕ) (hf : 3 * K.g + 3 ≤ f) :
    ValidR2 K id (fun _ _ => True) ({W K.g, Fr f} : Finset (IRec2 3)) := by
  have hne := W_ne_Fr K.g f
  have hmem : ∀ i, i ∈ ({W K.g, Fr f} : Finset (IRec2 3)) ↔ i = W K.g ∨ i = Fr f := by
    intro i; simp
  have hpad : Disjoint ((W K.g).base.pad K.toV1) ((Fr f).base.pad K.toV1) := by
    rw [W_pad, Fr_pad]
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rw [Finset.mem_Icc] at hx hy
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    rw [hmem] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · exact hpad
    · exact hpad.symm
    · exact absurd rfl hij
  · intro i hi j _
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp [W_forb]
    · simp [Fr_forb]
  · intro i hi r hr hch
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp only [id, W, wBase, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; simp [wRow] at hch
    · simp only [id, Fr, fBase, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr; simp [fRow] at hch
  · intro i hi a ha
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp [W_tgts] at ha
    · simp [Fr_tgts] at ha
  · intro i hi h
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp [W_implicit] at h
    · simp [Fr_implicit] at h
  · intro _ _ _ _ _
    trivial
  · intro i hi
    rw [hmem] at hi
    rcases hi with rfl | rfl <;> simp [IRec2.rids, W, wX, Fr, fX]
  · intro i hi j hj hij
    rw [hmem] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · simp [IRec2.rids, W, wX, Fr, fX]
    · simp [IRec2.rids, W, wX, Fr, fX]
    · exact absurd rfl hij
  · intro i hi j hj hij
    rw [hmem] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · simp [IRec2.words, W, wX, Fr, fX]; omega
    · simp [IRec2.words, W, wX, Fr, fX]; omega
    · exact absurd rfl hij
  · intro i hi j hj hm
    rw [hmem] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · simp [W, wBase, Fr, fBase] at hm; omega
    · simp [W, wBase, Fr, fBase] at hm; omega
    · rfl
  · intro i hi q hq r' hr'
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp only [id, W, wBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      subst hq; simp [wX] at hr'
    · simp only [id, Fr, fBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      subst hq; simp [fX] at hr'
  · intro i hi q hq j _ ht
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp only [id, W, wBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      subst hq; simp [wRow] at ht
    · simp only [id, Fr, fBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hq
      subst hq; simp [fRow] at ht
  · refine convRows_of_noOut fun x hx => ?_
    obtain ⟨i, hi, hx⟩ := mem_rowsOf.mp hx
    rw [hmem] at hi
    rcases hi with rfl | rfl
    · simp only [id, W, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; rfl
    · simp only [id, Fr, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; rfl

theorem pair_narrow (f : ℕ) (g : ℕ) :
    SelfNarrow id ({W g, Fr f} : Finset (IRec2 3)) := by
  intro i hi q hq ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · simp only [id, W, wBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    subst hq; simp [wRow] at ht
  · simp only [id, Fr, fBase, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    subst hq; simp [fRow] at ht

/-- The wall-core clause of `W` against `Π`. -/
theorem W_core (K : PhiConst2) (hg : 1 ≤ K.g) : WallCore K (PiW K.g) (W K.g) := by
  have hs : (W K.g).base.term.s = 2 * K.g + 2 := rfl
  have he : (W K.g).base.term.e = 2 * K.g + 2 := rfl
  have hfi : (W K.g).base.first = K.g + 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs, mem_PiW]; omega
  · rw [he, mem_PiW]; omega
  · rw [hs, he]
  · intro o _ h1 h2
    rw [hs] at h1; rw [he] at h2; omega
  · intro o ho
    rw [mem_PiW] at ho
    rw [hs]; omega
  · intro o ho
    rw [mem_PiW] at ho
    rw [he]; omega
  · intro r hr
    simp only [W, wBase, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    simp only [padIv, ell0, wStr, Finset.mem_Icc] at hx
    obtain ⟨o, ho, h1, h2⟩ := (mem_obs K.g).mp hy
    rw [mem_PiW] at ho
    omega
  · intro o ho
    rw [mem_PiW] at ho
    rw [hfi, hs]; omega

/-- The obstacle tests of the pair `{W, F_f}`, for a free word whose padded span misses `obs`. -/
theorem pair_obs (K : PhiConst2) (hg : 1 ≤ K.g) (f : ℕ)
    (hF : Disjoint ((Fr f).base.pad K.toV1) (obsOf K.g (PiW K.g))) :
    ObsTests K (PiW K.g) id ({W K.g, Fr f} : Finset (IRec2 3)) := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact ⟨fun h => absurd rfl h, fun _ => W_core K hg⟩
  · refine ⟨fun _ => ⟨hF, by simp [Fr_forb]⟩, fun h => ?_⟩
    simp [Fr, fBase] at h

end ObsNV

open ObsNV in
/-- **Node OBS-NONVACUOUS** (proved; frozen statement in `d6phi3Nodes`). -/
theorem obs_nonvacuous (K : PhiConst2) (hg : 1 ≤ K.g) :
    ∃ (t : ℕ) (Pi : Finset ℕ) (W F F' : IRec2 3) (o : ℕ),
      W.base.tkind = OKind.wall ∧ 0 < W.base.dec ∧ W.base.str ≠ [] ∧
      o ∈ Pi ∧ F.base.tkind ≠ OKind.wall ∧ F.base.first = o + K.g + 1 ∧
      WF2 K t W ∧ WF2 K t F ∧ ValidR3 K id (fun _ _ => True) Pi {W, F} ∧
      ¬ Disjoint (W.base.pad K.toV1) (obsOf K.g Pi) ∧
      F'.base.tkind ≠ OKind.wall ∧ F'.base.first + 1 = F.base.first ∧ WF2 K t F' ∧
      ValidR2 K id (fun _ _ => True) {W, F'} ∧ ¬ ValidR3 K id (fun _ _ => True) Pi {W, F'} := by
  have hFpad : Disjoint ((Fr (4 * K.g + 4)).base.pad K.toV1) (obsOf K.g (PiW K.g)) := by
    rw [Fr_pad]
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    rw [Finset.mem_Icc] at hx
    obtain ⟨o, ho, h1, h2⟩ := (mem_obs K.g).mp hy
    rw [mem_PiW] at ho
    omega
  refine ⟨5 * K.g + 5, PiW K.g, ObsNV.W K.g, Fr (4 * K.g + 4), Fr (4 * K.g + 3), 3 * K.g + 3,
    rfl, by simp [ObsNV.W, wBase], by simp [ObsNV.W, wBase], by rw [mem_PiW]; omega,
    by simp [Fr, fBase], by simp [IRec.first, Fr, fBase, fTerm]; omega,
    W_wf K _ (by omega), Fr_wf K _ _ (by omega) (by omega),
    ⟨pair_valid2 K _ (by omega), pair_narrow _ _, pair_obs K hg _ hFpad⟩, ?_,
    by simp [Fr, fBase], by simp [IRec.first, Fr, fBase, fTerm],
    Fr_wf K _ _ (by omega) (by omega), pair_valid2 K _ (by omega), ?_⟩
  · rw [Finset.not_disjoint_iff]
    refine ⟨2 * K.g + 2, ?_, mem_obsOf_self hg (by rw [mem_PiW]; omega)⟩
    rw [W_pad, Finset.mem_Icc]
    omega
  · intro h
    have hF := ((h.2.2 (Fr (4 * K.g + 3)) (by simp)).1 (by simp [Fr, fBase])).1
    simp only [id] at hF
    rw [Fr_pad] at hF
    have hx : 4 * K.g + 2 ∈ Icc (4 * K.g + 3 - 1) (4 * K.g + 3 + K.g - 1) := by
      rw [Finset.mem_Icc]; omega
    have hy : 4 * K.g + 2 ∈ obsOf K.g (PiW K.g) := by
      rw [mem_obs]
      exact ⟨3 * K.g + 3, by rw [mem_PiW]; omega, by omega, by omega⟩
    exact Finset.disjoint_left.mp hF hx hy

end CritFPTAS.SC.Phi.N3
