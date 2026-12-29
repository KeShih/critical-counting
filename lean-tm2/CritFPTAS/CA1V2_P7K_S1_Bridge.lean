import CritFPTAS.CA1V2_P7K_S1_I

/-!
# CA-1 v2, P7K, Step 1. From the class sum to the coefficient at the first mark

For pieces 1b–1d (CA1V2_P7K_S1_I.lean). For a directional short row (no tie name), the class
sum in `S1.Vanishes` is the multiplier times the (B22) recombination of `P7.recombine_alternatives`
(CA1V2_P7_Rows.lean:551) with mark set `S1.marksOf` (`classSum_directional`). Hence `Vanishes`
follows from the vanishing of the shortened coefficient `P7.gapProbe` at the first mark of the
placement (successor slot) or at no stop (other slots): `vanishes_of_firstMark`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S1
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ}

/-- The marks of a placement and the permanent sites: the set `M` of the (B22) windows. -/
def marksOf (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) : Finset ℕ :=
  (c.map fun P => P.recd.base.marks).foldr (· ∪ ·) ∅ ∪ wallMk (permanents x.P w)

theorem winOK_iff_marksOf (x : Instc d) (w : Word d x.t) (c : List (Part d x.t)) (t : RowD) :
    winOK x w c t ↔ Disjoint (marksOf x w c) t.forbWin := by
  unfold winOK marksOf
  rw [Finset.disjoint_union_left]
  have h : ∀ l : List (Part d x.t), (∀ P ∈ l, Disjoint P.recd.base.marks t.forbWin) ↔
      Disjoint ((l.map fun P => P.recd.base.marks).foldr (· ∪ ·) ∅) t.forbWin := by
    intro l
    induction l with
    | nil => simp
    | cons P l ih =>
      simp only [List.forall_mem_cons, List.map_cons, List.foldr_cons, Finset.disjoint_union_left, ih]
  rw [h c, disjoint_comm (a := t.forbWin)]

section Row
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

theorem exempt_nm (I : IRec2 d) (r : RowD) {u₁ u₂ : RowX d} (h : u₁.nm = u₂.nm)
    (i : D6.Index d x.t) : D8.exempt x ⟨w, I, (r, u₁), i⟩ = D8.exempt x ⟨w, I, (r, u₂), i⟩ := by
  unfold D8.exempt
  simp only [h]

theorem lawRow_nm (η : Ω L p x) (I : IRec2 d) (i : D6.Index d x.t) (r : RowD) {u₁ u₂ : RowX d}
    (h : u₁.nm = u₂.nm) (D : D8.Labels x) (v : ℂ) :
    P7.lawRow L p x w η I i (r, u₁) D v = P7.lawRow L p x w η I i (r, u₂) D v := by
  have hs : ∀ B, D8.stoppedProb L x ⟨w, I, (r, u₁), i⟩ D B = D8.stoppedProb L x ⟨w, I, (r, u₂), i⟩ D B := by
    intro B
    unfold D8.stoppedProb D8.massAt
    simp only [exempt_nm I r h i]
    rfl
  unfold P7.lawRow
  split
  · split
    · unfold P7.meanChange
      simp only [hs]
      rfl
    · rfl
  · rfl

theorem index_swapInc (I : IRec2 d) (q : D4.Inc d) {t : RowD} (hp : t.pos = q.1.pos)
    (hs : t.slot = q.1.slot) : D6.index x I (swapInc q t) = D6.index x I q := by
  unfold D6.index
  simp only [swapInc, setRd, hp, hs]

theorem multiplier_swapInc (q : D4.Inc d) {t : RowD} (hp : t.pos = q.1.pos) (hs : t.slot = q.1.slot) :
    D8.multiplier x w (swapInc q t) = D8.multiplier x w q := by
  unfold D8.multiplier D8.successor
  simp only [swapInc, setRd, hp, hs]

theorem physical_index {I : IRec2 d} {q : D4.Inc d} (hnm : q.2.nm = none) {s : Fin d}
    (hs : q.1.slot = some s.val) {i : D6.Index d x.t} (hi : D6.index x I q = some i) :
    D6.physical x w i = some (q.1.pos, s) ∧ i.isRight = true := by
  unfold D6.index at hi
  rw [hs, hnm] at hi
  by_cases h1 : q.1.pos < x.t + 1
  · simp [D6.atFin, h1, s.isLt] at hi
    rw [← hi]
    exact ⟨rfl, rfl⟩
  · simp [D6.atFin, h1] at hi

open Classical in
/-- **The class sum of a directional row** is its multiplier times the (B22) recombination at the
marks of the placement. -/
theorem classSum_directional (hd : 2 ≤ d) (c : List (Part d x.t)) (P : Part d x.t) (q : D4.Inc d)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = none) (s : Fin d) (hs : q.1.slot = some s.val)
    (η : Ω L p x) (i : D6.Index d x.t) (hi : D6.index x P.recd q = some i) :
    ((rowMenu L x w s q.2.nm.isNone q.1).map fun t =>
        if winOK x w c t then P7.averagedRow L p x w η (P.recd, swapInc q t) (P7.deliveries x w c)
        else 0).sum =
      D8.multiplier x w q *
        (if D8.successor x w (er q.1) then
          SC.KID.kAtFirstMark (er q.1).pos (x.t - (er q.1).pos) (marksOf x w c)
            (fun h => P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 (some h))
            (P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 none)
        else P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 none) := by
  classical
  obtain ⟨hphys, hright⟩ := physical_index (w := w) hnm hs hi
  have hrec := P7.recombine_alternatives L p x w η P.recd i hd s q.2.wd (er q.1) rfl rfl
    ((short_of_er (er_er q.1)).trans hsh)
    hphys hright (marksOf x w c) (P7.deliveries x w c) 1
  rw [← hrec, ← List.sum_map_mul_left]
  have hdir : q.2.nm.isNone = true := by rw [hnm]; rfl
  unfold rowMenu
  rw [hdir]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  have hmem : t ∈ rowMenu L x w s true q.1 := ht
  have he := er_of_mem hmem
  obtain ⟨hp, -, hsl, -⟩ := er_fields he
  rw [winOK_iff_marksOf]
  split
  · unfold P7.averagedRow
    rw [index_swapInc P.recd q hp hsl, hi]
    simp only
    rw [multiplier_swapInc q hp hsl]
    refine congrArg₂ (fun a b : ℂ => a * b) rfl ?_
    exact lawRow_nm η P.recd i t (by simp [swapInc, setRd, D4.annotate, hnm]) _ 1
  · rw [mul_zero]

/-- **`Vanishes` from the coefficient at the first mark** (directional rows). -/
theorem vanishes_of_firstMark (hd : 2 ≤ d) {c : List (Part d x.t)} {a k : ℕ} {P : Part d x.t}
    {q : D4.Inc d} (hP : c[a]? = some P) (hq : (D4.rows P.recd)[k]? = some q)
    (hsh : D4.short q.1 = true) (hnm : q.2.nm = none)
    (hK : ∀ s : Fin d, q.1.slot = some s.val → ∀ (η : Ω L p x) (i : D6.Index d x.t),
      D6.index x P.recd q = some i →
      (if D8.successor x w (er q.1) then
          SC.KID.kAtFirstMark (er q.1).pos (x.t - (er q.1).pos) (marksOf x w c)
            (fun h => P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 (some h))
            (P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 none)
        else P7.gapProbe L p x w η P.recd i q.2.wd (er q.1) (P7.deliveries x w c) 1 none) = 0) :
    Vanishes L p x w c a k := by
  classical
  refine ⟨P, hP, q, hq, hsh, fun s hs η => ?_⟩
  cases hi : D6.index x P.recd q with
  | none =>
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hp, -, hsl, -⟩ := er_fields (er_of_mem ht)
    split
    · unfold P7.averagedRow
      rw [index_swapInc P.recd q hp hsl, hi]
    · rfl
  | some i =>
    rw [classSum_directional hd c P q hsh hnm s hs η i hi, hK s hs η i hi, mul_zero]

end Row

end CritFPTAS.CA1V2J.P7K.S1
end
