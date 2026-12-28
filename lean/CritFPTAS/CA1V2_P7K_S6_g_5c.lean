import CritFPTAS.CA1V2_P7K_S6_g_5b

/-!
# CA-1 v2, P7K, Step 6, piece 6g5 (part c): realized labels and the sides of a word

* `realized_site`: if a node of a slot tree has the leg of an output label as its arm, the label's
  heat-bath site is the node's vertex, its auxiliary tag is a dart at that vertex, and a matrix
  label's output dart is a dart at that vertex (copies of the 6f arm facts:
  `vEnc_inj`, `mapM_id_snoc`, `armOf_last`).
* `sideIncs_pair`: an `oA` side incidence is followed by the `oB` side of the same `CO` word;
  `sideIncs_same`: two distinct side incidences of one word (no repeated word) are the two distinct
  sides of a `CO` word.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S6.G
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi SC.Words
open ConcreteC (vEnc vDec)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

section Codes
variable (x : Instc d)

theorem vEnc_inj' : Function.Injective (vEnc (V := x.V)) := fun a b h => by
  have := congrArg (vDec x.P) h
  simpa [ConcreteC.vDec_vEnc] using this

theorem map_vEnc_inj' : Function.Injective (List.map (vEnc (V := x.V))) :=
  List.map_injective_iff.mpr (vEnc_inj' x)

theorem dart_inj' : Function.Injective (D4.dart (V := x.V)) := by
  intro a b h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
  exact Prod.ext (vEnc_inj' x h1) (vEnc_inj' x h2)

theorem undart_dart' (q : D4.Dart x.V) : D4.undart x (D4.dart q) = q := by
  simp [D4.undart, D4.dart, Nat.unpair_pair, ConcreteC.vDec_vEnc]

end Codes

theorem mapM_id_snoc' {α : Type*} (l : List (Option α)) (a : Option α) :
    (l ++ [a]).mapM id = (l.mapM id).bind fun vs => a.map fun v => vs ++ [v] := by
  rw [List.mapM_append]
  rcases h : l.mapM id with _ | vs <;> rcases a with _ | v <;> simp

/-- The arm of a position ends at its label. -/
theorem armOf_last {V : Type*} {n : ℕ} (u : V) (lab : SC.Proj.Pos n → Option V)
    (z : SC.Proj.Pos n) {A : List V} (hA : SCShort.armOf u lab z = some A) :
    A.getLast? = lab z := by
  have hpref : (List.range (z.length + 1)).map (fun k => lab (z.take k)) =
      (List.range z.length).map (fun k => lab (z.take k)) ++ [lab z] := by
    rw [List.range_succ, List.map_append, List.map_singleton, List.take_length]
  unfold SCShort.armOf at hA
  dsimp only at hA
  rw [hpref, mapM_id_snoc'] at hA
  rcases h1 : ((List.range z.length).map fun k => lab (z.take k)).mapM id with _ | vs
  · simp [h1] at hA
  · rcases h2 : lab z with _ | v
    · simp [h1, h2] at hA
    · simp [h1, h2] at hA
      rw [← hA, ← List.cons_append, List.getLast?_concat]

/-- An arm is never empty. -/
theorem armOf_ne_nil {V : Type*} {n : ℕ} (u : V) (lab : SC.Proj.Pos n → Option V)
    (z : SC.Proj.Pos n) {A : List V} (hA : SCShort.armOf u lab z = some A) : A ≠ [] := by
  unfold SCShort.armOf at hA
  dsimp only at hA
  split at hA
  · cases hA; simp
  · cases hA

section Realized
variable (x : Instc d) (w : Word d x.t)

/-- A realized output label sits at the vertex of its node. -/
theorem realized_site {j : ℕ} {s : Fin d} {lab : RowD} (hlab : lab ∈ D4.outputs x w j s)
    {D : D8.SlotD x.V d} {z : SC.Proj.Pos (d - 1)}
    (harm : D8.arm x D z = some (D4.mainLeg lab)) :
    lab.site = some (vEnc (D8.zVD D z)) ∧
      (lab.ch = .phys → lab.tag = some (Nat.pair 0 (vEnc (D8.zVD D z)))) ∧
      (lab.ch = .aux → ∃ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
        lab.tag = some (Nat.pair 1 (D4.dart q))) ∧
      (lab.ch = .mat → ∃ q ∈ SC.Cover.incTags x.P.GS (D8.zVD D z),
        (lab.matIO.getD (0, 0)).1 = D4.dart q ∧ lab.tag = none) ∧
      lab.ch ≠ .fore ∧ lab.ch ≠ .stop := by
  unfold D4.outputs at hlab
  obtain ⟨path, _, hl⟩ := List.mem_flatMap.mp hlab
  -- the node vertex is the last vertex of the label's path
  have hlast : D4.mainLeg lab = path.map vEnc →
      D8.zVD D z = path.getLast?.getD x.P.root := by
    intro hml
    rw [hml] at harm
    unfold D8.arm at harm
    obtain ⟨A, hA, hAeq⟩ := Option.map_eq_some_iff.mp harm
    have hAp : A = path := map_vEnc_inj' x hAeq
    subst hAp
    have hl := armOf_last D.u (CompT11.layLab D.c) z hA
    have hne := armOf_ne_nil D.u (CompT11.layLab D.c) z hA
    obtain ⟨y, hy⟩ : ∃ y, A.getLast? = some y := ⟨A.getLast hne, List.getLast?_eq_some_getLast hne⟩
    unfold D8.zVD
    rw [← hl, hy]
    rfl
  rcases List.mem_cons.mp hl with rfl | hl
  · have hz := hlast rfl
    refine ⟨by rw [hz], fun _ => by rw [hz], ?_, ?_, ?_, ?_⟩
    · intro h; simp [D4.vacant] at h
    · intro h; simp [D4.vacant] at h
    · simp [D4.vacant]
    · simp [D4.vacant]
  · obtain ⟨q, hq, hl⟩ := List.mem_flatMap.mp hl
    rcases List.mem_cons.mp hl with rfl | hl
    · have hz := hlast rfl
      refine ⟨by rw [hz], ?_, fun _ => ⟨q, ?_, rfl⟩, ?_, ?_, ?_⟩
      · intro h; simp at h
      · rw [hz]; exact Finset.mem_toList.mp hq
      · intro h; simp at h
      · simp
      · simp
    · obtain ⟨⟨e, test⟩, _, hl⟩ := List.mem_filterMap.mp hl
      by_cases hqe : q = e
      · simp [hqe] at hl
      · simp only [hqe, ↓reduceIte, Option.some.injEq] at hl
        subst hl
        have hz := hlast rfl
        refine ⟨by rw [hz], ?_, ?_, fun _ => ⟨q, ?_, rfl, rfl⟩, ?_, ?_⟩
        · intro h; simp at h
        · intro h; simp at h
        · rw [hz]; exact Finset.mem_toList.mp hq
        · simp
        · simp

end Realized

section Sides

/-- The side incidences of one word. -/
def sideBlk (v : WWord d) : List (WWord d × Role × Side d) :=
  match v.st with
  | .CO a b => [(v, .oA, a), (v, .oB, b)]
  | .CP a => [(v, .p, a)]
  | _ => []

/-- An `oA` side incidence is followed by the `oB` side of the same `CO` word. -/
theorem sideIncs_pair : ∀ (ws : List (WWord d)) (k : ℕ) (hk : k < (sideIncs ws).length)
    (hk1 : k + 1 < (sideIncs ws).length), ((sideIncs ws)[k]).2.1 = .oA →
    ∃ b, ((sideIncs ws)[k]).1.st = .CO ((sideIncs ws)[k]).2.2 b ∧
      (sideIncs ws)[k + 1] = (((sideIncs ws)[k]).1, .oB, b)
  | [], k, hk, _, _ => by simp [sideIncs] at hk
  | v :: ws, k, hk, hk1, hA => by
    have hcons : sideIncs (v :: ws) = sideBlk v ++ sideIncs ws := rfl
    have key : ∀ (blk : List (WWord d × Role × Side d)), sideIncs (v :: ws) = blk ++ sideIncs ws →
        (blk = [] ∨ (∃ a, v.st = .CP a ∧ blk = [(v, .p, a)]) ∨
          (∃ a b, v.st = .CO a b ∧ blk = [(v, .oA, a), (v, .oB, b)])) →
        ∃ b, ((sideIncs (v :: ws))[k]).1.st = .CO ((sideIncs (v :: ws))[k]).2.2 b ∧
          (sideIncs (v :: ws))[k + 1] = (((sideIncs (v :: ws))[k]).1, .oB, b) := by
      intro blk hb hcases
      have hk' : k < (blk ++ sideIncs ws).length := hb ▸ hk
      have hk1' : k + 1 < (blk ++ sideIncs ws).length := hb ▸ hk1
      simp only [hb] at hA ⊢
      by_cases hlt : k + 1 < blk.length
      · rcases hcases with rfl | ⟨a, _, rfl⟩ | ⟨a, b, hst, rfl⟩
        · simp at hlt
        · simp at hlt
        · have hk0 : k = 0 := by simp at hlt; omega
          subst hk0
          exact ⟨b, by simpa using hst, by simp⟩
      · by_cases hlt' : k < blk.length
        · -- `k` is the last entry of the block: a `CP` entry or the `oB` entry
          exfalso
          rcases hcases with rfl | ⟨a, _, rfl⟩ | ⟨a, b, _, rfl⟩
          · simp at hlt'
          · have hk0 : k = 0 := by simp at hlt'; omega
            subst hk0; simp at hA
          · have hk0 : k = 1 := by simp at hlt hlt'; omega
            subst hk0; simp at hA
        · push Not at hlt hlt'
          have hk2 : k - blk.length < (sideIncs ws).length := by
            simp only [List.length_append] at hk'; omega
          have hk3 : k - blk.length + 1 < (sideIncs ws).length := by
            simp only [List.length_append] at hk1'; omega
          rw [List.getElem_append_right hlt'] at hA ⊢
          rw [List.getElem_append_right (by omega)]
          have hidx : k + 1 - blk.length = k - blk.length + 1 := by omega
          simp only [hidx]
          exact sideIncs_pair ws (k - blk.length) hk2 hk3 hA
    apply key _ hcons
    unfold sideBlk
    cases v.st <;> simp

end Sides

end CritFPTAS.CA1V2J.P7K.S6.G
end
