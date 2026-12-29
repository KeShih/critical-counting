import CritFPTAS.d6phiDefs

/-!
# d6phi node `lemmaB_inj` (W-L Lemma B, the (W2) correspondence, injectivity) — proof

Frozen statement: `lean/CritFPTAS/SCPhiNodes.lean:98`, theorem `CritFPTAS.SC.Phi.lemmaB_inj` (v1).
Proved here as `CritFPTAS.SC.Phi.N.lemmaB_inj` (alias `N.lemmaB_inj_proof`): the implication from the
frozen statements `lemmaI` and `lemmaT_pot` (explicit hypotheses `H_lemmaI`, `H_lemmaT_pot`, verbatim
types at the node's `d`, other binders universally quantified) to the frozen statement.  `lemmaX`
(allowed) is not used.  The file is sorry-free.

Source (W-L §2.8): "Map each pair (original placement, rightmost-first branch) to its final
configuration … This map is injective"; R01 §3.4 consequence (a); the informal proof "undo each
component's operations from its own description (each operation is reversible on positions)".

## Proof (helpers in `N.lemmaB_inj_aux`)

1. **Event-indexed decoder** (§§1–4). `coreEvs g L w R` lists the event lists of the branches of
   `stageAt` in the same order; `out g L w R E` is the branch with events `E` (decoded through the
   branch description `brOf`, with the run-membership checks).  **Fusion** `fus_stage :
   stageAt g L w R = (coreEvs g L w R).map (out g L w R)` (unconditional).
2. **The new item** (§§5–8b). `out_eq_nw`: every branch keeps the unjoined neighbours and puts one new
   item `nw g L w R E` between them.  `nw_sh` (translation covariance), `nw_ind` (independence from
   unjoined neighbours), `nw_pin` (the joining events pin the gaps), `nw_key` (the new history is
   `w.hist ++ E ++ tailJ …`; `E` is a row event followed by chain/run events).
3. **Parser** (§8c). Histories are concatenations of blocks (`VH`); `last_block` (the last block is
   unique), `core_unique`, `blk_stage` (stage blocks are blocks).
4. **Reachable configurations** (§§11–13). `focus_spec`, the frontier (`FrontOK`: items left of the
   focus are pristine), reachability with cluster decomposition `RP` (`rp_inv`, `reach_rp`,
   `rp_reach`), cluster starts `cs`/`At` and their bookkeeping (`at_step`).
5. **DET** (§§14–15). In reachable configurations of two same-shape placements, items with the same
   cluster start and the same key (kind and histories) are translates (`det`, by induction on both
   derivations; the new/new case is `det_core` = `parse_new` + `transport`).
6. **BD** (§16). Two reachable configurations with a common successor coincide (`bd`).
7. **ND** (§17). No two branches of a stage give the same configuration (`nd`: `coreEvs_nd` and
   `out_inj`).
8. **Reduction** (§§9–10). `lemmaB_inj_of` derives both halves from BD, ND, the potential
   (`lemmaT_pot`: no cycles) and `step_np` (stage results are not pristine).

Inputs used: `H_lemmaI` (`Inv`: the gap rule and the positions of words, for the translation
covariance and the gap pinning) and `H_lemmaT_pot` (acyclicity for the count half).
-/

namespace CritFPTAS.SC.Phi.N.lemmaB_inj_aux

open CritFPTAS.SC.Phi

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

variable {d : ℕ}

/-! ## 1. Run events and their decoding -/

/-- The event recorded by a run outcome (`applyRun`). -/
def runEv (dir : Dir) : ROut d → List (Ev d)
  | .none => []
  | .succ a x => [.succ dir a x.lab]
  | .exh a => [.exh dir a]

/-- Decoding a run event back to the outcome, given the run data `(p, b)` and the gap `n`, with the
membership checks of `runOut` (`a < b + n − g` for a success, `a = b + n − g` for the exhaustion). -/
def decRun (g p b n : ℕ) (dir : Dir) : Ev d → Option (ROut d)
  | .succ dir' a ℓ =>
      if dir' = dir ∧ a + g < b + n then some (.succ a ⟨(match dir with
        | .R => p + a + 1
        | .L => p - (a + 1)), ℓ⟩) else none
  | .exh dir' a => if dir' = dir ∧ g ≤ b + n ∧ a = b + n - g then some (.exh a) else none
  | _ => none

theorem mem_runOut {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    (∃ a ℓ, a + g < b + n ∧ o = .succ a ⟨(match dir with
      | .R => p + a + 1
      | .L => p - (a + 1)), ℓ⟩) ∨ (g ≤ b + n ∧ o = .exh (b + n - g)) := by
  unfold runOut at h
  split_ifs at h with hg
  · rcases List.mem_append.mp h with h1 | h1
    · obtain ⟨a, ha, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp h2
      left
      refine ⟨a, ℓ, by simp at ha; omega, ?_⟩
      cases dir <;> rfl
    · right
      simp at h1
      exact ⟨hg, h1⟩
  · simp at h

theorem decRun_runEv {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    ∃ e, runEv dir o = [e] ∧ decRun g p b n dir e = some o := by
  rcases mem_runOut h with ⟨a, ℓ, ha, rfl⟩ | ⟨hg, rfl⟩
  · refine ⟨_, rfl, ?_⟩
    simp only [decRun, true_and, if_pos ha]
  · refine ⟨_, rfl, ?_⟩
    simp only [decRun, true_and, hg, if_true]

/-! ## 2. The pair body, the T-steps, and their event-indexed forms -/

/-- The body of `doPair` for fixed run outcomes. -/
def pairBody (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (oL oR : ROut d) : Option (List (Item d)) :=
  let x1 := applyRun .L r sides oL
  let x2 := applyRun .R x1.1 x1.2.1 oR
  classify L x2.1 w.mrk x2.2.1 x1.2.2 x2.2.2 R

/-- The run-outcome lists of `doPair`. -/
def oLs (g : ℕ) (L : Item d) (w : WWord d) (rl : Option (ℕ × ℕ)) : List (ROut d) :=
  match rl with
  | none => [.none]
  | some (p, b) => runOut g p b (gapB L (.wd w)) .L

def oRs (g : ℕ) (w : WWord d) (R : Item d) (rr : Option (ℕ × ℕ)) : List (ROut d) :=
  match rr with
  | none => [.none]
  | some (p, b) => runOut g p b (gapB (.wd w) R) .R

theorem doPair_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ)) :
    doPair g L w R r sides rl rr =
      (oLs g L w rl).flatMap fun oL => (oRs g w R rr).map fun oR => pairBody L w R r sides oL oR := by
  rfl

/-- The event lists of the branches of `doPair`. -/
def pairEvs (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (rl rr : Option (ℕ × ℕ)) :
    List (List (Ev d)) :=
  (oLs g L w rl).flatMap fun oL => (oRs g w R rr).map fun oR => runEv .L oL ++ runEv .R oR

/-- The `doPair` branch with run events `E` (with the run checks). -/
def outPair (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (rl rr : Option (ℕ × ℕ)) (E : List (Ev d)) : Option (List (Item d)) :=
  match rl, rr, E with
  | none, none, [] => pairBody L w R r sides .none .none
  | some (p, b), none, [e] =>
      (decRun g p b (gapB L (.wd w)) .L e).bind fun oL => pairBody L w R r sides oL .none
  | none, some (q, b'), [e] =>
      (decRun g q b' (gapB (.wd w) R) .R e).bind fun oR => pairBody L w R r sides .none oR
  | some (p, b), some (q, b'), [e, e'] =>
      (decRun g p b (gapB L (.wd w)) .L e).bind fun oL =>
        (decRun g q b' (gapB (.wd w) R) .R e').bind fun oR => pairBody L w R r sides oL oR
  | _, _, _ => none

theorem fus_pair (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ)) :
    doPair g L w R r sides rl rr = (pairEvs g L w R rl rr).map (outPair g L w R r sides rl rr) := by
  rw [doPair_eq]
  unfold pairEvs
  rw [List.map_flatMap]
  refine List.flatMap_congr fun oL hoL => ?_
  rw [List.map_map]
  refine List.map_congr_left fun oR hoR => ?_
  simp only [Function.comp]
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩
  · simp only [oLs, List.mem_singleton] at hoL
    simp only [oRs, List.mem_singleton] at hoR
    subst hoL; subst hoR; rfl
  · simp only [oLs, List.mem_singleton] at hoL
    subst hoL
    simp only [oRs] at hoR
    obtain ⟨e, he, hd⟩ := decRun_runEv hoR
    rw [show runEv Dir.L (ROut.none : ROut d) = [] from rfl, he, List.nil_append]
    simp only [outPair, hd, Option.bind_some]
  · simp only [oRs, List.mem_singleton] at hoR
    subst hoR
    simp only [oLs] at hoL
    obtain ⟨e, he, hd⟩ := decRun_runEv hoL
    rw [show runEv Dir.R (ROut.none : ROut d) = [] from rfl, he, List.append_nil]
    simp only [outPair, hd, Option.bind_some]
  · simp only [oLs] at hoL
    simp only [oRs] at hoR
    obtain ⟨e, he, hd⟩ := decRun_runEv hoL
    obtain ⟨e', he', hd'⟩ := decRun_runEv hoR
    rw [he, he', List.cons_append, List.nil_append]
    simp only [outPair, hd, hd', Option.bind_some]

/-- T+ (the first summand of `doT`). -/
def tPlus (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) : Option (List (Item d)) :=
  match R with
  | .ob _ b' att' =>
      some [L, .ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.sTp, .attach .R] } :: att')]
  | .wd x =>
      let r' := (({ r with hist := r.hist ++ [.sTp] } : Rec d)).absorb x.toRec .R
      match x.st with
      | .CO y z => some [L, .wd ⟨r', .CO y z, w.mrk || x.mrk⟩]
      | .CP y => some [L, .wd ⟨r', .CP y, true⟩]
      | .CD j => some [L, .wd ⟨r', .U2 j .M, w.mrk || x.mrk⟩]
      | _ => none

/-- T− (the second summand of `doT`). -/
def tMinus (L : Item d) (R : Item d) (r : Rec d) (p : ℕ) : Option (List (Item d)) :=
  match L with
  | .ob a b att =>
      some [.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.sTm, .attach .L] }]), R]
  | .wd x =>
      if x.st.unfinished then
        some [.wd ⟨(({ r with hist := r.hist ++ [.sTm] } : Rec d)).absorb x.toRec .L,
          .U2 (p - 1) .F, x.mrk⟩, R]
      else none

theorem doT_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    doT g L w R r p = (if gapB (.wd w) R = g then [tPlus L w R r] else []) ++
      (if gapB L (.wd w) = g then [tMinus L R r p] else []) := by
  rfl

/-! ## 3. The scalar chain -/

/-- The sD branch for the product `x` (the body of the `flatMap` in `doChain`). -/
def sdBody (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) : List (Option (List (Item d))) :=
  let r' : Rec d := { r with hist := r.hist ++ [.sD x.1 x.2.1 x.2.2] }
  match x.1 with
  | ℓ₀ :: ℓ₁ :: _ => [some [L, .wd ⟨r', .CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩, w.mrk⟩, R]]
  | [ℓ] =>
      if x.2.1 then doPair g L w R r' [⟨p, ℓ⟩] (some (p, p - w.s)) none
      else doPair g L w R r' [⟨p, ℓ⟩] none (some (p, w.e - p))
  | [] => doPair g L w R r' [] (some (p, p - w.s)) (some (p, w.e - p))

theorem doChain_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    doChain g L w R r p =
      [some [L, .wd ⟨{ r with hist := r.hist ++ [.sM] }, .CD p, w.mrk⟩, R]] ++
      (sdProducts d).flatMap (sdBody g L w R r p) ++ doT g L w R r p := by
  rfl

/-- The run-start data of the sD branch for `x`. -/
def sdRuns (w : WWord d) (p : ℕ) (x : List (Fin (d - 1)) × Bool × Bool) :
    Option (ℕ × ℕ) × Option (ℕ × ℕ) :=
  match x.1 with
  | [_] => if x.2.1 then (some (p, p - w.s), none) else (none, some (p, w.e - p))
  | _ => (some (p, p - w.s), some (p, w.e - p))

/-- The retained sides of the sD branch for `x`. -/
def sdSides (p : ℕ) (x : List (Fin (d - 1)) × Bool × Bool) : List (Side d) :=
  match x.1 with
  | [ℓ] => [⟨p, ℓ⟩]
  | _ => []

/-- The event lists of the sD branch for `x` (after the `sD` event). -/
def sdEvs (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) : List (List (Ev d)) :=
  match x.1 with
  | _ :: _ :: _ => [[]]
  | _ => pairEvs g L w R (sdRuns w p x).1 (sdRuns w p x).2

/-- The sD branch with events `E` (after the `sD` event). -/
def outSD (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) (E : List (Ev d)) : Option (List (Item d)) :=
  let r' : Rec d := { r with hist := r.hist ++ [.sD x.1 x.2.1 x.2.2] }
  match x.1 with
  | ℓ₀ :: ℓ₁ :: _ => match E with
    | [] => some [L, .wd ⟨r', .CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩, w.mrk⟩, R]
    | _ => none
  | _ => outPair g L w R r' (sdSides p x) (sdRuns w p x).1 (sdRuns w p x).2 E

theorem fus_sd (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) :
    sdBody g L w R r p x = (sdEvs g L w R p x).map (outSD g L w R r p x) := by
  rcases x with ⟨sl, bk, fw⟩
  rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
  · simp only [sdBody, sdEvs, outSD, sdRuns, sdSides]
    exact fus_pair g L w R _ _ _ _
  · cases bk
    · simp only [sdBody, sdEvs, outSD, sdRuns, sdSides, Bool.false_eq_true, if_false]
      exact fus_pair g L w R _ _ _ _
    · simp only [sdBody, sdEvs, outSD, sdRuns, sdSides, if_true]
      exact fus_pair g L w R _ _ _ _
  · rfl

/-- The event lists of the chain (after the row event). -/
def chainEvs (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (p : ℕ) : List (List (Ev d)) :=
  [[.sM]] ++ (sdProducts d).flatMap (fun x => (sdEvs g L w R p x).map (.sD x.1 x.2.1 x.2.2 :: ·)) ++
    ((if gapB (.wd w) R = g then [[.sTp]] else []) ++ (if gapB L (.wd w) = g then [[.sTm]] else []))

/-- The chain branch with events `E` (after the row event), with the T-checks. -/
def outChain (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    List (Ev d) → Option (List (Item d))
  | [.sM] => some [L, .wd ⟨{ r with hist := r.hist ++ [.sM] }, .CD p, w.mrk⟩, R]
  | .sD sl bk fw :: E => outSD g L w R r p (sl, bk, fw) E
  | [.sTp] => if gapB (.wd w) R = g then tPlus L w R r else none
  | [.sTm] => if gapB L (.wd w) = g then tMinus L R r p else none
  | _ => none

theorem fus_chain (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (p : ℕ) :
    doChain g L w R r p = (chainEvs g L w R p).map (outChain g L w R r p) := by
  rw [doChain_eq, doT_eq]
  unfold chainEvs
  simp only [List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · congr 1
    refine List.flatMap_congr fun x _ => ?_
    rw [fus_sd]
    refine List.map_congr_left fun E _ => ?_
    rfl
  · split_ifs with h1 h2 h2 <;> simp [outChain, h1, h2]

/-! ## 4. One stage, event-indexed -/

/-- The event lists of the branches of `stageAt` (in the same order). -/
def coreEvs (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : List (List (Ev d)) :=
  match w.mrk, w.st with
  | true, .U1 _ => [[.rowA]]
  | true, .U3 _ _ => [[.rowA]]
  | false, .U1 x =>
      (chainEvs g L w R x.piv).map (.rowB0 :: ·) ++
      ((sidesRange d w.s (w.e + 1 - w.s)).filter (fun y => decide (y ≠ x))).map (fun y =>
        [.rowB1 (y.piv - w.s) y.lab]) ++
      (pairEvs g L w R (some (w.s, 0)) none).map (.rowB2 :: ·) ++
      (pairEvs g L w R none (some (w.e, 0))).map (.rowB3 :: ·)
  | false, .U2 i Lf =>
      (match Lf with
        | .M => [[.rowC0]]
        | .F => (chainEvs g L w R i).map (.rowC0 :: ·)) ++
      (match Lf with
        | .M =>
            ((labels d).flatMap fun ℓ => (sidesRange d w.s (i - w.s)).map fun y =>
              [.rowC1 ℓ (y.piv - w.s) y.lab]) ++
            (labels d).flatMap (fun ℓ => (pairEvs g L w R (some (w.s, 0)) none).map (.rowC2 ℓ :: ·))
        | .F => []) ++
      (sidesRange d w.s (i - w.s)).flatMap (fun y =>
        (pairEvs g L w R none (some (i, w.e - i))).map (.rowC3 (y.piv - w.s) y.lab :: ·)) ++
      (pairEvs g L w R (some (w.s, 0)) (some (i, w.e - i))).map (.rowC4 :: ·)
  | true, .U2 i Lf =>
      (match Lf with
        | .M => (labels d).map fun ℓ => [.rowD1 ℓ]
        | .F => []) ++
      (pairEvs g L w R none (some (i, w.e - i))).map (.rowD2 :: ·)
  | false, .U3 _ i =>
      (labels d).map (fun ℓ => [.rowE1 ℓ]) ++
      (pairEvs g L w R none (some (i, w.e - i))).map (.rowE2 :: ·)
  | _, _ => [[]]

/-- The stage record with events `es` and working intervals `wi`. -/
def evR (w : WWord d) (es : List (Ev d)) (wi : List (ℕ × ℕ)) : Rec d :=
  { w.toRec with stg := w.stg + 1, hist := w.hist ++ es, wint := w.wint ++ wi }

/-- **A branch description** (decoded from the events, relative to the current word): a completed
word (`fin`), a pair with runs (`pair`, the run events still to decode), T+ (`tp`), T− (`tm`). -/
inductive Br (d : ℕ)
  | fin (es : List (Ev d)) (wi : List (ℕ × ℕ)) (st : WSt d) (mk : Bool)
  | pair (es : List (Ev d)) (wi : List (ℕ × ℕ)) (sides : List (Side d)) (rl rr : Option (ℕ × ℕ))
      (E : List (Ev d))
  | tp (es : List (Ev d))
  | tm (es : List (Ev d)) (p : ℕ)

/-- The chain part of the decoding (after the row events `es`, at pivot `p`). -/
def chBr (w : WWord d) (es : List (Ev d)) (p : ℕ) : List (Ev d) → Option (Br d)
  | [.sM] => some (.fin (es ++ [.sM]) [] (.CD p) w.mrk)
  | .sD sl bk fw :: E' => match sl with
    | ℓ₀ :: ℓ₁ :: _ => match E' with
      | [] => some (.fin (es ++ [.sD sl bk fw]) [] (.CO ⟨p, ℓ₀⟩ ⟨p, ℓ₁⟩) w.mrk)
      | _ => none
    | _ => some (.pair (es ++ [.sD sl bk fw]) [] (sdSides p (sl, bk, fw)) (sdRuns w p (sl, bk, fw)).1
        (sdRuns w p (sl, bk, fw)).2 E')
  | [.sTp] => some (.tp es)
  | [.sTm] => some (.tm es p)
  | _ => none

/-- **Decoding the events of a stage** into a branch description (relative to `w`). -/
def brOf (w : WWord d) (E : List (Ev d)) : Option (Br d) :=
  match w.mrk, w.st, E with
  | true, .U1 x, [.rowA] => some (.fin [.rowA] [] (.CP x) true)
  | true, .U3 x _, [.rowA] => some (.fin [.rowA] [] (.CP x) true)
  | false, .U1 x, .rowB0 :: E' => chBr w [.rowB0] x.piv E'
  | false, .U1 x, [.rowB1 off ℓ] =>
      some (.fin [.rowB1 off ℓ] [(w.s, w.e)] (.CO x ⟨w.s + off, ℓ⟩) false)
  | false, .U1 x, .rowB2 :: E' => some (.pair [.rowB2] [] [x] (some (w.s, 0)) none E')
  | false, .U1 x, .rowB3 :: E' => some (.pair [.rowB3] [] [x] none (some (w.e, 0)) E')
  | false, .U2 i .M, [.rowC0] => some (.fin [.rowC0] [] (.CD i) false)
  | false, .U2 i .F, .rowC0 :: E' => chBr w [.rowC0] i E'
  | false, .U2 i .M, [.rowC1 ℓ off ℓ'] =>
      some (.fin [.rowC1 ℓ off ℓ'] [(w.s, i)] (.CO ⟨i, ℓ⟩ ⟨w.s + off, ℓ'⟩) false)
  | false, .U2 i .M, .rowC2 ℓ :: E' => some (.pair [.rowC2 ℓ] [] [⟨i, ℓ⟩] (some (w.s, 0)) none E')
  | false, .U2 i _, .rowC3 off ℓ :: E' =>
      some (.pair [.rowC3 off ℓ] [(w.s, i)] [⟨w.s + off, ℓ⟩] none (some (i, w.e - i)) E')
  | false, .U2 i _, .rowC4 :: E' => some (.pair [.rowC4] [] [] (some (w.s, 0)) (some (i, w.e - i)) E')
  | true, .U2 i .M, [.rowD1 ℓ] => some (.fin [.rowD1 ℓ] [] (.CP ⟨i, ℓ⟩) true)
  | true, .U2 i _, .rowD2 :: E' => some (.pair [.rowD2] [] [] none (some (i, w.e - i)) E')
  | false, .U3 x i, [.rowE1 ℓ] => some (.fin [.rowE1 ℓ] [] (.CO x ⟨i, ℓ⟩) false)
  | false, .U3 x i, .rowE2 :: E' => some (.pair [.rowE2] [] [x] none (some (i, w.e - i)) E')
  | _, _, _ => none

/-- Running a branch description on the window `L, w, R`. -/
def runBr (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : Br d → Option (List (Item d))
  | .fin es wi st mk => some [L, .wd ⟨evR w es wi, st, mk⟩, R]
  | .pair es wi sides rl rr E => outPair g L w R (evR w es wi) sides rl rr E
  | .tp es => if gapB (.wd w) R = g then tPlus L w R (evR w es []) else none
  | .tm es p => if gapB L (.wd w) = g then tMinus L R (evR w es []) p else none

/-- **The stage branch with events `E`** (the decoder of `stageAt`). -/
def out (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (E : List (Ev d)) : Option (List (Item d)) :=
  (brOf w E).bind (runBr g L w R)

theorem evR_app (w : WWord d) (es es' : List (Ev d)) :
    ({ evR w es [] with hist := (evR w es []).hist ++ es' } : Rec d) = evR w (es ++ es') [] := by
  simp [evR, List.append_assoc]

theorem out_chain (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (es : List (Ev d)) (p : ℕ)
    (E : List (Ev d)) :
    (chBr w es p E).bind (runBr g L w R) = outChain g L w R (evR w es []) p E := by
  match E with
  | [.sM] => simp only [chBr, runBr, outChain, Option.bind_some, ← evR_app]
  | .sD sl bk fw :: E' =>
    rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
    · simp only [chBr, runBr, outChain, outSD, Option.bind_some, ← evR_app]
    · simp only [chBr, runBr, outChain, outSD, Option.bind_some, ← evR_app]
    · cases E' <;> simp only [chBr, runBr, outChain, outSD, Option.bind_some, Option.bind_none,
        ← evR_app]
  | [.sTp] => simp only [chBr, runBr, outChain, Option.bind_some]
  | [.sTm] => simp only [chBr, runBr, outChain, Option.bind_some]
  | [] => rfl
  | .sM :: _ :: _ => rfl
  | .sTp :: _ :: _ => rfl
  | .sTm :: _ :: _ => rfl
  | .rowA :: _ => rfl
  | .rowB0 :: _ => rfl
  | .rowB1 .. :: _ => rfl
  | .rowB2 :: _ => rfl
  | .rowB3 :: _ => rfl
  | .rowC0 :: _ => rfl
  | .rowC1 .. :: _ => rfl
  | .rowC2 .. :: _ => rfl
  | .rowC3 .. :: _ => rfl
  | .rowC4 :: _ => rfl
  | .rowD1 .. :: _ => rfl
  | .rowD2 :: _ => rfl
  | .rowE1 .. :: _ => rfl
  | .rowE2 :: _ => rfl
  | .succ .. :: _ => rfl
  | .exh .. :: _ => rfl
  | .absorb .. :: _ => rfl
  | .attach .. :: _ => rfl

theorem mem_sidesRange {a n : ℕ} {y : Side d} (h : y ∈ sidesRange d a n) :
    a ≤ y.piv ∧ y.piv < a + n := by
  unfold sidesRange at h
  obtain ⟨p, hp, h2⟩ := List.mem_flatMap.mp h
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp h2
  simp only [List.mem_range'_1] at hp
  exact ⟨hp.1, hp.2⟩

theorem side_off {a n : ℕ} {y : Side d} (h : y ∈ sidesRange d a n) :
    (⟨a + (y.piv - a), y.lab⟩ : Side d) = y := by
  have := (mem_sidesRange h).1
  have h2 : a + (y.piv - a) = y.piv := by omega
  rw [h2]

/-- **Fusion**: `stageAt` is the event-indexed decoder mapped over the event lists. -/
theorem fus_stage (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) :
    stageAt g L w R = (coreEvs g L w R).map (out g L w R) := by
  rcases w with ⟨r, st, mk⟩
  cases mk
  · cases st with
    | U1 x =>
      simp only [stageAt, coreEvs, List.map_append, List.map_map]
      rw [fus_chain, fus_pair, fus_pair]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_) ?_
      · exact List.map_congr_left fun E _ => (out_chain g L _ R _ _ E).symm
      · refine List.map_congr_left fun y hy => ?_
        simp only [Function.comp, out, brOf, runBr, Option.bind_some]
        rw [side_off (List.mem_filter.mp hy).1]
        rfl
      · exact List.map_congr_left fun E _ => rfl
      · exact List.map_congr_left fun E _ => rfl
    | U2 i Lf =>
      cases Lf
      · simp only [stageAt, coreEvs, List.map_append, List.map_map, List.map_flatMap]
        rw [fus_chain, fus_pair]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ rfl) ?_) ?_
        · exact List.map_congr_left fun E _ => (out_chain g L _ R _ _ E).symm
        · refine List.flatMap_congr fun y hy => ?_
          rw [fus_pair]
          refine List.map_congr_left fun E _ => ?_
          simp only [Function.comp, out, brOf, runBr, Option.bind_some]
          rw [side_off hy]
          rfl
        · exact List.map_congr_left fun E _ => rfl
      · simp only [stageAt, coreEvs, List.map_append, List.map_map, List.map_flatMap]
        rw [fus_pair]
        refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl
          (congrArg₂ (· ++ ·) ?_ ?_)) ?_) ?_
        · refine List.flatMap_congr fun ℓ _ => ?_
          refine List.map_congr_left fun y hy => ?_
          simp only [Function.comp, out, brOf, runBr, Option.bind_some]
          rw [side_off hy]
          rfl
        · refine List.flatMap_congr fun ℓ _ => ?_
          rw [fus_pair]
          exact List.map_congr_left fun E _ => rfl
        · refine List.flatMap_congr fun y hy => ?_
          rw [fus_pair]
          refine List.map_congr_left fun E _ => ?_
          simp only [Function.comp, out, brOf, runBr, Option.bind_some]
          rw [side_off hy]
          rfl
        · exact List.map_congr_left fun E _ => rfl
    | U3 x i =>
      simp only [stageAt, coreEvs, List.map_append, List.map_map]
      rw [fus_pair]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · exact List.map_congr_left fun E _ => rfl
      · exact List.map_congr_left fun E _ => rfl
    | CO x y => rfl
    | CP x => rfl
    | CD i => rfl
  · cases st with
    | U1 x => rfl
    | U2 i Lf =>
      cases Lf
      · simp only [stageAt, coreEvs, List.map_append, List.map_map]
        rw [fus_pair]
        refine congrArg₂ (· ++ ·) rfl ?_
        exact List.map_congr_left fun E _ => rfl
      · simp only [stageAt, coreEvs, List.map_append, List.map_map]
        rw [fus_pair]
        refine congrArg₂ (· ++ ·) ?_ ?_
        · exact List.map_congr_left fun E _ => rfl
        · exact List.map_congr_left fun E _ => rfl
    | U3 x i => rfl
    | CO x y => rfl
    | CP x => rfl
    | CD i => rfl

/-! ## 5. The new item of a window -/

/-- The output window around the new item `X` (unjoined neighbours kept). -/
def wrap (L R : Item d) (jL jR : Bool) (X : Item d) : List (Item d) :=
  (if jL then [] else [L]) ++ [X] ++ (if jR then [] else [R])

/-- The new item of `attachWin`. -/
def attNew (L : Item d) (r : Rec d) (R : Item d) (jL jR : Bool) : Option (Item d) :=
  match jL, L, jR, R with
  | true, .ob a b att, true, .ob a' b' att' =>
      some (.ob a b' (att ++ [{ r with s := b + 1, e := a' - 1, jn := r.jn + 2, hist := r.hist ++ [.attach .L, .attach .R] }] ++ att'))
  | true, .ob a b att, _, _ =>
      some (.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.attach .L] }]))
  | _, _, true, .ob _ b' att' =>
      some (.ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.attach .R] } :: att'))
  | _, _, _, _ => none

theorem attachWin_eq (L : Item d) (r : Rec d) (R : Item d) (jL jR : Bool) :
    attachWin L r R jL jR = (attNew L r R jL jR).map (wrap L R jL jR) := by
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;> simp [attachWin, attNew, wrap]

/-- The state of the new word in `classify`. -/
def stOf (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) : Option (WSt d) :=
  if μ && decide (1 ≤ s) then ord.head?.map WSt.CP
  else if !μ && decide (2 ≤ s) then
    (match ord with
      | x :: y :: _ => some (WSt.CO x y)
      | _ => none)
  else if !μ && decide (s = 1) then
    (match ord.head?, cdj with
      | some x, some j => some (WSt.U3 x j)
      | some x, none => some (WSt.U1 x)
      | none, _ => none)
  else cdj.map fun j => WSt.U2 j FM.M

/-- The joined neighbour word. -/
def jw (j : Bool) (Z : Item d) : Option (WWord d) :=
  if j then (match Z with
    | .wd x => some x
    | .ob .. => none) else none

/-- Whether a joined neighbour is an obstacle. -/
def jo (j : Bool) (Z : Item d) : Bool :=
  j && (match Z with
    | .ob .. => true
    | .wd _ => false)

/-- The new item of `classify` (combinator form). -/
def clNew (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jL jR : Bool)
    (R : Item d) : Option (Item d) :=
  if ((jw jL L).any fun x => !x.st.unfinished) || ((jw jR R).any fun x => x.st.unfinished) then none
  else
    let r1 := ((jw jR R).map fun x => r.absorb x.toRec .R).getD r
    let r2 := ((jw jL L).map fun x => r1.absorb x.toRec .L).getD r1
    if jo jL L || jo jR R then attNew L r2 R jL jR
    else
      let Rs := ((jw jR R).map fun x => x.st.sides).getD []
      let μ := mk || ((jw jL L).any fun x => x.mrk) || ((jw jR R).any fun x => x.st.isCP)
      (stOf μ (sides.length + Rs.length) (Rs ++ sides.reverse)
        ((jw jR R).bind fun x => x.st.cdPiv)).map fun st => Item.wd ⟨r2, st, μ⟩

theorem classify_eq (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jL jR : Bool)
    (R : Item d) :
    classify L r mk sides jL jR R = (clNew L r mk sides jL jR R).map (wrap L R jL jR) := by
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y
  all_goals simp only [classify, clNew, jw, jo, stOf, Bool.false_eq_true, Bool.or_true, Bool.true_or,
    Bool.or_false, Bool.false_or, if_true, if_false, Option.any_none, Option.any_some, Option.map_none,
    Option.map_some, Option.getD_some, Option.getD_none, Option.bind_some, Option.bind_none,
    Bool.and_true, Bool.true_and, Bool.and_false, Bool.false_and]
  all_goals first
    | exact attachWin_eq _ _ _ _ _
    | (split_ifs <;> first
      | rfl
      | exact attachWin_eq _ _ _ _ _
      | (simp only [Option.map_map]; rfl))

/-- The new item of `tPlus`. -/
def tpNew (w : WWord d) (R : Item d) (r : Rec d) : Option (Item d) :=
  match R with
  | .ob _ b' att' =>
      some (.ob r.s b' ({ r with e := R.lo - 1, jn := r.jn + 1, hist := r.hist ++ [.sTp, .attach .R] } :: att'))
  | .wd x =>
      let r' := (({ r with hist := r.hist ++ [.sTp] } : Rec d)).absorb x.toRec .R
      match x.st with
      | .CO y z => some (.wd ⟨r', .CO y z, w.mrk || x.mrk⟩)
      | .CP y => some (.wd ⟨r', .CP y, true⟩)
      | .CD j => some (.wd ⟨r', .U2 j .M, w.mrk || x.mrk⟩)
      | _ => none

theorem tPlus_eq (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) :
    tPlus L w R r = (tpNew w R r).map (wrap L R false true) := by
  rcases R with ⟨a', b', att'⟩ | x
  · simp [tPlus, tpNew, wrap]
  · rcases x with ⟨xr, xst, xm⟩
    cases xst <;> simp [tPlus, tpNew, wrap]

/-- The new item of `tMinus`. -/
def tmNew (L : Item d) (r : Rec d) (p : ℕ) : Option (Item d) :=
  match L with
  | .ob a b att =>
      some (.ob a r.e (att ++ [{ r with s := b + 1, jn := r.jn + 1, hist := r.hist ++ [.sTm, .attach .L] }]))
  | .wd x =>
      if x.st.unfinished then
        some (.wd ⟨(({ r with hist := r.hist ++ [.sTm] } : Rec d)).absorb x.toRec .L,
          .U2 (p - 1) .F, x.mrk⟩)
      else none

theorem tMinus_eq (L : Item d) (R : Item d) (r : Rec d) (p : ℕ) :
    tMinus L R r p = (tmNew L r p).map (wrap L R true false) := by
  rcases L with ⟨a, b, att⟩ | x
  · simp [tMinus, tmNew, wrap]
  · simp only [tMinus, tmNew]
    split_ifs <;> simp [wrap]

/-! ## 6. Translations (shifts to the right by `δ`) -/

def shS (δ : ℕ) (x : Side d) : Side d := ⟨x.piv + δ, x.lab⟩

def shSt (δ : ℕ) : WSt d → WSt d
  | .U1 x => .U1 (shS δ x)
  | .U2 i L => .U2 (i + δ) L
  | .U3 x i => .U3 (shS δ x) (i + δ)
  | .CO x y => .CO (shS δ x) (shS δ y)
  | .CP x => .CP (shS δ x)
  | .CD i => .CD (i + δ)

def shR (δ : ℕ) (r : Rec d) : Rec d :=
  { r with s := r.s + δ, e := r.e + δ, wint := r.wint.map fun I => (I.1 + δ, I.2 + δ) }

def shW (δ : ℕ) (w : WWord d) : WWord d := ⟨shR δ w.toRec, shSt δ w.st, w.mrk⟩

def shI (δ : ℕ) : Item d → Item d
  | .ob a b att => .ob (a + δ) (b + δ) (att.map (shR δ))
  | .wd w => .wd (shW δ w)

def shO (δ : ℕ) : ROut d → ROut d
  | .none => .none
  | .succ a x => .succ a (shS δ x)
  | .exh a => .exh a

@[simp] theorem shS_piv (δ : ℕ) (x : Side d) : (shS δ x).piv = x.piv + δ := rfl
@[simp] theorem shS_lab (δ : ℕ) (x : Side d) : (shS δ x).lab = x.lab := rfl
@[simp] theorem shSt_unf (δ : ℕ) (st : WSt d) : (shSt δ st).unfinished = st.unfinished := by
  cases st <;> rfl
@[simp] theorem shSt_isCP (δ : ℕ) (st : WSt d) : (shSt δ st).isCP = st.isCP := by
  cases st <;> rfl
@[simp] theorem shSt_sides (δ : ℕ) (st : WSt d) : (shSt δ st).sides = st.sides.map (shS δ) := by
  cases st <;> rfl
@[simp] theorem shSt_cdPiv (δ : ℕ) (st : WSt d) :
    (shSt δ st).cdPiv = st.cdPiv.map (· + δ) := by
  cases st <;> rfl
@[simp] theorem shR_s (δ : ℕ) (r : Rec d) : (shR δ r).s = r.s + δ := rfl
@[simp] theorem shR_e (δ : ℕ) (r : Rec d) : (shR δ r).e = r.e + δ := rfl
@[simp] theorem shR_N (δ : ℕ) (r : Rec d) : (shR δ r).N = r.N := rfl
@[simp] theorem shR_hist (δ : ℕ) (r : Rec d) : (shR δ r).hist = r.hist := rfl
@[simp] theorem shR_jn (δ : ℕ) (r : Rec d) : (shR δ r).jn = r.jn := rfl
@[simp] theorem shW_toRec (δ : ℕ) (w : WWord d) : (shW δ w).toRec = shR δ w.toRec := rfl
@[simp] theorem shW_st (δ : ℕ) (w : WWord d) : (shW δ w).st = shSt δ w.st := rfl
@[simp] theorem shW_mrk (δ : ℕ) (w : WWord d) : (shW δ w).mrk = w.mrk := rfl
@[simp] theorem shW_s (δ : ℕ) (w : WWord d) : (shW δ w).s = w.s + δ := rfl
@[simp] theorem shW_e (δ : ℕ) (w : WWord d) : (shW δ w).e = w.e + δ := rfl
@[simp] theorem shW_hist (δ : ℕ) (w : WWord d) : (shW δ w).hist = w.hist := rfl
@[simp] theorem shW_N (δ : ℕ) (w : WWord d) : (shW δ w).N = w.N := rfl
@[simp] theorem shI_lo (δ : ℕ) (Z : Item d) : (shI δ Z).lo = Z.lo + δ := by
  cases Z <;> rfl
@[simp] theorem shI_hi (δ : ℕ) (Z : Item d) : (shI δ Z).hi = Z.hi + δ := by
  cases Z <;> rfl
@[simp] theorem gapB_sh (δ : ℕ) (A B : Item d) : gapB (shI δ A) (shI δ B) = gapB A B := by
  unfold gapB; simp only [shI_lo, shI_hi]; omega

theorem shR_absorb (δ : ℕ) (a b : Rec d) (dir : Dir) :
    shR δ (a.absorb b dir) = (shR δ a).absorb (shR δ b) dir := by
  simp only [shR, Rec.absorb, List.map_append]
  congr 1 <;> omega

theorem shR_zero (r : Rec d) : shR 0 r = r := by
  simp [shR]

theorem shW_zero (w : WWord d) : shW 0 w = w := by
  rcases w with ⟨r, st, mk⟩
  simp only [shW, shR_zero]
  cases st <;> simp [shSt, shS]

theorem shI_zero (Z : Item d) : shI 0 Z = Z := by
  have h0 : shR (d := d) 0 = id := funext shR_zero
  cases Z with
  | ob a b att => simp [shI, h0]
  | wd w => simp [shI, shW_zero]

theorem stOf_sh (δ : ℕ) (μ : Bool) (s : ℕ) (ord : List (Side d)) (cdj : Option ℕ) :
    stOf μ s (ord.map (shS δ)) (cdj.map (· + δ)) = (stOf μ s ord cdj).map (shSt δ) := by
  unfold stOf
  split_ifs
  · cases ord <;> simp [shSt]
  · rcases ord with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> simp [shSt]
  · rcases ord with _ | ⟨x, t⟩ <;> rcases cdj with _ | j <;> simp [shSt]
  · cases cdj <;> simp [shSt]

theorem stOf_sh' (δ : ℕ) (μ : Bool) (s : ℕ) (ord : List (Side d)) :
    stOf μ s (ord.map (shS δ)) none = (stOf μ s ord none).map (shSt δ) := by
  have := stOf_sh δ μ s ord none
  simpa using this

theorem attNew_sh (δ : ℕ) (L : Item d) (r : Rec d) (R : Item d) (jL jR : Bool)
    (hR : 1 ≤ R.lo) :
    attNew (shI δ L) (shR δ r) (shI δ R) jL jR = (attNew L r R jL jR).map (shI δ) := by
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [attNew, shI, shR, Option.map_some, Option.map_none, List.map_append, List.map_cons,
      List.map_nil, Item.lo] at hR ⊢
  all_goals simp only [Nat.add_right_comm _ δ 1, Nat.sub_add_comm hR]

theorem clNew_sh (δ : ℕ) (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d))
    (jL jR : Bool) (R : Item d) (hR : 1 ≤ R.lo) :
    clNew (shI δ L) (shR δ r) mk (sides.map (shS δ)) jL jR (shI δ R) =
      (clNew L r mk sides jL jR R).map (shI δ) := by
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y
  all_goals
    simp only [clNew, jw, jo, shI, Bool.false_eq_true, if_false, if_true, Option.any_none,
      Option.any_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      Option.bind_none, Option.bind_some, Bool.or_false, Bool.false_or, Bool.and_false,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_true, Bool.true_or,
      shW_st, shW_toRec, shW_mrk, shSt_unf, shSt_isCP, shSt_sides, shSt_cdPiv,
      ← shR_absorb, List.length_map, ← List.map_reverse, ← List.map_append, List.map_nil,
      stOf_sh, stOf_sh', Option.map_map, Function.comp_def, List.nil_append, Item.lo] at hR ⊢
  all_goals first
    | rfl
    | exact attNew_sh δ (.ob _ _ _) _ (.ob _ _ _) _ _ hR
    | exact attNew_sh δ (.ob _ _ _) _ (.wd _) _ _ hR
    | exact attNew_sh δ (.wd _) _ (.ob _ _ _) _ _ hR
    | exact attNew_sh δ (.wd _) _ (.wd _) _ _ hR
    | (split_ifs <;> first
        | rfl
        | exact attNew_sh δ (.ob _ _ _) _ (.ob _ _ _) _ _ hR
        | exact attNew_sh δ (.ob _ _ _) _ (.wd _) _ _ hR
        | exact attNew_sh δ (.wd _) _ (.ob _ _ _) _ _ hR
        | exact attNew_sh δ (.wd _) _ (.wd _) _ _ hR
        | (simp only [Option.map_map, Function.comp_def]; rfl))

/-! ## 7. The new item of a decoded branch -/

def isExh : ROut d → Bool
  | .exh _ => true
  | _ => false

theorem applyRun_j (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).2.2 = isExh o := by
  cases o <;> rfl

theorem applyRun_sh (δ : ℕ) (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    applyRun dir (shR δ r) (sides.map (shS δ)) (shO δ o) =
      (shR δ (applyRun dir r sides o).1, (applyRun dir r sides o).2.1.map (shS δ),
        (applyRun dir r sides o).2.2) := by
  cases o with
  | none => rfl
  | exh a => simp [applyRun, shO, shR]
  | succ a x =>
    cases dir <;> simp only [applyRun, shO, succRec, shR, shS, List.map_append, List.map_cons,
      List.map_nil, Prod.mk.injEq, and_true] <;> congr 1 <;> omega

/-- The new item of `pairBody`. -/
def pairNew (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (oL oR : ROut d) : Option (Item d) :=
  let x1 := applyRun .L r sides oL
  let x2 := applyRun .R x1.1 x1.2.1 oR
  clNew L x2.1 w.mrk x2.2.1 x1.2.2 x2.2.2 R

theorem pairBody_eq (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (oL oR : ROut d) :
    pairBody L w R r sides oL oR =
      (pairNew L w R r sides oL oR).map (wrap L R (isExh oL) (isExh oR)) := by
  simp only [pairBody, pairNew, classify_eq, applyRun_j]

theorem pairNew_sh (δ : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (oL oR : ROut d) (hR : 1 ≤ R.lo) :
    pairNew (shI δ L) (shW δ w) (shI δ R) (shR δ r) (sides.map (shS δ)) (shO δ oL) (shO δ oR) =
      (pairNew L w R r sides oL oR).map (shI δ) := by
  simp only [pairNew, applyRun_sh, shW_mrk]
  exact clNew_sh δ _ _ _ _ _ _ _ hR

theorem decRun_sh (δ g p b n : ℕ) (dir : Dir) (e : Ev d) (hg : 1 ≤ g)
    (hp : dir = .L → b + n ≤ p) :
    decRun g (p + δ) b n dir e = (decRun g p b n dir e).map (shO δ) := by
  cases e with
  | succ dir' a ℓ =>
    simp only [decRun]
    split_ifs with h
    · simp only [Option.map_some, shO, Option.some.injEq, ROut.succ.injEq, true_and]
      cases dir
      · have := hp rfl
        simp only [shS, Side.mk.injEq, and_true]
        omega
      · simp only [shS, Side.mk.injEq, and_true]
        omega
    · rfl
  | exh dir' a =>
    simp only [decRun]
    split_ifs <;> rfl
  | _ => rfl

def isJL : Ev d → Bool
  | .exh .L _ => true
  | .sTm => true
  | _ => false

def isJR : Ev d → Bool
  | .exh .R _ => true
  | .sTp => true
  | _ => false

/-- Whether the events join the left (resp. right) neighbour. -/
def jLE (E : List (Ev d)) : Bool := E.any isJL
def jRE (E : List (Ev d)) : Bool := E.any isJR

theorem decRun_L {g p b n : ℕ} {e : Ev d} {o : ROut d} (h : decRun g p b n .L e = some o) :
    isJL e = isExh o ∧ isJR e = false := by
  cases e with
  | succ dir' a ℓ =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1
      simp only [Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | exh dir' a =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1
      simp only [Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | _ => simp [decRun] at h

theorem decRun_R {g p b n : ℕ} {e : Ev d} {o : ROut d} (h : decRun g p b n .R e = some o) :
    isJR e = isExh o ∧ isJL e = false := by
  cases e with
  | succ dir' a ℓ =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1
      simp only [Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | exh dir' a =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1
      simp only [Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl⟩
  | _ => simp [decRun] at h

/-- The new item of `outPair`. -/
def nwPair (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d) (sides : List (Side d))
    (rl rr : Option (ℕ × ℕ)) (E : List (Ev d)) : Option (Item d) :=
  match rl, rr, E with
  | none, none, [] => pairNew L w R r sides .none .none
  | some (p, b), none, [e] =>
      (decRun g p b (gapB L (.wd w)) .L e).bind fun oL => pairNew L w R r sides oL .none
  | none, some (q, b'), [e] =>
      (decRun g q b' (gapB (.wd w) R) .R e).bind fun oR => pairNew L w R r sides .none oR
  | some (p, b), some (q, b'), [e, e'] =>
      (decRun g p b (gapB L (.wd w)) .L e).bind fun oL =>
        (decRun g q b' (gapB (.wd w) R) .R e').bind fun oR => pairNew L w R r sides oL oR
  | _, _, _ => none

theorem outPair_eq (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ)) (E : List (Ev d)) :
    outPair g L w R r sides rl rr E =
      (nwPair g L w R r sides rl rr E).map (wrap L R (jLE E) (jRE E)) := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;> simp only [outPair, nwPair, Option.map_none]
  · simp only [pairBody_eq, jLE, jRE, List.any_nil]; rfl
  · cases h : decRun g q b' (gapB (Item.wd w) R) Dir.R e with
    | none => rfl
    | some oR =>
      obtain ⟨h1, h2⟩ := decRun_R h
      simp only [Option.bind_some, pairBody_eq, jLE, jRE, List.any_cons, List.any_nil, h1, h2,
        Bool.or_false]
      rfl
  · cases h : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => rfl
    | some oL =>
      obtain ⟨h1, h2⟩ := decRun_L h
      simp only [Option.bind_some, pairBody_eq, jLE, jRE, List.any_cons, List.any_nil, h1, h2,
        Bool.or_false]
      rfl
  · cases h : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => rfl
    | some oL =>
      cases h' : decRun g q b' (gapB (Item.wd w) R) Dir.R e' with
      | none => rfl
      | some oR =>
        obtain ⟨h1, h2⟩ := decRun_L h
        obtain ⟨h1', h2'⟩ := decRun_R h'
        simp only [Option.bind_some, pairBody_eq, jLE, jRE, List.any_cons, List.any_nil, h1, h2,
          h1', h2', Bool.or_false, Bool.false_or]

/-- The new item of a branch description. -/
def nwBr (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : Br d → Option (Item d)
  | .fin es wi st mk => some (.wd ⟨evR w es wi, st, mk⟩)
  | .pair es wi sides rl rr E => nwPair g L w R (evR w es wi) sides rl rr E
  | .tp es => if gapB (.wd w) R = g then tpNew w R (evR w es []) else none
  | .tm es p => if gapB L (.wd w) = g then tmNew L (evR w es []) p else none

/-- **The new item of the stage branch with events `E`.** -/
def nw (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (E : List (Ev d)) : Option (Item d) :=
  (brOf w E).bind (nwBr g L w R)

/-- The events of a branch description. -/
def brEvs : Br d → List (Ev d)
  | .fin es _ _ _ => es
  | .pair es _ _ _ _ E => es ++ E
  | .tp es => es ++ [.sTp]
  | .tm es _ => es ++ [.sTm]

/-- The row (and chain) events of a branch description. -/
def brPre : Br d → List (Ev d)
  | .fin es _ _ _ => es
  | .pair es _ _ _ _ _ => es
  | .tp es => es
  | .tm es _ => es

/-- No joining event. -/
def clean (l : List (Ev d)) : Prop := ∀ e ∈ l, isJL e = false ∧ isJR e = false

theorem clean_append {l₁ l₂ : List (Ev d)} (h1 : clean l₁) (h2 : clean l₂) : clean (l₁ ++ l₂) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h

theorem chBr_spec {w : WWord d} {es : List (Ev d)} {p : ℕ} {E : List (Ev d)} {br : Br d}
    (h : chBr w es p E = some br) (hes : clean es) :
    es ++ E = brEvs br ∧ clean (brPre br) := by
  match E, h with
  | [.sM], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact ⟨rfl, clean_append hes (by simp [clean, isJL, isJR])⟩
  | .sD sl bk fw :: E', h =>
    rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
    · simp only [chBr, Option.some.injEq] at h; subst h
      exact ⟨by simp [brEvs], clean_append hes (by simp [clean, isJL, isJR])⟩
    · simp only [chBr, Option.some.injEq] at h; subst h
      exact ⟨by simp [brEvs], clean_append hes (by simp [clean, isJL, isJR])⟩
    · cases E' with
      | nil =>
        simp only [chBr, Option.some.injEq] at h; subst h
        exact ⟨by simp [brEvs], clean_append hes (by simp [clean, isJL, isJR])⟩
      | cons _ _ => simp [chBr] at h
  | [.sTp], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact ⟨rfl, hes⟩
  | [.sTm], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact ⟨rfl, hes⟩

theorem clean_row (e : Ev d) (h : isJL e = false ∧ isJR e = false) : clean [e] := by
  intro x hx; simp at hx; subst hx; exact h

theorem brOf_spec {w : WWord d} {E : List (Ev d)} {br : Br d} (h : brOf w E = some br) :
    E = brEvs br ∧ clean (brPre br) := by
  rcases w with ⟨r, st, mk⟩
  unfold brOf at h
  split at h
  all_goals first
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, clean_row _ ⟨rfl, rfl⟩⟩)
    | (simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, by simp [clean, isJL, isJR]⟩)
    | (obtain ⟨h1, h2⟩ := chBr_spec h (clean_row _ ⟨rfl, rfl⟩); exact ⟨h1.symm ▸ rfl, h2⟩)
    | simp at h

theorem jLE_clean {l m : List (Ev d)} (h : clean l) : jLE (l ++ m) = jLE m := by
  unfold jLE
  rw [List.any_append]
  have : l.any isJL = false := by
    rw [List.any_eq_false]; intro e he; simp [(h e he).1]
  rw [this, Bool.false_or]

theorem jRE_clean {l m : List (Ev d)} (h : clean l) : jRE (l ++ m) = jRE m := by
  unfold jRE
  rw [List.any_append]
  have : l.any isJR = false := by
    rw [List.any_eq_false]; intro e he; simp [(h e he).2]
  rw [this, Bool.false_or]

theorem jLE_of_clean {l : List (Ev d)} (h : clean l) : jLE l = false := by
  have := jLE_clean (m := []) h; simpa [jLE] using this

theorem jRE_of_clean {l : List (Ev d)} (h : clean l) : jRE l = false := by
  have := jRE_clean (m := []) h; simpa [jRE] using this

/-- **The window of a stage branch**: unjoined neighbours are kept, the new item in between. -/
theorem out_eq_nw (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (E : List (Ev d)) :
    out g L w R E = (nw g L w R E).map (wrap L R (jLE E) (jRE E)) := by
  unfold out nw
  cases h : brOf w E with
  | none => rfl
  | some br =>
    obtain ⟨hE, hc⟩ := brOf_spec h
    subst hE
    cases br with
    | fin es wi st mk =>
      simp only [brPre] at hc
      simp only [Option.bind_some, runBr, nwBr, brEvs, Option.map_some, jLE_of_clean hc,
        jRE_of_clean hc]
      rfl
    | pair es wi sides rl rr E' =>
      simp only [brPre] at hc
      simp only [Option.bind_some, runBr, nwBr, brEvs, jLE_clean hc, jRE_clean hc]
      exact outPair_eq g L w R _ sides rl rr E'
    | tp es =>
      simp only [brPre] at hc
      simp only [Option.bind_some, runBr, nwBr, brEvs]
      rw [jLE_clean hc, jRE_clean hc]
      simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR, Bool.or_false]
      split_ifs
      · rw [tPlus_eq]
      · rfl
    | tm es p =>
      simp only [brPre] at hc
      simp only [Option.bind_some, runBr, nwBr, brEvs]
      rw [jLE_clean hc, jRE_clean hc]
      simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR, Bool.or_false]
      split_ifs
      · rw [tMinus_eq]
      · rfl

def shP (δ : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1 + δ, x.2)

def shBr (δ : ℕ) : Br d → Br d
  | .fin es wi st mk => .fin es (wi.map fun I => (I.1 + δ, I.2 + δ)) (shSt δ st) mk
  | .pair es wi sides rl rr E =>
      .pair es (wi.map fun I => (I.1 + δ, I.2 + δ)) (sides.map (shS δ)) (rl.map (shP δ))
        (rr.map (shP δ)) E
  | .tp es => .tp es
  | .tm es p => .tm es (p + δ)

theorem sdSides_sh (δ p : ℕ) (x : List (Fin (d - 1)) × Bool × Bool) :
    sdSides (p + δ) x = (sdSides p x).map (shS δ) := by
  rcases x with ⟨sl, bk, fw⟩
  rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩ <;> rfl

theorem sdRuns_sh (δ : ℕ) (w : WWord d) (p : ℕ) (x : List (Fin (d - 1)) × Bool × Bool) :
    sdRuns (shW δ w) (p + δ) x = ((sdRuns w p x).1.map (shP δ), (sdRuns w p x).2.map (shP δ)) := by
  rcases x with ⟨sl, bk, fw⟩
  rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩ <;> [skip; cases bk; skip] <;>
    simp [sdRuns, shP, Nat.add_sub_add_right]

theorem chBr_sh (δ : ℕ) (w : WWord d) (es : List (Ev d)) (p : ℕ) (E : List (Ev d)) :
    chBr (shW δ w) es (p + δ) E = (chBr w es p E).map (shBr δ) := by
  rcases E with _ | ⟨ev, E'⟩
  · rfl
  cases ev
  case sD sl bk fw =>
    rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
    · simp only [chBr, Option.map_some, shBr, sdSides_sh, sdRuns_sh, List.map_nil]
    · simp only [chBr, Option.map_some, shBr, sdSides_sh, sdRuns_sh, List.map_nil]
    · cases E' <;> simp [chBr, shBr, shSt, shS]
  all_goals first
    | rfl
    | (cases E' <;> rfl)

theorem brOf_sh (δ : ℕ) (w : WWord d) (E : List (Ev d)) :
    brOf (shW δ w) E = (brOf w E).map (shBr δ) := by
  rcases w with ⟨r, st, mk⟩
  rcases E with _ | ⟨ev, E'⟩
  · cases mk <;> rcases st with x | ⟨i, _ | _⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i <;> rfl
  cases mk <;> rcases st with x | ⟨i, _ | _⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  all_goals cases ev
  all_goals first
    | rfl
    | exact chBr_sh δ _ _ _ _
    | (cases E' <;> first
        | rfl
        | (simp only [brOf, shW, shSt, shR, shBr, shS, shP, Option.map_some, Option.map_none,
            List.map_cons, List.map_nil, Nat.add_right_comm, Nat.add_sub_add_right]; done))
    | (simp only [brOf, shW, shSt, shR, shBr, shS, shP, Option.map_some, Option.map_none,
            List.map_cons, List.map_nil, Nat.add_right_comm, Nat.add_sub_add_right]; done)

theorem evR_sh (δ : ℕ) (w : WWord d) (es : List (Ev d)) (wi : List (ℕ × ℕ)) :
    evR (shW δ w) es (wi.map fun I => (I.1 + δ, I.2 + δ)) = shR δ (evR w es wi) := by
  simp [evR, shW, shR, List.map_append]

theorem gapB_shL (δ : ℕ) (L : Item d) (w : WWord d) :
    gapB (shI δ L) (.wd (shW δ w)) = gapB L (.wd w) := gapB_sh δ L (.wd w)

theorem gapB_shR (δ : ℕ) (w : WWord d) (R : Item d) :
    gapB (.wd (shW δ w)) (shI δ R) = gapB (.wd w) R := gapB_sh δ (.wd w) R

theorem gapB_le (L : Item d) (w : WWord d) : gapB L (.wd w) ≤ w.s := by
  unfold gapB; simp [Item.lo]

theorem tpNew_sh (δ : ℕ) (w : WWord d) (R : Item d) (r : Rec d) (hR : 1 ≤ R.lo) :
    tpNew (shW δ w) (shI δ R) (shR δ r) = (tpNew w R r).map (shI δ) := by
  rcases R with ⟨a', b', att'⟩ | ⟨xr, xst, xm⟩
  · simp only [Item.lo] at hR
    simp only [tpNew, shI, shR, Item.lo, Option.map_some, List.map_cons, Option.some.injEq,
      Item.ob.injEq, true_and, List.cons.injEq, and_true]
    simp only [Nat.sub_add_comm hR]
  · cases xst <;> simp only [tpNew, shI, shW, shSt, Option.map_some, Option.map_none,
      shR_absorb] <;> rfl

theorem tmNew_sh (δ : ℕ) (L : Item d) (r : Rec d) (p : ℕ) (hp : 1 ≤ p) :
    tmNew (shI δ L) (shR δ r) (p + δ) = (tmNew L r p).map (shI δ) := by
  rcases L with ⟨a, b, att⟩ | x
  · simp [tmNew, shI, shR, List.map_append, Nat.add_right_comm _ δ 1]
  · simp only [tmNew, shI, shW_st, shSt_unf]
    split_ifs
    · have : p + δ - 1 = p - 1 + δ := by omega
      simp only [Option.map_some, shI, shW, shSt, this, shR_absorb]
      rfl
    · rfl

theorem nwPair_sh (δ g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (r : Rec d)
    (sides : List (Side d)) (rl rr : Option (ℕ × ℕ)) (E : List (Ev d)) (hg : 1 ≤ g)
    (hl : ∀ p b, rl = some (p, b) → b + gapB L (.wd w) ≤ p) (hR : 1 ≤ R.lo) :
    nwPair g (shI δ L) (shW δ w) (shI δ R) (shR δ r) (sides.map (shS δ)) (rl.map (shP δ))
      (rr.map (shP δ)) E = (nwPair g L w R r sides rl rr E).map (shI δ) := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;>
    simp only [nwPair, Option.map_none, Option.map_some, shP, gapB_shL, gapB_shR]
  · have := pairNew_sh δ L w R r sides .none .none hR
    simpa [shO] using this
  · rw [decRun_sh δ g q b' _ _ e hg (by simp)]
    cases decRun g q b' (gapB (Item.wd w) R) Dir.R e with
    | none => rfl
    | some oR =>
      simp only [Option.map_some, Option.bind_some]
      have := pairNew_sh δ L w R r sides .none oR hR
      simpa [shO] using this
  · rw [decRun_sh δ g p b _ _ e hg (fun _ => hl p b rfl)]
    cases decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => rfl
    | some oL =>
      simp only [Option.map_some, Option.bind_some]
      have := pairNew_sh δ L w R r sides oL .none hR
      simpa [shO] using this
  · rw [decRun_sh δ g p b _ _ e hg (fun _ => hl p b rfl), decRun_sh δ g q b' _ _ e' hg (by simp)]
    cases decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => rfl
    | some oL =>
      cases decRun g q b' (gapB (Item.wd w) R) Dir.R e' with
      | none => rfl
      | some oR =>
        simp only [Option.map_some, Option.bind_some]
        exact pairNew_sh δ L w R r sides oL oR hR

/-- Positional side conditions of a decoded branch. -/
def BrOK (w : WWord d) : Br d → Prop
  | .pair _ _ _ rl _ _ => ∀ p b, rl = some (p, b) → b + w.s ≤ p
  | .tm _ p => 1 ≤ p
  | _ => True

theorem chBr_ok {w : WWord d} {es : List (Ev d)} {p : ℕ} {E : List (Ev d)} {br : Br d}
    (h : chBr w es p E = some br) (hp : w.s ≤ p) (h1 : 1 ≤ w.s) : BrOK w br := by
  match E, h with
  | [.sM], h => simp only [chBr, Option.some.injEq] at h; subst h; trivial
  | .sD sl bk fw :: E', h =>
    rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
    · simp only [chBr, Option.some.injEq] at h; subst h
      intro p' b' hpb
      simp only [sdRuns, Option.some.injEq, Prod.mk.injEq] at hpb
      omega
    · simp only [chBr, Option.some.injEq] at h; subst h
      intro p' b' hpb
      cases bk <;> simp [sdRuns] at hpb
      omega
    · cases E' with
      | nil => simp only [chBr, Option.some.injEq] at h; subst h; trivial
      | cons _ _ => simp [chBr] at h
  | [.sTp], h => simp only [chBr, Option.some.injEq] at h; subst h; trivial
  | [.sTm], h => simp only [chBr, Option.some.injEq] at h; subst h; exact le_trans h1 hp

theorem brOf_ok {w : WWord d} {E : List (Ev d)} {br : Br d} (h : brOf w E = some br)
    (h1 : 1 ≤ w.s) (hw : w.StPos) : BrOK w br := by
  rcases w with ⟨r, st, mk⟩
  cases mk <;> rcases st with x | ⟨i, _ | _⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  all_goals simp only [WWord.StPos] at hw
  all_goals unfold brOf at h
  all_goals split at h
  all_goals (try simp only [reduceCtorEq, WSt.U1.injEq, WSt.U2.injEq, WSt.U3.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_true, true_and, and_false] at *)
  all_goals (try subst_vars)
  all_goals first
    | (simp at h; done)
    | (exact chBr_ok h hw.1 h1)
    | (simp only [Option.some.injEq] at h; subst h; simp [BrOK]; done)
    | (simp only [Option.some.injEq] at h; subst h; simp [BrOK]; omega)
    | (subst h; simp [BrOK]; done)
    | (subst h; simp [BrOK]; omega)

/-- **Covariance of the new item.** -/
theorem nw_sh (δ g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (E : List (Ev d)) (hg : 1 ≤ g)
    (h1 : 1 ≤ w.s) (hw : w.StPos) (hR : 1 ≤ R.lo) :
    nw g (shI δ L) (shW δ w) (shI δ R) E = (nw g L w R E).map (shI δ) := by
  unfold nw
  rw [brOf_sh]
  cases h : brOf w E with
  | none => rfl
  | some br =>
    have hok := brOf_ok h h1 hw
    simp only [Option.map_some, Option.bind_some]
    cases br with
    | fin es wi st mk =>
      simp only [shBr, nwBr, evR_sh, Option.map_some]
      rfl
    | pair es wi sides rl rr E' =>
      simp only [nwBr, shBr, evR_sh]
      exact nwPair_sh δ g L w R _ sides rl rr E' hg
        (fun p b hpb => le_trans (Nat.add_le_add_left (gapB_le L w) b) (hok p b hpb)) hR
    | tp es =>
      simp only [nwBr, shBr, gapB_shR]
      split_ifs
      · rw [show evR (shW δ w) es [] = shR δ (evR w es []) by
          simpa using evR_sh δ w es []]
        exact tpNew_sh δ w R _ hR
      · rfl
    | tm es p =>
      simp only [nwBr, shBr, gapB_shL]
      split_ifs
      · rw [show evR (shW δ w) es [] = shR δ (evR w es []) by
          simpa using evR_sh δ w es []]
        exact tmNew_sh δ L _ p hok
      · rfl

/-! ## 8. Independence, gap pinning, and the key of the new item -/

theorem decRun_val {g p b n n' : ℕ} {dir : Dir} {e : Ev d} {o o' : ROut d}
    (h : decRun g p b n dir e = some o) (h' : decRun g p b n' dir e = some o') : o = o' := by
  cases e <;> simp only [decRun] at h h' <;> (try split_ifs at h h') <;>
    simp_all

theorem attNew_indL (L L' : Item d) (r : Rec d) (R : Item d) (jR : Bool) :
    attNew L r R false jR = attNew L' r R false jR := by
  rcases L with ⟨a, b, att⟩ | x <;> rcases L' with ⟨a₂, b₂, att₂⟩ | x₂ <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;> rfl

theorem attNew_indR (L : Item d) (r : Rec d) (R R' : Item d) (jL : Bool) :
    attNew L r R jL false = attNew L r R' jL false := by
  rcases L with ⟨a, b, att⟩ | x <;> rcases jL with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y <;> rcases R' with ⟨a₂, b₂, att₂⟩ | y₂ <;> rfl

theorem clNew_indL (L L' : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jR : Bool)
    (R : Item d) : clNew L r mk sides false jR R = clNew L' r mk sides false jR R := by
  simp only [clNew, jw, jo, Bool.false_eq_true, if_false, Bool.false_and, Bool.false_or,
    Option.any_none, Option.map_none, Option.getD_none, attNew_indL L L']

theorem clNew_indR (L : Item d) (r : Rec d) (mk : Bool) (sides : List (Side d)) (jL : Bool)
    (R R' : Item d) : clNew L r mk sides jL false R = clNew L r mk sides jL false R' := by
  simp only [clNew, jw, jo, Bool.false_eq_true, if_false, Bool.false_and, Bool.or_false,
    Option.any_none, Option.map_none, Option.getD_none, Option.bind_none, (attNew_indR L · R R')]

theorem clNew_ind {L L' : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)} {jL jR : Bool}
    {R R' : Item d} (hL : jL = true → L = L') (hR : jR = true → R = R') :
    clNew L r mk sides jL jR R = clNew L' r mk sides jL jR R' := by
  rcases jL with _ | _ <;> rcases jR with _ | _
  · rw [clNew_indL L L', clNew_indR L' r mk sides false R R']
  · rw [hR rfl, clNew_indL L L']
  · rw [hL rfl, clNew_indR L' r mk sides true R R']
  · rw [hL rfl, hR rfl]

theorem nwPair_ind {g : ℕ} {L L' : Item d} {w : WWord d} {R R' : Item d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {E : List (Ev d)} {X X' : Item d}
    (h : nwPair g L w R r sides rl rr E = some X) (h' : nwPair g L' w R' r sides rl rr E = some X')
    (hL : jLE E = true → L = L') (hR : jRE E = true → R = R') : X = X' := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;> simp only [nwPair] at h h' <;>
    (try simp at h)
  · simp only [pairNew] at h h'
    rw [clNew_ind (L' := L') (R' := R') (by simp [applyRun_j, isExh])
      (by simp [applyRun_j, isExh])] at h
    rw [h] at h'; exact Option.some.inj h'
  · cases hd : decRun g q b' (gapB (Item.wd w) R) Dir.R e with
    | none => simp [hd] at h
    | some oR =>
      cases hd' : decRun g q b' (gapB (Item.wd w) R') Dir.R e with
      | none => simp [hd'] at h'
      | some oR' =>
        have := decRun_val hd hd'; subst this
        simp only [hd, hd', Option.bind_some, pairNew] at h h'
        obtain ⟨h1, h2⟩ := decRun_R hd
        rw [clNew_ind (L' := L') (R' := R') (by simp [applyRun_j, isExh])
          (fun hj => hR (by simpa [jRE, h1, applyRun_j] using hj))] at h
        rw [h] at h'; exact Option.some.inj h'
  · cases hd : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => simp [hd] at h
    | some oL =>
      cases hd' : decRun g p b (gapB L' (Item.wd w)) Dir.L e with
      | none => simp [hd'] at h'
      | some oL' =>
        have := decRun_val hd hd'; subst this
        simp only [hd, hd', Option.bind_some, pairNew] at h h'
        obtain ⟨h1, h2⟩ := decRun_L hd
        rw [clNew_ind (L' := L') (R' := R') (fun hj => hL (by simpa [jLE, h1, applyRun_j] using hj))
          (by simp [applyRun_j, isExh])] at h
        rw [h] at h'; exact Option.some.inj h'
  · cases hd : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => simp [hd] at h
    | some oL =>
    cases hd2 : decRun g q b' (gapB (Item.wd w) R) Dir.R e' with
    | none => simp [hd, hd2] at h
    | some oR =>
    cases hd' : decRun g p b (gapB L' (Item.wd w)) Dir.L e with
    | none => simp [hd'] at h'
    | some oL' =>
    cases hd2' : decRun g q b' (gapB (Item.wd w) R') Dir.R e' with
    | none => simp [hd', hd2'] at h'
    | some oR' =>
      have := decRun_val hd hd'; subst this
      have := decRun_val hd2 hd2'; subst this
      simp only [hd, hd', hd2, hd2', Option.bind_some, pairNew] at h h'
      obtain ⟨h1, h2⟩ := decRun_L hd
      obtain ⟨h1', h2'⟩ := decRun_R hd2
      rw [clNew_ind (L' := L') (R' := R')
        (fun hj => hL (by simpa [jLE, h1, h2', applyRun_j] using hj))
        (fun hj => hR (by simpa [jRE, h1', h2, applyRun_j] using hj))] at h
      rw [h] at h'; exact Option.some.inj h'

/-- **Independence of the new item from unjoined neighbours.** -/
theorem nw_ind {g : ℕ} {L L' : Item d} {w : WWord d} {R R' : Item d} {E : List (Ev d)}
    {X X' : Item d} (h : nw g L w R E = some X) (h' : nw g L' w R' E = some X')
    (hL : jLE E = true → L = L') (hR : jRE E = true → R = R') : X = X' := by
  unfold nw at h h'
  cases hb : brOf w E with
  | none => simp [hb] at h
  | some br =>
    obtain ⟨hE, hc⟩ := brOf_spec hb
    subst hE
    simp only [hb, Option.bind_some] at h h'
    cases br with
    | fin es wi st mk => simp only [nwBr, Option.some.injEq] at h h'; rw [← h, ← h']
    | pair es wi sides rl rr E' =>
      simp only [brPre] at hc
      simp only [nwBr] at h h'
      simp only [brEvs, jLE_clean hc, jRE_clean hc] at hL hR
      exact nwPair_ind h h' hL hR
    | tp es =>
      simp only [brPre] at hc
      simp only [brEvs, jRE_clean hc] at hR
      have hRR := hR (by simp [jRE, isJR])
      subst hRR
      simp only [nwBr] at h h'
      split_ifs at h h' <;> simp_all
    | tm es p =>
      simp only [brPre] at hc
      simp only [brEvs, jLE_clean hc] at hL
      have hLL := hL (by simp [jLE, isJL])
      subst hLL
      simp only [nwBr] at h h'
      split_ifs at h h' <;> simp_all

theorem decRun_gapL {g p b n : ℕ} {e : Ev d} {o : ROut d} (h : decRun g p b n .L e = some o)
    (hj : isJL e = true) : ∃ a, g ≤ b + n ∧ a = b + n - g ∧ e = .exh .L a := by
  cases e with
  | exh dir' a =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, h3⟩ := h1; exact ⟨a, h2, h3, rfl⟩
  | succ dir' a ℓ =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1; simp [isJL] at hj
  | _ => simp [decRun] at h

theorem decRun_gapR {g p b n : ℕ} {e : Ev d} {o : ROut d} (h : decRun g p b n .R e = some o)
    (hj : isJR e = true) : ∃ a, g ≤ b + n ∧ a = b + n - g ∧ e = .exh .R a := by
  cases e with
  | exh dir' a =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, h2, h3⟩ := h1; exact ⟨a, h2, h3, rfl⟩
  | succ dir' a ℓ =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1; simp [isJR] at hj
  | _ => simp [decRun] at h

theorem nwPair_pin {g δ : ℕ} {L₁ L₂ : Item d} {w : WWord d} {R₁ R₂ : Item d} {r r' : Rec d}
    {sides sides' : List (Side d)} {rl rr : Option (ℕ × ℕ)} {E : List (Ev d)} {X₁ X₂ : Item d}
    (h₁ : nwPair g L₁ w R₁ r sides rl rr E = some X₁)
    (h₂ : nwPair g L₂ (shW δ w) R₂ r' sides' (rl.map (shP δ)) (rr.map (shP δ)) E = some X₂) :
    (jLE E = true → gapB L₁ (.wd w) = gapB L₂ (.wd (shW δ w))) ∧
      (jRE E = true → gapB (.wd w) R₁ = gapB (.wd (shW δ w)) R₂) := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;>
    simp only [nwPair, Option.map_none, Option.map_some, shP] at h₁ h₂ <;> (try simp at h₁)
  · simp [jLE, jRE]
  · obtain ⟨oR, hd, -⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨oR', hd', -⟩ := Option.bind_eq_some_iff.mp h₂
    obtain ⟨-, hl⟩ := decRun_R hd
    refine ⟨fun hj => by simp [jLE, hl] at hj, fun hj => ?_⟩
    have hj' : isJR e = true := by simpa [jRE] using hj
    obtain ⟨a, h1, h2, he1⟩ := decRun_gapR hd hj'
    obtain ⟨a', h1', h2', he⟩ := decRun_gapR hd' hj'
    rw [he] at he1; cases he1
    omega
  · obtain ⟨oL, hd, -⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨oL', hd', -⟩ := Option.bind_eq_some_iff.mp h₂
    obtain ⟨-, hr⟩ := decRun_L hd
    refine ⟨fun hj => ?_, fun hj => by simp [jRE, hr] at hj⟩
    have hj' : isJL e = true := by simpa [jLE] using hj
    obtain ⟨a, h1, h2, he1⟩ := decRun_gapL hd hj'
    obtain ⟨a', h1', h2', he⟩ := decRun_gapL hd' hj'
    rw [he] at he1; cases he1
    omega
  · obtain ⟨oL, hd, h₁'⟩ := Option.bind_eq_some_iff.mp h₁
    obtain ⟨oR, hd2, -⟩ := Option.bind_eq_some_iff.mp h₁'
    obtain ⟨oL', hd', h₂'⟩ := Option.bind_eq_some_iff.mp h₂
    obtain ⟨oR', hd2', -⟩ := Option.bind_eq_some_iff.mp h₂'
    obtain ⟨-, hr⟩ := decRun_L hd
    obtain ⟨-, hl⟩ := decRun_R hd2
    refine ⟨fun hj => ?_, fun hj => ?_⟩
    · have hj' : isJL e = true := by simpa [jLE, hl] using hj
      obtain ⟨a, h1, h2, he1⟩ := decRun_gapL hd hj'
      obtain ⟨a', h1', h2', he⟩ := decRun_gapL hd' hj'
      rw [he] at he1; cases he1
      omega
    · have hj' : isJR e' = true := by simpa [jRE, hr] using hj
      obtain ⟨a, h1, h2, he1⟩ := decRun_gapR hd2 hj'
      obtain ⟨a', h1', h2', he⟩ := decRun_gapR hd2' hj'
      rw [he] at he1; cases he1
      omega

/-- **Gap pinning**: the joining events fix the gaps to the joined neighbours. -/
theorem nw_pin {g δ : ℕ} {L₁ L₂ : Item d} {w : WWord d} {R₁ R₂ : Item d} {E : List (Ev d)}
    {X₁ X₂ : Item d} (h₁ : nw g L₁ w R₁ E = some X₁) (h₂ : nw g L₂ (shW δ w) R₂ E = some X₂) :
    (jLE E = true → gapB L₁ (.wd w) = gapB L₂ (.wd (shW δ w))) ∧
      (jRE E = true → gapB (.wd w) R₁ = gapB (.wd (shW δ w)) R₂) := by
  unfold nw at h₁ h₂
  rw [brOf_sh] at h₂
  cases hb : brOf w E with
  | none => simp [hb] at h₁
  | some br =>
    obtain ⟨hE, hc⟩ := brOf_spec hb
    subst hE
    simp only [hb, Option.bind_some, Option.map_some] at h₁ h₂
    cases br with
    | fin es wi st mk =>
      simp only [brPre] at hc
      simp [brEvs, jLE_of_clean hc, jRE_of_clean hc]
    | pair es wi sides rl rr E' =>
      simp only [brPre] at hc
      simp only [nwBr, shBr] at h₁ h₂
      simp only [brEvs, jLE_clean hc, jRE_clean hc]
      exact nwPair_pin h₁ h₂
    | tp es =>
      simp only [brPre] at hc
      simp only [nwBr, shBr] at h₁ h₂
      simp only [brEvs, jLE_clean hc, jRE_clean hc]
      split_ifs at h₁ h₂ with e1 e2
      · simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR]
        exact ⟨fun h => by simp at h, fun _ => by rw [e1, e2]⟩
      all_goals simp at h₁ h₂
    | tm es p =>
      simp only [brPre] at hc
      simp only [nwBr, shBr] at h₁ h₂
      simp only [brEvs, jLE_clean hc, jRE_clean hc]
      split_ifs at h₁ h₂ with e1 e2
      · simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR]
        exact ⟨fun _ => by rw [e1, e2], fun h => by simp at h⟩
      all_goals simp at h₁ h₂

/-! ## 8b. The key of the new item -/

def isOb : Item d → Bool
  | .ob .. => true
  | .wd _ => false

def attOf : Item d → List (Rec d)
  | .ob _ _ att => att
  | .wd _ => []

def Nof : Item d → ℕ
  | .wd x => x.N
  | .ob .. => 0

/-- The absorbed history of a joined neighbour word (with its marker). -/
def absPart (dir : Dir) : Item d → List (Ev d)
  | .wd x => .absorb dir x.hist.length :: x.hist
  | .ob .. => []

/-- The tail of a stage block after its core events. -/
def tailJ (jL jR : Bool) (L R : Item d) : List (Ev d) :=
  (if jR then absPart .R R else []) ++ (if jL then absPart .L L else []) ++
    (if jL && isOb L then [.attach .L] else []) ++ (if jR && isOb R then [.attach .R] else [])

/-- The key facts about a new item with core history `H`. -/
def KeyOK (jL jR : Bool) (L R : Item d) (H : List (Ev d)) (n : ℕ) (X : Item d) : Prop :=
  isOb X = (jL && isOb L || jR && isOb R) ∧
  (∀ x, X = .wd x → x.hist = H ++ tailJ jL jR L R ∧
      x.N = n + (if jR then Nof R else 0) + (if jL then Nof L else 0)) ∧
  (∀ a b att, X = .ob a b att → ∃ p : Rec d,
      att = (if jL then attOf L else []) ++ p :: (if jR then attOf R else []) ∧
      p.hist = H ++ tailJ jL jR L R)

theorem clNew_key {L : Item d} {r : Rec d} {mk : Bool} {sides : List (Side d)} {jL jR : Bool}
    {R : Item d} {X : Item d} (h : clNew L r mk sides jL jR R = some X) :
    KeyOK jL jR L R r.hist r.N X := by
  rcases jL with _ | _ <;> rcases L with ⟨a, b, att⟩ | x <;> rcases jR with _ | _ <;>
    rcases R with ⟨a', b', att'⟩ | y
  all_goals simp only [clNew, jw, jo, attNew, Bool.false_eq_true, if_false, if_true, Option.any_none,
      Option.any_some, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      Option.bind_none, Option.bind_some, Bool.or_false, Bool.false_or, Bool.and_false,
      Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_true, Bool.true_or] at h
  all_goals (try split_ifs at h)
  all_goals (try simp only [Option.some.injEq, reduceCtorEq] at h)
  all_goals (first
    | (obtain ⟨st, -, rfl⟩ := Option.map_eq_some_iff.mp h)
    | subst h
    | simp at h)
  all_goals simp [KeyOK, isOb, tailJ, absPart, attOf, Nof, Rec.absorb, List.append_assoc]
  all_goals omega

theorem decRun_inv {g p b n : ℕ} {dir : Dir} {e : Ev d} {o : ROut d}
    (h : decRun g p b n dir e = some o) : runEv dir o = [e] := by
  cases e with
  | succ dir' a ℓ =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -⟩ := h1; simp only [Option.some.injEq] at h; subst h; rfl
  | exh dir' a =>
    simp only [decRun] at h
    split_ifs at h with h1
    · obtain ⟨rfl, -, -⟩ := h1; simp only [Option.some.injEq] at h; subst h; rfl
  | _ => simp [decRun] at h

theorem applyRun_hist (dir : Dir) (r : Rec d) (sides : List (Side d)) (o : ROut d) :
    (applyRun dir r sides o).1.hist = r.hist ++ runEv dir o ∧
      (applyRun dir r sides o).1.N = r.N := by
  cases o <;> simp [applyRun, succRec, runEv]

theorem pairNew_key {L : Item d} {w : WWord d} {R : Item d} {r : Rec d} {sides : List (Side d)}
    {oL oR : ROut d} {X : Item d} (h : pairNew L w R r sides oL oR = some X) :
    KeyOK (isExh oL) (isExh oR) L R (r.hist ++ runEv .L oL ++ runEv .R oR) r.N X := by
  simp only [pairNew, applyRun_j] at h
  have := clNew_key h
  simp only [(applyRun_hist _ _ _ _).1, (applyRun_hist _ _ _ _).2, List.append_assoc] at this ⊢
  exact this

def isRun : Ev d → Bool
  | .succ .. => true
  | .exh .. => true
  | _ => false

theorem decRun_isRun {g p b n : ℕ} {dir : Dir} {e : Ev d} {o : ROut d}
    (h : decRun g p b n dir e = some o) : isRun e = true := by
  cases e <;> simp_all [decRun, isRun]

theorem nwPair_key {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {r : Rec d}
    {sides : List (Side d)} {rl rr : Option (ℕ × ℕ)} {E : List (Ev d)} {X : Item d}
    (h : nwPair g L w R r sides rl rr E = some X) :
    KeyOK (jLE E) (jRE E) L R (r.hist ++ E) r.N X ∧ ∀ e ∈ E, isRun e = true := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;> simp only [nwPair] at h <;> (try simp at h)
  · have := pairNew_key h
    refine ⟨?_, by simp⟩
    simpa [isExh, runEv, jLE, jRE] using this
  · obtain ⟨oR, hd, h'⟩ := Option.bind_eq_some_iff.mp h
    have := pairNew_key h'
    obtain ⟨h1, h2⟩ := decRun_R hd
    refine ⟨?_, fun x hx => by simp at hx; subst hx; exact decRun_isRun hd⟩
    have hj1 : jLE [e] = isExh (ROut.none : ROut d) := by simp [jLE, h2, isExh]
    have hj2 : jRE [e] = isExh oR := by simp [jRE, h1]
    have hh : r.hist ++ [e] = r.hist ++ runEv .L (ROut.none : ROut d) ++ runEv .R oR := by
      rw [decRun_inv hd, show runEv Dir.L (ROut.none : ROut d) = [] from rfl, List.append_nil]
    rw [hj1, hj2, hh]; exact this
  · obtain ⟨oL, hd, h'⟩ := Option.bind_eq_some_iff.mp h
    have := pairNew_key h'
    obtain ⟨h1, h2⟩ := decRun_L hd
    refine ⟨?_, fun x hx => by simp at hx; subst hx; exact decRun_isRun hd⟩
    have hj1 : jLE [e] = isExh oL := by simp [jLE, h1]
    have hj2 : jRE [e] = isExh (ROut.none : ROut d) := by simp [jRE, h2, isExh]
    have hh : r.hist ++ [e] = r.hist ++ runEv .L oL ++ runEv .R (ROut.none : ROut d) := by
      rw [decRun_inv hd, show runEv Dir.R (ROut.none : ROut d) = [] from rfl, List.append_nil]
    rw [hj1, hj2, hh]; exact this
  · obtain ⟨oL, hd, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨oR, hd2, h''⟩ := Option.bind_eq_some_iff.mp h'
    have := pairNew_key h''
    obtain ⟨h1, h2⟩ := decRun_L hd
    obtain ⟨h1', h2'⟩ := decRun_R hd2
    refine ⟨?_, fun x hx => ?_⟩
    · have hj1 : jLE [e, e'] = isExh oL := by simp [jLE, h1, h2']
      have hj2 : jRE [e, e'] = isExh oR := by simp [jRE, h1', h2]
      have hh : r.hist ++ [e, e'] = r.hist ++ runEv .L oL ++ runEv .R oR := by
        simp [decRun_inv hd, decRun_inv hd2]
      rw [hj1, hj2, hh]; exact this
    · simp at hx
      rcases hx with rfl | rfl
      · exact decRun_isRun hd
      · exact decRun_isRun hd2

def isRow : Ev d → Bool
  | .rowA | .rowB0 | .rowB1 .. | .rowB2 | .rowB3 | .rowC0 | .rowC1 .. | .rowC2 _ | .rowC3 ..
  | .rowC4 | .rowD1 _ | .rowD2 | .rowE1 _ | .rowE2 => true
  | _ => false

def isChain : Ev d → Bool
  | .sM | .sD .. | .sTp | .sTm => true
  | _ => false

/-- Core events after the row event: chain and run events. -/
def isCR (e : Ev d) : Bool := isChain e || isRun e

/-- The core shape of a stage's events: a row event followed by chain/run events. -/
def CoreShape (E : List (Ev d)) : Prop := ∃ r t, E = r :: t ∧ isRow r = true ∧ ∀ e ∈ t, isCR e = true

theorem chBr_pre {w : WWord d} {es : List (Ev d)} {p : ℕ} {E : List (Ev d)} {br : Br d}
    (h : chBr w es p E = some br) :
    brPre br = es ∨ ∃ c, isChain c = true ∧ brPre br = es ++ [c] := by
  match E, h with
  | [.sM], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact Or.inr ⟨.sM, rfl, rfl⟩
  | .sD sl bk fw :: E', h =>
    rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
    · simp only [chBr, Option.some.injEq] at h; subst h
      exact Or.inr ⟨_, rfl, rfl⟩
    · simp only [chBr, Option.some.injEq] at h; subst h
      exact Or.inr ⟨_, rfl, rfl⟩
    · cases E' with
      | nil =>
        simp only [chBr, Option.some.injEq] at h; subst h
        exact Or.inr ⟨_, rfl, rfl⟩
      | cons _ _ => simp [chBr] at h
  | [.sTp], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact Or.inl rfl
  | [.sTm], h =>
    simp only [chBr, Option.some.injEq] at h; subst h
    exact Or.inl rfl

/-- The row/chain part of a decoded branch is a row event, possibly followed by a chain event. -/
theorem brOf_pre {w : WWord d} {E : List (Ev d)} {br : Br d} (h : brOf w E = some br) :
    ∃ r, isRow r = true ∧ (brPre br = [r] ∨ ∃ c, isChain c = true ∧ brPre br = [r, c]) := by
  rcases w with ⟨rr, st, mk⟩
  cases mk <;> rcases st with x | ⟨i, _ | _⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  all_goals unfold brOf at h
  all_goals split at h
  all_goals (try simp only [reduceCtorEq, WSt.U1.injEq, WSt.U2.injEq, WSt.U3.injEq,
    Bool.false_eq_true, Bool.true_eq_false, and_true, true_and, and_false] at *)
  all_goals (try subst_vars)
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h
       exact ⟨_, rfl, Or.inl rfl⟩)
    | (rcases chBr_pre h with h1 | ⟨c, hc, h1⟩
       · exact ⟨_, rfl, Or.inl h1⟩
       · exact ⟨_, rfl, Or.inr ⟨c, hc, h1⟩⟩)

/-- **The key of the new item and the core shape of its events.** -/
theorem nw_key {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {E : List (Ev d)} {X : Item d}
    (h : nw g L w R E = some X) :
    KeyOK (jLE E) (jRE E) L R (w.hist ++ E) w.N X ∧ CoreShape E := by
  unfold nw at h
  cases hb : brOf w E with
  | none => simp [hb] at h
  | some br =>
    obtain ⟨hE, hc⟩ := brOf_spec hb
    obtain ⟨r0, hr0, hpre⟩ := brOf_pre hb
    subst hE
    simp only [hb, Option.bind_some] at h
    cases br with
    | fin es wi st mk =>
      simp only [brPre] at hc hpre
      simp only [nwBr, Option.some.injEq] at h
      subst h
      refine ⟨?_, ?_⟩
      · simp only [brEvs, jLE_of_clean hc, jRE_of_clean hc]
        refine ⟨rfl, fun x hx => ?_, fun a b att hx => by simp at hx⟩
        simp only [Item.wd.injEq] at hx; subst hx
        simp [tailJ, evR]
      · rcases hpre with rfl | ⟨c, hcc, rfl⟩
        · exact ⟨r0, [], rfl, hr0, by simp⟩
        · refine ⟨r0, [c], rfl, hr0, fun e he => ?_⟩
          simp only [List.mem_singleton] at he; subst he
          rw [isCR, hcc, Bool.true_or]
    | pair es wi sides rl rr E' =>
      simp only [brPre] at hc hpre
      simp only [nwBr] at h
      obtain ⟨hk, hrun⟩ := nwPair_key h
      refine ⟨?_, ?_⟩
      · simp only [brEvs, jLE_clean hc, jRE_clean hc]
        simpa [evR, List.append_assoc] using hk
      · rcases hpre with rfl | ⟨c, hcc, rfl⟩
        · exact ⟨r0, E', rfl, hr0, fun e he => by simp [isCR, hrun e he]⟩
        · refine ⟨r0, c :: E', by simp [brEvs], hr0, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | he
          · rw [isCR, hcc, Bool.true_or]
          · simp [isCR, hrun e he]
    | tp es =>
      simp only [brPre] at hc hpre
      simp only [nwBr] at h
      split_ifs at h
      refine ⟨?_, ?_⟩
      · simp only [brEvs, jLE_clean hc, jRE_clean hc]
        simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR, Bool.or_false]
        rcases R with ⟨a', b', att'⟩ | ⟨xr, xst, xm⟩
        · simp only [tpNew, Option.some.injEq] at h; subst h
          refine ⟨rfl, fun x hx => by simp at hx, fun a b att hx => ?_⟩
          simp only [Item.ob.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          simp only [attOf, if_true, Bool.false_eq_true, if_false, List.nil_append]
          exact ⟨_, rfl, by simp [tailJ, isOb, absPart, evR, List.append_assoc]⟩
        · cases xst
          all_goals simp only [tpNew] at h
          all_goals first
            | (simp at h; done)
            | (simp only [Option.some.injEq] at h; subst h
               exact ⟨rfl, fun x hx => by
                 simp only [Item.wd.injEq] at hx; subst hx
                 simp [tailJ, isOb, absPart, evR, Rec.absorb, Nof, List.append_assoc],
                 fun a b att hx => by simp at hx⟩)
      · rcases hpre with rfl | ⟨c, hcc, h2⟩
        · exact ⟨r0, [.sTp], by simp [brEvs], hr0, by simp [isCR, isChain]⟩
        · subst h2
          refine ⟨r0, [c, .sTp], by simp [brEvs], hr0, fun e he => ?_⟩
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rw [isCR, hcc, Bool.true_or]
          · rfl
    | tm es p =>
      simp only [brPre] at hc hpre
      simp only [nwBr] at h
      split_ifs at h
      refine ⟨?_, ?_⟩
      · simp only [brEvs, jLE_clean hc, jRE_clean hc]
        simp only [jLE, jRE, List.any_cons, List.any_nil, isJL, isJR, Bool.or_false]
        rcases L with ⟨a, b, att⟩ | ⟨xr, xst, xm⟩
        · simp only [tmNew, Option.some.injEq] at h; subst h
          refine ⟨rfl, fun x hx => by simp at hx, fun a' b' att' hx => ?_⟩
          simp only [Item.ob.injEq] at hx
          obtain ⟨rfl, rfl, rfl⟩ := hx
          simp only [attOf, if_true, Bool.false_eq_true, if_false, List.append_nil]
          exact ⟨_, rfl, by simp [tailJ, isOb, absPart, evR, List.append_assoc]⟩
        · revert h
          simp only [tmNew]
          split_ifs
          · intro h
            simp only [Option.some.injEq] at h; subst h
            exact ⟨rfl, fun x hx => by
              simp only [Item.wd.injEq] at hx; subst hx
              simp [tailJ, isOb, absPart, evR, Rec.absorb, Nof, List.append_assoc],
              fun a b att hx => by simp at hx⟩
          · intro h; simp at h
      · rcases hpre with rfl | ⟨c, hcc, h2⟩
        · exact ⟨r0, [.sTm], by simp [brEvs], hr0, by simp [isCR, isChain]⟩
        · subst h2
          refine ⟨r0, [c, .sTm], by simp [brEvs], hr0, fun e he => ?_⟩
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl
          · rw [isCR, hcc, Bool.true_or]
          · rfl

/-! ## 8c. Histories as sequences of blocks (the parser) -/

/-- Skip the core events of a block: the row event and the following chain/run events. -/
def skipCore : List (Ev d) → Option (List (Ev d))
  | r :: t => if isRow r then some (t.dropWhile isCR) else none
  | [] => none

def dropAtt : List (Ev d) → List (Ev d)
  | .attach _ :: t => dropAtt t
  | l => l

def dropAbs (dir : Dir) : List (Ev d) → List (Ev d)
  | .absorb dir' n :: t => if dir' = dir then t.drop n else .absorb dir' n :: t
  | l => l

/-- Skip the tail of a block: an absorbed right history, an absorbed left history, markers. -/
def skipTail (t : List (Ev d)) : List (Ev d) := dropAtt (dropAbs .L (dropAbs .R t))

/-- Skip one block. -/
def skip1 (h : List (Ev d)) : Option (List (Ev d)) := (skipCore h).map skipTail

def RowHd (l : List (Ev d)) : Prop := l = [] ∨ ∃ e t, l = e :: t ∧ isRow e = true

/-- A block: it starts with a row event and the parser skips exactly it. -/
def Blk (B : List (Ev d)) : Prop :=
  (∃ e t, B = e :: t ∧ isRow e = true) ∧ ∀ rest, RowHd rest → skip1 (B ++ rest) = some rest

/-- A valid history: a concatenation of blocks. -/
def VH (h : List (Ev d)) : Prop := ∃ bs : List (List (Ev d)), (∀ B ∈ bs, Blk B) ∧ h = bs.flatten

theorem flatten_rowHd : ∀ (bs : List (List (Ev d))), (∀ B ∈ bs, Blk B) → RowHd bs.flatten
  | [], _ => Or.inl rfl
  | B :: bs, h => by
      obtain ⟨⟨e, t, rfl, he⟩, -⟩ := h B List.mem_cons_self
      exact Or.inr ⟨e, t ++ bs.flatten, by simp, he⟩

theorem fact_unique : ∀ (bs bs' : List (List (Ev d))), (∀ B ∈ bs, Blk B) → (∀ B ∈ bs', Blk B) →
    bs.flatten = bs'.flatten → bs = bs'
  | [], [], _, _, _ => rfl
  | [], B :: bs', _, h', heq => by
      obtain ⟨⟨e, t, rfl, -⟩, -⟩ := h' B List.mem_cons_self
      simp at heq
  | B :: bs, [], h, _, heq => by
      obtain ⟨⟨e, t, rfl, -⟩, -⟩ := h B List.mem_cons_self
      simp at heq
  | B :: bs, B' :: bs', h, h', heq => by
      have hB := h B List.mem_cons_self
      have hB' := h' B' List.mem_cons_self
      have hr := flatten_rowHd bs (fun X hX => h X (List.mem_cons_of_mem _ hX))
      have hr' := flatten_rowHd bs' (fun X hX => h' X (List.mem_cons_of_mem _ hX))
      simp only [List.flatten_cons] at heq
      have e1 := hB.2 _ hr
      have e2 := hB'.2 _ hr'
      rw [heq] at e1
      rw [e1] at e2
      have e3 : bs.flatten = bs'.flatten := Option.some.inj e2
      rw [e3] at heq
      have e4 : B = B' := List.append_cancel_right heq
      subst e4
      rw [fact_unique bs bs' (fun X hX => h X (List.mem_cons_of_mem _ hX))
        (fun X hX => h' X (List.mem_cons_of_mem _ hX)) e3]

/-- **The last block of a valid history is unique.** -/
theorem last_block {h₁ h₂ B₁ B₂ : List (Ev d)} (v₁ : VH h₁) (v₂ : VH h₂) (b₁ : Blk B₁)
    (b₂ : Blk B₂) (heq : h₁ ++ B₁ = h₂ ++ B₂) : h₁ = h₂ ∧ B₁ = B₂ := by
  obtain ⟨bs₁, hb₁, rfl⟩ := v₁
  obtain ⟨bs₂, hb₂, rfl⟩ := v₂
  have := fact_unique (bs₁ ++ [B₁]) (bs₂ ++ [B₂])
    (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · exact hb₁ X hX
      · simp at hX; subst hX; exact b₁)
    (fun X hX => by
      rcases List.mem_append.mp hX with hX | hX
      · exact hb₂ X hX
      · simp at hX; subst hX; exact b₂)
    (by simpa using heq)
  obtain ⟨e1, e2⟩ := List.append_inj' this rfl
  subst e1
  exact ⟨rfl, by simpa using e2⟩

theorem VH_nil : VH ([] : List (Ev d)) := ⟨[], by simp, rfl⟩

theorem VH_append {h B : List (Ev d)} (v : VH h) (b : Blk B) : VH (h ++ B) := by
  obtain ⟨bs, hb, rfl⟩ := v
  refine ⟨bs ++ [B], fun X hX => ?_, by simp⟩
  rcases List.mem_append.mp hX with hX | hX
  · exact hb X hX
  · simp at hX; subst hX; exact b

theorem isCR_absorb (dir : Dir) (n : ℕ) : isCR (Ev.absorb dir n : Ev d) = false := rfl
theorem isCR_attach (dir : Dir) : isCR (Ev.attach dir : Ev d) = false := rfl

theorem skipCore_shape {E T : List (Ev d)} (hE : CoreShape E)
    (hT : ∀ e t, T = e :: t → isCR e = false) : skipCore (E ++ T) = some T := by
  obtain ⟨r, t, rfl, hr, ht⟩ := hE
  simp only [List.cons_append, skipCore, hr, if_true, Option.some.injEq]
  rw [List.dropWhile_append_of_pos (fun e he => ht e he)]
  cases T with
  | nil => rfl
  | cons e t' => rw [List.dropWhile_cons_of_neg (by simp [hT e t' rfl])]

theorem row_not_CR {e : Ev d} (h : isRow e = true) : isCR e = false := by
  cases e <;> simp_all [isRow, isCR, isChain, isRun]

theorem tailJ_head (jL jR : Bool) (L R : Item d) (rest : List (Ev d)) (hr : RowHd rest) :
    ∀ e t, tailJ jL jR L R ++ rest = e :: t → isCR e = false := by
  intro e t h
  rcases jL with _ | _ <;> rcases jR with _ | _ <;>
    rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [tailJ, absPart, isOb, if_true, if_false, Bool.false_eq_true, Bool.true_and,
      Bool.false_and, List.nil_append, List.cons_append, List.append_nil] at h
  all_goals first
    | (simp only [List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; rfl)
    | (rcases hr with rfl | ⟨e', t', rfl, he'⟩
       · simp at h
       · simp only [List.cons.injEq] at h; obtain ⟨rfl, -⟩ := h; exact row_not_CR he')

theorem dropAtt_row {rest : List (Ev d)} (hr : RowHd rest) : dropAtt rest = rest := by
  rcases hr with rfl | ⟨e, t, rfl, he⟩
  · rfl
  · cases e <;> simp_all [dropAtt, isRow]

theorem dropAbs_row (dir : Dir) {rest : List (Ev d)} (hr : RowHd rest) : dropAbs dir rest = rest := by
  rcases hr with rfl | ⟨e, t, rfl, he⟩
  · rfl
  · cases e <;> simp_all [dropAbs, isRow]

@[simp] theorem dropAbs_same (dir : Dir) (n : ℕ) (t : List (Ev d)) :
    dropAbs dir (.absorb dir n :: t) = t.drop n := by simp [dropAbs]
@[simp] theorem dropAbs_LR (n : ℕ) (t : List (Ev d)) :
    dropAbs .R (.absorb .L n :: t) = .absorb .L n :: t := by simp [dropAbs]
@[simp] theorem dropAbs_att (dir dir' : Dir) (t : List (Ev d)) :
    dropAbs dir (.attach dir' :: t) = .attach dir' :: t := rfl
@[simp] theorem dropAtt_att (dir : Dir) (t : List (Ev d)) :
    dropAtt (.attach dir :: t) = dropAtt t := rfl

theorem skipTail_tailJ (jL jR : Bool) (L R : Item d) (rest : List (Ev d)) (hr : RowHd rest) :
    skipTail (tailJ jL jR L R ++ rest) = rest := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;>
    rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y <;>
    simp only [skipTail, tailJ, absPart, isOb, if_true, if_false, Bool.false_eq_true,
      Bool.true_and, Bool.false_and, List.nil_append, List.cons_append, List.append_nil,
      List.append_assoc, dropAbs_same, dropAbs_LR, dropAbs_att, dropAtt_att, List.drop_left,
      dropAbs_row _ hr, dropAtt_row hr]

/-- **Stage blocks are blocks.** -/
theorem blk_stage {E : List (Ev d)} (hE : CoreShape E) (jL jR : Bool) (L R : Item d) :
    Blk (E ++ tailJ jL jR L R) := by
  refine ⟨?_, fun rest hr => ?_⟩
  · obtain ⟨r, t, rfl, hr0, -⟩ := hE
    exact ⟨r, t ++ tailJ jL jR L R, rfl, hr0⟩
  · unfold skip1
    rw [List.append_assoc, skipCore_shape hE (tailJ_head jL jR L R rest hr)]
    simp only [Option.map_some, skipTail_tailJ jL jR L R rest hr]

/-- **The core events are determined by the block.** -/
theorem core_unique {E₁ E₂ T₁ T₂ : List (Ev d)} (h₁ : CoreShape E₁) (h₂ : CoreShape E₂)
    (t₁ : ∀ e t, T₁ = e :: t → isCR e = false) (t₂ : ∀ e t, T₂ = e :: t → isCR e = false)
    (heq : E₁ ++ T₁ = E₂ ++ T₂) : E₁ = E₂ ∧ T₁ = T₂ := by
  have e1 := skipCore_shape h₁ t₁
  have e2 := skipCore_shape h₂ t₂
  rw [heq] at e1
  rw [e1] at e2
  have hT : T₁ = T₂ := Option.some.inj e2
  subst hT
  exact ⟨List.append_cancel_right heq, rfl⟩

/-! ## 9. Reachability with step counts and the reduction of Lemma B (injectivity) -/

/-- Reachability in exactly `n` stages. -/
inductive RN (g : ℕ) (c : List (Item d)) : ℕ → List (Item d) → Prop
  | refl : RN g c 0 c
  | tail {n : ℕ} {y y' : List (Item d)} : RN g c n y → some y' ∈ step g y → RN g c (n + 1) y'

theorem RN.reach {g : ℕ} {c : List (Item d)} {n : ℕ} {y : List (Item d)} (h : RN g c n y) :
    Reach g c y := by
  induction h with
  | refl => exact Reach.refl
  | tail _ hs ih => exact Reach.tail ih hs

theorem reach_RN {g : ℕ} {c y : List (Item d)} (h : Reach g c y) : ∃ n, RN g c n y := by
  induction h with
  | refl => exact ⟨0, RN.refl⟩
  | tail _ hs ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, RN.tail hn hs⟩

theorem reach_trans {g : ℕ} {a b c : List (Item d)} (h1 : Reach g a b) (h2 : Reach g b c) :
    Reach g a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact Reach.tail ih hs

theorem exec_RN {g : ℕ} : ∀ (n : ℕ) (y f : List (Item d)), some f ∈ exec g n y → ∃ j, RN g y j f
  | 0, y, f, hf => by
      simp only [exec, List.mem_singleton, Option.some.injEq] at hf
      subst hf; exact ⟨0, RN.refl⟩
  | n + 1, y, f, hf => by
      simp only [exec] at hf
      split_ifs at hf with hu
      · obtain ⟨o, ho, hfo⟩ := List.mem_flatMap.mp hf
        cases o with
        | none => simp at hfo
        | some y' =>
          obtain ⟨j, hj⟩ := exec_RN n y' f hfo
          -- prepend the first stage
          have key : ∀ j z, RN g y' j z → RN g y (j + 1) z := by
            intro j z h
            induction h with
            | refl => exact RN.tail RN.refl ho
            | tail _ hs ih => exact RN.tail ih hs
          exact ⟨j + 1, key j f hj⟩
      · simp only [List.mem_singleton, Option.some.injEq] at hf
        subst hf; exact ⟨0, RN.refl⟩

/-- The potential does not increase along paths from a reachable configuration. -/
theorem pot_RN {g : ℕ} {c : List (Item d)}
    (hT : ∀ c' c'', Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c') :
    ∀ {a : List (Item d)} {j : ℕ} {b : List (Item d)}, Reach g c a → RN g a j b →
      pot b + j ≤ pot a := by
  intro a j b ha h
  induction h with
  | refl => omega
  | @tail n y y' hy hs ih =>
    have hr : Reach g c y := reach_trans ha hy.reach
    have := hT y y' hr hs
    omega

/-- **Backward uniqueness of paths** (from BD): two paths ending in the same configuration start at
comparable configurations. -/
theorem paths_cmp {g : ℕ} {c c' : List (Item d)}
    (hBD : ∀ y₁ y₂ x, Reach g c y₁ → Reach g c' y₂ → some x ∈ step g y₁ → some x ∈ step g y₂ →
      y₁ = y₂) :
    ∀ (m k : ℕ) (a b f : List (Item d)), Reach g c a → Reach g c' b → RN g a m f → RN g b k f →
      (∃ j, j + k = m ∧ RN g a j b) ∨ (∃ j, j + m = k ∧ RN g b j a) := by
  intro m
  induction m with
  | zero =>
    intro k a b f _ _ ha hb
    cases ha
    exact Or.inr ⟨k, by omega, hb⟩
  | succ m ih =>
    intro k a b f hca hcb ha hb
    cases hb with
    | refl => exact Or.inl ⟨m + 1, by omega, ha⟩
    | @tail k' b' _ hb' hsb =>
      cases ha with
      | @tail _ a' _ ha' hsa =>
        have heq := hBD a' b' f (reach_trans hca ha'.reach) (reach_trans hcb hb'.reach) hsa hsb
        subst heq
        rcases ih k' a b a' hca hcb ha' hb' with ⟨j, hj, h⟩ | ⟨j, hj, h⟩
        · exact Or.inl ⟨j, by omega, h⟩
        · exact Or.inr ⟨j, by omega, h⟩

theorem sum_two {α : Type*} (h : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, h a ≤ 1) → 2 ≤ (l.map h).sum →
      ∃ l₁ a l₂ b l₃, l = l₁ ++ a :: (l₂ ++ b :: l₃) ∧ h a = 1 ∧ h b = 1
  | [], _, hs => by simp at hs
  | x :: l, hl, hs => by
      simp only [List.map_cons, List.sum_cons] at hs
      have hx := hl x List.mem_cons_self
      have hl' : ∀ a ∈ l, h a ≤ 1 := fun a ha => hl a (List.mem_cons_of_mem _ ha)
      by_cases h1 : h x = 1
      · -- find a second one in l
        have h2 : 1 ≤ (l.map h).sum := by omega
        have : ∃ b ∈ l, h b = 1 := by
          by_contra hne
          push Not at hne
          have : (l.map h).sum = 0 := by
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
            have := hl' b hb; have := hne b hb; omega
          omega
        obtain ⟨b, hb, hb1⟩ := this
        obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hb
        exact ⟨[], x, l₂, b, l₃, rfl, h1, hb1⟩
      · have : 2 ≤ (l.map h).sum := by omega
        obtain ⟨l₁, a, l₂, b, l₃, rfl, ha, hb⟩ := sum_two h l hl' this
        exact ⟨x :: l₁, a, l₂, b, l₃, rfl, ha, hb⟩

theorem sum_le_one {α : Type*} (h : α → ℕ) (l : List α) (hle : ∀ a ∈ l, h a ≤ 1)
    (hpair : ∀ l₁ a l₂ b l₃, l = l₁ ++ a :: (l₂ ++ b :: l₃) → h a = 1 → h b = 1 → False) :
    (l.map h).sum ≤ 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l₁, a, l₂, b, l₃, hs, ha, hb⟩ := sum_two h l hle (by omega)
  exact hpair l₁ a l₂ b l₃ hs ha hb

theorem count_two_of {α : Type*} [BEq α] [LawfulBEq α] (l₁ l₂ l₃ : List α) (a : α) :
    2 ≤ (l₁ ++ a :: (l₂ ++ a :: l₃)).count a := by
  simp [List.count_append, List.count_cons]
  omega

/-- **Count half from BD, ND and the potential.** -/
theorem count_le_one {g : ℕ} {c : List (Item d)} (f : List (Item d))
    (hBD : ∀ y₁ y₂ x, Reach g c y₁ → Reach g c y₂ → some x ∈ step g y₁ → some x ∈ step g y₂ →
      y₁ = y₂)
    (hND : ∀ y x, Reach g c y → (step g y).count (some x) ≤ 1)
    (hT : ∀ c' c'', Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c') :
    ∀ n y, Reach g c y → (exec g n y).count (some f) ≤ 1 := by
  intro n
  induction n with
  | zero => intro y _; simp only [exec]; exact List.count_le_length.trans (by simp)
  | succ n ih =>
    intro y hy
    simp only [exec]
    split_ifs with hu
    · rw [List.count_flatMap]
      apply sum_le_one
      · intro o ho
        cases o with
        | none => simp
        | some y' => exact ih y' (Reach.tail hy ho)
      · intro l₁ a l₂ b l₃ hsplit ha hb
        have hmem_a : a ∈ step g y := by rw [hsplit]; simp
        have hmem_b : b ∈ step g y := by rw [hsplit]; simp
        cases a with
        | none => simp at ha
        | some ya =>
        cases b with
        | none => simp at hb
        | some yb =>
        have hfa : some f ∈ exec g n ya := by
          simp only [Function.comp] at ha; exact List.count_pos_iff.mp (by omega)
        have hfb : some f ∈ exec g n yb := by
          simp only [Function.comp] at hb; exact List.count_pos_iff.mp (by omega)
        obtain ⟨ja, hja⟩ := exec_RN n ya f hfa
        obtain ⟨jb, hjb⟩ := exec_RN n yb f hfb
        have hra : Reach g c ya := Reach.tail hy hmem_a
        have hrb : Reach g c yb := Reach.tail hy hmem_b
        -- a cycle through `y` is impossible
        have nocyc : ∀ (u v : List (Item d)) (j : ℕ), some u ∈ step g y → some v ∈ step g y →
            Reach g c u → RN g u j v → u = v := by
          intro u v j hu hv hru huv
          cases huv with
          | refl => rfl
          | @tail j' z _ huz hzv =>
            have hrz : Reach g c z := reach_trans hru huz.reach
            have hyz := hBD y z v hy hrz hv hzv
            subst hyz
            have h1 := pot_RN hT hru huz
            have h2 := hT y u hy hu
            omega
        rcases paths_cmp hBD ja jb ya yb f hra hrb hja hjb with ⟨j, -, h⟩ | ⟨j, -, h⟩
        · have heq := nocyc ya yb j hmem_a hmem_b hra h
          subst heq
          have := hND y (ya) hy
          have h2 := count_two_of l₁ l₂ l₃ (some ya)
          rw [← hsplit] at h2
          omega
        · have heq := nocyc yb ya j hmem_b hmem_a hrb h
          subst heq
          have := hND y (yb) hy
          have h2 := count_two_of l₁ l₂ l₃ (some yb)
          rw [← hsplit] at h2
          omega
    · exact List.count_le_length.trans (by simp)

/-- Pristine items: untouched originals. -/
def pristine : Item d → Prop
  | .wd w => w.hist = []
  | .ob _ _ att => att = []

/-- **Cross half from BD-cross and the non-pristine step results.** -/
theorem cross_eq {g : ℕ} {c c' : List (Item d)}
    (hBD : ∀ y₁ y₂ x, Reach g c y₁ → Reach g c' y₂ → some x ∈ step g y₁ → some x ∈ step g y₂ →
      y₁ = y₂)
    (hNP : ∀ y x : List (Item d), some x ∈ step g y → ∃ Z ∈ x, ¬ pristine Z)
    (hc : ∀ Z ∈ c, pristine Z) (hc' : ∀ Z ∈ c', pristine Z) :
    ∀ (m k : ℕ) (f : List (Item d)), RN g c m f → RN g c' k f → c = c' := by
  intro m
  induction m with
  | zero =>
    intro k f hm hk
    cases hm
    cases hk with
    | refl => rfl
    | tail _ hs =>
      obtain ⟨Z, hZ, hnp⟩ := hNP _ _ hs
      exact absurd (hc Z hZ) hnp
  | succ m ih =>
    intro k f hm hk
    cases hm with
    | @tail _ a _ ha hsa =>
    cases hk with
    | refl =>
      obtain ⟨Z, hZ, hnp⟩ := hNP _ _ hsa
      exact absurd (hc' Z hZ) hnp
    | @tail k' b _ hb hsb =>
      have heq := hBD a b f ha.reach hb.reach hsa hsb
      subst heq
      exact ih k' a ha hb

/-! ## 10. Stage results -/

/-- A stage result decomposes through the focus, the event lists and the decoder. -/
theorem step_mem {g : ℕ} {y x : List (Item d)} (h : some x ∈ step g y) :
    ∃ pre L w R suf E win, focus y = some (pre, L, w, R, suf) ∧ E ∈ coreEvs g L w R ∧
      out g L w R E = some win ∧ x = pre ++ win ++ suf := by
  unfold step at h
  split_ifs at h with hu
  · cases hf : focus y with
    | none => simp [hf] at h
    | some q =>
      obtain ⟨pre, L, w, R, suf⟩ := q
      simp only [hf] at h
      obtain ⟨o, ho, hox⟩ := List.mem_map.mp h
      rw [fus_stage] at ho
      obtain ⟨E, hE, rfl⟩ := List.mem_map.mp ho
      cases hw : out g L w R E with
      | none => simp [hw] at hox
      | some win =>
        simp only [hw, Option.map_some, Option.some.injEq] at hox
        exact ⟨pre, L, w, R, suf, E, win, rfl, hE, hw, hox.symm⟩
  · simp at h

theorem wrap_mem (L R : Item d) (jL jR : Bool) (X : Item d) : X ∈ wrap L R jL jR X := by
  simp [wrap]

/-- The new item of a stage is not pristine. -/
theorem nw_np {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {E : List (Ev d)} {X : Item d}
    (h : nw g L w R E = some X) : ¬ pristine X := by
  obtain ⟨⟨-, hw, ho⟩, ⟨r, t, rfl, -, -⟩⟩ := nw_key h
  cases X with
  | wd x =>
    obtain ⟨hx, -⟩ := hw x rfl
    simp [pristine, hx]
  | ob a b att =>
    obtain ⟨p, hp, -⟩ := ho a b att rfl
    simp [pristine, hp]

/-- **Stage results are not pristine** (NP). -/
theorem step_np {g : ℕ} (y x : List (Item d)) (h : some x ∈ step g y) :
    ∃ Z ∈ x, ¬ pristine Z := by
  obtain ⟨pre, L, w, R, suf, E, win, -, -, hwin, rfl⟩ := step_mem h
  rw [out_eq_nw] at hwin
  cases hX : nw g L w R E with
  | none => simp [hX] at hwin
  | some X =>
    simp only [hX, Option.map_some, Option.some.injEq] at hwin
    subst hwin
    exact ⟨X, by simp [wrap_mem], nw_np hX⟩

theorem init_pristine {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) : ∀ Z ∈ c, pristine Z := by
  obtain ⟨-, -, -, hall⟩ := hc
  intro Z hZ
  have := hall Z hZ
  cases Z with
  | ob a b att => exact this.2
  | wd w => exact this.2.2.2.2.2.2.2.2.2.2.1

/-- **The reduction**: Lemma B (injectivity) from backward determinism BD, the local
no-duplicate property ND and the potential (Theorem T). -/
theorem lemmaB_inj_of {g c₁ : ℕ} {c c' f : List (Item d)}
    (hBD : ∀ c₀ c₀' : List (Item d), InitOK g c₁ c₀ → InitOK g c₁ c₀' →
      c₀.map Item.shape = c₀'.map Item.shape → ∀ y₁ y₂ x, Reach g c₀ y₁ → Reach g c₀' y₂ →
        some x ∈ step g y₁ → some x ∈ step g y₂ → y₁ = y₂)
    (hND : ∀ y x, Reach g c y → (step g y).count (some x) ≤ 1)
    (hT : ∀ c' c'', Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c')
    (hc : InitOK g c₁ c) (hc' : InitOK g c₁ c') (hsh : c.map Item.shape = c'.map Item.shape)
    (hf : some f ∈ finals g c) (hf' : some f ∈ finals g c') :
    c = c' ∧ (finals g c).count (some f) = 1 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, hm⟩ := exec_RN _ c f hf
    obtain ⟨k, hk⟩ := exec_RN _ c' f hf'
    exact cross_eq (hBD c c' hc hc' hsh) step_np (init_pristine hc) (init_pristine hc') m k f hm hk
  · have h1 := count_le_one f (hBD c c hc hc rfl) hND hT (pot c) c Reach.refl
    have h2 : 0 < (finals g c).count (some f) := List.count_pos_iff.mpr hf
    unfold finals at h2 ⊢
    omega

/-! ## 11. The focus and the frontier -/

theorem focus_spec {c pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : focus c = some (pre, L, w, R, suf)) :
    c = pre ++ L :: Item.wd w :: R :: suf ∧ w.st.unfinished = true ∧
      ∀ Z ∈ R :: suf, Z.isUnf = false := by
  unfold focus at h
  split at h
  · simp at h
  rename_i j hj
  obtain ⟨hjl, hpj, hlt⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
  have hjc : j < c.length := by simpa using hjl
  have hrev : ∀ i (hi : i < c.length), c.reverse[i]? = c[c.length - 1 - i]? := fun i hi => by
    rw [List.getElem?_reverse hi]
  dsimp only at h
  split at h
  · rename_i k' w' R' heq h1 h2
    split at h
    · rename_i L' h3
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      have hk : c.length - 1 - j = k' + 1 := heq
      rw [hk] at h1 h2
      rw [hk]
      obtain ⟨hk1, hw⟩ := List.getElem?_eq_some_iff.mp h1
      obtain ⟨hk2, hR⟩ := List.getElem?_eq_some_iff.mp h2
      obtain ⟨hk3, hL⟩ := List.getElem?_eq_some_iff.mp h3
      have hd2 : c.drop (k' + 1 + 1) = R' :: c.drop (k' + 1 + 2) := by
        rw [List.drop_eq_getElem_cons hk2, hR]
      refine ⟨?_, ?_, ?_⟩
      · conv_lhs => rw [← List.take_append_drop k' c]
        congr 1
        rw [List.drop_eq_getElem_cons hk3, hL, List.drop_eq_getElem_cons hk1, hw, hd2]
      · have e1 := hrev j hjc
        rw [hk, h1, List.getElem?_eq_getElem hjl, Option.some.injEq] at e1
        rw [e1] at hpj
        exact hpj
      · intro Z hZ
        rw [← hd2] at hZ
        obtain ⟨m, hm, hmZ⟩ := List.getElem_of_mem hZ
        have hm' : k' + 1 + 1 + m < c.length := by simp at hm; omega
        have hcm : c[k' + 1 + 1 + m]? = some Z := by
          rw [← hmZ, List.getElem_drop]; exact List.getElem?_eq_getElem hm'
        have hi : c.length - 1 - (k' + 1 + 1 + m) < j := by omega
        have hic : c.length - 1 - (k' + 1 + 1 + m) < c.length := by omega
        have := hlt _ hi
        have e1 := hrev _ hic
        have e2 : c.length - 1 - (c.length - 1 - (k' + 1 + 1 + m)) = k' + 1 + 1 + m := by omega
        rw [e2, hcm, List.getElem?_eq_getElem (by simpa using hic), Option.some.injEq] at e1
        rw [e1] at this
        simpa using this
    · simp at h
  · simp at h

/-- **The frontier**: every item left of the focus word is pristine. -/
def FrontOK (y : List (Item d)) : Prop :=
  ∀ pre L w R suf, focus y = some (pre, L, w, R, suf) → ∀ Z ∈ pre ++ [L], pristine Z

theorem front_init {g c₁ : ℕ} {c : List (Item d)} (hc : InitOK g c₁ c) : FrontOK c := by
  intro pre L w R suf hf Z hZ
  obtain ⟨hc', -, -⟩ := focus_spec hf
  apply init_pristine hc
  rw [hc']
  simp only [List.mem_append, List.mem_singleton] at hZ
  rcases hZ with h | rfl
  · simp [h]
  · simp

theorem front_step {y pre suf : List (Item d)} {L R X : Item d} {w : WWord d}
    {jL jR : Bool} (hF : FrontOK y) (hf : focus y = some (pre, L, w, R, suf)) :
    FrontOK (pre ++ wrap L R jL jR X ++ suf) := by
  intro pre' L' w' R' suf' hf' Z hZ
  obtain ⟨hy, -, hRs⟩ := focus_spec hf
  obtain ⟨hy', hw', -⟩ := focus_spec hf'
  have hA : ∀ Z ∈ pre ++ (if jL then [] else [L]), pristine Z := by
    intro Z hZ
    apply hF pre L w R suf hf
    simp only [List.mem_append] at hZ ⊢
    rcases hZ with h | h
    · exact Or.inl h
    · split_ifs at h <;> simp_all
  have hB : ∀ Z ∈ (if jR then [] else [R]) ++ suf, Z.isUnf = false := by
    intro Z hZ
    apply hRs
    simp only [List.mem_append] at hZ
    rcases hZ with h | h
    · split_ifs at h <;> simp_all
    · exact List.mem_cons_of_mem _ h
  set A := pre ++ (if jL then [] else [L]) with hAdef
  set B := (if jR then [] else [R]) ++ suf with hBdef
  have hsplit : pre ++ wrap L R jL jR X ++ suf = A ++ X :: B := by
    simp [wrap, hAdef, hBdef, List.append_assoc]
  rw [hsplit] at hy'
  -- the index of the new focus word is at most |A|
  have hle : pre'.length + 1 ≤ A.length := by
    by_contra hcon
    push Not at hcon
    have hi : pre'.length + 1 < (A ++ X :: B).length := by
      rw [hy']; simp
    have e1 : (A ++ X :: B)[pre'.length + 1]? = some (Item.wd w') := by
      rw [hy']; simp
    by_cases hX : pre'.length + 1 = A.length
    · omega
    · have e2 : (A ++ X :: B)[pre'.length + 1]? = B[pre'.length + 1 - A.length - 1]? := by
        rw [List.getElem?_append_right (by omega)]
        rw [show pre'.length + 1 - A.length = (pre'.length + 1 - A.length - 1) + 1 by omega]
        rfl
      rw [e2] at e1
      have hmem := List.mem_of_getElem? e1
      have := hB _ hmem
      simp [Item.isUnf, hw'] at this
  have htake : (A ++ X :: B).take (pre'.length + 1) = pre' ++ [L'] := by
    rw [hy', List.append_cons pre' L']
    exact List.take_left' (by simp)
  rw [List.take_append_of_le_length hle] at htake
  have hZ' : Z ∈ A.take (pre'.length + 1) := by rw [htake]; exact hZ
  exact hA Z (List.mem_of_mem_take hZ')

/-! ## 12. Reachability with clusters of original items -/

/-- The parts of the window after a stage (joined neighbours merge into the new item). -/
def mergeP (jL jR : Bool) (pL pw pR : List (Item d)) : List (List (Item d)) :=
  (if jL then [] else [pL]) ++ [(if jL then pL else []) ++ pw ++ (if jR then pR else [])] ++
    (if jR then [] else [pR])

/-- Valid histories of an item. -/
def HV : Item d → Prop
  | .wd x => VH x.hist
  | .ob _ _ att => ∀ q ∈ att, VH q.hist

/-- The per-item invariant: pristine items are their own original; words have `N` originals;
histories are valid. -/
def PartOK (Z : Item d) (p : List (Item d)) : Prop :=
  (pristine Z → p = [Z]) ∧ (∀ x, Z = .wd x → p.length = x.N) ∧ HV Z

/-- **Reachability with the cluster decomposition** of the original placement. -/
inductive RP (g : ℕ) (c₀ : List (Item d)) : List (Item d) → List (List (Item d)) → Prop
  | init : RP g c₀ c₀ (c₀.map fun Z => [Z])
  | step {y pre suf : List (Item d)} {L R : Item d} {w : WWord d} {E : List (Ev d)} {X : Item d}
      {Q₁ Q₂ : List (List (Item d))} {pL pw pR : List (Item d)} :
      RP g c₀ y (Q₁ ++ pL :: pw :: pR :: Q₂) → focus y = some (pre, L, w, R, suf) →
      Q₁.length = pre.length → E ∈ coreEvs g L w R → nw g L w R E = some X →
      RP g c₀ (pre ++ wrap L R (jLE E) (jRE E) X ++ suf)
        (Q₁ ++ mergeP (jLE E) (jRE E) pL pw pR ++ Q₂)

theorem forall₂_split {α β : Type*} {Rel : α → β → Prop} :
    ∀ {a c : List α} {b e : List β}, List.Forall₂ Rel (a ++ c) (b ++ e) → a.length = b.length →
      List.Forall₂ Rel a b ∧ List.Forall₂ Rel c e
  | [], c, [], e, h, _ => ⟨List.Forall₂.nil, h⟩
  | x :: a, c, y :: b, e, h, hl => by
      simp only [List.cons_append] at h
      cases h with
      | cons hxy h' =>
        obtain ⟨h1, h2⟩ := forall₂_split h' (by simpa using hl)
        exact ⟨List.Forall₂.cons hxy h1, h2⟩
  | [], _, _ :: _, _, _, hl => by simp at hl
  | _ :: _, _, [], _, _, hl => by simp at hl

theorem vh_item_new {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {E : List (Ev d)}
    {X : Item d} (h : nw g L w R E = some X) (hw : VH w.hist) (hL : HV L) (hR : HV R)
    (hLp : pristine L) : HV X := by
  obtain ⟨⟨hob, hwd, hatt⟩, hcore⟩ := nw_key h
  have hb := blk_stage hcore (jLE E) (jRE E) L R
  cases X with
  | wd x =>
    obtain ⟨hx, -⟩ := hwd x rfl
    show VH x.hist
    rw [hx, List.append_assoc]
    exact VH_append hw hb
  | ob a b att =>
    obtain ⟨p, hp, hph⟩ := hatt a b att rfl
    intro q hq
    rw [hp] at hq
    simp only [List.mem_append, List.mem_cons] at hq
    rcases hq with hq | rfl | hq
    · split_ifs at hq
      · cases L with
        | ob _ _ attL => simp [pristine] at hLp; subst hLp; simp [attOf] at hq
        | wd _ => simp [attOf] at hq
      · simp at hq
    · rw [hph, List.append_assoc]; exact VH_append hw hb
    · split_ifs at hq
      · cases R with
        | ob _ _ attR => exact hR q (by simpa [attOf] using hq)
        | wd _ => simp [attOf] at hq
      · simp at hq

theorem partOK_win {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {E : List (Ev d)}
    {X : Item d} {pL pw pR : List (Item d)} (h : nw g L w R E = some X) (hL : PartOK L pL)
    (hw : PartOK (.wd w) pw) (hR : PartOK R pR) (hLp : pristine L) :
    List.Forall₂ PartOK (wrap L R (jLE E) (jRE E) X) (mergeP (jLE E) (jRE E) pL pw pR) := by
  have hX : PartOK X ((if jLE E then pL else []) ++ pw ++ (if jRE E then pR else [])) := by
    refine ⟨fun hp => absurd hp (nw_np h), fun x hx => ?_, vh_item_new h hw.2.2 hL.2.2 hR.2.2 hLp⟩
    obtain ⟨⟨hob, hwd, -⟩, -⟩ := nw_key h
    obtain ⟨-, hN⟩ := hwd x hx
    subst hx
    have hwN := hw.2.1 w rfl
    rw [hN, List.length_append, List.length_append, hwN]
    have hLw : jLE E = true → ∃ y, L = .wd y := by
      intro hj
      rcases L with ⟨a, b, att⟩ | y
      · simp [hj, isOb] at hob
      · exact ⟨y, rfl⟩
    have hRw : jRE E = true → ∃ y, R = .wd y := by
      intro hj
      rcases R with ⟨a, b, att⟩ | y
      · simp [hj, isOb] at hob
      · exact ⟨y, rfl⟩
    rcases hjl : jLE E <;> rcases hjr : jRE E <;> simp only [if_true, if_false, List.length_nil,
      Bool.false_eq_true]
    · omega
    · obtain ⟨y, rfl⟩ := hRw hjr; rw [hR.2.1 y rfl]; simp [Nof] <;> omega
    · obtain ⟨y, rfl⟩ := hLw hjl; rw [hL.2.1 y rfl]; simp [Nof] <;> omega
    · obtain ⟨y, rfl⟩ := hRw hjr; obtain ⟨y', rfl⟩ := hLw hjl
      rw [hR.2.1 y rfl, hL.2.1 y' rfl]; simp [Nof] <;> omega
  rcases hjl : jLE E <;> rcases hjr : jRE E <;> simp only [wrap, mergeP, hjl, hjr] at hX ⊢ <;>
    simp only [if_true, if_false, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.singleton_append, List.cons_append] at hX ⊢
  · exact List.Forall₂.cons hL (List.Forall₂.cons hX (List.Forall₂.cons hR List.Forall₂.nil))
  · exact List.Forall₂.cons hL (List.Forall₂.cons hX List.Forall₂.nil)
  · exact List.Forall₂.cons hX (List.Forall₂.cons hR List.Forall₂.nil)
  · exact List.Forall₂.cons hX List.Forall₂.nil

theorem mergeP_flatten (jL jR : Bool) (pL pw pR : List (Item d)) :
    (mergeP jL jR pL pw pR).flatten = pL ++ pw ++ pR := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;> simp [mergeP]

theorem flatten_singletons : ∀ (l : List (Item d)), (l.map fun Z => [Z]).flatten = l
  | [] => rfl
  | Z :: l => by simp [flatten_singletons l]

/-- **The invariants of `RP`.** -/
theorem rp_inv {g c₁ : ℕ} {c₀ : List (Item d)} (hc : InitOK g c₁ c₀) {y : List (Item d)}
    {P : List (List (Item d))} (h : RP g c₀ y P) :
    List.Forall₂ PartOK y P ∧ P.flatten = c₀ ∧ FrontOK y := by
  induction h with
  | init =>
    refine ⟨?_, flatten_singletons _, front_init hc⟩
    obtain ⟨-, -, -, hall⟩ := hc
    rw [List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun Z hZ => ?_
    have hI := hall Z hZ
    refine ⟨fun _ => rfl, fun x hx => ?_, ?_⟩
    · subst hx; exact hI.1.symm
    · cases Z with
      | ob a b att => intro q hq; rw [hI.2] at hq; simp at hq
      | wd x => show VH x.hist; rw [hI.2.2.2.2.2.2.2.2.2.2.1]; exact VH_nil
  | @step y pre suf L R w E X Q₁ Q₂ pL pw pR _ hf hlen hE hX ih =>
    obtain ⟨hF2, hfl, hFr⟩ := ih
    obtain ⟨hy, -, -⟩ := focus_spec hf
    rw [hy] at hF2
    obtain ⟨hpre, hrest⟩ := forall₂_split hF2 hlen.symm
    cases hrest with
    | cons hLp hrest =>
    cases hrest with
    | cons hwp hrest =>
    cases hrest with
    | cons hRp hsuf =>
    have hLpr : pristine L := hFr pre L w R suf hf L (by simp)
    refine ⟨?_, ?_, front_step hFr hf⟩
    · exact List.rel_append (List.rel_append hpre (partOK_win hX hLp hwp hRp hLpr)) hsuf
    · rw [← hfl]
      simp [List.flatten_append, mergeP_flatten, List.append_assoc]

theorem unf_of_focus {y pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (hf : focus y = some (pre, L, w, R, suf)) : unfinishedAny y = true := by
  obtain ⟨hy, hw, -⟩ := focus_spec hf
  unfold unfinishedAny
  rw [List.any_eq_true]
  exact ⟨.wd w, by rw [hy]; simp, by simpa [Item.isUnf] using hw⟩

theorem step_of {g : ℕ} {y pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    {E : List (Ev d)} {X : Item d} (hf : focus y = some (pre, L, w, R, suf))
    (hE : E ∈ coreEvs g L w R) (hX : nw g L w R E = some X) :
    some (pre ++ wrap L R (jLE E) (jRE E) X ++ suf) ∈ step g y := by
  unfold step
  rw [if_pos (unf_of_focus hf), hf]
  simp only
  rw [fus_stage]
  refine List.mem_map.mpr ⟨out g L w R E, List.mem_map_of_mem hE, ?_⟩
  rw [out_eq_nw, hX]
  rfl

theorem rp_reach {g : ℕ} {c₀ y : List (Item d)} {P : List (List (Item d))} (h : RP g c₀ y P) :
    Reach g c₀ y := by
  induction h with
  | init => exact Reach.refl
  | step _ hf _ hE hX ih => exact Reach.tail ih (step_of hf hE hX)

theorem reach_rp {g c₁ : ℕ} {c₀ : List (Item d)} (hc : InitOK g c₁ c₀) {y : List (Item d)}
    (h : Reach g c₀ y) : ∃ P, RP g c₀ y P := by
  induction h with
  | refl => exact ⟨_, RP.init⟩
  | @tail y y' _ hs ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨pre, L, w, R, suf, E, win, hf, hE, hwin, rfl⟩ := step_mem hs
    rw [out_eq_nw] at hwin
    cases hX : nw g L w R E with
    | none => simp [hX] at hwin
    | some X =>
      simp only [hX, Option.map_some, Option.some.injEq] at hwin
      subst hwin
      obtain ⟨hF2, -, -⟩ := rp_inv hc hP
      have hlen := hF2.length_eq
      obtain ⟨hy, -, -⟩ := focus_spec hf
      rw [hy] at hlen
      simp at hlen
      have hlen2 : 3 ≤ (P.drop pre.length).length := by simp; omega
      obtain ⟨pL, pw, pR, Q₂, hd⟩ : ∃ pL pw pR Q₂, P.drop pre.length = pL :: pw :: pR :: Q₂ := by
        match P.drop pre.length, hlen2 with
        | pL :: pw :: pR :: Q₂, _ => exact ⟨pL, pw, pR, Q₂, rfl⟩
        | [], h => simp at h
        | [_], h => simp at h
        | [_, _], h => simp at h
      have hP' : P = P.take pre.length ++ pL :: pw :: pR :: Q₂ := by
        rw [← hd, List.take_append_drop]
      rw [hP'] at hP
      exact ⟨_, RP.step hP hf (by simp; omega) hE hX⟩

/-! ## 13. Cluster starts -/

/-- The cluster start of the item at index `k`: the number of original items to its left. -/
def cs (P : List (List (Item d))) (k : ℕ) : ℕ := ((P.take k).map List.length).sum

/-- An item with its cluster start. -/
def At (y : List (Item d)) (P : List (List (Item d))) (Z : Item d) (q : ℕ) : Prop :=
  ∃ k, y[k]? = some Z ∧ cs P k = q

theorem cs_append (A B : List (List (Item d))) (k : ℕ) (hk : A.length ≤ k) :
    cs (A ++ B) k = (A.map List.length).sum + cs B (k - A.length) := by
  unfold cs
  rw [List.take_append, List.take_of_length_le hk]
  simp

theorem cs_append_le (A B : List (List (Item d))) (k : ℕ) (hk : k ≤ A.length) :
    cs (A ++ B) k = cs A k := by
  unfold cs
  rw [List.take_append_of_le_length hk]

theorem cs_cons_succ (p : List (Item d)) (B : List (List (Item d))) (k : ℕ) :
    cs (p :: B) (k + 1) = p.length + cs B k := by
  simp [cs]

theorem cs_zero (B : List (List (Item d))) : cs B 0 = 0 := by simp [cs]

/-- Replacing a middle segment with parts of the same total keeps the cluster starts outside. -/
theorem at_mid {A M M' B : List (Item d)} {PA PM PM' PB : List (List (Item d))}
    (hA : A.length = PA.length) (hM : M.length = PM.length) (hM' : M'.length = PM'.length)
    (hsum : (PM.map List.length).sum = (PM'.map List.length).sum) {Z : Item d} {q : ℕ}
    (h : At (A ++ M ++ B) (PA ++ PM ++ PB) Z q) :
    (∃ j, M[j]? = some Z ∧ q = (PA.map List.length).sum + cs PM j) ∨
      At (A ++ M' ++ B) (PA ++ PM' ++ PB) Z q := by
  obtain ⟨k, hk, rfl⟩ := h
  by_cases h1 : k < A.length
  · right
    refine ⟨k, ?_, ?_⟩
    · rw [List.append_assoc, List.getElem?_append_left h1] at hk ⊢; exact hk
    · rw [List.append_assoc, List.append_assoc, cs_append_le _ _ _ (by omega),
        cs_append_le _ _ _ (by omega)]
  · push Not at h1
    by_cases h2 : k < A.length + M.length
    · left
      refine ⟨k - A.length, ?_, ?_⟩
      · rw [List.append_assoc, List.getElem?_append_right h1,
          List.getElem?_append_left (by omega)] at hk
        exact hk
      · rw [List.append_assoc, cs_append _ _ _ (by omega), cs_append_le _ _ _ (by omega), hA]
    · push Not at h2
      right
      obtain ⟨t, rfl⟩ : ∃ t, k = A.length + M.length + t := ⟨k - A.length - M.length, by omega⟩
      refine ⟨A.length + M'.length + t, ?_, ?_⟩
      · rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega)] at hk
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_right (by omega)]
        have e1 : A.length + M.length + t - A.length - M.length = t := by omega
        have e2 : A.length + M'.length + t - A.length - M'.length = t := by omega
        rw [e1] at hk; rw [e2]; exact hk
      · rw [List.append_assoc, List.append_assoc, cs_append _ _ _ (by omega),
          cs_append _ _ _ (by omega), cs_append _ _ _ (by omega), cs_append _ _ _ (by omega)]
        have e1 : A.length + M.length + t - PA.length - PM.length = t := by omega
        have e2 : A.length + M'.length + t - PA.length - PM'.length = t := by omega
        rw [e1, e2, hsum]

theorem mergeP_sum (jL jR : Bool) (pL pw pR : List (Item d)) :
    ((mergeP jL jR pL pw pR).map List.length).sum = ([pL, pw, pR].map List.length).sum := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;> simp [mergeP] <;> omega

theorem mergeP_len (jL jR : Bool) (L R X : Item d) (pL pw pR : List (Item d)) :
    (wrap L R jL jR X).length = (mergeP jL jR pL pw pR).length := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;> rfl

/-- The window of a stage: the new item, or a kept neighbour at its old cluster start. -/
theorem at_window {L R X : Item d} {jL jR : Bool} {pL pw pR : List (Item d)} {Z : Item d}
    {j : ℕ} (h : (wrap L R jL jR X)[j]? = some Z) :
    (Z = X ∧ cs (mergeP jL jR pL pw pR) j = (if jL then 0 else pL.length)) ∨
      (Z = L ∧ cs (mergeP jL jR pL pw pR) j = 0) ∨
      (Z = R ∧ cs (mergeP jL jR pL pw pR) j = pL.length + pw.length) := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;>
    simp only [wrap, if_true, if_false, Bool.false_eq_true, List.nil_append, List.append_nil,
      List.singleton_append, List.cons_append] at h
  · rcases j with _ | _ | _ | j <;> simp at h
    · exact Or.inr (Or.inl ⟨h.symm, by simp [cs]⟩)
    · exact Or.inl ⟨h.symm, by simp [cs, mergeP]⟩
    · exact Or.inr (Or.inr ⟨h.symm, by simp [cs, mergeP]⟩)
  · rcases j with _ | _ | j <;> simp at h
    · exact Or.inr (Or.inl ⟨h.symm, by simp [cs]⟩)
    · exact Or.inl ⟨h.symm, by simp [cs, mergeP]⟩
  · rcases j with _ | _ | j <;> simp at h
    · exact Or.inl ⟨h.symm, by simp [cs]⟩
    · refine Or.inr (Or.inr ⟨h.symm, ?_⟩)
      simp [cs, mergeP]
  · rcases j with _ | j <;> simp at h
    · exact Or.inl ⟨h.symm, by simp [cs]⟩

/-- **Bookkeeping of a stage**: an item of the new configuration is the new item, or an item of
the old configuration with the same cluster start. -/
theorem at_step {pre suf : List (Item d)} {L R X : Item d} {w : WWord d} {jL jR : Bool}
    {Q₁ Q₂ : List (List (Item d))} {pL pw pR : List (Item d)}
    (h1 : pre.length = Q₁.length) {Z : Item d} {q : ℕ}
    (h : At (pre ++ wrap L R jL jR X ++ suf) (Q₁ ++ mergeP jL jR pL pw pR ++ Q₂) Z q) :
    (Z = X ∧ q = (Q₁.map List.length).sum + (if jL then 0 else pL.length)) ∨
      At (pre ++ L :: Item.wd w :: R :: suf) (Q₁ ++ pL :: pw :: pR :: Q₂) Z q := by
  rcases at_mid (M' := [L, .wd w, R]) (PM' := [pL, pw, pR]) h1 (mergeP_len jL jR L R X pL pw pR)
    rfl (mergeP_sum jL jR pL pw pR) h with ⟨j, hj, rfl⟩ | h2
  · rcases at_window (pL := pL) (pw := pw) (pR := pR) hj with ⟨rfl, hc⟩ | ⟨rfl, hc⟩ | ⟨rfl, hc⟩
    · left; exact ⟨rfl, by rw [hc]⟩
    · right
      refine ⟨pre.length, by simp, ?_⟩
      rw [cs_append_le _ _ _ (by omega), hc]
      unfold cs; rw [List.take_of_length_le (by omega)]; simp
    · right
      refine ⟨pre.length + 2, by simp, ?_⟩
      rw [show Q₁ ++ pL :: pw :: pR :: Q₂ = Q₁ ++ [pL, pw, pR] ++ Q₂ by simp, List.append_assoc,
        cs_append _ _ _ (by omega), hc, ← h1]
      rw [show pre.length + 2 - pre.length = 2 by omega]
      simp [cs]
  · right
    simpa using h2

/-! ## 14. Keys, translates, and the two steps of determinism -/

def hists : Item d → List (List (Ev d))
  | .wd x => [x.hist]
  | .ob _ _ att => att.map Rec.hist

/-- The key of an item: its kind and its histories. -/
def key (Z : Item d) : Bool × List (List (Ev d)) := (isOb Z, hists Z)

/-- Translates. -/
def Tr (Z₁ Z₂ : Item d) : Prop := ∃ δ, Z₂ = shI δ Z₁ ∨ Z₁ = shI δ Z₂

theorem key_pristine {Z₁ Z₂ : Item d} (hk : key Z₁ = key Z₂) (hp : pristine Z₂) : pristine Z₁ := by
  rcases Z₁ with ⟨a, b, att⟩ | x <;> rcases Z₂ with ⟨a', b', att'⟩ | y <;>
    simp_all [key, isOb, hists, pristine]

theorem key_pristine_eq {Z₁ Z₂ : Item d} (h1 : pristine Z₁) (h2 : pristine Z₂)
    (ho : isOb Z₁ = isOb Z₂) : key Z₁ = key Z₂ := by
  rcases Z₁ with ⟨a, b, att⟩ | x <;> rcases Z₂ with ⟨a', b', att'⟩ | y <;>
    simp_all [key, isOb, hists, pristine]

def decR (t : List (Ev d)) : Option (List (Ev d)) :=
  match t with
  | .absorb .R n :: t' => some (t'.take n)
  | _ => none

def decL (t : List (Ev d)) : Option (List (Ev d)) :=
  match dropAbs .R t with
  | .absorb .L n :: t' => some (t'.take n)
  | _ => none

def remT (t : List (Ev d)) : List (Ev d) := dropAbs .L (dropAbs .R t)

theorem tailJ_dec (jL jR : Bool) (L R : Item d) :
    decR (tailJ jL jR L R) = (if jR && !isOb R then some (hists R).head! else none) ∧
    decL (tailJ jL jR L R) = (if jL && !isOb L then some (hists L).head! else none) ∧
    remT (tailJ jL jR L R) = (if jL && isOb L then [.attach .L] else []) ++
      (if jR && isOb R then [.attach .R] else []) := by
  rcases jL with _ | _ <;> rcases jR with _ | _ <;>
    rcases L with ⟨a, b, att⟩ | x <;> rcases R with ⟨a', b', att'⟩ | y <;>
    simp [tailJ, absPart, isOb, hists, decR, decL, remT, dropAbs, List.take_left']

theorem tailJ_inj {jL jR : Bool} {L₁ L₂ R₁ R₂ : Item d}
    (h : tailJ jL jR L₁ R₁ = tailJ jL jR L₂ R₂) :
    (jL = true → isOb L₁ = isOb L₂ ∧ (isOb L₁ = false → hists L₁ = hists L₂)) ∧
      (jR = true → isOb R₁ = isOb R₂ ∧ (isOb R₁ = false → hists R₁ = hists R₂)) := by
  obtain ⟨a1, b1, c1⟩ := tailJ_dec jL jR L₁ R₁
  obtain ⟨a2, b2, c2⟩ := tailJ_dec jL jR L₂ R₂
  rw [h] at a1 b1 c1
  rw [a1] at a2; rw [b1] at b2; rw [c1] at c2
  have hh : ∀ Z : Item d, isOb Z = false → hists Z = [(hists Z).head!] := by
    intro Z hZ; cases Z <;> simp_all [isOb, hists]
  refine ⟨fun hj => ?_, fun hj => ?_⟩
  · subst hj
    have hob : isOb L₁ = isOb L₂ := by
      rcases h1 : isOb L₁ <;> rcases h2 : isOb L₂ <;> rw [h1, h2] at c2 b2 <;>
        simp at c2 b2 <;> rfl
    refine ⟨hob, fun h0 => ?_⟩
    have h0' : isOb L₂ = false := hob ▸ h0
    rw [h0, h0'] at b2
    simp only [Bool.not_false, Bool.and_true, if_true, Option.some.injEq] at b2
    rw [hh L₁ h0, hh L₂ h0', b2]
  · subst hj
    have hob : isOb R₁ = isOb R₂ := by
      rcases h1 : isOb R₁ <;> rcases h2 : isOb R₂ <;> rw [h1, h2] at c2 a2 <;>
        simp at c2 a2 <;> rfl
    refine ⟨hob, fun h0 => ?_⟩
    have h0' : isOb R₂ = false := hob ▸ h0
    rw [h0, h0'] at a2
    simp only [Bool.not_false, Bool.and_true, if_true, Option.some.injEq] at a2
    rw [hh R₁ h0, hh R₂ h0', a2]

theorem attOf_pristine {L : Item d} (h : pristine L) : attOf L = [] := by
  cases L <;> simp_all [attOf, pristine]

/-- **Determinism, parse step**: equal keys of new items determine the events, the current
history, and the keys of the joined neighbours. -/
theorem parse_new {g : ℕ} {L₁ L₂ R₁ R₂ X₁ X₂ : Item d} {w₁ w₂ : WWord d} {E₁ E₂ : List (Ev d)}
    (h₁ : nw g L₁ w₁ R₁ E₁ = some X₁) (h₂ : nw g L₂ w₂ R₂ E₂ = some X₂)
    (hL₁ : pristine L₁) (hL₂ : pristine L₂) (v₁ : VH w₁.hist) (v₂ : VH w₂.hist)
    (hk : key X₁ = key X₂) :
    E₁ = E₂ ∧ w₁.hist = w₂.hist ∧ (jLE E₁ = true → key L₁ = key L₂) ∧
      (jRE E₁ = true → key R₁ = key R₂) := by
  obtain ⟨⟨ob₁, wd₁, at₁⟩, co₁⟩ := nw_key h₁
  obtain ⟨⟨ob₂, wd₂, at₂⟩, co₂⟩ := nw_key h₂
  have hob : isOb X₁ = isOb X₂ := congrArg Prod.fst hk
  have hhs : hists X₁ = hists X₂ := congrArg Prod.snd hk
  -- the core equation
  have core : ∀ {H₁ H₂ : List (Ev d)}, H₁ = w₁.hist ++ E₁ ++ tailJ (jLE E₁) (jRE E₁) L₁ R₁ →
      H₂ = w₂.hist ++ E₂ ++ tailJ (jLE E₂) (jRE E₂) L₂ R₂ → H₁ = H₂ →
      E₁ = E₂ ∧ w₁.hist = w₂.hist ∧
        tailJ (jLE E₁) (jRE E₁) L₁ R₁ = tailJ (jLE E₂) (jRE E₂) L₂ R₂ := by
    intro H₁ H₂ e1 e2 e3
    rw [e1, e2, List.append_assoc, List.append_assoc] at e3
    obtain ⟨hw, hb⟩ := last_block v₁ v₂ (blk_stage co₁ _ _ L₁ R₁) (blk_stage co₂ _ _ L₂ R₂) e3
    obtain ⟨hE, hT⟩ := core_unique co₁ co₂
      (fun e t ht => tailJ_head _ _ L₁ R₁ [] (Or.inl rfl) e t (by simpa using ht))
      (fun e t ht => tailJ_head _ _ L₂ R₂ [] (Or.inl rfl) e t (by simpa using ht)) hb
    exact ⟨hE, hw, hT⟩
  have finish : E₁ = E₂ → w₁.hist = w₂.hist →
      tailJ (jLE E₁) (jRE E₁) L₁ R₁ = tailJ (jLE E₂) (jRE E₂) L₂ R₂ →
      (jRE E₁ = true → isOb R₁ = true → (attOf R₁).map Rec.hist = (attOf R₂).map Rec.hist) →
      E₁ = E₂ ∧ w₁.hist = w₂.hist ∧ (jLE E₁ = true → key L₁ = key L₂) ∧
        (jRE E₁ = true → key R₁ = key R₂) := by
    intro hE hw hT hRatt
    subst hE
    obtain ⟨tL, tR⟩ := tailJ_inj hT
    refine ⟨rfl, hw, fun hj => key_pristine_eq hL₁ hL₂ (tL hj).1, fun hj => ?_⟩
    obtain ⟨o1, o2⟩ := tR hj
    rcases hR1 : isOb R₁
    · have := o2 hR1
      simp [key, o1 ▸ hR1, hR1, this]
    · have := hRatt hj hR1
      rcases R₁ with ⟨a, b, att⟩ | x <;> rcases R₂ with ⟨a', b', att'⟩ | y <;>
        simp_all [key, isOb, hists, attOf]
  cases X₁ with
  | wd x₁ =>
    cases X₂ with
    | ob a' b' att' => simp [isOb] at hob
    | wd x₂ =>
      obtain ⟨hx₁, -⟩ := wd₁ x₁ rfl
      obtain ⟨hx₂, -⟩ := wd₂ x₂ rfl
      have : x₁.hist = x₂.hist := by simpa [hists] using hhs
      obtain ⟨hE, hw, hT⟩ := core hx₁ hx₂ this
      refine finish hE hw hT fun hj hR => ?_
      exfalso
      rw [hj, hR, Bool.and_true, Bool.or_true] at ob₁
      simp [isOb] at ob₁
  | ob a b att =>
    cases X₂ with
    | wd y => simp [isOb] at hob
    | ob a' b' att' =>
      obtain ⟨p₁, hp₁, hph₁⟩ := at₁ a b att rfl
      obtain ⟨p₂, hp₂, hph₂⟩ := at₂ a' b' att' rfl
      rw [attOf_pristine hL₁] at hp₁
      rw [attOf_pristine hL₂] at hp₂
      simp only [ite_self, List.nil_append] at hp₁ hp₂
      have hh' : (p₁ :: (if jRE E₁ = true then attOf R₁ else [])).map Rec.hist =
          (p₂ :: (if jRE E₂ = true then attOf R₂ else [])).map Rec.hist := by
        rw [← hp₁, ← hp₂]; simpa [hists] using hhs
      simp only [List.map_cons, List.cons.injEq] at hh'
      obtain ⟨hE, hw, hT⟩ := core hph₁ hph₂ hh'.1
      refine finish hE hw hT fun hj hR => ?_
      have := hh'.2
      rw [hE] at this hj
      simpa [hj] using this

theorem shift_of_gapL {L₁ L₂ : Item d} {w : WWord d} {δ : ℕ} (g1 : L₁.hi < w.s)
    (g2 : L₂.hi < w.s + δ) (hgap : gapB L₁ (.wd w) = gapB L₂ (.wd (shW δ w))) (ht : Tr L₁ L₂) :
    L₂ = shI δ L₁ := by
  unfold gapB at hgap
  simp only [Item.lo, shW_s] at hgap
  obtain ⟨δ', h | h⟩ := ht
  · subst h
    simp only [shI_hi] at g2 hgap
    have : δ' = δ := by omega
    subst this; rfl
  · subst h
    simp only [shI_hi] at g1 hgap
    have h0 : δ' = 0 ∧ δ = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h0
    rw [shI_zero, shI_zero]

theorem shift_of_gapR {R₁ R₂ : Item d} {w : WWord d} {δ : ℕ} (g1 : w.e < R₁.lo)
    (g2 : w.e + δ < R₂.lo) (hgap : gapB (.wd w) R₁ = gapB (.wd (shW δ w)) R₂) (ht : Tr R₁ R₂) :
    R₂ = shI δ R₁ := by
  unfold gapB at hgap
  simp only [Item.hi, shW_e] at hgap
  obtain ⟨δ', h | h⟩ := ht
  · subst h
    simp only [shI_lo] at g2 hgap
    have : δ' = δ := by omega
    subst this; rfl
  · subst h
    simp only [shI_lo] at g1 hgap
    have h0 : δ' = 0 ∧ δ = 0 := by omega
    obtain ⟨rfl, rfl⟩ := h0
    rw [shI_zero, shI_zero]

/-- **Determinism, transport step**: translated current words with translated joined neighbours
give translated new items. -/
theorem transport {g : ℕ} {L₁ L₂ R₁ R₂ X₁ X₂ : Item d} {w₁ : WWord d} {δ : ℕ} {E : List (Ev d)}
    (h₁ : nw g L₁ w₁ R₁ E = some X₁) (h₂ : nw g L₂ (shW δ w₁) R₂ E = some X₂)
    (hg : 1 ≤ g) (hs : 1 ≤ w₁.s) (hw : w₁.StPos)
    (gL₁ : L₁.hi < w₁.s) (gL₂ : L₂.hi < w₁.s + δ) (gR₁ : w₁.e < R₁.lo) (gR₂ : w₁.e + δ < R₂.lo)
    (tL : jLE E = true → Tr L₁ L₂) (tR : jRE E = true → Tr R₁ R₂) : X₂ = shI δ X₁ := by
  obtain ⟨pL, pR⟩ := nw_pin h₁ h₂
  have hcov := nw_sh δ g L₁ w₁ R₁ E hg hs hw (by omega)
  rw [h₁, Option.map_some] at hcov
  exact (nw_ind hcov h₂ (fun hj => (shift_of_gapL gL₁ gL₂ (pL hj) (tL hj)).symm)
    (fun hj => (shift_of_gapR gR₁ gR₂ (pR hj) (tR hj)).symm)).symm

/-! ## 15. Determinism (DET): equal cluster start and key give translates -/

theorem tr_symm {Z₁ Z₂ : Item d} (h : Tr Z₁ Z₂) : Tr Z₂ Z₁ := by
  obtain ⟨δ, h | h⟩ := h
  · exact ⟨δ, Or.inr h⟩
  · exact ⟨δ, Or.inl h⟩

theorem tr_N {w₁ w₂ : WWord d} (h : Tr (.wd w₁) (.wd w₂)) : w₁.N = w₂.N := by
  obtain ⟨δ, h | h⟩ := h <;> simp only [shI, Item.wd.injEq] at h <;> subst h <;> rfl

/-- The normal form of an original word. -/
def origNF (s e k : ℕ) (lab : Option (Fin (d - 1))) (m : Bool) : WWord d :=
  ⟨⟨s, e, 1, e + 1 - s, k, 0, 0, 0, 0, 0, [], []⟩,
    (match lab with
      | some ℓ => .U1 ⟨e, ℓ⟩
      | none => .U2 e .F), m⟩

def labOf (st : WSt d) : Option (Fin (d - 1)) :=
  match st with
  | .U1 x => some x.lab
  | _ => none

theorem orig_eq {c₁ : ℕ} {w : WWord d} (h : OrigOK c₁ w) :
    w = origNF w.s w.e w.deg (labOf w.st) w.mrk := by
  obtain ⟨hN, -, ho, -, -, hl, hj, hc, ht, hr, hh, hi, hst⟩ := h
  rcases w with ⟨⟨s, e, N, o, k, l, j, c, t, r, hs, wi⟩, st, m⟩
  simp only at hN ho hl hj hc ht hr hh hi hst
  subst hN ho hl hj hc ht hr hh hi
  rcases hst with ⟨x, hx, rfl⟩ | rfl
  · rcases x with ⟨px, lx⟩
    simp only at hx
    subst hx
    rfl
  · rfl

theorem origNF_sh (δ s e k : ℕ) (lab : Option (Fin (d - 1))) (m : Bool) (hse : s ≤ e) :
    origNF (s + δ) (e + δ) k lab m = shW δ (origNF s e k lab m) := by
  rcases lab with _ | ℓ <;> simp only [origNF, shW, shR, shSt, shS, List.map_nil] <;>
    (congr 2; omega)

/-- Two original items of the same shape are translates. -/
theorem orig_tr {c₁ : ℕ} {Z₁ Z₂ : Item d} (h₁ : InitItem c₁ Z₁) (h₂ : InitItem c₁ Z₂)
    (hs : Z₁.shape = Z₂.shape) : Tr Z₁ Z₂ := by
  rcases Z₁ with ⟨a, b, att⟩ | w₁ <;> rcases Z₂ with ⟨a', b', att'⟩ | w₂ <;>
    simp only [Item.shape, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hs
  · obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨-, rfl⟩ := h₁; obtain ⟨-, rfl⟩ := h₂
    exact ⟨0, Or.inl (by simp [shI])⟩
  · have hse₁ : w₁.s ≤ w₁.e := h₁.2.1
    have hse₂ : w₂.s ≤ w₂.e := h₂.2.1
    obtain ⟨s₁, e₁, k₁, l₁, m₁, rfl⟩ : ∃ s e k l m, w₁ = (origNF s e k l m : WWord d) :=
      ⟨_, _, _, _, _, orig_eq h₁⟩
    obtain ⟨s₂, e₂, k₂, l₂, m₂, rfl⟩ : ∃ s e k l m, w₂ = (origNF s e k l m : WWord d) :=
      ⟨_, _, _, _, _, orig_eq h₂⟩
    obtain ⟨hl, hm, hdeg, hlb⟩ := hs
    have hll : l₁ = l₂ := by
      rcases l₁ with _ | ℓ₁ <;> rcases l₂ with _ | ℓ₂ <;> simp [origNF] at hlb
      · rfl
      · rw [hlb]
    simp only [origNF] at hl hm hdeg hse₁ hse₂
    subst hm hdeg hll
    by_cases hle : s₁ ≤ s₂
    · refine ⟨s₂ - s₁, Or.inl ?_⟩
      simp only [shI, Item.wd.injEq]
      rw [← origNF_sh _ _ _ _ _ _ hse₁]
      congr 1 <;> omega
    · refine ⟨s₁ - s₂, Or.inr ?_⟩
      simp only [shI, Item.wd.injEq]
      rw [← origNF_sh _ _ _ _ _ _ hse₂]
      congr 1 <;> omega

theorem flatten_cs : ∀ (P : List (List (Item d))) (k : ℕ) (Z : Item d) (t : List (Item d)),
    P[k]? = some (Z :: t) → P.flatten[cs P k]? = some Z
  | [], _, _, _, h => by simp at h
  | p :: P, 0, Z, t, h => by simp at h; subst h; simp [cs]
  | p :: P, k + 1, Z, t, h => by
      simp only [List.getElem?_cons_succ] at h
      rw [cs_cons_succ, List.flatten_cons, List.getElem?_append_right (by omega)]
      simpa using flatten_cs P k Z t h

theorem at_pristine {c₀ y : List (Item d)} {P : List (List (Item d))}
    (hF : List.Forall₂ PartOK y P) (hfl : P.flatten = c₀) {Z : Item d} {q : ℕ} (h : At y P Z q)
    (hp : pristine Z) : c₀[q]? = some Z := by
  obtain ⟨k, hk, rfl⟩ := h
  obtain ⟨p, hpk, hpo⟩ : ∃ p, P[k]? = some p ∧ PartOK Z p := by
    obtain ⟨hk1, hk2⟩ := List.getElem?_eq_some_iff.mp hk
    have hl := hF.length_eq
    refine ⟨P[k]'(by omega), List.getElem?_eq_getElem _, ?_⟩
    have := List.forall₂_iff_get.mp hF
    have h3 := this.2 k hk1 (by omega)
    simp only [List.get_eq_getElem] at h3
    rw [hk2] at h3; exact h3
  rw [hpo.1 hp] at hpk
  rw [← hfl]
  exact flatten_cs P k Z [] hpk

theorem at_win {pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    {Q₁ Q₂ : List (List (Item d))} {pL pw pR : List (Item d)} (h1 : pre.length = Q₁.length) :
    At (pre ++ L :: Item.wd w :: R :: suf) (Q₁ ++ pL :: pw :: pR :: Q₂) L (Q₁.map List.length).sum ∧
    At (pre ++ L :: Item.wd w :: R :: suf) (Q₁ ++ pL :: pw :: pR :: Q₂) (.wd w)
      ((Q₁.map List.length).sum + pL.length) ∧
    At (pre ++ L :: Item.wd w :: R :: suf) (Q₁ ++ pL :: pw :: pR :: Q₂) R
      ((Q₁.map List.length).sum + pL.length + pw.length) := by
  refine ⟨⟨pre.length, by simp, ?_⟩, ⟨pre.length + 1, by simp, ?_⟩, ⟨pre.length + 2, by simp, ?_⟩⟩
  · rw [cs_append_le _ _ _ (by omega)]; unfold cs; rw [List.take_of_length_le (by omega)]
  · rw [cs_append _ _ _ (by omega), show pre.length + 1 - Q₁.length = 0 + 1 by omega,
      cs_cons_succ, cs_zero]; omega
  · rw [cs_append _ _ _ (by omega), show pre.length + 2 - Q₁.length = 0 + 1 + 1 by omega,
      cs_cons_succ, cs_cons_succ, cs_zero]; omega

theorem gap_win {g : ℕ} {pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    (h : GapRule g (pre ++ L :: Item.wd w :: R :: suf)) : L.hi + g < w.s ∧ w.e + g < R.lo := by
  have := gapRule_append h
  exact ⟨this.1, this.2.1⟩

/-- The facts about a window of a reachable configuration used by determinism. -/
structure WinFacts (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (pL pw pR : List (Item d)) :
    Prop where
  gL : L.hi + g < w.s
  gR : w.e + g < R.lo
  s1 : 1 ≤ w.s
  sp : w.StPos
  pL : PartOK L pL
  pw : PartOK (.wd w) pw
  pR : PartOK R pR
  prL : pristine L

theorem winFacts {g c₁ : ℕ} {c₀ y pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    {Q₁ Q₂ : List (List (Item d))} {pL pw pR : List (Item d)} (hc : InitOK g c₁ c₀)
    (hrp : RP g c₀ y (Q₁ ++ pL :: pw :: pR :: Q₂)) (hinv : Inv g y)
    (hf : focus y = some (pre, L, w, R, suf)) (hlen : Q₁.length = pre.length) :
    WinFacts g L w R pL pw pR := by
  obtain ⟨hF, -, hFr⟩ := rp_inv hc hrp
  obtain ⟨hy, -, -⟩ := focus_spec hf
  have hgap := hinv.gap
  rw [hy] at hgap hF
  obtain ⟨g1, g2⟩ := gap_win hgap
  have hpos := hinv.pos w (mem_words (by rw [hy]; simp))
  obtain ⟨-, hrest⟩ := forall₂_split hF hlen.symm
  cases hrest with
  | cons hLp hrest =>
  cases hrest with
  | cons hwp hrest =>
  cases hrest with
  | cons hRp _ =>
  exact ⟨g1, g2, hpos.1, hpos.2, hLp, hwp, hRp, hFr pre L w R suf hf L (by simp)⟩

theorem tr_wd {w₁ w₂ : WWord d} (h : Tr (.wd w₁) (.wd w₂)) :
    ∃ δ, w₂ = shW δ w₁ ∨ w₁ = shW δ w₂ := by
  obtain ⟨δ, h | h⟩ := h <;> simp only [shI, Item.wd.injEq] at h
  · exact ⟨δ, Or.inl h⟩
  · exact ⟨δ, Or.inr h⟩

/-- **The new/new case of determinism.** -/
theorem det_core {g : ℕ} (hg : 2 ≤ g) {y₁ y₂ pre₁ suf₁ pre₂ suf₂ : List (Item d)}
    {L₁ R₁ L₂ R₂ X₁ X₂ : Item d} {w₁ w₂ : WWord d} {E₁ E₂ : List (Ev d)}
    {Q₁ Q₂ Q₁' Q₂' : List (List (Item d))} {pL₁ pw₁ pR₁ pL₂ pw₂ pR₂ : List (Item d)}
    (hf₁ : focus y₁ = some (pre₁, L₁, w₁, R₁, suf₁)) (hf₂ : focus y₂ = some (pre₂, L₂, w₂, R₂, suf₂))
    (hl₁ : Q₁.length = pre₁.length) (hl₂ : Q₁'.length = pre₂.length)
    (W₁ : WinFacts g L₁ w₁ R₁ pL₁ pw₁ pR₁) (W₂ : WinFacts g L₂ w₂ R₂ pL₂ pw₂ pR₂)
    (hX₁ : nw g L₁ w₁ R₁ E₁ = some X₁) (hX₂ : nw g L₂ w₂ R₂ E₂ = some X₂)
    (IH : ∀ {Z₁ Z₂ q}, At y₁ (Q₁ ++ pL₁ :: pw₁ :: pR₁ :: Q₂) Z₁ q →
      At y₂ (Q₁' ++ pL₂ :: pw₂ :: pR₂ :: Q₂') Z₂ q → key Z₁ = key Z₂ → Tr Z₁ Z₂)
    (hq : (Q₁.map List.length).sum + (if jLE E₁ then 0 else pL₁.length) =
      (Q₁'.map List.length).sum + (if jLE E₂ then 0 else pL₂.length))
    (hk : key X₁ = key X₂) : Tr X₁ X₂ := by
  obtain ⟨hy₁, -, -⟩ := focus_spec hf₁
  obtain ⟨hy₂, -, -⟩ := focus_spec hf₂
  obtain ⟨hE, hwh, hkL, hkR⟩ := parse_new hX₁ hX₂ W₁.prL W₂.prL W₁.pw.2.2 W₂.pw.2.2 hk
  subst hE
  have hpL₁ : pL₁ = [L₁] := W₁.pL.1 W₁.prL
  have hpL₂ : pL₂ = [L₂] := W₂.pL.1 W₂.prL
  subst hpL₁ hpL₂
  have hQ : (Q₁.map List.length).sum = (Q₁'.map List.length).sum := by
    split_ifs at hq <;> simpa using hq
  obtain ⟨aL₁, aw₁, aR₁⟩ := at_win (suf := suf₁) (L := L₁) (w := w₁) (R := R₁) (Q₂ := Q₂)
    (pL := [L₁]) (pw := pw₁) (pR := pR₁) hl₁.symm
  obtain ⟨aL₂, aw₂, aR₂⟩ := at_win (suf := suf₂) (L := L₂) (w := w₂) (R := R₂) (Q₂ := Q₂')
    (pL := [L₂]) (pw := pw₂) (pR := pR₂) hl₂.symm
  rw [← hy₁] at aL₁ aw₁ aR₁
  rw [← hy₂] at aL₂ aw₂ aR₂
  rw [hQ] at aL₁ aw₁ aR₁
  have tw : Tr (.wd w₁) (.wd w₂) := IH aw₁ aw₂ (by simp [key, isOb, hists, hwh])
  have tL : jLE E₁ = true → Tr L₁ L₂ := fun hj => IH aL₁ aL₂ (hkL hj)
  have hN : pw₁.length = pw₂.length := by
    rw [W₁.pw.2.1 w₁ rfl, W₂.pw.2.1 w₂ rfl, tr_N tw]
  have tR : jRE E₁ = true → Tr R₁ R₂ := fun hj => IH aR₁ (by rw [hN] at aR₁; rw [hN]; exact aR₂)
    (hkR hj)
  obtain ⟨δ, hw | hw⟩ := tr_wd tw
  · subst hw
    refine ⟨δ, Or.inl ?_⟩
    have g1 := W₁.gL; have g2 := W₂.gL; have g3 := W₁.gR; have g4 := W₂.gR
    simp only [shW_s, shW_e] at g2 g4
    exact transport hX₁ hX₂ (by omega) W₁.s1 W₁.sp (by omega) (by omega) (by omega) (by omega)
      tL tR
  · subst hw
    refine ⟨δ, Or.inr ?_⟩
    have g1 := W₁.gL; have g2 := W₂.gL; have g3 := W₁.gR; have g4 := W₂.gR
    simp only [shW_s, shW_e] at g1 g3
    exact transport hX₂ hX₁ (by omega) W₂.s1 W₂.sp (by omega) (by omega) (by omega) (by omega)
      (fun hj => tr_symm (tL hj)) (fun hj => tr_symm (tR hj))

/-- **DET**: in reachable configurations of two same-shape placements, items with the same
cluster start and the same key are translates. -/
theorem det {g c₁ : ℕ} {c₀ c₀' : List (Item d)} (hg : 2 ≤ g) (hc : InitOK g c₁ c₀)
    (hc' : InitOK g c₁ c₀') (hsh : c₀.map Item.shape = c₀'.map Item.shape)
    (hI : ∀ y, Reach g c₀ y → Inv g y) (hI' : ∀ y, Reach g c₀' y → Inv g y)
    {y₁ : List (Item d)} {P₁ : List (List (Item d))} (h₁ : RP g c₀ y₁ P₁) :
    ∀ {y₂ : List (Item d)} {P₂ : List (List (Item d))}, RP g c₀' y₂ P₂ →
      ∀ {Z₁ Z₂ : Item d} {q : ℕ}, At y₁ P₁ Z₁ q → At y₂ P₂ Z₂ q → key Z₁ = key Z₂ →
        Tr Z₁ Z₂ := by
  induction h₁ with
  | init =>
    intro y₂ P₂ h₂ Z₁ Z₂ q a₁ a₂ hk
    have hF₁ := (rp_inv hc (RP.init (g := g))).1
    have hp₁ : pristine Z₁ := by
      obtain ⟨k, hk1, -⟩ := a₁
      exact init_pristine hc Z₁ (List.mem_of_getElem? hk1)
    have e₁ : c₀[q]? = some Z₁ := at_pristine hF₁ (flatten_singletons _) a₁ hp₁
    obtain ⟨hF₂, hfl₂, -⟩ := rp_inv hc' h₂
    have e₂ : c₀'[q]? = some Z₂ := at_pristine hF₂ hfl₂ a₂ (key_pristine hk.symm hp₁)
    have hs : Z₁.shape = Z₂.shape := by
      have := congrArg (·[q]?) hsh
      simp only [List.getElem?_map, e₁, e₂, Option.map_some, Option.some.injEq] at this
      exact this
    obtain ⟨-, -, -, hall⟩ := hc
    obtain ⟨-, -, -, hall'⟩ := hc'
    exact orig_tr (hall Z₁ (List.mem_of_getElem? e₁)) (hall' Z₂ (List.mem_of_getElem? e₂)) hs
  | @step y pre suf L R w E X Q₁ Q₂ pL pw pR hrp hf hlen hE hX ih =>
    intro y₂ P₂ h₂ Z₁ Z₂ q a₁ a₂ hk
    obtain ⟨hy, -, -⟩ := focus_spec hf
    rcases at_step (w := w) hlen.symm a₁ with ⟨rfl, hq⟩ | a₁'
    · have W₁ := winFacts hc hrp (hI y (rp_reach hrp)) hf hlen
      revert a₂ hk hq
      induction h₂ with
      | init =>
        intro a₂ hk _
        have hp₂ : pristine Z₂ := by
          obtain ⟨k, hk1, -⟩ := a₂
          exact init_pristine hc' Z₂ (List.mem_of_getElem? hk1)
        exact absurd (key_pristine hk hp₂) (nw_np hX)
      | @step y' pre' suf' L' R' w' E' X' Q₁' Q₂' pL' pw' pR' hrp' hf' hlen' hE' hX' ih' =>
        intro a₂ hk hq
        obtain ⟨hy', -, -⟩ := focus_spec hf'
        rcases at_step (w := w') hlen'.symm a₂ with ⟨rfl, hq'⟩ | a₂'
        · have W₂ := winFacts hc' hrp' (hI' y' (rp_reach hrp')) hf' hlen'
          exact det_core hg hf hf' hlen hlen' W₁ W₂ hX hX'
            (fun b₁ b₂ b₃ => ih hrp' b₁ b₂ b₃) (hq.symm.trans hq') hk
        · rw [← hy'] at a₂'
          exact ih' a₂' hk hq
    · rw [← hy] at a₁'
      exact ih h₂ a₁' a₂ hk

/-! ## 16. Backward determinism (BD) -/

theorem first_np : ∀ {A₁ A₂ B₁ B₂ : List (Item d)} {X₁ X₂ : Item d},
    A₁ ++ X₁ :: B₁ = A₂ ++ X₂ :: B₂ → (∀ Z ∈ A₁, pristine Z) → (∀ Z ∈ A₂, pristine Z) →
      ¬ pristine X₁ → ¬ pristine X₂ → A₁ = A₂ ∧ X₁ = X₂ ∧ B₁ = B₂
  | [], [], _, _, _, _, h, _, _, _, _ => by simp at h; exact ⟨rfl, h.1, h.2⟩
  | [], Z :: A₂, _, _, _, _, h, _, h2, n1, _ => by
      simp at h; obtain ⟨rfl, -⟩ := h; exact absurd (h2 _ List.mem_cons_self) n1
  | Z :: A₁, [], _, _, _, _, h, h1, _, _, n2 => by
      simp at h; obtain ⟨rfl, -⟩ := h; exact absurd (h1 _ List.mem_cons_self) n2
  | Z :: A₁, Z' :: A₂, _, _, _, _, h, h1, h2, n1, n2 => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨e1, e2, e3⟩ := first_np h (fun Y hY => h1 Y (List.mem_cons_of_mem _ hY))
        (fun Y hY => h2 Y (List.mem_cons_of_mem _ hY)) n1 n2
      exact ⟨by rw [e1], e2, e3⟩

theorem shI_fix {δ : ℕ} {Z : Item d} (h : shI δ Z = Z) : δ = 0 := by
  cases Z with
  | ob a b att => simp only [shI, Item.ob.injEq] at h; omega
  | wd w =>
    simp only [shI, Item.wd.injEq] at h
    have := congrArg (fun w : WWord d => w.s) h
    simp at this; omega

theorem sum_pristine {pre : List (Item d)} {Q : List (List (Item d))}
    (hF : List.Forall₂ PartOK pre Q) (hp : ∀ Z ∈ pre, pristine Z) :
    (Q.map List.length).sum = pre.length := by
  induction hF with
  | nil => rfl
  | @cons Z p pre' Q' hZ hF ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [hZ.1 (hp Z List.mem_cons_self), ih (fun Y hY => hp Y (List.mem_cons_of_mem _ hY))]
    simp; omega

theorem rp_decomp {g c₁ : ℕ} {c₀ y pre suf : List (Item d)} {L R : Item d} {w : WWord d}
    {P : List (List (Item d))} (hc : InitOK g c₁ c₀) (hP : RP g c₀ y P)
    (hf : focus y = some (pre, L, w, R, suf)) :
    ∃ Q₁ pL pw pR Q₂, P = Q₁ ++ pL :: pw :: pR :: Q₂ ∧ Q₁.length = pre.length := by
  obtain ⟨hF2, -, -⟩ := rp_inv hc hP
  have hlen := hF2.length_eq
  obtain ⟨hy, -, -⟩ := focus_spec hf
  rw [hy] at hlen
  simp at hlen
  have hlen2 : 3 ≤ (P.drop pre.length).length := by simp; omega
  obtain ⟨pL, pw, pR, Q₂, hd⟩ : ∃ pL pw pR Q₂, P.drop pre.length = pL :: pw :: pR :: Q₂ := by
    match P.drop pre.length, hlen2 with
    | pL :: pw :: pR :: Q₂, _ => exact ⟨pL, pw, pR, Q₂, rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
  exact ⟨P.take pre.length, pL, pw, pR, Q₂, by rw [← hd, List.take_append_drop], by simp; omega⟩

/-- **BD (backward determinism)**: two reachable configurations of same-shape placements with a
common successor coincide. -/
theorem bd {g c₁ : ℕ} {c₀ c₀' : List (Item d)} (hg : 2 ≤ g) (hc : InitOK g c₁ c₀)
    (hc' : InitOK g c₁ c₀') (hsh : c₀.map Item.shape = c₀'.map Item.shape)
    (hI : ∀ y, Reach g c₀ y → Inv g y) (hI' : ∀ y, Reach g c₀' y → Inv g y) :
    ∀ y₁ y₂ x, Reach g c₀ y₁ → Reach g c₀' y₂ → some x ∈ step g y₁ → some x ∈ step g y₂ →
      y₁ = y₂ := by
  intro y₁ y₂ x r₁ r₂ s₁ s₂
  obtain ⟨P₁, hP₁⟩ := reach_rp hc r₁
  obtain ⟨P₂, hP₂⟩ := reach_rp hc' r₂
  obtain ⟨pre₁, L₁, w₁, R₁, suf₁, E₁, win₁, hf₁, hE₁, hw₁, rfl⟩ := step_mem s₁
  obtain ⟨pre₂, L₂, w₂, R₂, suf₂, E₂, win₂, hf₂, hE₂, hw₂, hx⟩ := step_mem s₂
  rw [out_eq_nw] at hw₁ hw₂
  cases hX₁ : nw g L₁ w₁ R₁ E₁ with
  | none => simp [hX₁] at hw₁
  | some X₁ =>
  cases hX₂ : nw g L₂ w₂ R₂ E₂ with
  | none => simp [hX₂] at hw₂
  | some X₂ =>
  simp only [hX₁, hX₂, Option.map_some, Option.some.injEq] at hw₁ hw₂
  subst hw₁ hw₂
  obtain ⟨Q₁, pL₁, pw₁, pR₁, Q₂, rfl, hl₁⟩ := rp_decomp hc hP₁ hf₁
  obtain ⟨Q₁', pL₂, pw₂, pR₂, Q₂', rfl, hl₂⟩ := rp_decomp hc' hP₂ hf₂
  have W₁ := winFacts hc hP₁ (hI _ r₁) hf₁ hl₁
  have W₂ := winFacts hc' hP₂ (hI' _ r₂) hf₂ hl₂
  obtain ⟨hy₁, -, -⟩ := focus_spec hf₁
  obtain ⟨hy₂, -, -⟩ := focus_spec hf₂
  obtain ⟨hF₁, -, hFr₁⟩ := rp_inv hc hP₁
  obtain ⟨hF₂, -, hFr₂⟩ := rp_inv hc' hP₂
  have hpre₁ : ∀ Z ∈ pre₁, pristine Z := fun Z hZ => hFr₁ _ _ _ _ _ hf₁ Z (by simp [hZ])
  have hpre₂ : ∀ Z ∈ pre₂, pristine Z := fun Z hZ => hFr₂ _ _ _ _ _ hf₂ Z (by simp [hZ])
  -- the new item is the first non-pristine item
  have hA₁ : ∀ Z ∈ pre₁ ++ (if jLE E₁ then [] else [L₁]), pristine Z := by
    intro Z hZ; simp only [List.mem_append] at hZ
    rcases hZ with h | h
    · exact hpre₁ Z h
    · split_ifs at h <;> simp_all [W₁.prL]
  have hA₂ : ∀ Z ∈ pre₂ ++ (if jLE E₂ then [] else [L₂]), pristine Z := by
    intro Z hZ; simp only [List.mem_append] at hZ
    rcases hZ with h | h
    · exact hpre₂ Z h
    · split_ifs at h <;> simp_all [W₂.prL]
  have hsplit : ∀ (pre suf : List (Item d)) L R (jL jR : Bool) (X : Item d),
      pre ++ wrap L R jL jR X ++ suf =
        (pre ++ (if jL then [] else [L])) ++ X :: ((if jR then [] else [R]) ++ suf) := by
    intro pre suf L R jL jR X; simp [wrap, List.append_assoc]
  rw [hsplit, hsplit] at hx
  obtain ⟨eA, eX, eB⟩ := first_np hx hA₁ hA₂ (nw_np hX₁) (nw_np hX₂)
  subst eX
  obtain ⟨hE, hwh, hkL, hkR⟩ := parse_new hX₁ hX₂ W₁.prL W₂.prL W₁.pw.2.2 W₂.pw.2.2 rfl
  subst hE
  -- the prefixes and suffixes
  have hpre : pre₁ = pre₂ ∧ (jLE E₁ = false → L₁ = L₂) := by
    rcases hj : jLE E₁
    · simp only [hj, if_false, Bool.false_eq_true] at eA
      obtain ⟨h1, h2⟩ := List.append_inj' eA rfl
      exact ⟨h1, fun _ => by simpa using h2⟩
    · simp only [hj, if_true, List.append_nil] at eA
      exact ⟨eA, fun h => by simp at h⟩
  obtain ⟨hp, hLk⟩ := hpre
  subst hp
  have hsuf : suf₁ = suf₂ ∧ (jRE E₁ = false → R₁ = R₂) := by
    rcases hj : jRE E₁
    · simp only [hj, if_false, Bool.false_eq_true, List.singleton_append, List.cons.injEq] at eB
      exact ⟨eB.2, fun _ => eB.1⟩
    · simp only [hj, if_true, List.nil_append] at eB
      exact ⟨eB, fun h => by simp at h⟩
  obtain ⟨hs, hRk⟩ := hsuf
  subst hs
  -- cluster starts and DET
  obtain ⟨preF₁, hrest₁⟩ := forall₂_split (hy₁ ▸ hF₁) hl₁.symm
  obtain ⟨preF₂, hrest₂⟩ := forall₂_split (hy₂ ▸ hF₂) hl₂.symm
  have hQ : (Q₁.map List.length).sum = (Q₁'.map List.length).sum := by
    rw [sum_pristine preF₁ hpre₁, sum_pristine preF₂ hpre₂]
  have hpL₁ : pL₁ = [L₁] := W₁.pL.1 W₁.prL
  have hpL₂ : pL₂ = [L₂] := W₂.pL.1 W₂.prL
  subst hpL₁ hpL₂
  obtain ⟨aL₁, aw₁, aR₁⟩ := at_win (suf := suf₁) (L := L₁) (w := w₁) (R := R₁) (Q₂ := Q₂)
    (pL := [L₁]) (pw := pw₁) (pR := pR₁) hl₁.symm
  obtain ⟨aL₂, aw₂, aR₂⟩ := at_win (suf := suf₁) (L := L₂) (w := w₂) (R := R₂) (Q₂ := Q₂')
    (pL := [L₂]) (pw := pw₂) (pR := pR₂) hl₂.symm
  rw [← hy₁] at aL₁ aw₁ aR₁
  rw [← hy₂] at aL₂ aw₂ aR₂
  rw [hQ] at aL₁ aw₁ aR₁
  have D := fun {Z₁ Z₂ : Item d} {q : ℕ} (a : At _ _ Z₁ q) (b : At _ _ Z₂ q) (k : key Z₁ = key Z₂) =>
    det hg hc hc' hsh hI hI' hP₁ hP₂ a b k
  have tw : Tr (.wd w₁) (.wd w₂) := D aw₁ aw₂ (by simp [key, isOb, hists, hwh])
  have tL : jLE E₁ = true → Tr L₁ L₂ := fun hj => D aL₁ aL₂ (hkL hj)
  have hN : pw₁.length = pw₂.length := by
    rw [W₁.pw.2.1 w₁ rfl, W₂.pw.2.1 w₂ rfl, tr_N tw]
  have tR : jRE E₁ = true → Tr R₁ R₂ := fun hj => D aR₁ (by rw [hN] at aR₁; rw [hN]; exact aR₂)
    (hkR hj)
  have g1 := W₁.gL; have g2 := W₂.gL; have g3 := W₁.gR; have g4 := W₂.gR
  -- the translation is trivial
  obtain ⟨δ, hw | hw⟩ := tr_wd tw
  · subst hw
    simp only [shW_s, shW_e] at g2 g4
    have := transport hX₁ hX₂ (by omega) W₁.s1 W₁.sp (by omega) (by omega) (by omega) (by omega)
      tL tR
    have hδ := shI_fix this.symm
    subst hδ
    simp only [Nat.add_zero] at g2 g4
    obtain ⟨pinL, pinR⟩ := nw_pin hX₁ hX₂
    have eL : L₁ = L₂ := by
      rcases hj : jLE E₁
      · exact hLk hj
      · have := shift_of_gapL (δ := 0) (w := w₁) (by omega) (by simp; omega) (pinL hj) (tL hj)
        rw [this, shI_zero]
    have eR : R₁ = R₂ := by
      rcases hj : jRE E₁
      · exact hRk hj
      · have := shift_of_gapR (δ := 0) (w := w₁) (by omega) (by simp; omega) (pinR hj) (tR hj)
        rw [this, shI_zero]
    rw [hy₁, hy₂, eL, eR, shW_zero]
  · subst hw
    simp only [shW_s, shW_e] at g1 g3
    have := transport hX₂ hX₁ (by omega) W₂.s1 W₂.sp (by omega) (by omega) (by omega) (by omega)
      (fun hj => tr_symm (tL hj)) (fun hj => tr_symm (tR hj))
    have hδ := shI_fix this.symm
    subst hδ
    simp only [Nat.add_zero] at g1 g3
    obtain ⟨pinL, pinR⟩ := nw_pin hX₂ hX₁
    have eL : L₂ = L₁ := by
      rcases hj : jLE E₁
      · exact (hLk hj).symm
      · have := shift_of_gapL (δ := 0) (w := w₂) (by omega) (by simp; omega) (pinL hj)
          (tr_symm (tL hj))
        rw [this, shI_zero]
    have eR : R₂ = R₁ := by
      rcases hj : jRE E₁
      · exact (hRk hj).symm
      · have := shift_of_gapR (δ := 0) (w := w₂) (by omega) (by simp; omega) (pinR hj)
          (tr_symm (tR hj))
        rw [this, shI_zero]
    rw [hy₁, hy₂, eL, eR, shW_zero]

/-! ## 17. ND: no two branches of a stage give the same configuration -/

def evTag : Ev d → ℕ
  | .rowA => 1 | .rowB0 => 2 | .rowB1 .. => 3 | .rowB2 => 4 | .rowB3 => 5 | .rowC0 => 6
  | .rowC1 .. => 7 | .rowC2 _ => 8 | .rowC3 .. => 9 | .rowC4 => 10 | .rowD1 _ => 11 | .rowD2 => 12
  | .rowE1 _ => 13 | .rowE2 => 14 | .sM => 15 | .sD .. => 16 | .sTp => 17 | .sTm => 18
  | .succ .. => 19 | .exh .. => 20 | .absorb .. => 21 | .attach _ => 22

def tagOf (E : List (Ev d)) : ℕ := (E.head?.map evTag).getD 0

theorem nd_flatMap {α β : Type*} {l : List α} {f : α → List β} (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hd : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨hf, hl.imp_of_mem fun ha hb hab => fun x hx hx' =>
    hd _ ha _ hb hab x hx hx'⟩

theorem nd_tag {A B : List (List (Ev d))} {t : ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (ha : ∀ a ∈ A, tagOf a < t) (hb : ∀ b ∈ B, tagOf b = t) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun a h1 b h2 he => by
    have := ha a h1; rw [he, hb b h2] at this; omega⟩

theorem tag_app {A B : List (List (Ev d))} {t : ℕ} (ha : ∀ a ∈ A, tagOf a < t)
    (hb : ∀ b ∈ B, tagOf b < t) : ∀ x ∈ A ++ B, tagOf x < t := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem tag_mapcons (e : Ev d) (l : List (List (Ev d))) : ∀ E ∈ l.map (e :: ·), tagOf E = evTag e := by
  intro E hE; obtain ⟨E', -, rfl⟩ := List.mem_map.mp hE; rfl

theorem nd_mapcons (e : Ev d) {l : List (List (Ev d))} (h : l.Nodup) : (l.map (e :: ·)).Nodup :=
  h.map_on fun _ _ _ _ hab => List.cons_injective hab

theorem labels_nd : (labels d).Nodup := List.nodup_finRange _

theorem sidesRange_nd (a n : ℕ) : (sidesRange d a n).Nodup := by
  unfold sidesRange
  refine nd_flatMap List.nodup_range' (fun p _ => labels_nd.map_on fun x _ y _ h => by
    simpa using h) (fun p _ q _ hpq x hx hx' => ?_)
  obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨ℓ', -, h⟩ := List.mem_map.mp hx'
  simp only [Side.mk.injEq] at h
  exact hpq h.1.symm

theorem runOut_nd (g p b n : ℕ) (dir : Dir) : (runOut g p b n dir : List (ROut d)).Nodup := by
  unfold runOut
  split_ifs
  · refine List.nodup_append.mpr ⟨nd_flatMap List.nodup_range (fun a _ =>
      labels_nd.map_on fun x _ y _ h => by simp at h; exact h) (fun a _ a' _ haa x hx hx' => ?_),
      List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    · obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ℓ', -, h⟩ := List.mem_map.mp hx'
      simp only [ROut.succ.injEq] at h
      exact haa h.1.symm
    · obtain ⟨a, -, hx2⟩ := List.mem_flatMap.mp hx
      obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hx2
      simp at hy; subst hy; simp at hxy
  · exact List.nodup_nil

theorem runEv_inj {g p b n : ℕ} {dir : Dir} {o o' : ROut d} (h : o ∈ runOut g p b n dir)
    (h' : o' ∈ runOut g p b n dir) (he : runEv dir o = runEv dir o') : o = o' := by
  rcases mem_runOut h with ⟨a, ℓ, -, rfl⟩ | ⟨-, rfl⟩ <;>
    rcases mem_runOut h' with ⟨a', ℓ', -, rfl⟩ | ⟨-, rfl⟩ <;> simp_all [runEv]

theorem runEv_len {g p b n : ℕ} {dir : Dir} {o : ROut d} (h : o ∈ runOut g p b n dir) :
    (runEv dir o).length = 1 := by
  rcases mem_runOut h with ⟨a, ℓ, -, rfl⟩ | ⟨-, rfl⟩ <;> rfl

theorem oLs_nd (g : ℕ) (L : Item d) (w : WWord d) (rl : Option (ℕ × ℕ)) : (oLs g L w rl).Nodup := by
  rcases rl with _ | ⟨p, b⟩
  · exact List.nodup_singleton _
  · simp only [oLs]; exact runOut_nd _ _ _ _ _

theorem oRs_nd (g : ℕ) (w : WWord d) (R : Item d) (rr : Option (ℕ × ℕ)) : (oRs g w R rr).Nodup := by
  rcases rr with _ | ⟨p, b⟩
  · exact List.nodup_singleton _
  · simp only [oRs]; exact runOut_nd _ _ _ _ _

theorem oLs_len {g : ℕ} {L : Item d} {w : WWord d} {rl : Option (ℕ × ℕ)} {o : ROut d}
    (h : o ∈ oLs g L w rl) : (runEv .L o).length = (if rl.isSome then 1 else 0) := by
  rcases rl with _ | ⟨p, b⟩
  · simp [oLs] at h; subst h; rfl
  · simp only [oLs] at h; simpa using runEv_len h

theorem oLs_inj {g : ℕ} {L : Item d} {w : WWord d} {rl : Option (ℕ × ℕ)} {o o' : ROut d}
    (h : o ∈ oLs g L w rl) (h' : o' ∈ oLs g L w rl) (he : runEv .L o = runEv .L o') : o = o' := by
  rcases rl with _ | ⟨p, b⟩
  · simp [oLs] at h h'; rw [h, h']
  · simp only [oLs] at h h'; exact runEv_inj h h' he

theorem oRs_inj {g : ℕ} {w : WWord d} {R : Item d} {rr : Option (ℕ × ℕ)} {o o' : ROut d}
    (h : o ∈ oRs g w R rr) (h' : o' ∈ oRs g w R rr) (he : runEv .R o = runEv .R o') : o = o' := by
  rcases rr with _ | ⟨p, b⟩
  · simp [oRs] at h h'; rw [h, h']
  · simp only [oRs] at h h'; exact runEv_inj h h' he

theorem pairEvs_nd (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (rl rr : Option (ℕ × ℕ)) :
    (pairEvs g L w R rl rr).Nodup := by
  unfold pairEvs
  refine nd_flatMap (oLs_nd g L w rl) (fun oL _ => (oRs_nd g w R rr).map_on
    fun x hx y hy hxy => oRs_inj hx hy (List.append_cancel_left hxy))
    (fun oL hoL oL' hoL' hne x hx hx' => ?_)
  obtain ⟨oR, -, rfl⟩ := List.mem_map.mp hx
  obtain ⟨oR', -, he⟩ := List.mem_map.mp hx'
  have hl := (oLs_len hoL').trans (oLs_len hoL).symm
  obtain ⟨h1, -⟩ := List.append_inj he hl
  exact hne (oLs_inj hoL' hoL h1).symm

theorem pairEvs_tag {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {rl rr : Option (ℕ × ℕ)}
    (e : Ev d) : ∀ E ∈ (pairEvs g L w R rl rr).map (e :: ·), tagOf E = evTag e :=
  tag_mapcons e _

theorem sdProducts_nd : (sdProducts d).Nodup := by
  unfold sdProducts
  refine List.Nodup.filter _ (nd_flatMap (List.nodup_sublists.mpr labels_nd) (fun sl _ => ?_)
    (fun sl _ sl' _ hne x hx hx' => ?_))
  · simp
  · simp only [List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hx' with h | h | h | h <;>
      simp [Prod.mk.injEq] at h <;> first | exact hne h | exact hne h.symm | exact hne h.1 | exact hne h.1.symm

theorem sdEvs_nd (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (p : ℕ)
    (x : List (Fin (d - 1)) × Bool × Bool) : (sdEvs g L w R p x).Nodup := by
  rcases x with ⟨sl, bk, fw⟩
  rcases sl with _ | ⟨ℓ, _ | ⟨ℓ', sl⟩⟩
  · exact pairEvs_nd _ _ _ _ _ _
  · exact pairEvs_nd _ _ _ _ _ _
  · exact List.nodup_singleton _

theorem ite_nd (c : Prop) [Decidable c] (E : List (Ev d)) :
    (if c then [E] else []).Nodup := by
  split_ifs
  · exact List.nodup_singleton _
  · exact List.nodup_nil

theorem chainEvs_nd (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) (p : ℕ) :
    (chainEvs g L w R p).Nodup := by
  unfold chainEvs
  have hT : ((if gapB (.wd w) R = g then [[Ev.sTp]] else []) ++
      (if gapB L (.wd w) = g then [[Ev.sTm]] else [] : List (List (Ev d)))).Nodup := by
    split_ifs <;> simp
  have hTt : ∀ E ∈ ((if gapB (.wd w) R = g then [[Ev.sTp]] else []) ++
      (if gapB L (.wd w) = g then [[Ev.sTm]] else [] : List (List (Ev d)))), 16 < tagOf E := by
    intro E hE; split_ifs at hE <;> simp at hE <;> rcases hE with rfl | rfl <;> simp [tagOf, evTag]
  have hF : ((sdProducts d).flatMap (fun x => (sdEvs g L w R p x).map
      (.sD x.1 x.2.1 x.2.2 :: ·))).Nodup :=
    nd_flatMap sdProducts_nd (fun x _ => nd_mapcons _ (sdEvs_nd _ _ _ _ _ _))
      (fun x _ x' _ hne E hE hE' => by
        obtain ⟨E1, -, rfl⟩ := List.mem_map.mp hE
        obtain ⟨E2, -, h⟩ := List.mem_map.mp hE'
        simp only [List.cons.injEq, Ev.sD.injEq] at h
        exact hne (Prod.ext h.1.1.symm (Prod.ext h.1.2.1.symm h.1.2.2.symm)))
  have hFt : ∀ E ∈ (sdProducts d).flatMap (fun x => (sdEvs g L w R p x).map
      (.sD x.1 x.2.1 x.2.2 :: ·)), tagOf E = 16 := by
    intro E hE
    obtain ⟨x, -, h⟩ := List.mem_flatMap.mp hE
    obtain ⟨E', -, rfl⟩ := List.mem_map.mp h
    rfl
  refine List.nodup_append.mpr ⟨nd_tag (List.nodup_singleton _) hF
    (fun a ha => by simp at ha; subst ha; simp [tagOf, evTag]) hFt, hT, fun a ha b hb hab => ?_⟩
  have := hTt b hb
  rw [← hab] at this
  rcases List.mem_append.mp ha with h | h
  · simp at h; subst h; simp [tagOf, evTag] at this
  · rw [hFt a h] at this; omega

theorem nd_tagR {A B : List (List (Ev d))} {t : ℕ} (hA : A.Nodup) (hB : B.Nodup)
    (ha : ∀ a ∈ A, tagOf a = t) (hb : ∀ b ∈ B, t < tagOf b) : (A ++ B).Nodup :=
  List.nodup_append.mpr ⟨hA, hB, fun a h1 b h2 he => by
    have := hb b h2; rw [← he, ha a h1] at this; omega⟩

theorem tag_appR {A B : List (List (Ev d))} {t : ℕ} (ha : ∀ a ∈ A, t < tagOf a)
    (hb : ∀ b ∈ B, t < tagOf b) : ∀ x ∈ A ++ B, t < tagOf x := by
  intro x hx; rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem tag_eq_lt {l : List (List (Ev d))} {t t' : ℕ} (h : ∀ a ∈ l, tagOf a = t') (ht : t < t') :
    ∀ a ∈ l, t < tagOf a := fun a ha => by rw [h a ha]; exact ht

theorem side_inj {s : ℕ} {y y' : Side d} (hy : s ≤ y.piv) (hy' : s ≤ y'.piv)
    (h1 : y.piv - s = y'.piv - s) (h2 : y.lab = y'.lab) : y = y' := by
  rcases y with ⟨p, ℓ⟩; rcases y' with ⟨p', ℓ'⟩
  simp only at hy hy' h1 h2
  subst h2
  have : p = p' := by omega
  subst this; rfl

theorem coreEvs_nd (g : ℕ) (L : Item d) (w : WWord d) (R : Item d) : (coreEvs g L w R).Nodup := by
  rcases w with ⟨r, st, mk⟩
  have hside : ∀ {a n : ℕ} {y : Side d}, y ∈ sidesRange d a n → a ≤ y.piv := fun h =>
    (mem_sidesRange h).1
  cases mk <;> rcases st with x | ⟨i, _ | _⟩ | ⟨x, i⟩ | ⟨x, y⟩ | x | i
  all_goals simp only [coreEvs, List.append_assoc, List.nil_append, List.append_nil]
  -- false U1
  · refine nd_tagR (t := 2) (nd_mapcons _ (chainEvs_nd _ _ _ _ _)) ?_ (tag_mapcons _ _) ?_
    · refine nd_tagR (t := 3) ?_ ?_ ?_ ?_
      · refine (List.Nodup.filter _ (sidesRange_nd _ _)).map_on fun y hy y' hy' h => ?_
        simp only [List.cons.injEq, Ev.rowB1.injEq, and_true] at h
        exact side_inj (hside (List.mem_filter.mp hy).1) (hside (List.mem_filter.mp hy').1) h.1 h.2
      · exact nd_tagR (t := 4) (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _))
          (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)) (tag_mapcons _ _)
          (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
      · intro a ha; obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha; rfl
      · exact tag_appR (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
          (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
    · refine tag_appR ?_ (tag_appR (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
        (tag_eq_lt (tag_mapcons _ _) (by simp [evTag])))
      intro a ha; obtain ⟨y, -, rfl⟩ := List.mem_map.mp ha; simp [tagOf, evTag]
  -- false U2 F
  · refine nd_tagR (t := 6) (nd_mapcons _ (chainEvs_nd _ _ _ _ _)) ?_ (tag_mapcons _ _) ?_
    · refine nd_tagR (t := 9) ?_ (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)) ?_
        (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
      · refine nd_flatMap (sidesRange_nd _ _) (fun y _ => nd_mapcons _ (pairEvs_nd _ _ _ _ _ _))
          (fun y hy y' hy' hne E hE hE' => ?_)
        obtain ⟨E1, -, rfl⟩ := List.mem_map.mp hE
        obtain ⟨E2, -, h⟩ := List.mem_map.mp hE'
        simp only [List.cons.injEq, Ev.rowC3.injEq] at h
        exact hne (side_inj (hside hy') (hside hy) h.1.1 h.1.2).symm
      · intro a ha; obtain ⟨y, -, h⟩ := List.mem_flatMap.mp ha
        obtain ⟨E, -, rfl⟩ := List.mem_map.mp h; rfl
    · refine tag_appR ?_ (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
      intro a ha; obtain ⟨y, -, h⟩ := List.mem_flatMap.mp ha
      obtain ⟨E, -, rfl⟩ := List.mem_map.mp h; simp [tagOf, evTag]
  -- false U2 M
  · have hC1 : ((labels d).flatMap fun ℓ => (sidesRange d r.s (i - r.s)).map fun y =>
        [Ev.rowC1 ℓ (y.piv - r.s) y.lab]).Nodup := by
      refine nd_flatMap labels_nd (fun ℓ _ => (sidesRange_nd _ _).map_on fun y hy y' hy' h => ?_)
        (fun ℓ _ ℓ' _ hne E hE hE' => ?_)
      · simp only [List.cons.injEq, Ev.rowC1.injEq, and_true] at h
        exact side_inj (hside hy) (hside hy') h.2.1 h.2.2
      · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hE
        obtain ⟨y', -, h⟩ := List.mem_map.mp hE'
        simp only [List.cons.injEq, Ev.rowC1.injEq] at h
        exact hne h.1.1.symm
    have hC1t : ∀ a ∈ ((labels d).flatMap fun ℓ => (sidesRange d r.s (i - r.s)).map fun y =>
        [Ev.rowC1 ℓ (y.piv - r.s) y.lab]), tagOf a = 7 := by
      intro a ha; obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp ha
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp h; rfl
    have hC2 : ((labels d).flatMap fun ℓ =>
        (pairEvs g L ⟨r, .U2 i .M, false⟩ R (some (r.s, 0)) none).map (Ev.rowC2 ℓ :: ·)).Nodup := by
      refine nd_flatMap labels_nd (fun ℓ _ => nd_mapcons _ (pairEvs_nd _ _ _ _ _ _))
        (fun ℓ _ ℓ' _ hne E hE hE' => ?_)
      obtain ⟨E1, -, rfl⟩ := List.mem_map.mp hE
      obtain ⟨E2, -, h⟩ := List.mem_map.mp hE'
      simp only [List.cons.injEq, Ev.rowC2.injEq] at h
      exact hne h.1.symm
    have hC2t : ∀ a ∈ ((labels d).flatMap fun ℓ =>
        (pairEvs g L ⟨r, .U2 i .M, false⟩ R (some (r.s, 0)) none).map (Ev.rowC2 ℓ :: ·)),
        tagOf a = 8 := by
      intro a ha; obtain ⟨ℓ, -, h⟩ := List.mem_flatMap.mp ha
      obtain ⟨E, -, rfl⟩ := List.mem_map.mp h; rfl
    have hC3 : ((sidesRange d r.s (i - r.s)).flatMap fun y =>
        (pairEvs g L ⟨r, .U2 i .M, false⟩ R none (some (i, r.e - i))).map
          (Ev.rowC3 (y.piv - r.s) y.lab :: ·)).Nodup := by
      refine nd_flatMap (sidesRange_nd _ _) (fun y _ => nd_mapcons _ (pairEvs_nd _ _ _ _ _ _))
        (fun y hy y' hy' hne E hE hE' => ?_)
      obtain ⟨E1, -, rfl⟩ := List.mem_map.mp hE
      obtain ⟨E2, -, h⟩ := List.mem_map.mp hE'
      simp only [List.cons.injEq, Ev.rowC3.injEq] at h
      exact hne (side_inj (hside hy') (hside hy) h.1.1 h.1.2).symm
    have hC3t : ∀ a ∈ ((sidesRange d r.s (i - r.s)).flatMap fun y =>
        (pairEvs g L ⟨r, .U2 i .M, false⟩ R none (some (i, r.e - i))).map
          (Ev.rowC3 (y.piv - r.s) y.lab :: ·)), tagOf a = 9 := by
      intro a ha; obtain ⟨y, -, h⟩ := List.mem_flatMap.mp ha
      obtain ⟨E, -, rfl⟩ := List.mem_map.mp h; rfl
    refine nd_tagR (t := 6) (List.nodup_singleton _) ?_ (by simp [tagOf, evTag]) ?_
    · refine nd_tagR (t := 7) hC1 ?_ hC1t ?_
      · refine nd_tagR (t := 8) hC2 ?_ hC2t ?_
        · exact nd_tagR (t := 9) hC3 (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)) hC3t
            (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
        · exact tag_appR (tag_eq_lt hC3t (by omega)) (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
      · exact tag_appR (tag_eq_lt hC2t (by omega)) (tag_appR (tag_eq_lt hC3t (by omega))
          (tag_eq_lt (tag_mapcons _ _) (by simp [evTag])))
    · exact tag_appR (tag_eq_lt hC1t (by omega)) (tag_appR (tag_eq_lt hC2t (by omega))
        (tag_appR (tag_eq_lt hC3t (by omega)) (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))))
  -- false U3
  · refine nd_tagR (t := 13) (labels_nd.map_on fun ℓ _ ℓ' _ h => by simpa using h)
      (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)) ?_ (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
    intro a ha; obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha; rfl
  -- false CO, CP, CD
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  -- true U1
  · exact List.nodup_singleton _
  -- true U2 F
  · exact nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)
  -- true U2 M
  · refine nd_tagR (t := 11) (labels_nd.map_on fun ℓ _ ℓ' _ h => by simpa using h)
      (nd_mapcons _ (pairEvs_nd _ _ _ _ _ _)) ?_ (tag_eq_lt (tag_mapcons _ _) (by simp [evTag]))
    intro a ha; obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp ha; rfl
  -- true U3, CO, CP, CD
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _
  · exact List.nodup_singleton _

theorem count_map_le_one {α β : Type*} [BEq β] [LawfulBEq β] {h : α → β} {x : β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, h a = x → h b = x → a = b) →
      (l.map h).count x ≤ 1
  | [], _, _ => by simp
  | a :: l, hl, hinj => by
      rw [List.map_cons, List.count_cons]
      have hl' := (List.nodup_cons.mp hl)
      by_cases ha : h a = x
      · have : (l.map h).count x = 0 := by
          rw [List.count_eq_zero]
          intro hm
          obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hm
          have := hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) ha hbx
          subst this; exact hl'.1 hb
        rw [this]; split_ifs <;> omega
      · have := count_map_le_one hl'.2 (fun a' ha' b hb => hinj a' (List.mem_cons_of_mem _ ha') b
          (List.mem_cons_of_mem _ hb))
        simp [ha]; omega

/-- **Injectivity of the decoder** at a pristine left neighbour. -/
theorem out_inj {g : ℕ} {L : Item d} {w : WWord d} {R : Item d} {E₁ E₂ : List (Ev d)}
    {win : List (Item d)} (hL : pristine L) (hv : VH w.hist) (h₁ : out g L w R E₁ = some win)
    (h₂ : out g L w R E₂ = some win) : E₁ = E₂ := by
  rw [out_eq_nw] at h₁ h₂
  cases hX₁ : nw g L w R E₁ with
  | none => simp [hX₁] at h₁
  | some X₁ =>
  cases hX₂ : nw g L w R E₂ with
  | none => simp [hX₂] at h₂
  | some X₂ =>
  simp only [hX₁, hX₂, Option.map_some, Option.some.injEq] at h₁ h₂
  rw [← h₂] at h₁
  have gX : ∀ (jL jR : Bool) (X : Item d), (wrap L R jL jR X)[if jL then 0 else 1]? = some X := by
    intro jL jR X; rcases jL with _ | _ <;> rcases jR with _ | _ <;> rfl
  have g0 : ∀ (jR : Bool) (X : Item d), (wrap L R false jR X)[0]? = some L := by
    intro jR X; rcases jR with _ | _ <;> rfl
  have hX : X₁ = X₂ := by
    rcases hj1 : jLE E₁ <;> rcases hj2 : jLE E₂
    · have e1 := gX false (jRE E₁) X₁; have e2 := gX false (jRE E₂) X₂
      rw [hj1] at h₁; rw [hj2] at h₁; rw [h₁] at e1
      simp only [Bool.false_eq_true, if_false] at e1 e2
      rw [e1] at e2; exact Option.some.inj e2
    · have e1 := g0 (jRE E₁) X₁; have e2 := gX true (jRE E₂) X₂
      rw [hj1, hj2] at h₁; rw [h₁] at e1
      simp only [if_true] at e2
      rw [e1] at e2
      exact absurd ((Option.some.inj e2) ▸ hL) (nw_np hX₂)
    · have e1 := gX true (jRE E₁) X₁; have e2 := g0 (jRE E₂) X₂
      rw [hj1, hj2] at h₁; rw [h₁] at e1
      simp only [if_true] at e1
      rw [e1] at e2
      exact absurd ((Option.some.inj e2).symm ▸ hL) (nw_np hX₁)
    · have e1 := gX true (jRE E₁) X₁; have e2 := gX true (jRE E₂) X₂
      rw [hj1, hj2] at h₁; rw [h₁] at e1
      simp only [if_true] at e1 e2
      rw [e1] at e2; exact Option.some.inj e2
  subst hX
  exact (parse_new hX₁ hX₂ hL hL hv hv rfl).1

/-- **ND**: in a reachable configuration, a successor arises from at most one branch. -/
theorem nd {g c₁ : ℕ} {c₀ : List (Item d)} (hc : InitOK g c₁ c₀) :
    ∀ y x, Reach g c₀ y → (step g y).count (some x) ≤ 1 := by
  intro y x hr
  obtain ⟨P, hP⟩ := reach_rp hc hr
  unfold step
  split_ifs with hu
  · cases hf : focus y with
    | none => simp
    | some q =>
      obtain ⟨pre, L, w, R, suf⟩ := q
      simp only
      obtain ⟨hF, -, hFr⟩ := rp_inv hc hP
      obtain ⟨Q₁, pL, pw, pR, Q₂, rfl, hl⟩ := rp_decomp hc hP hf
      obtain ⟨hy, -, -⟩ := focus_spec hf
      rw [hy] at hF
      obtain ⟨-, hrest⟩ := forall₂_split hF hl.symm
      have hwv : VH w.hist := by
        cases hrest with
        | cons _ hrest => cases hrest with
          | cons hwp _ => exact hwp.2.2
      have hLp : pristine L := hFr pre L w R suf hf L (by simp)
      rw [fus_stage, List.map_map]
      refine count_map_le_one (coreEvs_nd g L w R) fun E₁ _ E₂ _ h₁ h₂ => ?_
      simp only [Function.comp] at h₁ h₂
      cases ho₁ : out g L w R E₁ with
      | none => simp [ho₁] at h₁
      | some win₁ =>
      cases ho₂ : out g L w R E₂ with
      | none => simp [ho₂] at h₂
      | some win₂ =>
      simp only [ho₁, ho₂, Option.map_some, Option.some.injEq] at h₁ h₂
      rw [← h₂] at h₁
      have hw : win₁ = win₂ := by
        rw [List.append_assoc, List.append_assoc] at h₁
        exact List.append_cancel_right (List.append_cancel_left h₁)
      subst hw
      exact out_inj hLp hwv ho₁ ho₂
  · simp

end CritFPTAS.SC.Phi.N.lemmaB_inj_aux

namespace CritFPTAS.SC.Phi.N

open CritFPTAS.SC.Phi N.lemmaB_inj_aux

/-- **W-L Lemma B (the (W2) correspondence), injectivity** (W-L §2.8: "Map each pair (original
placement, rightmost-first branch) to its final configuration … This map is injective"; R01 §3.4
consequence (a)): two original placements of the same shapes with a common final configuration
coincide, and the final configuration arises from exactly one branch. Implication form from the
frozen `lemmaI` and `lemmaT_pot`. -/
theorem lemmaB_inj {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    (H_lemmaT_pot : ∀ {g c₁ : ℕ} {c c' c'' : List (Item d)}, InitOK g c₁ c → 2 ≤ g →
      Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c')
    {g c₁ : ℕ} {c c' f : List (Item d)} (hc : InitOK g c₁ c) (hc' : InitOK g c₁ c')
    (hg : 2 ≤ g) (hsh : c.map Item.shape = c'.map Item.shape) (hf : some f ∈ finals g c)
    (hf' : some f ∈ finals g c') : c = c' ∧ (finals g c).count (some f) = 1 :=
  lemmaB_inj_of
    (fun _ _ h₀ h₀' hs => bd hg h₀ h₀' hs (fun _ hr => H_lemmaI h₀ hg hr)
      (fun _ hr => H_lemmaI h₀' hg hr))
    (nd hc) (fun _ _ hr hs => H_lemmaT_pot hc hg hr hs) hc hc' hsh hf hf'

/-- Alias of `N.lemmaB_inj` (the name requested by the proving plan). -/
theorem lemmaB_inj_proof {d : ℕ}
    (H_lemmaI : ∀ {g c₁ : ℕ} {c c' : List (Item d)}, InitOK g c₁ c → 2 ≤ g → Reach g c c' →
      Inv g c')
    (H_lemmaT_pot : ∀ {g c₁ : ℕ} {c c' c'' : List (Item d)}, InitOK g c₁ c → 2 ≤ g →
      Reach g c c' → some c'' ∈ step g c' → pot c'' < pot c')
    {g c₁ : ℕ} {c c' f : List (Item d)} (hc : InitOK g c₁ c) (hc' : InitOK g c₁ c')
    (hg : 2 ≤ g) (hsh : c.map Item.shape = c'.map Item.shape) (hf : some f ∈ finals g c)
    (hf' : some f ∈ finals g c') : c = c' ∧ (finals g c).count (some f) = 1 :=
  lemmaB_inj H_lemmaI H_lemmaT_pot hc hc' hg hsh hf hf'

end CritFPTAS.SC.Phi.N
