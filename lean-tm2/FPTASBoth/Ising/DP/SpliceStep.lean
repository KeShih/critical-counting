import FPTASBoth.Ising.DP.Iterate

/-! The uncompressed step of the continuation loop. On a miss, using the
current dart as the fallback makes the retry branch unreachable. This is
the same rule as an exact hit on the current dart. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table

namespace FPTASBoth.Ising.DP

section Cut
variable {V B : Type} [DecidableEq V] [DecidableEq B]

def cutInfo (N : TurnNet V B ℚ) (a : B) (l : SList B) : SList B × (B × Bool) :=
  let c := cutAt N (N.head a) l
  (c.1,c.2.getD (a,false))

theorem cutInfo_idx (N : TurnNet V B ℚ) (a : B) (l : SList B) :
    cutInfo N a l =
      let i := (l.map fun p => N.head p.1).idxOf (N.head a)
      (l.take i,l.getD i (a,false)) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,s⟩ := p
    by_cases h : N.head b = N.head a
    · simp [cutInfo, cutAt, h, List.getD_eq_getElem?_getD]
    · simp only [cutInfo,cutAt,if_neg h,List.map_cons,List.idxOf_cons_ne _ h,
        List.take_succ_cons]
      have hs := congrArg Prod.snd ih
      exact Prod.ext (congrArg (List.cons (b,s)) (congrArg Prod.fst ih)) hs

def retry (N : TurnNet V B ℚ) (a b : B) (w : ℚ) (u : Mix B) (p : ℚ × SList B) : Mix B :=
  let c := cutInfo N a p.2
  if c.2.1 = a then [(p.1 * w,c.1)] else
    (p.1 * w * (1 - N.Q c.2.1 b),c.1) ::
      u.map fun q => (p.1 * q.1 * N.Q c.2.1 b,c.1 ++ signL (!c.2.2) q.2)

theorem spliceOne_eq (N : TurnNet V B ℚ) (a b : B) (w : ℚ) (u : Mix B) (p : ℚ × SList B) :
    spliceOne N a b w u p = retry N a b w u p := by
  cases h : (cutAt N (N.head a) p.2).2 with
  | none => simp [spliceOne, retry, cutInfo, h]
  | some q =>
    obtain ⟨c,s⟩ := q
    simp [spliceOne, retry, cutInfo, h]

end Cut

section Machines
variable {A : Type} {e : A ↪ List Bool} {r : A → Run} {a b : A → Dart}
  {l : A → SList Dart} {u v : A → Mix Dart} {p : A → Term} {w : A → ℚ}

theorem cutInfo_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) (hl : ComputableInPolyTime l e (encList encSigned)) :
    ComputableInPolyTime (fun x => cutInfo (net Δ (r x)) (a x) (l x)) e
      (encProd (encList encSigned) encSigned) := by
  have hd := ComputableInPolyTime.snd encRun encSigned
  have ht := head_poly (ComputableInPolyTime.fst encRun encSigned) hd.fst'
  have hi := idxOfWithInput (mapWith ht hr hl) (head_poly hr ha)
  have hv := listGetD_dyn hl hi (ha.prod (ComputableInPolyTime.const false))
  exact ((listTakeWithInput hl hi).prod hv).of_enc_eq fun x =>
    congrArg (encProd (encList encSigned) encSigned) (cutInfo_idx (net Δ (r x)) (a x) (l x))

theorem spliceOne_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) (hb : ComputableInPolyTime b e encDart)
    (hw : ComputableInPolyTime w e encRat) (hu : ComputableInPolyTime u e encMix)
    (hp : ComputableInPolyTime p e encTerm) :
    ComputableInPolyTime (fun x => spliceOne (net Δ (r x)) (a x) (b x) (w x) (u x) (p x))
      e encMix := by
  have hc := cutInfo_poly Δ hr ha hp.snd'
  have he := hc.snd'.fst'.decide_eq' ha
  have hq := turn_poly Δ hr hc.snd'.fst' hb
  have hm := rat_mul' hp.fst' hw
  have hy := cons' (hm.prod hc.fst') (ComputableInPolyTime.const [])
  have ht := rat_mul' hm (rat_sub' (ComputableInPolyTime.const 1) hq)
  have hx := ComputableInPolyTime.fst e encTerm
  have hz := ComputableInPolyTime.snd e encTerm
  have hw' := rat_mul' (rat_mul' (hp.fst'.comp hx) hz.fst') (hq.comp hx)
  have hs := bool_not.comp (hc.snd'.snd'.comp hx)
  have hl := (hc.fst'.comp hx).listAppend' (signL_poly.comp (hs.prod hz.snd'))
  have hn := cons' (ht.prod hc.fst') (mapWith (hw'.prod hl) id' hu)
  exact (ite_decide he hy hn).of_enc_eq fun x =>
    congrArg encMix (spliceOne_eq (net Δ (r x)) (a x) (b x) (w x) (u x) (p x))

theorem splice_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) (hb : ComputableInPolyTime b e encDart)
    (hu : ComputableInPolyTime u e encMix) (hv : ComputableInPolyTime v e encMix) :
    ComputableInPolyTime (fun x => splice (net Δ (r x)) (a x) (b x) (u x) (v x)) e encMix := by
  have hx := ComputableInPolyTime.fst e encTerm
  have hp := ComputableInPolyTime.snd e encTerm
  have ht := spliceOne_poly Δ (hr.comp hx) (ha.comp hx) (hb.comp hx)
    ((mass_poly.comp hv).comp hx) (hv.comp hx) hp
  have hm := flatMapWith ht id' hu
  have hret := (retain_poly Δ).comp ((hr.comp hx).prod hp.snd')
  exact prune_poly.comp (mapWith (hp.fst'.prod hret) id' hm)

end Machines

variable {Δ : ℕ}

theorem cutInfo_pack (j : Job Δ) (a : Actual j) (l : SList (Actual j)) :
    cutInfo (net Δ (runAt j.val.1 (key j))) (packDart a) (packList l) =
      (packList (cutInfo (actualNet j) a l).1,
        packDart (cutInfo (actualNet j) a l).2.1, (cutInfo (actualNet j) a l).2.2) := by
  let N := net Δ (runAt j.val.1 (key j))
  have he (b : Actual j) : N.head (packDart b) = packPort ((actualNet j).head b) :=
    head_eq j.val.1 (key j) b
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,s⟩ := p
    change cutInfo N (packDart a) ((packDart b,s) :: packList l) = _
    have same : N.head (packDart b) = N.head (packDart a) ↔
        (actualNet j).head b = (actualNet j).head a := by
      rw [he b, he a, packPort_eq]
    simp only [cutInfo, cutAt, same]
    by_cases h : (actualNet j).head b = (actualNet j).head a
    · simp only [if_pos h] <;> rfl
    · simp only [if_neg h]
      have hs := congrArg Prod.snd ih
      exact Prod.ext (congrArg (List.cons (packDart b,s)) (congrArg Prod.fst ih)) hs

theorem packList_append {n m : ℕ} (l t : SList (D n m Δ)) :
    packList (l ++ t) = packList l ++ packList t := List.map_append

theorem spliceOne_pack (j : Job Δ) (a b : Actual j) (w : ℚ) (u : Mix (Actual j))
    (p : ℚ × SList (Actual j)) :
    spliceOne (net Δ (runAt j.val.1 (key j))) (packDart a) (packDart b) w (packMix u)
      (p.1, packList p.2) = packMix (spliceOne (actualNet j) a b w u p) := by
  have hq (c : Actual j) : (net Δ (runAt j.val.1 (key j))).Q (packDart c) (packDart b) =
      (actualNet j).Q c b := turn_eq j.val.1 (key j) c b
  rw [spliceOne_eq,spliceOne_eq]
  simp only [retry, cutInfo_pack j, packDart_eq, hq]
  split <;> simp only [packMix,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    packList_append,signL_pack]

theorem splice_pack (j : Job Δ) (a b : Actual j) (u v : Mix (Actual j)) :
    splice (net Δ (runAt j.val.1 (key j))) (packDart a) (packDart b) (packMix u) (packMix v) =
      packMix (splice (actualNet j) a b u v) := by
  let N := net Δ (runAt j.val.1 (key j))
  have hflat :
      (packMix u).flatMap (spliceOne N (packDart a) (packDart b) (mass v) (packMix v)) =
        packMix (u.flatMap (spliceOne (actualNet j) a b (mass v) v)) := by
    rw [show packMix u = u.map (fun p => (p.1,packList p.2)) from rfl, List.flatMap_map]
    conv_rhs => rw [packMix, List.map_flatMap]
    apply congrArg (fun f : (ℚ × SList (Actual j)) → Mix Dart => u.flatMap f)
    funext p
    exact spliceOne_pack j a b (mass v) v p
  rw [splice, splice, mass_pack, ← prune_pack]
  apply congrArg prune
  rw [hflat]
  simp only [packMix,List.map_map,Function.comp_def,retain_pack j]

/-- All data for the compressed step except the Gram calculation and the
deterministic choice from the resulting candidates. -/
def candidates (Δ : ℕ) (x : IterInput) : Mix Dart :=
  let a := x.1.1.2
  let b := x.1.2
  let t := x.1.1.1.2.2
  splice (net Δ (pairSetup x.1).1.1) a b (fetch [] t b) x.2

theorem candidates_poly (Δ : ℕ) : ComputableInPolyTime (candidates Δ) encIterInput encMix := by
  have hp := ComputableInPolyTime.fst encPair encMix
  have hv := ComputableInPolyTime.snd encPair encMix
  have hr := (pairSetup_poly.comp hp).fst'.fst'
  have ht := hp.fst'.fst'.snd'.snd'
  have hf := (fetch_poly [] encMix).comp (hp.snd'.prod ht)
  exact splice_poly Δ hr hp.fst'.snd' hp.snd' hf hv

variable (hΔ : 3 ≤ Δ)

def actualCandidates (z : Iteration Δ) : Mix (Actual z.val.1.1.1.val.1) :=
  let p := z.val.1
  let j := p.1.1.val.1
  let h := p.1.1.val.2
  splice (actualNet j) p.1.2 p.2 (entry hΔ j (h+1) p.2) (continuation hΔ p z.val.2)

theorem candidates_eq (z : Iteration Δ) :
    candidates Δ (iterInput hΔ z) = packMix (actualCandidates hΔ z) := by
  let p := z.val.1
  let j := p.1.1.val.1
  let h := p.1.1.val.2
  change splice (net Δ (runAt j.val.1 (key j))) (packDart p.1.2) (packDart p.2)
    (fetch [] (level hΔ j (h+1)) (packDart p.2)) (packMix (continuation hΔ p z.val.2)) = _
  rw [fetch_level]
  exact splice_pack j _ _ _ _

end FPTASBoth.Ising.DP
