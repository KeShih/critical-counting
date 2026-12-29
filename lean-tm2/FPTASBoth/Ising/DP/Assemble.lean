import FPTASBoth.Ising.DP.Levels
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-! Step 3. Scan the continuations, apply their turn weights and add the
leftover mass. The signed list keeps the first dart at each head. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists
open CriticalCounting.Walks.Ising.Table

namespace FPTASBoth.Ising.DP

private theorem fold_retain (N : TurnNet Port Dart ℚ) (l kept : SList Dart) :
    l.foldl (fun k a => if k.any (fun b => decide (N.head a.1 = N.head b.1))
      then k else k ++ [a]) kept =
    kept ++ retainAux N (kept.reverse.map fun p => N.head p.1) l := by
  induction l generalizing kept with
  | nil => simp [retainAux]
  | cons p l ih =>
    obtain ⟨a,s⟩ := p
    have h : (kept.any fun b => decide (N.head a = N.head b.1)) =
        decide (N.head a ∈ kept.reverse.map fun b => N.head b.1) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map, List.mem_reverse]
      exact ⟨fun ⟨p,hp,he⟩ => ⟨p,hp,he.symm⟩,fun ⟨p,hp,he⟩ => ⟨p,hp,he.symm⟩⟩
    rw [List.foldl_cons, h, retainAux]
    simp only [decide_eq_true_eq]
    by_cases hm : N.head a ∈ kept.reverse.map fun p => N.head p.1
    · rw [if_pos hm, if_pos hm, ih]
    · rw [if_neg hm, if_neg hm, ih]
      simp [List.reverse_append]

theorem retain_eq (N : TurnNet Port Dart ℚ) (l : SList Dart) :
    retain N l = l.eraseDupsBy (fun p q => decide (N.head p.1 = N.head q.1)) := by
  rw [List.eraseDupsBy_eq_foldl, fold_retain] <;> rfl

theorem retain_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : Run × SList Dart => retain (net Δ p.1) p.2)
    (encProd encRun (encList encSigned)) (encList encSigned) := by
  let e := encProd encRun (encList encSigned)
  have hx := ComputableInPolyTime.fst (encProd e encSigned) encSigned
  have hy := ComputableInPolyTime.snd (encProd e encSigned) encSigned
  have hr := hx.fst'.fst'
  have he := (head_poly hr hx.snd'.fst').decide_eq' (head_poly hr hy.fst')
  have hf := eraseDupsByWithInput
    (r := fun p : Run × SList Dart => fun a b : Signed =>
      decide (headAt p.1 a.1 = headAt p.1 b.1))
    (ComputableInPolyTime.snd encRun (encList encSigned)) he
  exact hf.of_enc_eq fun p => congrArg (encList encSigned) (retain_eq (net Δ p.1) p.2)

section Assemble
variable {A : Type} {e : A ↪ List Bool} {r : A → Run} {a : A → Dart}
  {ds : A → List Dart} {U : A → Dart → Mix Dart}

theorem mixU_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (hd : ComputableInPolyTime ds e (encList encDart)) (ha : ComputableInPolyTime a e encDart)
    (hu : ComputableInPolyTime (fun p : A × Dart => U p.1 p.2) (encProd e encDart) encMix) :
    ComputableInPolyTime (fun x => mixU (net Δ (r x)) (ds x) (a x) (U x)) e encMix := by
  have hx := ComputableInPolyTime.fst e encDart
  have hb := ComputableInPolyTime.snd e encDart
  have hq := turn_poly Δ (hr.comp hx) (ha.comp hx) hb
  have ht := ComputableInPolyTime.snd encRat encTerm
  have hbody := (rat_mul' (ComputableInPolyTime.fst encRat encTerm) ht.fst').prod ht.snd'
  have hf := ite_decide (hq.decide_eq' (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.const []) (mapWith hbody hq hu)
  exact flatMapWith hf id' (ComputableInPolyTime.dedup hd)

theorem assemble_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (hd : ComputableInPolyTime ds e (encList encDart)) (ha : ComputableInPolyTime a e encDart)
    (hu : ComputableInPolyTime (fun p : A × Dart => U p.1 p.2) (encProd e encDart) encMix) :
    ComputableInPolyTime (fun x => assemble (net Δ (r x)) (ds x) (a x) (U x)) e encMix := by
  have hm := mixU_poly (U := U) Δ hr hd ha hu
  have hw := rat_sub' (ComputableInPolyTime.const 1) (mass_poly.comp hm)
  have hb := cons' (hw.prod (ComputableInPolyTime.const [])) hm
  have hx := ComputableInPolyTime.fst e encTerm
  have ht := ComputableInPolyTime.snd e encTerm
  have hl := cons' ((ha.comp hx).prod (ComputableInPolyTime.const true)) ht.snd'
  have hbody := ht.fst'.prod ((retain_poly Δ).comp ((hr.comp hx).prod hl))
  exact mulR_poly.comp ((r_poly Δ hr ha).prod (mapWith hbody id' hb))

end Assemble

variable {Δ : ℕ}

theorem retainAux_pack (j : Job Δ) (l : SList (Actual j)) (seen : List (ActualPort j)) :
    retainAux (net Δ (runAt j.val.1 (key j))) (seen.map packPort) (packList l) =
      packList (retainAux (actualNet j) seen l) := by
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,s⟩ := p
    have he : (net Δ (runAt j.val.1 (key j))).head (packDart a) =
        packPort ((actualNet j).head a) := head_eq j.val.1 (key j) a
    have hm : packPort ((actualNet j).head a) ∈ seen.map packPort ↔
        (actualNet j).head a ∈ seen := by simp
    change retainAux _ _ ((packDart a,s) :: packList l) = _
    rw [retainAux, retainAux, he]
    by_cases h : (actualNet j).head a ∈ seen
    · rw [if_pos (hm.mpr h), if_pos h]
      exact ih seen
    · rw [if_neg (mt hm.mp h), if_neg h]
      exact congrArg (List.cons (packDart a,s)) (ih ((actualNet j).head a :: seen))

theorem retain_pack (j : Job Δ) (l : SList (Actual j)) :
    retain (net Δ (runAt j.val.1 (key j))) (packList l) =
      packList (retain (actualNet j) l) :=
  retainAux_pack j l []

theorem mixU_pack (j : Job Δ) (a : Actual j) (U : Dart → Mix Dart)
    (u : Actual j → Mix (Actual j)) (hu : ∀ b, U (packDart b) = packMix (u b)) :
    mixU (net Δ (runAt j.val.1 (key j))) ((actualList j).map packDart) (packDart a) U =
      packMix (mixU (actualNet j) (actualList j) a u) := by
  have hi : Function.Injective (packDart (n := j.val.1.val.1)
      (m := j.val.1.val.2.1.length) (Δ := Δ)) := fun _ _ h => packDart_eq.mp h
  rw [mixU, List.dedup_map_of_injective hi, List.flatMap_map, packMix, mixU, List.map_flatMap]
  apply congrArg (fun f : Actual j → Mix Dart => (actualList j).dedup.flatMap f)
  funext b
  have he : (net Δ (runAt j.val.1 (key j))).Q (packDart a) (packDart b) =
      (actualNet j).Q a b := turn_eq j.val.1 (key j) a b
  simp only [Function.comp_def, he, hu]
  split <;> simp only [List.map_nil, packMix, List.map_map, Function.comp_def]

theorem assemble_pack (j : Job Δ) (a : Actual j) (U : Dart → Mix Dart)
    (u : Actual j → Mix (Actual j)) (hu : ∀ b, U (packDart b) = packMix (u b)) :
    assemble (net Δ (runAt j.val.1 (key j))) ((actualList j).map packDart) (packDart a) U =
      packMix (assemble (actualNet j) (actualList j) a u) := by
  rw [assemble, assemble, r_eq, ← mulR_pack, mixU_pack j a U u hu, mass_pack]
  apply congrArg (mulR _)
  simp only [List.map_cons, packMix, List.map_map, Function.comp_def]
  have h (l : SList (Actual j)) :
      retain (net Δ (runAt j.val.1 (key j))) ((packDart a,true) :: packList l) =
        packList (retain (actualNet j) ((a,true) :: l)) :=
    retain_pack j ((a,true) :: l)
  have h₀ : retain (net Δ (runAt j.val.1 (key j))) [(packDart a,true)] =
      packList (retain (actualNet j) [(a,true)]) := h []
  simp only [h, h₀]

abbrev PairJob (Δ : ℕ) := Σ z : RowJob Δ, Actual z.1.val.1
abbrev PairData := (Work × Dart) × Dart
abbrev encPair : PairData ↪ List Bool := encProd encRowJob encDart

variable (hΔ : 3 ≤ Δ)

def pairInput (p : PairJob Δ) : PairData := (rowInput hΔ p.1,packDart p.2)

def continuation (p : PairJob Δ) (i : ℕ) : Mix (Actual p.1.1.val.1) :=
  let j := p.1.1.val.1
  let h := p.1.1.val.2
  iterU (actualNet j) (actualList j) (pivot hΔ j) (dep hΔ j) h (countM Δ j.val.1)
    p.1.2 p.2 (entry hΔ j (h+1) p.2) i

def pairResult (p : PairJob Δ) : Mix Dart :=
  packMix (continuation hΔ p (countJ Δ p.1.1.val.1.val.1))

theorem row_of_pair (hu : Realize encPair (pairInput hΔ) encMix (pairResult hΔ)) :
    Realize encRowJob (rowInput hΔ) encMix (rowResult hΔ) := by
  obtain ⟨p,hp,he⟩ := hu
  have hw := ComputableInPolyTime.fst encWork encDart
  have ha := ComputableInPolyTime.snd encWork encDart
  have ht := assemble_poly (U := fun x b => p (x,b)) Δ hw.fst'.fst'.fst' hw.fst'.snd'.fst' ha hp
  refine ⟨_,ht,?_⟩
  rintro ⟨z,a⟩
  let j := z.val.1
  let h := z.val.2
  have hh : h < Fintype.card (ActualPort j) := by
    simpa [ActualPort, nV, j, h] using z.property.2
  change assemble (net Δ (runAt j.val.1 (key j))) (setup Δ j.val).2.1 (packDart a)
    (fun b => p (rowInput hΔ ⟨z,a⟩,b)) = packMix (entry hΔ j h a)
  rw [setup_darts, entry, tblF_of_lt _ _ _ _ _ _ hh]
  apply assemble_pack
  intro b
  exact he ⟨⟨z,a⟩,b⟩

end FPTASBoth.Ising.DP
