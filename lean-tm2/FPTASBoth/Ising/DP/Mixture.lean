import FPTASBoth.Ising.DP.Network

/-! Machine operations on packed mixtures, including initialization of
the uppermost level, lookup in an association list, and final marking. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.DP

abbrev Signed := Dart × Bool
abbrev Term := ℚ × SList Dart
abbrev Level := List (Dart × Mix Dart)
abbrev encSigned : Signed ↪ List Bool := encProd encDart encBool
abbrev encTerm : Term ↪ List Bool := encProd encRat (encList encSigned)
abbrev encMix : Mix Dart ↪ List Bool := encList encTerm
abbrev encLevel : Level ↪ List Bool := encList (encProd encDart encMix)

variable {n m Δ : ℕ}

def packList (l : SList (D n m Δ)) : SList Dart :=
  l.map fun p => (packDart p.1,p.2)

def packMix (u : Mix (D n m Δ)) : Mix Dart := u.map fun p => (p.1, packList p.2)

theorem signL_pack (s : Bool) (l : SList (D n m Δ)) :
    signL s (packList l) = packList (signL s l) := by
  cases s <;> simp [signL, packList, List.map_map, Function.comp_def]

theorem mass_pack (u : Mix (D n m Δ)) : mass (packMix u) = mass u := by
  simp only [mass, packMix, List.map_map, Function.comp_def]

theorem prune_pack (u : Mix (D n m Δ)) : prune (packMix u) = packMix (prune u) := by
  simp only [prune, packMix, List.filter_map, Function.comp_def]

theorem mulR_pack (q : ℚ) (u : Mix (D n m Δ)) :
    mulR q (packMix u) = packMix (mulR q u) := by
  rw [mulR, mulR, mass_pack, ← prune_pack]
  apply congrArg prune
  simp only [packMix, List.map_cons, List.map_map, Function.comp_def, signL_pack] <;> rfl

private theorem abs_poly : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
  (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
    fun q => congrArg encRat (abs_eq_max_neg (a := q))

theorem signL_poly : ComputableInPolyTime (fun p : Bool × SList Dart => signL p.1 p.2)
    (encProd encBool (encList encSigned)) (encList encSigned) := by
  have hl := ComputableInPolyTime.snd encBool (encList encSigned)
  have hflip := (ComputableInPolyTime.fst encDart encBool).prod
    (bool_not.comp (ComputableInPolyTime.snd encDart encBool))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.fst _ _) hl
    ((ComputableInPolyTime.map hflip).comp hl)

theorem mass_poly : ComputableInPolyTime (mass (D := Dart)) encMix encRat :=
  rat_sum.comp (ComputableInPolyTime.map (ComputableInPolyTime.fst encRat (encList encSigned)))

theorem prune_poly : ComputableInPolyTime (prune (D := Dart)) encMix encMix :=
  ComputableInPolyTime.filter
    (decide_ne (ComputableInPolyTime.fst encRat (encList encSigned))
      (ComputableInPolyTime.const 0))

theorem mulR_poly : ComputableInPolyTime (fun p : ℚ × Mix Dart => mulR p.1 p.2)
    (encProd encRat encMix) encMix := by
  have hq := ComputableInPolyTime.fst encRat encMix
  have hm := ComputableInPolyTime.snd encRat encMix
  have hleft := rat_mul' (mass_poly.comp hm)
    (rat_sub' (ComputableInPolyTime.const 1) (abs_poly.comp hq))
  have hr := ComputableInPolyTime.fst encRat encTerm
  have ht := ComputableInPolyTime.snd encRat encTerm
  have hg := rat_le' (ComputableInPolyTime.const 0) hr
  have hbody := (rat_mul' ht.fst' (abs_poly.comp hr)).prod (signL_poly.comp (hg.prod ht.snd'))
  exact prune_poly.comp
    (cons' (hleft.prod (ComputableInPolyTime.const [])) (mapWith hbody hq hm))

theorem top_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : Run × Dart => top (net Δ p.1) p.2) (encProd encRun encDart) encMix := by
  have hr := ComputableInPolyTime.fst encRun encDart
  have ha := ComputableInPolyTime.snd encRun encDart
  have hl : ComputableInPolyTime (fun p : Run × Dart => [(p.2,true)])
      (encProd encRun encDart) (encList encSigned) :=
    cons' (ha.prod (ComputableInPolyTime.const true)) (ComputableInPolyTime.const [])
  exact mulR_poly.comp ((r_poly Δ hr ha).prod
    (cons' ((ComputableInPolyTime.const 1).prod hl) (ComputableInPolyTime.const [])))

def initialLevel (Δ : ℕ) (r : Run) (ds : List Dart) : Level :=
  ds.map fun a => (a, top (net Δ r) a)

theorem initialLevel_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : Run × List Dart => initialLevel Δ p.1 p.2)
    (encProd encRun (encList encDart)) encLevel :=
  mapWith ((ComputableInPolyTime.snd encRun encDart).prod (top_poly Δ))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)

theorem top_pack (x : Checked Δ) (k : Fin x.val.2.1.length) (a : D x.val.1 x.val.2.1.length Δ) :
    top (net Δ (runAt x k)) (packDart a) =
      packMix (top (rawNet (graph x) (fits x) k) a) := by
  rw [top, top, r_eq, ← mulR_pack] <;> rfl

section Lookup
variable {α : Type} (d : α)

private theorem fetch_filter (l : List (Dart × α)) (a : Dart) :
    fetch d l a = ((l.filter fun p => decide (a = p.1)).headD (a,d)).2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,q⟩ := p
    by_cases h : a = b <;> simp [fetch, h, ih]

theorem fetch_poly (eα : α ↪ List Bool) :
    ComputableInPolyTime (fun p : Dart × List (Dart × α) => fetch d p.2 p.1)
      (encProd encDart (encList (encProd encDart eα))) eα := by
  have ha := ComputableInPolyTime.fst encDart (encList (encProd encDart eα))
  have hl := ComputableInPolyTime.snd encDart (encList (encProd encDart eα))
  have ht := (ComputableInPolyTime.fst encDart (encProd encDart eα)).decide_eq'
    (ComputableInPolyTime.snd encDart (encProd encDart eα)).fst'
  have hf := filterWith ht ha hl
  have h := listHeadDWithInput hf (ha.prod (ComputableInPolyTime.const d))
  exact h.snd'.of_enc_eq fun p => congrArg eα (fetch_filter d p.2 p.1)

theorem fetch_pack_map {β : Type} (f : β → α) (l : List (D n m Δ)) (v : D n m Δ → β)
    {a : D n m Δ} (ha : a ∈ l) :
    fetch d (l.map fun b => (packDart b,f (v b))) (packDart a) = f (v a) := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, fetch]
    by_cases h : a = b
    · subst b
      rw [if_pos rfl]
    · exact (if_neg (mt packDart_eq.mp h)).trans (ih ((List.mem_cons.mp ha).resolve_left h))

end Lookup

abbrev Request := Port × Dart × Dart
abbrev encRequest : Request ↪ List Bool := encProd encPort (encProd encDart encDart)

def markLevel (Δ : ℕ) (r : Run) (u : Request) (T : Level) : MarkedMix :=
  markMix (net Δ r) u.1 u.2.1 (fetch [] T u.2.2)

theorem markLevel_poly (Δ : ℕ) : ComputableInPolyTime
    (fun p : (Run × Request) × Level => markLevel Δ p.1.1 p.1.2 p.2)
    (encProd (encProd encRun encRequest) encLevel) encMarkedMix := by
  let c := encProd encRun encRequest
  have hc := ComputableInPolyTime.fst c encSigned
  have hs := ComputableInPolyTime.snd c encSigned
  have hv := (head_poly hc.fst' hs.fst').decide_eq' hc.snd'.fst'
  have hd := hc.snd'.snd'.fst'.decide_eq' hs.fst'
  have hmark := hv.prod (hd.prod hs.snd')
  have ht := ComputableInPolyTime.snd c encTerm
  have hrow := ht.fst'.prod (mapWith hmark (ComputableInPolyTime.fst c encTerm) ht.snd')
  have hu := ComputableInPolyTime.fst c encLevel
  have htable := ComputableInPolyTime.snd c encLevel
  have hm := (fetch_poly [] encMix).comp (hu.snd'.snd'.snd'.prod htable)
  exact mapWith hrow hu hm

theorem markMix_pack (x : Checked Δ) (k : Fin x.val.2.1.length)
    (v : Fin x.val.1 × Fin Δ) (a : D x.val.1 x.val.2.1.length Δ)
    (u : Mix (D x.val.1 x.val.2.1.length Δ)) :
    markMix (net Δ (runAt x k)) (packPort v) (packDart a) (packMix u) =
      markMix (rawNet (graph x) (fits x) k) v a u := by
  simp only [markMix, packMix, markList, packList, List.map_map, Function.comp_def,
    net, head_eq, packPort_eq, packDart_eq]

end FPTASBoth.Ising.DP
