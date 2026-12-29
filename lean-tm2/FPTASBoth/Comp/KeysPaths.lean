import FPTASBoth.Comp.KeysReports

/-! Simple paths for the reverse trial. The frontier is a list of partial
paths with their actual terminal darts. Only the terminal read reverses the
path. Even on invalid raw inputs the trace machine guards the whole frontier. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab (pathsIter pathStep simplePathsC portsC revPort slotPorts
  length_pathsIter length_simplePathsC)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem

abbrev PartialPath := List ℕ × Dart
abbrev encPath := encProd encVertices encDart
abbrev encPaths := encList encPath

def extendPath (p : PartialPath) (y : ℕ) : List PartialPath :=
  if y ∈ p.1 then [] else [(y :: p.1,fresh p.2 y)]

def advance (r : Raw) (l : List PartialPath) :=
  l.flatMap fun p => (ports r p.2).flatMap (extendPath p)

theorem advance_poly :
    ComputableInPolyTime (fun z : Raw × List PartialPath => advance z.1 z.2)
      (encProd encRaw encPaths) encPaths := by
  have hp := ComputableInPolyTime.fst encPath encUnary
  have hy := ComputableInPolyTime.snd encPath encUnary
  have hx : ComputableInPolyTime (fun z : PartialPath × ℕ => extendPath z.1 z.2)
      (encProd encPath encUnary) encPaths :=
    ite_decide (decide_mem hp.fst' hy) (const [])
      (cons' ((cons' hy hp.fst').prod (freshPoly.comp (hp.snd'.prod hy))) (const []))
  have ha := ComputableInPolyTime.fst encRaw encPath
  have hb := ComputableInPolyTime.snd encRaw encPath
  exact flatMapWith (f := fun z : Raw × PartialPath =>
    (ports z.1 z.2.2).flatMap (extendPath z.2))
    (flatMapWith (f := fun p : PartialPath × ℕ => extendPath p.1 p.2)
      hx hb (portsPoly ha hb.snd'))
    (ComputableInPolyTime.fst encRaw encPaths) (ComputableInPolyTime.snd encRaw encPaths)

section
variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n)

def partialPath (p : List (Fin n) × Context n) : PartialPath := (p.1.map Fin.val,dart p.2)

theorem advance_eq (l : List (List (Fin n) × Context n)) :
    advance (Problem.pack P) (l.map partialPath) = (pathStep P l).map partialPath := by
  simp only [advance,pathStep,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  simp only [partialPath,ports_eq,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro y _
  by_cases h : y ∈ p.1 <;> simp [extendPath,mem_vals,h,partialPath,fresh,dart,flag]

theorem portCount : (portsC P x.1 x.2).length ≤ d + 2 := by
  have hu : (revPort P x.1 x.2).length ≤ 1 := by
    unfold revPort
    cases x.1 with
    | none => simp
    | some y => dsimp only; split_ifs <;> simp
  have hv : (slotPorts P x.1 x.2).length ≤ d := by
    unfold slotPorts
    split
    · refine (lengthFlat _ _ 1 ?_).trans (by simp)
      intro j _
      cases P.slots x.2 x.1 j with
      | none => simp
      | some v => dsimp only; split_ifs <;> simp
    · simp
  rw [portsC,List.length_append]
  omega

theorem pathCount (i : ℕ) : (pathsIter P x.1 x.2 i).length ≤ (d + 2) ^ i := by
  induction i with
  | zero => simp [pathsIter]
  | succ i ih =>
    rw [pathsIter,pathStep,pow_succ]
    refine (lengthFlat _ _ (d+2) ?_).trans (Nat.mul_le_mul_right _ ih)
    intro p _
    refine (lengthFlat _ _ 1 ?_).trans ?_
    · intro y _
      split_ifs <;> simp
    · simpa only [Nat.mul_one] using portCount P p.2

theorem vertices_length (l : List (Fin n)) {k : ℕ} (h : l.length ≤ k) :
    (encVertices (l.map Fin.val)).length ≤ listCap k n := by
  refine BitLength.framed encUnary (by simpa using h) ?_
  intro y hy
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  simpa only [encUnary_apply,List.length_replicate] using v.isLt.le

def reverseTrial (H : ℕ) :=
  [] :: (List.range' 1 H).flatMap (simplePathsC P x.1 x.2)

theorem reverse_length (H : ℕ) (t : List (Fin n)) (ht : t ∈ reverseTrial P x H) :
    t.length ≤ H + 1 := by
  rcases List.mem_cons.mp ht with rfl|ht
  · simp
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ht
  rw [length_simplePathsC P _ _ _ _ h]
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  simp only [Nat.one_mul] <;> omega

end

section
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ z, DirectedProblem (Fin (n z)) d} {x : ∀ z, Context (n z)} {k H : E → ℕ}

theorem paths_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hk : Realize e ρ encUnary k)
    (hb : PolyBounded (fun z => (e (ρ z)).length) (fun z => (d + 2) ^ k z)) :
    Realize e ρ encPaths (fun z => (pathsIter (P z) (x z).1 (x z).2 (k z)).map partialPath) := by
  have hn := (readSize hr).unaryAmount
  have hs := pairCap_poly (listCap_poly (hk.unaryAmount.add (.const 1)) hn)
    (((PolyBounded.const 3).mul hn).add (.const 7))
  obtain ⟨Q,hQ⟩ := (listCap_poly hb hs).exists_polynomial
  let state (z : E) (i : ℕ) := (pathsIter (P z) (x z).1 (x z).2 i).map partialPath
  refine Realize.trace (state := state) hk ?_ ?_ Q ?_
  · exact single ((single (hx.post (ComputableInPolyTime.snd encFlag encUnary))).pair hx)
  · obtain ⟨p,hp,he⟩ := hr
    refine ⟨_,advance_poly.comp ((hp.comp (ComputableInPolyTime.fst e encPaths)).prod
      (ComputableInPolyTime.snd e encPaths)),?_⟩
    rintro ⟨⟨z,i⟩,_⟩
    change advance (p (ρ z)) (state z i) = state z (i+1)
    unfold state
    rw [he,advance_eq,pathsIter]
  · intro z i hi
    refine le_trans ?_ (hQ z)
    unfold state
    refine BitLength.framed encPath (by
      rw [List.length_map]
      exact (pathCount (P z) (x z) i).trans (Nat.pow_le_pow_right (by omega) hi)) ?_
    intro y hy
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    refine pair_length (vertices_length p.1 ?_) (dart_length p.2)
    rw [length_pathsIter (P z) _ _ i _ hp]
    omega

theorem simplePaths_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hk : Realize e ρ encUnary k)
    (hb : PolyBounded (fun z => (e (ρ z)).length) (fun z => (d + 2) ^ k z)) :
    Realize e ρ encSupport
      (fun z => (simplePathsC (P z) (x z).1 (x z).2 (k z)).map (List.map Fin.val)) := by
  have h := paths_realize (P := P) (x := x) hr hx hk hb
  simpa only [simplePathsC,List.map_map,Function.comp_def,partialPath,List.map_reverse] using
    h.post (ComputableInPolyTime.map
      ((listReverse encUnary).comp (ComputableInPolyTime.fst encVertices encDart)))

theorem lens_realize (hH : Realize e ρ encUnary H) :
    Realize e ρ encVertices (fun z => List.range' 1 (H z)) := by
  have h : ComputableInPolyTime (fun j : ℕ => 1 + j) encUnary encUnary :=
    unary_add' (const 1) ComputableInPolyTime.id'
  obtain ⟨p,hp,he⟩ := hH
  refine ⟨_,(ComputableInPolyTime.map h).comp (unary_range' hp),fun z => ?_⟩
  change (List.range (p (ρ z))).map (fun j => 1+j) = _
  rw [he]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_map,List.getElem_range,List.getElem_range',Nat.one_mul]

theorem reverse_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hH : Realize e ρ encUnary H)
    (hb : Realize e ρ encUnary (fun z => (d + 2) ^ H z)) :
    Realize e ρ encSupport (fun z => (reverseTrial (P z) (x z) (H z)).map (List.map Fin.val)) := by
  simp only [reverseTrial,List.map_cons,List.map_nil,List.map_flatMap]
  refine join (Realize.const _ _ encSupport [[]]) ?_
  refine flat (f := fun z i =>
    (simplePathsC (P z) (x z).1 (x z).2 i).map (List.map Fin.val)) (lens_realize hH) ?_
  let I := {z : E × ℕ // z.2 ∈ List.range' 1 (H z.1)}
  let π (z : I) := z.val.1
  let a (z : I) := z.val.2
  have hw := (hb.extend (c := encUnary) π a).unaryAmount
  refine simplePaths_realize (n := n ∘ π) (P := fun z => P (π z)) (x := fun z => x (π z))
    (k := a) (hr.extend π a) (hx.extend π a)
    ⟨_,ComputableInPolyTime.snd e encUnary,fun _ => rfl⟩ (hw.mono ?_)
  rintro ⟨⟨z,i⟩,hi⟩
  change (d + 2)^i ≤ (d + 2)^H z
  apply Nat.pow_le_pow_right (by omega)
  obtain ⟨j,hj,rfl⟩ := List.mem_range'.mp hi
  change j < H z at hj
  simp only [Nat.one_mul] <;> omega

end
#print axioms paths_realize
#print axioms reverse_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
