import FPTASBoth.Comp.KeysPaths

/-! The decoder does not fail on a bad port. It stays in place, except
that the separator resets the current dart to the issuing dart. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CritFPTAS (DirectedProblem)
open CritFPTAS.MSATab (decodeC decodeFromC portsC)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem

abbrev Cursor (n : ℕ) := Context n × List (Fin n)
abbrev encCursor := encProd encDart encVertices
abbrev encDecode := encProd encVertices encCursor

def cursor {n : ℕ} (c : Cursor n) := (dart c.1,c.2.map Fin.val)

def decodeNext (d : ℕ) (r : Raw) (x : Dart) (c : Dart × List ℕ) (j : ℕ) :=
  if j = d + 1 then (x,c.2) else
    let y := atIndex (ports r c.1) j
    if y.1 then (fresh c.1 y.2,c.2 ++ [y.2]) else c

theorem decodeNext_poly {A : Type} {e : A ↪ List Bool} {r : A → Raw} {x : A → Dart}
    {c : A → Dart × List ℕ} {j : A → ℕ} (d : ℕ)
    (hr : ComputableInPolyTime r e encRaw) (hx : ComputableInPolyTime x e encDart)
    (hc : ComputableInPolyTime c e encCursor) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => decodeNext d (r a) (x a) (c a) (j a)) e encCursor := by
  have hy := atIndexPoly (portsPoly hr hc.fst') hj
  exact ite_decide (hj.decide_eq' (const (d+1))) (hx.prod hc.snd')
    (ComputableInPolyTime.ite hy.fst' ((freshPoly.comp (hc.fst'.prod hy.snd')).prod
      (listAppend' hc.snd' (cons' hy.snd' (const [])))) hc)

section
variable {d n : ℕ} (P : DirectedProblem (Fin n) d) (x : Context n)

def walk (c : Cursor n) (j : Fin (d+2)) : Cursor n :=
  if j.val = d + 1 then (x,c.2) else
    match (portsC P c.1.1 c.1.2)[j.val]? with
    | none => c
    | some y => ((some c.1.2,y),c.2 ++ [y])

theorem decodeNext_eq (c : Cursor n) (j : Fin (d+2)) :
    decodeNext d (Problem.pack P) (dart x) (cursor c) j.val = cursor (walk P x c j) := by
  simp only [decodeNext,cursor,portAt_eq,walk]
  by_cases h : j.val = d + 1
  · simp [h]
  · cases hy : (portsC P c.1.1 c.1.2)[j.val]? <;>
      simp [h,hy,flag,cursor,fresh,dart]

theorem walk_length (w : List (Fin (d+2))) (c : Cursor n) :
    (w.foldl (walk P x) c).2.length ≤ c.2.length + w.length := by
  induction w generalizing c with
  | nil => simp
  | cons j w ih =>
    have h : (walk P x c j).2.length ≤ c.2.length + 1 := by
      unfold walk
      split
      · simp
      · split <;> simp
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by omega)

theorem walk_decode (w : List (Fin (d+2))) (c : Cursor n) :
    (w.foldl (walk P x) c).2 = c.2 ++ decodeFromC P x.2 x.1 c.1.1 c.1.2 w := by
  induction w generalizing c with
  | nil => simp [decodeFromC]
  | cons j w ih =>
    rw [List.foldl_cons,ih,decodeFromC]
    by_cases h : j.val = d + 1
    · simp [h,walk]
    · cases hy : (portsC P c.1.1 c.1.2)[j.val]? <;> simp [walk,h,hy,List.append_assoc]

theorem decode_length (w : List (Fin (d+2))) :
    (decodeC P x.1 x.2 w).length ≤ w.length + 1 := by
  have h := walk_length P x w (x,[])
  rw [walk_decode] at h
  simpa only [List.nil_append,List.length_nil,Nat.zero_add,decodeC,List.length_cons,
    Nat.add_le_add_iff_right] using h

def decodeState (w : List (Fin (d+2))) (i : ℕ) :=
  ((w.drop i).map Fin.val, cursor ((w.take i).foldl (walk P x) (x,[])))

theorem decodeState_length (w : List (Fin (d+2))) (i : ℕ) :
    (encDecode (decodeState P x w i)).length ≤ pairCap (listCap w.length (d+2))
      (pairCap (3*n+7) (listCap w.length n)) := by
  refine pair_length (vertices_length _ (List.drop_sublist _ _).length_le)
    (pair_length (dart_length _) (vertices_length _ ?_))
  have h := walk_length P x (w.take i) (x,[])
  exact h.trans (by simpa using (List.take_sublist i w).length_le)

end

section
variable {A E : Type} {e : A ↪ List Bool} {ρ : E → A} {n : E → ℕ} {d : ℕ}
    {P : ∀ z, DirectedProblem (Fin (n z)) d} {x : ∀ z, Context (n z)}
    {w : E → List (Fin (d+2))}

theorem decode_realize (hr : Realize e ρ encRaw (fun z => Problem.pack (P z)))
    (hx : Realize e ρ encDart (fun z => dart (x z)))
    (hw : Realize e ρ encVertices (fun z => (w z).map Fin.val)) :
    Realize e ρ encVertices (fun z => (decodeC (P z) (x z).1 (x z).2 (w z)).map Fin.val) := by
  have hn := (readSize hr).unaryAmount
  have hl : Realize e ρ encUnary (fun z => (w z).length) := by
    obtain ⟨f,hf,he⟩ := hw
    exact ⟨_,length_list' hf,fun z => (congrArg List.length (he z)).trans (List.length_map _)⟩
  have hlen := hl.unaryAmount
  obtain ⟨Q,hQ⟩ := (pairCap_poly (listCap_poly hlen (.const (d+2)))
    (pairCap_poly (((PolyBounded.const 3).mul hn).add (.const 7))
      (listCap_poly hlen hn))).exists_polynomial
  let state (z : E) := decodeState (P z) (x z) (w z)
  have ht : Realize e ρ encDecode (fun z => state z (w z).length) := by
    refine Realize.trace (state := state) hl ?_ ?_ Q ?_
    · simpa only [state,decodeState,List.drop_zero,List.take_zero,List.foldl_nil,
        cursor,List.map_nil] using hw.pair (hx.pair (Realize.const ρ e encVertices []))
    · obtain ⟨g,hg,hg'⟩ := hr
      obtain ⟨p,hp,hp'⟩ := hx
      have ha := ComputableInPolyTime.fst e encDecode
      have hs := ComputableInPolyTime.snd e encDecode
      refine ⟨_,(listDropWithInput hs.fst' (const 1)).prod
        (decodeNext_poly d (hg.comp ha) (hp.comp ha) hs.snd'
          (listGetDWithInput hs.fst' (const 0) 0)),?_⟩
      rintro ⟨⟨z,i⟩,hi⟩
      change i < (w z).length at hi
      change ((state z i).1.drop 1,
        decodeNext d (g (ρ z)) (p (ρ z)) (state z i).2 ((state z i).1.getD 0 0)) =
          state z (i+1)
      dsimp only [state,decodeState]
      rw [hg',hp',List.drop_eq_getElem_cons hi,List.map_cons,List.take_succ_eq_append_getElem hi,
        List.foldl_append]
      exact Prod.ext rfl (decodeNext_eq _ _ _ _)
    · exact fun z i _ => (decodeState_length (P z) (x z) (w z) i).trans (hQ z)
  have hu := ht.post (ComputableInPolyTime.snd encVertices encCursor).snd'
  have hv : Realize e ρ encVertices
      (fun z => (decodeFromC (P z) (x z).2 (x z).1 (x z).1 (x z).2 (w z)).map Fin.val) := by
    simpa only [state,decodeState,cursor,List.take_length,walk_decode,List.nil_append] using hu
  exact join (single (hx.post (ComputableInPolyTime.snd encFlag encUnary))) hv

end
#print axioms decode_realize
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
