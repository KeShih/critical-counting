import FPTASBoth.Ising.DP.Ports

/-! A finite list of names, with polynomial-time access to all four fields
of the turn network. Internal edge names carry a binary vertex and a unary
slot. External edge names carry a zero and the unary row number. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Ising.Proposal
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

namespace FPTASBoth.Ising.DP

abbrev Edge := Bool × Port
abbrev Dart := Edge × Bool
abbrev encEdge : Edge ↪ List Bool := encProd encBool encPort
abbrev encDart : Dart ↪ List Bool := encProd encEdge encBool
abbrev D (n m Δ : ℕ) := XDart (Fin n) (Fin m) Δ

variable {n m Δ : ℕ}

def packEdge {d : ℕ} : ((Fin n × Fin d) ⊕ Fin m) → Edge
  | .inl p => (true,p.1.val,p.2.val)
  | .inr i => (false,0,i.val)

def packDart (a : D n m Δ) : Dart := (packEdge a.1,a.2)

@[simp] theorem packDart_eq {a b : D n m Δ} : packDart a = packDart b ↔ a = b := by
  obtain ⟨p | i, s⟩ := a <;> obtain ⟨q | j, t⟩ := b <;>
    simp [packDart, packEdge, Prod.ext_iff, Fin.ext_iff]

def edgeNames (n m Δ : ℕ) : List Edge :=
  ((List.range n).flatMap fun v => (List.range (Δ - 1)).map fun i => (true,v,i)) ++
    (List.range m).map fun j => (false,0,j)

def darts (n m Δ : ℕ) : List Dart :=
  (edgeNames n m Δ).flatMap fun t => [(t,true),(t,false)]

theorem edgeNames_eq (n m Δ : ℕ) :
    (edgeList n m Δ).map packEdge = edgeNames n m Δ := by
  rw [edgeList, List.map_append, List.map_map, List.map_map, internalList, List.map_flatMap,
    edgeNames]
  apply congrArg₂ (fun l r : List Edge => l ++ r)
  · rw [List.flatMap_def, List.flatMap_def]
    refine congrArg List.flatten (map_range_fin _ _ _ ?_)
    intro v
    rw [List.map_map]
    exact map_range_fin _ _ _ fun _ => rfl
  · exact map_range_fin _ _ _ fun _ => rfl

theorem darts_eq (n m Δ : ℕ) :
    (dartList n m Δ).map packDart = darts n m Δ := by
  rw [dartList, darts, ← edgeNames_eq, List.map_flatMap, List.flatMap_map] <;> rfl

section Certificates
variable {A : Type} {e : A ↪ List Bool} {nv ne : A → ℕ}

theorem edgeNames_poly (Δ : ℕ) (hn : ComputableInPolyTime nv e encUnary)
    (hm : ComputableInPolyTime ne e encUnary) :
    ComputableInPolyTime (fun a => edgeNames (nv a) (ne a) Δ) e (encList encEdge) := by
  have hv : ComputableInPolyTime
      (fun v : ℕ => (List.range (Δ - 1)).map fun i => (true,v,i))
      encUnary (encList encEdge) := by
    refine mapConst _ (f := fun v i => (true,v,i)) ?_
    intro i _
    exact (ComputableInPolyTime.const true).prod
      (unary_to_binary.prod (ComputableInPolyTime.const i))
  have hj : ComputableInPolyTime (fun j : ℕ => (false,0,j)) encUnary encEdge :=
    (ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const 0).prod id')
  have hin := flatMapWith (hv.comp (ComputableInPolyTime.snd e encUnary)) id'
    (ComputableInPolyTime.range.comp hn)
  exact listAppend' hin ((ComputableInPolyTime.map hj).comp (ComputableInPolyTime.range.comp hm))

theorem darts_poly (Δ : ℕ) (hn : ComputableInPolyTime nv e encUnary)
    (hm : ComputableInPolyTime ne e encUnary) :
    ComputableInPolyTime (fun a => darts (nv a) (ne a) Δ) e (encList encDart) := by
  have ht := ComputableInPolyTime.snd e encEdge
  have hpair : ComputableInPolyTime (fun p : A × Edge => [(p.2,true),(p.2,false)])
      (encProd e encEdge) (encList encDart) :=
    cons' (ht.prod (ComputableInPolyTime.const true))
      (cons' (ht.prod (ComputableInPolyTime.const false)) (ComputableInPolyTime.const []))
  exact flatMapWith hpair id' (edgeNames_poly Δ hn hm)

end Certificates

def backwards (a : Dart) : Dart := (a.1,!a.2)

def headAt (r : Run) (a : Dart) : Port :=
  if a.1.1 then (a.1.2.1, if a.2 then a.1.2.2 + 1 else a.1.2.2)
  else endpoint r (!a.2) a.1.2.2

def tailAt (r : Run) (a : Dart) : Port := headAt r (backwards a)

def weight (Δ : ℕ) (a : Dart) : ℚ :=
  if a.1.1 then 1 else 1 / ((Δ - 1 : ℕ) : ℚ)

def height (Δ : ℕ) (a : Dart) : ℚ :=
  if a.1.1 then
    ((if a.2 then Δ - 1 - a.1.2.2 else a.1.2.2 + 1 : ℕ) : ℚ) / ((Δ - 1 : ℕ) : ℚ)
  else 1

def edgeFactor (r : Run) (a : Dart) : ℚ :=
  if a.1.1 then 1
  else if a.1.2.2 < r.2 + 1 then Paper.coupling (atRow r.1 a.1.2.2).2.2 else 0

def turn (Δ : ℕ) (r : Run) (a b : Dart) : ℚ :=
  if tailAt r b = headAt r a ∧ b ≠ backwards a then
    weight Δ b * height Δ b / height Δ a
  else 0

def net (Δ : ℕ) (r : Run) : TurnNet Port Dart ℚ where
  head := headAt r
  tail := tailAt r
  Q := turn Δ r
  r a := edgeFactor r a / weight Δ a

section Certificates
variable {A : Type} {e : A ↪ List Bool} {r : A → Run} {a b : A → Dart}

theorem backwards_poly (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => backwards (a x)) e encDart :=
  ha.fst'.prod (bool_not.comp ha.snd')

theorem head_poly (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => headAt (r x) (a x)) e encPort := by
  have hi := ha.fst'.snd'.snd'
  have hp := ha.fst'.snd'.fst'.prod
    (ComputableInPolyTime.ite ha.snd' (unary_add' hi (ComputableInPolyTime.const 1)) hi)
  exact ComputableInPolyTime.ite ha.fst'.fst' hp (endpoint_poly hr (bool_not.comp ha.snd') hi)

theorem tail_poly (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => tailAt (r x) (a x)) e encPort :=
  head_poly hr (backwards_poly ha)

theorem weight_poly (Δ : ℕ) (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => weight Δ (a x)) e encRat :=
  ComputableInPolyTime.ite ha.fst'.fst' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.const (1 / ((Δ - 1 : ℕ) : ℚ)))

theorem height_poly (Δ : ℕ) (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => height Δ (a x)) e encRat := by
  have hi := ha.fst'.snd'.snd'
  have hh := ComputableInPolyTime.ite ha.snd'
    (unary_sub' (ComputableInPolyTime.const (Δ - 1)) hi)
    (unary_add' hi (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite ha.fst'.fst'
    (rat_div' (rat_natCast.comp (unary_to_binary.comp hh))
      (ComputableInPolyTime.const ((Δ - 1 : ℕ) : ℚ))) (ComputableInPolyTime.const 1)

theorem edgeFactor_poly (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => edgeFactor (r x) (a x)) e encRat := by
  have hi := ha.fst'.snd'.snd'
  have hk := unary_add' hr.snd' (ComputableInPolyTime.const 1)
  have hβ := (atRow_poly hr.fst' hi).snd'.snd'
  have ht := rat_div' (rat_sub' hβ (ComputableInPolyTime.const 1))
    (rat_add' hβ (ComputableInPolyTime.const 1))
  exact ComputableInPolyTime.ite ha.fst'.fst' (ComputableInPolyTime.const 1)
    (ite_decide (unary_lt' hi hk) ht (ComputableInPolyTime.const 0))

theorem r_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) :
    ComputableInPolyTime (fun x => (net Δ (r x)).r (a x)) e encRat :=
  rat_div' (edgeFactor_poly hr ha) (weight_poly Δ ha)

theorem turn_poly (Δ : ℕ) (hr : ComputableInPolyTime r e encRun)
    (ha : ComputableInPolyTime a e encDart) (hb : ComputableInPolyTime b e encDart) :
    ComputableInPolyTime (fun x => (net Δ (r x)).Q (a x) (b x)) e encRat := by
  have he := (tail_poly hr hb).decide_eq' (head_poly hr ha)
  have hn := decide_ne hb (backwards_poly ha)
  have hw := rat_mul' (weight_poly Δ hb) (height_poly Δ hb)
  exact ite_decide (decide_and he hn) (rat_div' hw (height_poly Δ ha))
    (ComputableInPolyTime.const 0)

end Certificates

section Exact

theorem backwards_eq (a : D n m Δ) : backwards (packDart a) = packDart (rev a) := rfl

theorem weight_eq (a : D n m Δ) : weight Δ (packDart a) = wQ a := by
  obtain ⟨p | i,s⟩ := a <;> rfl

theorem height_eq (a : D n m Δ) : height Δ (packDart a) = hQ a := by
  obtain ⟨p | i,_ | _⟩ := a <;> rfl

variable (x : Checked Δ) (k : Fin x.val.2.1.length)
  (a b : D x.val.1 x.val.2.1.length Δ)

theorem head_eq :
    headAt (runAt x k) (packDart a) = packPort ((rawNet (graph x) (fits x) k).head a) := by
  obtain ⟨p | i,_ | _⟩ := a
  · rfl
  · rfl
  · exact endpoint_fst x k i
  · exact endpoint_snd x k i

theorem tail_eq :
    tailAt (runAt x k) (packDart a) = packPort ((rawNet (graph x) (fits x) k).tail a) := by
  rw [tailAt, backwards_eq, head_eq]
  obtain ⟨p | i,_ | _⟩ := a <;> rfl

theorem edgeFactor_eq :
    edgeFactor (runAt x k) (packDart a) =
      tQ (Δ := Δ) ((graph x).prefixQ (k.val + 1)) a.1 := by
  obtain ⟨p | i,s⟩ := a
  · rfl
  · change (if i.val < k.val + 1 then Paper.coupling (atRow x.val.2.1 i.val).2.2 else 0) = _
    rw [atRow_eq] <;> rfl

theorem r_eq :
    (net Δ (runAt x k)).r (packDart a) = (rawNet (graph x) (fits x) k).r a := by
  change edgeFactor _ _ / weight _ _ = _
  rw [edgeFactor_eq, weight_eq] <;> rfl

theorem turn_eq :
    (net Δ (runAt x k)).Q (packDart a) (packDart b) =
      (rawNet (graph x) (fits x) k).Q a b := by
  let N := rawNet (graph x) (fits x) k
  change turn Δ (runAt x k) (packDart a) (packDart b) =
    if N.tail b = N.head a ∧ b ≠ rev a then wQ b * hQ b / hQ a else 0
  simp only [turn, tail_eq, head_eq, packPort_eq, backwards_eq, ne_eq, packDart_eq,
    weight_eq, height_eq, N]

end Exact

end FPTASBoth.Ising.DP
