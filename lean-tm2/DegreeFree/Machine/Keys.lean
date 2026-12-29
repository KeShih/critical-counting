import DegreeFree.Machine.Params

/-! Unary addresses for the physical slots and the full scan state.
The key list enumerates every possible lookup on both tapes. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

abbrev Port := Slot ℕ
abbrev Addr := Port × ℕ × ℕ
abbrev encPort : Port ↪ List Bool := encProd encUnary encBool
abbrev encAddr : Addr ↪ List Bool := encProd encPort (encProd encUnary encUnary)

abbrev Point (x : Input) := Slot (Ix x)
abbrev Cell (x : Input) := Key (Ix x) (block x)

def port {m : ℕ} (a : Slot (Fin m)) : Port := (a.1.val,a.2)
def addr {m d : ℕ} (k : Key (Fin m) d) : Addr := (port k.1,k.2.1.val,k.2.2.val)

@[simp] theorem port_eq {m : ℕ} {a b : Slot (Fin m)} : port a = port b ↔ a = b := by
  simp [port,Prod.ext_iff,Fin.ext_iff]

@[simp] theorem addr_eq {m d : ℕ} {k l : Key (Fin m) d} : addr k = addr l ↔ k = l := by
  simp [addr,port,Prod.ext_iff,Fin.ext_iff]

def cells (x : Input) : List (Cell x) := allSlots x.2.1.length ×ˢ
  (List.finRange (block x) ×ˢ List.finRange (block x))

def ports (x : Input) := (allSlots x.2.1.length).map port
def keys (x : Input) := (cells x).map addr

theorem mem_cells (x : Input) (k : Cell x) : k ∈ cells x := by
  rcases k with ⟨⟨e,_|_⟩,i,j⟩ <;> simp [cells,allSlots,List.mem_product,List.mem_finRange]

theorem length_cells (x : Input) :
    (cells x).length = keyCount x.2.1.length (block x) := by
  simp [cells,allSlots,keyCount,List.length_product]
  ring

section Grid
variable {A B C D X : Type} {e : X ↪ List Bool} {ea : A ↪ List Bool} {eb : B ↪ List Bool}

theorem grid_poly {l : X → List A} {r : X → List B}
    (hl : ComputableInPolyTime l e (encList ea)) (hr : ComputableInPolyTime r e (encList eb)) :
    ComputableInPolyTime (fun x => l x ×ˢ r x) e (encList (encProd ea eb)) := by
  have hq := ComputableInPolyTime.snd (encList eb) ea
  have hs := ComputableInPolyTime.fst (encList eb) ea
  have ht := mapWith (ComputableInPolyTime.id' (encIn := encProd ea eb)) hq hs
  exact flatMapWith ht hr hl

theorem grid_map (l : List A) (r : List B) (f : A → C) (g : B → D) :
    (l ×ˢ r).map (fun p => (f p.1,g p.2)) = l.map f ×ˢ r.map g := by
  change (l.flatMap fun a => r.map (Prod.mk a)).map _ =
    (l.map f).flatMap fun c => (r.map g).map (Prod.mk c)
  simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]

theorem indices (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  (map_range_fin _ Fin.val id fun _ => rfl).trans (List.map_id _)

theorem ports_poly : ComputableInPolyTime ports encInput (encList encPort) := by
  have h := grid_poly (ComputableInPolyTime.range.comp (length_list' rows_poly))
    (const (encOut := encList encBool) [true,false])
  refine h.of_enc_eq fun x => congrArg (encList encPort) ?_
  have g := grid_map (List.finRange x.2.1.length) [true,false] Fin.val id
  rw [indices,List.map_id] at g
  exact g

theorem keys_poly : ComputableInPolyTime keys encInput (encList encAddr) := by
  have hi := ComputableInPolyTime.range.comp block_poly
  refine (grid_poly ports_poly (grid_poly hi hi)).of_enc_eq fun x => congrArg (encList encAddr) ?_
  unfold keys cells addr
  have g := grid_map (List.finRange (block x)) (List.finRange (block x)) Fin.val Fin.val
  rw [indices] at g
  exact (grid_map (allSlots x.2.1.length) _ port
    (fun p : Fin (block x) × Fin (block x) => (p.1.val,p.2.val))).trans
    (congrArg (fun r => ports x ×ˢ r) g)

end Grid

abbrev Tab (A : Type) := List (Addr × A)
abbrev encTab {A : Type} (ea : A ↪ List Bool) := encList (encProd encAddr ea)

def dump {A : Type} (x : Input) (v : Cell x → A) : Tab A :=
  (cells x).map fun k => (addr k,v k)

section Lookup
variable {A : Type} (z : A)

theorem lookup_dump (x : Input) (v : Cell x → A) (k : Cell x) :
    fetch z (dump x v) (addr k) = v k := by
  have hk := mem_cells x k
  unfold dump
  generalize cells x = l at *
  induction l with
  | nil => simp at hk
  | cons b l ih =>
    rw [List.map_cons,fetch]
    by_cases h : k = b
    · subst b; rw [ite_eq_left rfl]
    · rw [ite_eq_right (mt addr_eq.mp h)]
      exact ih ((List.mem_cons.mp hk).resolve_left h)

private theorem lookup_filter (l : Tab A) (a : Addr) :
    fetch z l a = ((l.filter fun p => decide (a = p.1)).headD (a,z)).2 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,q⟩ := p
    by_cases h : a = b <;> simp [fetch,h,ih]

theorem lookup_poly (ea : A ↪ List Bool) :
    ComputableInPolyTime (fun p : Addr × Tab A => fetch z p.2 p.1)
      (encProd encAddr (encTab ea)) ea := by
  have ha := ComputableInPolyTime.fst encAddr (encTab ea)
  have hl := ComputableInPolyTime.snd encAddr (encTab ea)
  have ht := (ComputableInPolyTime.fst encAddr (encProd encAddr ea)).decide_eq'
    (ComputableInPolyTime.snd encAddr (encProd encAddr ea)).fst'
  have hf := filterWith ht ha hl
  have h := listHeadDWithInput hf (ha.prod (const z))
  exact h.snd'.of_enc_eq fun p => congrArg ea (lookup_filter z p.2 p.1)

end Lookup

#print axioms keys_poly
#print axioms lookup_poly
end FPTASBoth.Ising.Uniform
