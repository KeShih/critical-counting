import DegreeFree.Machine.Mixture

/-! The first marked coordinate determines one retry. All preceding
items are prepended at once. This evaluates the recursive cut using
list operations of polynomial cost. -/

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

def prepend (l : SList Port) (m : Mix Port) : Mix Port := m.map fun p => (p.1,l ++ p.2)

theorem prepend_nil (m : Mix Port) : prepend [] m = m := by simp [prepend]
theorem prepend_cons (p : Signed) (l : SList Port) (m : Mix Port) :
    prepend (p :: l) m = put p.1 p.2 (prepend l m) := by
  simp [prepend,put,List.map_map,Function.comp_def]

def firstCut (C : List Port) (l : SList Port) :=
  (l.map fun p => decide (p.1 ∈ C)).idxOf true

def finishCut (keep : Bool) (a : Port) (s : ℚ) (m : Mix Port) (p : Signed) : Mix Port :=
  let t := retryMix a p.1 p.2 s m
  if keep then put p.1 p.2 t else t

def shortcut (C : List Port) (keep : Bool) (a : Port) (s : ℚ) (m : Mix Port)
    (l : SList Port) : Mix Port :=
  let i := firstCut C l
  prepend (l.take i) (if i < l.length then finishCut keep a s m (l.getD i pad) else blank)

theorem shortcut_eq (C : List Port) (keep : Bool) (a : Port) (s : ℚ) (m : Mix Port)
    (l : SList Port) : shortcut C keep a s m l = cutOne C.toFinset keep a s m l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b,σ⟩ := p
    rw [cutOne]
    by_cases hb : b ∈ C
    · have hi : firstCut C ((b,σ) :: l) = 0 := by simp [firstCut,hb]
      simp [shortcut,hi,prepend_nil,finishCut,hb]
    · have hi : firstCut C ((b,σ) :: l) = firstCut C l + 1 := by
        simp [firstCut,hb,List.idxOf_cons_ne]
      rw [ite_eq_right (by simpa using hb : b ∉ C.toFinset),← ih]
      simp only [shortcut,hi,List.take_succ_cons,prepend_cons,List.length_cons,
        Nat.succ_lt_succ_iff,List.getD_cons_succ]

section Certificates
variable {X : Type} {e : X ↪ List Bool} {l : X → SList Port} {C : X → List Port}
  {a : X → Port} {s : X → ℚ} {keep : X → Bool} {m v : X → Mix Port} {p : X → Signed}

theorem prepend_poly (hl : ComputableInPolyTime l e encSL)
    (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun x => prepend (l x) (m x)) e encMix := by
  have h := ComputableInPolyTime.snd encSL encTerm
  exact mapWith (h.fst'.prod (listAppend' (ComputableInPolyTime.fst _ _) h.snd')) hl hm

theorem firstCut_poly (hc : ComputableInPolyTime C e (encList encPort))
    (hl : ComputableInPolyTime l e encSL) :
    ComputableInPolyTime (fun x => firstCut (C x) (l x)) e encUnary := by
  have ht := decide_mem (ComputableInPolyTime.fst (encList encPort) encSigned)
    (ComputableInPolyTime.snd (encList encPort) encSigned).fst'
  exact idxOfWithInput (mapWith ht hc hl) (const true)

theorem finishCut_poly (hk : ComputableInPolyTime keep e encBool)
    (ha : ComputableInPolyTime a e encPort) (hs : ComputableInPolyTime s e encRat)
    (hm : ComputableInPolyTime m e encMix) (hp : ComputableInPolyTime p e encSigned) :
    ComputableInPolyTime (fun x => finishCut (keep x) (a x) (s x) (m x) (p x)) e encMix := by
  have hq := ComputableInPolyTime.ite hp.snd' (rat_neg.comp hs) hs
  have ht := ite_decide (hp.fst'.decide_eq' ha) (mulR_poly.comp (hq.prod hm)) (const blank)
  exact ComputableInPolyTime.ite hk (put_poly hp.fst' hp.snd' ht) ht

theorem cutOne_poly (hc : ComputableInPolyTime C e (encList encPort))
    (hk : ComputableInPolyTime keep e encBool) (ha : ComputableInPolyTime a e encPort)
    (hs : ComputableInPolyTime s e encRat) (hm : ComputableInPolyTime m e encMix)
    (hl : ComputableInPolyTime l e encSL) :
    ComputableInPolyTime
      (fun x => cutOne (C x).toFinset (keep x) (a x) (s x) (m x) (l x)) e encMix := by
  have hi := firstCut_poly hc hl
  have ht := finishCut_poly hk ha hs hm (listGetDWithInput hl hi pad)
  have hz := ite_decide (unary_lt' hi (length_list' hl)) ht (const blank)
  exact (prepend_poly (listTakeWithInput hl hi) hz).of_enc_eq fun _ =>
    congrArg encMix (shortcut_eq _ _ _ _ _ _).symm

theorem cut_poly (hc : ComputableInPolyTime C e (encList encPort))
    (hk : ComputableInPolyTime keep e encBool) (ha : ComputableInPolyTime a e encPort)
    (hs : ComputableInPolyTime s e encRat) (hv : ComputableInPolyTime v e encMix)
    (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime
      (fun x => cut (C x).toFinset (keep x) (a x) (s x) (v x) (m x)) e encMix := by
  have hx := ComputableInPolyTime.fst e encTerm
  have ht := ComputableInPolyTime.snd e encTerm
  have hu := cutOne_poly (hc.comp hx) (hk.comp hx) (ha.comp hx) (hs.comp hx) (hm.comp hx) ht.snd'
  exact flatMapWith (times_poly ht.fst' hu) id' hv

end Certificates
#print axioms cut_poly
end FPTASBoth.Ising.Uniform
