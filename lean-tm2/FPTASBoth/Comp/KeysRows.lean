import FPTASBoth.Comp.KeysRequest
import CritFPTAS.ContactAsmN_ballL
import CritFPTAS.ContactAsmN_tabBound_jointQ

/-! Re-express the actual support table as ordered blocks. Inactive
dummy and shifted trials each have a single empty tuple. In a shift the
substituted letter is the outer index of the product. -/
open CritFPTAS (DirectedProblem Letter PublicTable nL epsN)
open CritFPTAS.MSA (MSAConsts TabParams)
open CritFPTAS.KEnum (SuppEnum lettersQ)
open CritFPTAS.ContactAsm (seAppend seBall ballL)
open CritFPTAS.MSATab (seRev seReq seReadBase seRead seDummy seShift seUada
  letterOfC lettersQ_length_nL readBaseC readTableC uadaTableC tabQ)
namespace FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
open Problem

abbrev Block (n : ℕ) := List (List (List (Fin n)))

section
variable {n d : ℕ} (P : DirectedProblem (Fin n) d) (H Q r : ℕ)

def baseBlock (x : Context n) : Block n :=
  let a := requestTrial P x Q
  [reverseTrial P x H,a,a,a,a,[ballL P r x.1 x.2]]

def moved (x : Context n) (ℓ : Letter d) : Context n :=
  (some x.2,(P.shiftTarget x.1 x.2 ℓ).getD x.2)

def atTarget (x : Context n) (ℓ : Letter d) (k : ℕ) (f : Context n → Block n) : Block n :=
  if (P.shiftTarget x.1 x.2 ℓ).isSome then f (moved P x ℓ)
  else List.replicate k [[]]

def readBlock (x : Context n) (ℓ : Letter d) : Block n :=
  baseBlock P H Q r x ++ atTarget P x ℓ 6 (baseBlock P H Q r)

def allBlocks (R : ℕ) (x : Context n) (ℓ : Letter d) : Block n :=
  let a := readBlock P H Q r x ℓ
  let z := [[ballL P (R+1) x.1 x.2]]
  let b := (lettersQ d).flatMap fun lt =>
    atTarget P x ℓ 12 (fun y => readBlock P H Q r y lt)
  (a ++ z) ++ (((a ++ b) ++ z) ++ z)

def blockMap (l : Block n) := l.map (List.map (List.map Fin.val))

def enumeration {T : PublicTable (Fin n) d} (s : SuppEnum T) (j : ℕ) (x : Context n)
    (ℓ : Letter d) := List.ofFn fun i => s.L i j x.1 x.2 ℓ

theorem enum_support {T : PublicTable (Fin n) d} (s : SuppEnum T) (j : ℕ) (x : Context n)
    (ℓ : Letter d) : support s j x ℓ = blockMap (enumeration s j x ℓ) := by
  rw [enumeration,List.ofFn_eq_map,blockMap,List.map_map] <;> rfl

theorem enum_append {T U : PublicTable (Fin n) d} (s : SuppEnum T) (t : SuppEnum U)
    (j : ℕ) (x : Context n) (ℓ : Letter d) :
    enumeration (seAppend s t) j x ℓ = enumeration s j x ℓ ++ enumeration t j x ℓ := by
  change (List.ofFn fun i : Fin (T.k+U.k) => (seAppend s t).L i j x.1 x.2 ℓ) = _
  have h : (fun i : Fin (T.k+U.k) => (seAppend s t).L i j x.1 x.2 ℓ) =
      Fin.append (fun i => s.L i j x.1 x.2 ℓ) (fun i => t.L i j x.1 x.2 ℓ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [seAppend]
  rw [h,List.ofFn_fin_append] <;> rfl

theorem enum_ball (j : ℕ) (x : Context n) (ℓ : Letter d) :
    enumeration (seBall P r) j x ℓ = [[ballL P r x.1 x.2]] := by
  change (List.ofFn fun _ : Fin 1 => [ballL P r x.1 x.2]) = _
  simp [List.ofFn_succ]

theorem enum_base (κ c : ℚ) (B j : ℕ) (x : Context n) (ℓ : Letter d) :
    enumeration (seReadBase P H κ c B Q r) j x ℓ = baseBlock P H Q r x := by
  have ha : enumeration (seRev P H κ c) j x ℓ = [reverseTrial P x H] := by
    change (List.ofFn fun _ : Fin 1 => reverseTrial P x H) = _
    simp [List.ofFn_succ]
  have hb : enumeration (seReq P B Q) j x ℓ = [requestTrial P x Q] := by
    change (List.ofFn fun _ : Fin 1 => requestTrial P x Q) = _
    simp [List.ofFn_succ]
  refine (enum_append (seAppend (seAppend (seAppend (seAppend
    (seRev P H κ c) (seReq P B Q)) (seReq P B Q)) (seReq P B Q)) (seReq P B Q))
    (seBall P r) j x ℓ).trans ?_
  simp only [enum_append,ha,hb,enum_ball,baseBlock,List.cons_append,List.nil_append]

theorem enum_read (κ c : ℚ) (B j : ℕ) (x : Context n) (ℓ : Letter d) :
    enumeration (seRead P H κ c B Q r) j x ℓ = readBlock P H Q r x ℓ := by
  refine (enum_append (seReadBase P H κ c B Q r)
    (seDummy P (seReadBase P H κ c B Q r)) j x ℓ).trans ?_
  rw [enum_base,readBlock]
  apply congrArg (List.append _)
  have hd : CritFPTAS.AH.dummyTarget P x.1 x.2 ℓ = P.shiftTarget x.1 x.2 ℓ := rfl
  unfold enumeration
  cases h : P.shiftTarget x.1 x.2 ℓ with
  | none =>
    simp only [seDummy,hd,h,atTarget,Option.isSome_none,Bool.false_eq_true,if_false,
      List.ofFn_const] <;> rfl
  | some y =>
    simp only [seDummy,hd,h,atTarget,moved,Option.isSome_some,Option.getD_some,↓reduceIte]
    exact enum_base P H Q r κ c B (j+1) (some x.2,y) ℓ

private theorem letterList (d : ℕ) : List.ofFn (letterOfC d) = lettersQ d := by
  have h : ∀ {m : ℕ} (l : List (Letter d)) (hl : l.length = m),
      List.ofFn (fun i : Fin m => l.get (Fin.cast hl.symm i)) = l := by
    rintro _ l rfl
    exact List.ofFn_get l
  exact h (lettersQ d) (lettersQ_length_nL d)

private theorem prod_index {m k : ℕ} (a : Fin m) (b : Fin k)
    (h : a.val * k + b.val < m * k) :
    finProdFinEquiv.symm ⟨a.val * k + b.val,h⟩ = (a,b) := by
  have e : finProdFinEquiv (a,b) = ⟨a.val * k + b.val,h⟩ := by
    ext
    dsimp [finProdFinEquiv]
    ring
  rw [← e,Equiv.symm_apply_apply]

theorem enum_shift {T : PublicTable (Fin n) d} (s : SuppEnum T) (j : ℕ)
    (x : Context n) (ℓ : Letter d) :
    enumeration (seShift P s) j x ℓ = (lettersQ d).flatMap fun lt =>
      atTarget P x ℓ T.k (fun y => enumeration s (j+1) y lt) := by
  have hm {A B : Type} (l : List A) (f : A → List B) : l.flatMap f = (l.map f).flatten := by
    simp only [List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id_eq]
  change (List.ofFn fun i : Fin (nL d * T.k) => (seShift P s).L i j x.1 x.2 ℓ) = _
  rw [List.ofFn_mul,hm,← letterList d,List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext a
  cases h : P.shiftTarget x.1 x.2 ℓ with
  | none => simp [seShift,h,atTarget,List.ofFn_const]
  | some y =>
    simp only [atTarget,moved,h,Option.isSome_some,Option.getD_some,↓reduceIte,enumeration]
    apply congrArg List.ofFn
    funext b
    simp only [seShift,h,prod_index]

theorem enum_all (κ c : ℚ) (B R t j : ℕ) (x : Context n) (ℓ : Letter d) :
    enumeration (seUada P (𝔄 := fun _ => readTableC P H κ c B Q r)
      (fun _ => seRead P H κ c B Q r) R t) j x ℓ =
      allBlocks P H Q r R x ℓ := by
  refine (enum_append (seAppend (seRead P H κ c B Q r) (seBall P (R+1)))
    (seAppend (seAppend (seAppend (seRead P H κ c B Q r) (seShift P (seRead P H κ c B Q r)))
      (seBall P (R+1))) (seBall P (R+1))) j x ℓ).trans ?_
  simp only [enum_append,enum_ball,enum_shift,enum_read,allBlocks]
  <;> rfl

def short (m : ℕ) (l : Block n) : Prop := ∀ s ∈ l, ∀ t ∈ s, t.length ≤ m

theorem short_append {a b : Block n} {m : ℕ} (ha : short m a) (hb : short m b) :
    short m (a ++ b) := by
  intro s h
  exact (List.mem_append.mp h).elim (ha s) (hb s)

theorem short_move (x : Context n) (ℓ : Letter d) (k : ℕ)
    {m : ℕ} {f : Context n → Block n} (hf : ∀ y, short m (f y)) :
    short m (atTarget P x ℓ k f) := by
  unfold atTarget
  split
  · exact hf _
  · intro s hs t ht
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hs
    obtain rfl := List.mem_singleton.mp ht
    exact Nat.zero_le _

theorem short_ball (x : Context n) {m : ℕ} (h : (d+2)^r ≤ m) :
    short m [[ballL P r x.1 x.2]] := by
  intro s hs t ht
  obtain rfl := List.mem_singleton.mp hs
  obtain rfl := List.mem_singleton.mp ht
  exact (CritFPTAS.ContactAsm.N.ballL_length_le CritFPTAS.ContactAsm.N.ballL_sub
    P r x.1 x.2).trans h

theorem short_base (x : Context n) {m : ℕ} (hH : H+1 ≤ m) (hQ : Q+1 ≤ m) (hr : (d+2)^r ≤ m) :
    short m (baseBlock P H Q r x) := by
  intro s hs t ht
  simp only [baseBlock,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (reverse_length _ _ _ t ht).trans hH
  · exact (request_length _ _ _ t ht).trans hQ
  · exact (request_length _ _ _ t ht).trans hQ
  · exact (request_length _ _ _ t ht).trans hQ
  · exact (request_length _ _ _ t ht).trans hQ
  · exact short_ball P r x hr [ballL P r x.1 x.2] List.mem_cons_self t ht

theorem short_all (R : ℕ) (x : Context n) (ℓ : Letter d) {m : ℕ}
    (hH : H+1 ≤ m) (hQ : Q+1 ≤ m) (hr : (d+2)^r ≤ m) (hR : (d+2)^(R+1) ≤ m) :
    short m (allBlocks P H Q r R x ℓ) := by
  have hread (y : Context n) (lt : Letter d) : short m (readBlock P H Q r y lt) :=
    short_append (short_base P H Q r y hH hQ hr)
      (short_move P y lt 6 (short_base P H Q r · hH hQ hr))
  have hs : short m ((lettersQ d).flatMap fun lt =>
      atTarget P x ℓ 12 (fun y => readBlock P H Q r y lt)) := by
    intro s h
    obtain ⟨lt,_,h⟩ := List.mem_flatMap.mp h
    exact short_move P x ℓ 12 (f := fun y => readBlock P H Q r y lt)
      (fun y => hread y lt) s h
  have hz := short_ball P (R+1) x hR
  exact short_append (short_append (hread x ℓ) hz)
    (short_append (short_append (short_append (hread x ℓ) hs) hz) hz)

end

variable {d : ℕ} (K : MSAConsts d) (a : Visit d)

abbrev table (t : ℕ) :=
  CritFPTAS.MSARun.sEsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) t

def extra := (d+2)^K.tp.r₁ + (d+2)^(K.tp.R+1) + 1

theorem actual_row (t j : ℕ) (x : Context a.x.n) (ℓ : Letter d) :
    enumeration (table K a t) j x ℓ = allBlocks (problem a)
      (K.tp.CH * Params.cutoff K a) (K.tp.CQ * Params.cutoff K a) K.tp.r₁ K.tp.R x ℓ :=
  enum_all (problem a) (K.tp.CH * Params.cutoff K a) (K.tp.CQ * Params.cutoff K a)
    K.tp.r₁ K.tp.κ K.tp.c K.tp.B K.tp.R t j x ℓ

theorem actual_length (t j : ℕ) (x : Context a.x.n) (ℓ : Letter d)
    (i : Fin (CritFPTAS.MSARun.tabsR K (Fin a.x.n) (problem a) a.x.n (epsN a.x.m) t).k)
    (u : List (Fin a.x.n)) (hu : u ∈ (table K a t).L i j x.1 x.2 ℓ) :
    u.length ≤ (K.tp.CH+K.tp.CQ) * Params.cutoff K a + extra K := by
  have hm : (table K a t).L i j x.1 x.2 ℓ ∈ enumeration (table K a t) j x ℓ :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [actual_row] at hm
  refine short_all _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ _ hm u hu <;> unfold extra <;>
    rw [Nat.add_mul] <;> omega

#print axioms actual_row
#print axioms actual_length
end FPTASBoth.HardInput.Store.CompAlg.MixRow.EKeys
