import DegreeFree.Machine.Prefixes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-! Signed-list operations on the physical edge indices. The scaling
and pruning operations follow Ising.DP.Mixture. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

variable {m : ℕ}

theorem signL_pack (s : Bool) (l : SList (Slot (Fin m))) :
    signL s (packList l) = packList (signL s l) := by
  cases s <;> simp [signL, packList, List.map_map, Function.comp_def]

theorem mass_pack (u : Mix (Slot (Fin m))) : mass (packMix u) = mass u := by
  simp only [mass, packMix, List.map_map, Function.comp_def]

theorem prune_pack (u : Mix (Slot (Fin m))) : prune (packMix u) = packMix (prune u) := by
  simp only [prune, packMix, List.filter_map, Function.comp_def]

theorem mulR_pack (q : ℚ) (u : Mix (Slot (Fin m))) :
    mulR q (packMix u) = packMix (mulR q u) := by
  rw [mulR, mulR, mass_pack, ← prune_pack]
  apply congrArg prune
  simp only [packMix, List.map_cons, List.map_map, Function.comp_def, signL_pack]
  rfl

private theorem abs_poly : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
  (rat_max.comp (ComputableInPolyTime.id'.prod rat_neg)).of_enc_eq
    fun q => congrArg encRat (abs_eq_max_neg (a := q))

theorem signL_poly : ComputableInPolyTime (fun p : Bool × SList Port => signL p.1 p.2)
    (encProd encBool (encList encSigned)) (encList encSigned) := by
  have hl := ComputableInPolyTime.snd encBool (encList encSigned)
  have hflip := (ComputableInPolyTime.fst encPort encBool).prod
    (bool_not.comp (ComputableInPolyTime.snd encPort encBool))
  exact ComputableInPolyTime.ite (ComputableInPolyTime.fst _ _) hl
    ((ComputableInPolyTime.map hflip).comp hl)

theorem mass_poly : ComputableInPolyTime (mass (D := Port)) encMix encRat :=
  rat_sum.comp (ComputableInPolyTime.map (ComputableInPolyTime.fst encRat (encList encSigned)))

theorem prune_poly : ComputableInPolyTime (prune (D := Port)) encMix encMix :=
  ComputableInPolyTime.filter
    (decide_ne (ComputableInPolyTime.fst encRat (encList encSigned))
      (ComputableInPolyTime.const 0))

theorem mulR_poly : ComputableInPolyTime (fun p : ℚ × Mix Port => mulR p.1 p.2)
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

private theorem fold_retain (N : TurnNet ℕ Port ℚ) (l kept : SList Port) :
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
    · rw [ite_eq_left hm, ite_eq_left hm, ih]
    · rw [ite_eq_right hm, ite_eq_right hm, ih]
      simp [List.reverse_append]

theorem retain_eq (N : TurnNet ℕ Port ℚ) (l : SList Port) :
    retain N l = l.eraseDupsBy (fun p q => decide (N.head p.1 = N.head q.1)) := by
  rw [List.eraseDupsBy_eq_foldl, fold_retain]
  rfl


def mean (d : ℕ) (us : List (Mix Port)) := us.flatMap (times ((d:ℚ)⁻¹))

theorem put_pack (a : Slot (Fin m)) (s : Bool) (u : Mix (Slot (Fin m))) :
    put (port a) s (packMix u) = packMix (put a s u) := by
  simp only [put,packMix,packList,List.map_map,Function.comp_def,List.map_cons]

theorem times_pack (w : ℚ) (u : Mix (Slot (Fin m))) :
    times w (packMix u) = packMix (times w u) := by
  simp only [times,packMix,List.map_map,Function.comp_def]

theorem combine_pack (w : ℚ) (u v : Mix (Slot (Fin m))) :
    combine w (packMix u) (packMix v) = packMix (combine w u v) := by
  rw [Mixture.combine,Mixture.combine,times_pack,times_pack]
  simp only [packMix,List.map_append]

theorem mean_pack {d : ℕ} (v : Fin d → Mix (Slot (Fin m))) :
    mean d ((List.finRange d).map fun i => packMix (v i)) = packMix (pool v) := by
  rw [mean,List.flatMap_map,pool,packMix,List.map_flatMap]
  exact congrArg (fun f => (List.finRange d).flatMap f) (funext fun i => times_pack _ _)

theorem retainAux_pack (l : SList (Slot (Fin m))) (s : List (Fin m)) :
    retainAux (network ℕ) (s.map Fin.val) (packList l) =
    packList (retainAux (network (Fin m)) s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨a,b⟩ := p
    have h : packList ((a,b) :: l) = (port a,b) :: packList l := rfl
    have he : (network ℕ).head (port a) ∈ s.map Fin.val ↔ (network (Fin m)).head a ∈ s := by
      simp [network,port,Fin.val_inj]
    rw [h,retainAux,retainAux]
    by_cases hh : (network (Fin m)).head a ∈ s
    · rw [ite_eq_left hh,ite_eq_left (he.mpr hh)]
      exact ih s
    · rw [ite_eq_right hh,ite_eq_right (mt he.mp hh)]
      exact congrArg (List.cons (port a,b)) (ih (a.1 :: s))

theorem trim_pack (u : Mix (Slot (Fin m))) :
    trim (network ℕ) (packMix u) = packMix (trim (network (Fin m)) u) := by
  simp only [trim,packMix,List.map_map,Function.comp_def]
  exact List.map_congr_left fun p _ => Prod.ext rfl (retainAux_pack p.2 [])

theorem retain_poly : ComputableInPolyTime (retain (network ℕ)) encSL encSL := by
  have hx := ComputableInPolyTime.fst (encProd encSL encSigned) encSigned
  have hy := ComputableInPolyTime.snd (encProd encSL encSigned) encSigned
  have he := hx.snd'.fst'.fst'.decide_eq' hy.fst'.fst'
  have hf := eraseDupsByWithInput
    (r := fun _ : SList Port => fun a b : Signed => decide (a.1.1 = b.1.1))
    (ComputableInPolyTime.id' (encIn := encSL)) he
  exact hf.of_enc_eq fun l => congrArg encSL (retain_eq (network ℕ) l)

theorem trim_poly : ComputableInPolyTime (trim (network ℕ)) encMix encMix :=
  ComputableInPolyTime.map ((ComputableInPolyTime.fst encRat encSL).prod
    (retain_poly.comp (ComputableInPolyTime.snd encRat encSL)))

variable {A : Type} {e : A ↪ List Bool} {u v : A → Mix Port} {a : A → Port}
  {b : A → Bool} {w : A → ℚ}

theorem put_poly (ha : ComputableInPolyTime a e encPort)
    (hb : ComputableInPolyTime b e encBool) (hu : ComputableInPolyTime u e encMix) :
    ComputableInPolyTime (fun y => put (a y) (b y) (u y)) e encMix := by
  have ht := ComputableInPolyTime.snd encSigned encTerm
  exact mapWith (ht.fst'.prod (cons' (ComputableInPolyTime.fst _ _) ht.snd')) (ha.prod hb) hu

theorem times_poly (hw : ComputableInPolyTime w e encRat)
    (hu : ComputableInPolyTime u e encMix) :
    ComputableInPolyTime (fun y => times (w y) (u y)) e encMix := by
  have ht := ComputableInPolyTime.snd encRat encTerm
  exact mapWith ((rat_mul' (ComputableInPolyTime.fst _ _) ht.fst').prod ht.snd') hw hu

theorem combine_poly (hw : ComputableInPolyTime w e encRat)
    (hu : ComputableInPolyTime u e encMix) (hv : ComputableInPolyTime v e encMix) :
    ComputableInPolyTime (fun y => combine (w y) (u y) (v y)) e encMix :=
  listAppend' (times_poly hw hu) (times_poly (rat_sub' (const 1) hw) hv)

theorem mean_poly {d : A → ℕ} {l : A → List (Mix Port)} (hd : ComputableInPolyTime d e encUnary)
    (hl : ComputableInPolyTime l e (encList encMix)) :
    ComputableInPolyTime (fun y => mean (d y) (l y)) e encMix := by
  have hw := rat_inv.comp (rat_natCast.comp (unary_to_binary.comp hd))
  exact flatMapWith (times_poly (ComputableInPolyTime.fst encRat encMix)
    (ComputableInPolyTime.snd _ _)) hw hl

#print axioms trim_poly
#print axioms mean_poly
end FPTASBoth.Ising.Uniform
