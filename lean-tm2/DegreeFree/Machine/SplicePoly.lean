import DegreeFree.Machine.Splice

/-! Uniform certificates for the two alternatives at every scan position. -/
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open CriticalCounting.Threshold.Spin CriticalCounting.Threshold.Spin.Slot
open CriticalCounting.Threshold.Spin.Mixture
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

namespace FPTASBoth.Ising.Uniform

variable {A : Type} {e : A ↪ List Bool} {x : A → Input} {k : A → Addr}
  {T : A → Board} {m : A → Mix Port}

theorem rate_poly {i : A → ℕ} (hx : ComputableInPolyTime x e encInput)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun p => rate (x p) (i p)) e encRat := by
  have hb := (DP.atRow_poly (rows_poly.comp hx) hi).snd'.snd'
  exact rat_div' (rat_sub' hb (const 1)) (rat_add' hb (const 1))

theorem toQ_poly {n : A → ℕ} (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun p => (n p:ℚ)) e encRat :=
  rat_natCast.comp (unary_to_binary.comp hn)

theorem pass_poly (hx : ComputableInPolyTime x e encInput)
    (hk : ComputableInPolyTime k e encAddr) (ht : ComputableInPolyTime T e encBoard)
    (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun p => pass (x p) (k p) (T p) (m p)) e encMix := by
  have hv := ahead_poly blank hx ht hk
  have hp := ComputableInPolyTime.fst e encPort
  have hb := ComputableInPolyTime.snd e encPort
  have hr := rat_sub' (rat_sub' (toQ_poly (block_poly.comp hx)) (toQ_poly hk.snd'.snd')) (const 1)
  have hw := rat_mul' (hr.comp hp) (rate_poly (hx.comp hp) hb.fst')
  have hu := cut_poly (pairList_poly hb) (const true) (opp_poly hb) hw (hv.comp hp) (hm.comp hp)
  exact trim_poly.comp (optionElimWithInput
    (body := fun p b => cut (pairList b).toFinset true (opp b)
      (((block (x p):ℚ) - (k p).2.2 - 1) * rate (x p) b.1)
      (ahead blank (x p) (T p) (k p)) (m p))
    (scan_poly hx hk) hv hu)

theorem take_poly (hx : ComputableInPolyTime x e encInput)
    (hk : ComputableInPolyTime k e encAddr) (ht : ComputableInPolyTime T e encBoard)
    (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun p => take (x p) (k p) (T p) (m p)) e encMix := by
  have hd := block_poly.comp hx
  have hv := mean_poly hd (group_poly [] hx ht (nextPort_poly hx hk))
  have hp := ComputableInPolyTime.fst e encPort
  have hb := ComputableInPolyTime.snd e encPort
  have hz := listAppend' ((seen_poly hx hk).comp hp) (pairList_poly hb)
  have hu := cut_poly hz (const false) (hk.fst'.comp hp) (const 1) (hv.comp hp) (hm.comp hp)
  have hw := rat_mul' ((toQ_poly hd).comp hp) (rate_poly (hx.comp hp) hb.fst')
  have hf := put_poly hb (const true) (mulR_poly.comp (hw.prod hu))
  exact trim_poly.comp (optionElimWithInput
    (body := fun p (b : Port) => put b true (mulR ((block (x p):ℚ) * rate (x p) b.1)
      (cut (seen (x p) (k p).1 (k p).2.1 (k p).2.2 ++ pairList b).toFinset false (k p).1 1
        (mean (block (x p)) (group [] (x p) (T p) (nextPort (x p) (k p)))) (m p))))
    (scan_poly hx hk) (const blank) hf)

theorem changeAt_poly {b : A → Bool} (hx : ComputableInPolyTime x e encInput)
    (hk : ComputableInPolyTime k e encAddr) (ht : ComputableInPolyTime T e encBoard)
    (hb : ComputableInPolyTime b e encBool) (hm : ComputableInPolyTime m e encMix) :
    ComputableInPolyTime (fun p => changeAt (x p) (k p) (T p) (b p) (m p)) e encMix :=
  ComputableInPolyTime.ite hb (take_poly hx hk ht hm) (pass_poly hx hk ht hm)

#print axioms changeAt_poly
end FPTASBoth.Ising.Uniform
