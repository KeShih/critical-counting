import CritFPTAS.ConcreteALib
import CritFPTAS.RD4LN_coef4_locl

/-! # ConcreteA node N-FORE (proof; design log `reports/CONCRETEA-design.md` §4) -/

namespace CritFPTAS.ConcreteA

open CritFPTAS.SC.Phi CritFPTAS.AH

/-- The gated forecast obeys the `fore` bound at its own key's envelope. -/
theorem foreN_bd {d m t : ℕ} {Tag Hd : Type} [MeasurableSpace Hd] (C : RawConst) (M20 : ℕ)
    (B : Vals2.Vals d m t Hd Tag) (η : Hd) (sl : List (Option (Fin d))) (k : NameKey d) :
    ForeBd (wenvN C.WmaxN B η sl k.st k.len) k ((nfVals2 C M20 B).foreP η sl k) := by
  classical
  simp only [nfVals2]
  split_ifs with h
  · exact h.2 η
  · have h0 := (wenvN_mem (le_max_left 0 C.Wmax) B η sl k.st k.len).1
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [norm_zero]; exact h0
    · rw [norm_zero]; exact pow_nonneg h0 2

theorem toNKind_P {d : ℕ} {k : NK d} (h : RD4L.toNKind k = NKind.P) : k = NK.P := by
  cases k <;> simp_all [RD4L.toNKind]

theorem toNKind_O {d : ℕ} {k : NK d} (h : RD4L.toNKind k = NKind.O) : k = NK.O := by
  cases k <;> simp_all [RD4L.toNKind]

/-- N-FORE: the `fore` bound of `RDHyps2` by the forecast gate (`readout.md:45`; `AHRDv2Model.lean:233`). -/
theorem nfieldFore_proof : NFieldFore := by
  classical
  intro V _ _ d m C M20 P Qd t H Qlen r₁ κ c B Tag _ _ K X Gn Vl _ ext certEv Ci cap rq R7 w η n a ha
  obtain ⟨hst, hlen, -, -⟩ := RD4L.schedIv_data ha
  have hb := foreN_bd C M20 Vl.base (Hid2.drop K (nfX X).toV2 η.1) (Vals2.slotAll w) n.1
  refine ⟨fun hP => ?_, fun hO => ?_⟩
  · have := hb.1 (toNKind_P hP)
    rw [hst, hlen]
    exact this
  · have := hb.2 (toNKind_O hO)
    rw [hst, hlen]
    exact this

end CritFPTAS.ConcreteA
