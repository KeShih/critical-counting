import CritFPTAS.RD4V4Lib

/-!
# Proof of node `coef4_locl`, v4 (`RD4V4N_coef4_locl`; port of the v3 proof `RD4LN_coef4_locl`, sorry-free)

Source: `readout.md:57, 72`; `AHRDv2Model.lean:248` (`locl` clauses 4–5); `SCPhi2Vals.lean:105–125`
(`slotAll_congr`, `lpPre_congr`, `lpWin_congr`); `implicit_noRead_code` (`SCPhi2Vals.lean:255`).
-/

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset CritFPTAS.SC.Phi CritFPTAS.AH

/-- The scheduled interval of a key carries the key's start, length, offset and class (`SCPhi2Place.lean:545`). -/
theorem schedIv_data {d t H : ℕ} {n : NameKey d} {a : SchedInterval (t + 1) H}
    (ha : n.schedIv t H = some a) :
    (a.start : ℕ) = n.st ∧ a.len = n.len ∧ a.off = n.off ∧
      a.cls = decide (∃ x, n.kind = NK.D x) := by
  unfold NameKey.schedIv at ha
  split_ifs at ha with h
  cases ha
  exact ⟨rfl, rfl, rfl, rfl⟩

section Inst

variable {V : Type} [Fintype V] [DecidableEq V] {d m t : ℕ} {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
  (Gn : UnivGen d) (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)

/-- Record level: equal coefficient values and `ImpAgree` give equal `impMono` (`readout.md:57`). -/
theorem impMono_congr (hF : ImpFacLocal K P X Gn Vl) {I : IRec2 d}
    (hI : I ∈ (In4 K P X Gn Vl).nameRecR4 K t) {p p' : Word d t × (Fin t → Fin m)}
    (hag : ImpAgree (I.key K) p p') (η : Hid2.Hid K X.toV2) (a : (In4 K P X Gn Vl).toIn2.A20H K)
    {c c' : ℂ} (hc : c = c') :
    impMono K P X Gn Vl p I η a c = impMono K P X Gn Vl p' I η a c' := by
  classical
  subst hc
  obtain ⟨hem, hloc⟩ := hF I hI p p' hag
  obtain ⟨huZ, hdo⟩ := hloc (Hid2.drop K X.toV2 η)
  -- the record is implicit and well formed, so it has no reads
  have hName : I ∈ (In4 K P X Gn Vl).nameSet4 K t := (Finset.mem_filter.mp hI).1
  have hshape : I.base.implicitShape = true := (Finset.mem_filter.mp hName).2
  have hU : I ∈ univ4 K Gn t := (Finset.mem_filter.mp (Finset.mem_filter.mp hName).1).1
  have hWF : WF2 K t I := (name_facts hName).2.2.2.1
  have hrd : (Vl.toVals2 P.G).rdCode p I = (Vl.toVals2 P.G).rdCode p' I := by
    rw [(Vals2.implicit_noRead_code (Vl.toVals2 P.G) p hWF hshape).1,
      (Vals2.implicit_noRead_code (Vl.toVals2 P.G) p' hWF hshape).1]
  have hz : z12Rec K P X Vl p I η = z12Rec K P X Vl p' I η := by
    unfold z12Rec Vals2.z12Fac SC.Z12.phaseProd SC.Z12.emitProd
    rw [← hrd, ← hem]
    congr 1
    refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun j hj => ?_
    dsimp only
    rw [huZ r.1 r.2 j (Finset.mem_inter.mp hj).1]
  have ha20 : (In4 K P X Gn Vl).toIn2.a20Fac K p I η a =
      (In4 K P X Gn Vl).toIn2.a20Fac K p' I η a := by
    unfold PhiIn2.a20Fac
    refine Finset.prod_congr rfl fun τ _ => ?_
    have h1 := (hdo τ).1
    have h2 := (hdo τ).2
    show SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^
          (Vl.toVals2 P.G).dem p (Hid2.drop K X.toV2 η) I τ *
        SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ (Vl.toVals2 P.G).oth p (Hid2.drop K X.toV2 η) I τ =
      SCAn.A20.a20X (SCAn.A20.a20C K.ε0) K.M20 (a τ) ^
          (Vl.toVals2 P.G).dem p' (Hid2.drop K X.toV2 η) I τ *
        SCAn.A20.a20Y K.ε0 K.M20 (a τ) ^ (Vl.toVals2 P.G).oth p' (Hid2.drop K X.toV2 η) I τ
    rw [h1, h2]
  unfold impMono
  rw [hz, ha20]

/-- C3: `locl` clauses 4–5 for `coef4` (`readout.md:57, 72`; `AHRDv2Model.lean:248`). -/
theorem coef4_locl_proof (H : ℕ) (Ci : ImpCoef d m (Hid2.Hid0 X.toV2))
    (hF : ImpFacLocal K P X Gn Vl) : NCoef4Locl K P X Gn Vl H Ci := by
  classical
  intro w w' ρ ρ' η n a ha
  obtain ⟨hst, hlen, hoff, hcls⟩ := schedIv_data ha
  have htimes : a.times = Ico n.1.st (n.1.st + n.1.len) := by
    unfold SchedInterval.times; rw [hst, hlen]
  -- reduce to the records of the key
  have red : (∀ I : IRec2 d, I.key K = n.1 → ImpAgree (I.key K) (w, ρ) (w', ρ')) →
      (∀ I : IRec2 d, I.key K = n.1 → Ci.at w ρ (Hid2.drop K X.toV2 η.1) I n.1 =
        Ci.at w' ρ' (Hid2.drop K X.toV2 η.1) I n.1) →
      coef4 K P X Gn Vl Ci w ρ η n = coef4 K P X Gn Vl Ci w' ρ' η n := by
    intro hag hC
    unfold coef4
    refine Finset.sum_congr rfl fun I hI => ?_
    obtain ⟨hI1, hI2⟩ := Finset.mem_filter.mp hI
    exact impMono_congr K P X Gn Vl hF hI1 (hag I hI2) η.1 η.2 (hC I hI2)
  refine ⟨fun hc hs hw => ?_, fun hc hw => ?_⟩
  · -- class S: the key is not of kind D
    have hk : ∀ x, n.1.kind ≠ NK.D x := by
      intro x hx
      rw [hcls] at hc
      simp [hx] at hc
    apply red
    · intro I hIk
      rw [hIk]
      unfold ImpAgree
      cases hkd : n.1.kind with
      | O => exact Vals2.slotAll_congr hs
      | P => exact Vals2.slotAll_congr hs
      | D x => exact absurd hkd (hk x)
    · intro I _
      unfold ImpCoef.at
      cases hkd : n.1.kind with
      | O =>
        simp only
        rw [Vals2.slotAll_congr hs, Vals2.lpWin_congr fun k hk' => hw k (by rw [htimes]; exact hk')]
      | P =>
        simp only
        rw [Vals2.slotAll_congr hs, Vals2.lpWin_congr fun k hk' => hw k (by rw [htimes]; exact hk')]
      | D x => exact absurd hkd (hk x)
  · -- class D: the key is of kind D
    have hpt : ((procTime a : Fin (t + 1)) : ℕ) = n.1.st + n.1.off := by
      show (if a.cls then (a.start : ℕ) + a.off else a.start + a.len - 1) = _
      rw [hc, if_pos rfl, hst, hoff]
    have hpre : Vals2.lpPre w ρ (n.1.st + n.1.off) = Vals2.lpPre w' ρ' (n.1.st + n.1.off) :=
      Vals2.lpPre_congr fun k hk' => hw k (by rw [hpt]; exact hk')
    obtain ⟨x, hx⟩ : ∃ x, n.1.kind = NK.D x := by
      rw [hcls] at hc
      exact of_decide_eq_true hc
    apply red
    · intro I hIk
      rw [hIk]
      unfold ImpAgree
      rw [hx]
      exact hpre
    · intro I _
      unfold ImpCoef.at
      rw [hx]
      simp only
      rw [hpre]

end Inst

end CritFPTAS.RD4V4
