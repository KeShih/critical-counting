import CritFPTAS.ConcreteD4Defs
import CritFPTAS.d6phi4Defs

/-!
# ConcreteD v4: the two refutations of the frozen v4 owner Prop (`ConcreteD4N_refute`, sorry-free)

Design report `reports/CONCRETED4-design.md` §0–§1. Standard axioms only.

* **R-T0** `not_concreteA4_and_D4`: for `2 ≤ d`, no family `F : ReadoutAsm4.Fam4 d Qd` satisfies
  `ReadoutAsm4.ConcreteA4 F 0 ∧ ReadoutAsm4.ConcreteD4 F 0`. At the admissible instance `exists_t0_instance`
  (one vertex, `t = 0`, `CH = 1`): `ConcreteA4`'s FIX-4 clause (`Z3Gen`, `Z3Val`), `cutL CH ≤ Hc` and
  `CertVanishV4` make the sentinel cluster `({W₀}, ∅)` issued (`iss4_t0_nonempty`: `W₀` is retained, alone valid
  (`valid_sent`), connected, certified since its value `c_*⁻¹ − 1 = −d⁻²` is nonzero), and `ReqDatumOK` asks for
  a site of it in `Fin 0 × Fin 8`.
* **R-Q0** `concreteD4_req_Q0`: under `ConcreteD4`, at an admissible instance with `cutL CQ n s = 0` every issued
  cluster has auxiliary degree above the cap. The v3 instance of this (a permanent-forbiddance name singleton of
  auxiliary degree `g + 1 ≤ cap`) is `ConcreteD.N.not_d7_exists` (`ConcreteDN_d7_exists.lean`).  **Root patch
  V41-7** (`reports/V41ROOT-design.md`): `ParAdm4` carries `1 ≤ CH`, `1 ≤ CQ`, so no admissible instance has
  `cutL CQ n s = 0` (`ReadoutAsm4.qlen_one_le_of_instOK4`) and `concreteD4_req_Q0` is now vacuous; the former
  lemma `instOK4_Q0` (`CH = CQ = 0` stays admissible) is false under V41-7 and is removed.  The R-T0 instance
  uses `CH = 1`, `CQ = Creq + 1`.
-/

open Finset MeasureTheory CritFPTAS CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4

namespace CritFPTAS.ConcreteD4.N

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} {Tag : Type} [Fintype Tag] [DecidableEq Tag]

/-- The sentinel piece alone is valid in the PD data at `t = 0`. -/
theorem valid_sent (hd0 : 0 < d) (K : PhiConst2) (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d)
    (Gn : UnivGen d) (Vl : Vals3.Vals d m 0 (Hid2.Hid0 X.toV2) Tag V)
    (x0 : RD4V4.PcT (t := 0) K P X Gn Vl) (hx0 : x0.1.1 = sentW0 hd0)
    (filt : IRec2 d → IRec2 d → Prop) (hf : filt (sentW0 hd0) (sentW0 hd0)) (Pi : Finset ℕ)
    (h0 : 0 ∈ Pi) (hPi : Pi ⊆ range 1) :
    ValidR4 K (fun x : RD4V4.PcT (t := 0) K P X Gn Vl => x.1.1) filt Pi {x0} := by
  have hW : ∀ i ∈ ({x0} : Finset (RD4V4.PcT (t := 0) K P X Gn Vl)), i.1.1 = wallRun hd0 0 (0, 0, 0) :=
    fun i hi => by rw [mem_singleton.mp hi]; exact hx0
  have hEq : ∀ i ∈ ({x0} : Finset (RD4V4.PcT (t := 0) K P X Gn Vl)),
      ∀ j ∈ ({x0} : Finset (RD4V4.PcT (t := 0) K P X Gn Vl)), i = j :=
    fun i hi j hj => (mem_singleton.mp hi).trans (mem_singleton.mp hj).symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi j hj hij; exact absurd (hEq i hi j hj) hij
  · intro i hi j hj
    simp only [hW i hi, hW j hj, wallRun_forb]
    exact disjoint_empty_right _
  · intro i hi r hr
    simp only [hW i hi] at hr
    simp [wallRun] at hr
  · intro i hi a ha
    simp only [hW i hi] at ha
    simp only [wallRun_tgts] at ha
    simp at ha
  · intro i hi h
    simp only [hW i hi] at h
    simp only [wallRun_implicit] at h
    cases h
  · intro i hi j hj _
    simp only [hW i hi, hW j hj]
    exact hf
  · intro i hi
    simp only [hW i hi]
    simp [IRec2.rids, wallRun]
  · intro i hi j hj hij; exact absurd (hEq i hi j hj) hij
  · intro i hi j hj hij; exact absurd (hEq i hi j hj) hij
  · intro i hi j hj _; exact hEq i hi j hj
  · intro i hi q hq
    simp only [hW i hi] at hq
    simp [wallRun] at hq
  · intro i hi q hq
    simp only [hW i hi] at hq
    simp [wallRun] at hq
  · exact convRows_of_noOut fun r hr => by
      rw [mem_rowsOf] at hr
      obtain ⟨i, hi, hr'⟩ := hr
      simp only [hW i hi] at hr'
      simp [wallRun] at hr'
  · intro i hi q hq
    simp only [hW i hi] at hq
    simp [wallRun] at hq
  · intro i hi
    refine ⟨fun h => absurd (by simp only [hW i hi]; rfl) h, fun _ => ?_⟩
    simp only [hW i hi]
    exact wallCore4_wallRun h0 hPi


theorem singleton_piece_mem_candidates {A : Type*} [CommRing A] [Algebra ℂ A]
    (𝒟 : AH.PlacementData A) (x : 𝒟.Piece) (hv : 𝒟.valid {x}) :
    (({x} : Finset 𝒟.Piece), (∅ : Finset 𝒟.Name)) ∈ 𝒟.candidates := by
  classical
  unfold AH.PlacementData.candidates
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_, ?_, hv, ?_, ?_⟩
  · intro h
    have := congrArg Prod.fst h
    simp at this
  · intro R₁ hR₁ F₁ hF₁ hne1 hne2
    have hF1 : F₁ = ∅ := Finset.subset_empty.mp hF₁
    subst hF1
    rcases Finset.subset_singleton_iff.mp hR₁ with rfl | rfl
    · exact absurd rfl hne1
    · exact absurd rfl hne2
  · simp [AH.PlacementData.PadDisjoint]
  · intro a ha; simp at ha

theorem singleton_piece_mem_issued {Pth : Type} (K : PhiConst2) (In : PhiIn4 d Pth)
    (certEv : Pth → In.toIn2.Hid → ℕ → ℕ → Prop) (t : ℕ) (p : Pth) (η : In.toIn2.Hid)
    (a : In.toIn2.A20H K) (x : (In.pdCore K t p η a).Piece)
    (hv : (In.pdCore K t p η a).valid {x}) (hc : x.1.1.base.Certified certEv p η) :
    (({x} : Finset (In.pdCore K t p η a).Piece), (∅ : Finset (In.pdCore K t p η a).Name)) ∈
      In.issued K certEv t p η a := by
  classical
  unfold PhiIn4.issued
  rw [Finset.mem_filter]
  exact ⟨singleton_piece_mem_candidates _ x hv, Or.inl ⟨x, Finset.mem_singleton_self _, hc⟩⟩

/-- At `t = 0`, under FIX-4 (Z3) and `CertVanishV4`, the sentinel cluster `({W₀}, ∅)` is issued. -/
theorem iss4_t0_nonempty (hd0 : 0 < d) (K : PhiConst2) (hg : 1 ≤ K.g) (hHc : 1 ≤ K.Hc)
    (P : DirectedProblem V d) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d) {t : ℕ} (ht : t = 0)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V)
    (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (hZ : univ4 K Gn 0 = {sentW0 hd0}) (hV : Z3Val (mkIn4Pi K P X Gn Vl (SCB25.piBare P)) hd0)
    (hcert : CertVanishV4 K P X Gn Vl certEv) (w : Word d t) (ρ : Fin t → Fin m)
    (η : RD4L.HdT K X (Tag := Tag)) : (RD4V4.iss4 P t K X Gn Vl certEv w ρ η).Nonempty := by
  classical
  subst ht
  have hS : SuppOK4 K 0 (sentW0 hd0) := (wf4_wallRun hg).2.2.2.2.2.2.2.1
  have hP : (RD4V4.In4 K P X Gn Vl).pieceSet4 K 0 = {sentW0 hd0} := by
    unfold PhiIn4.pieceSet4
    change (univ4 K Gn 0).filter _ = _
    rw [hZ]
    ext I
    simp only [mem_filter, mem_singleton]
    constructor
    · exact fun h => h.1
    · intro h; subst h; exact ⟨rfl, hS⟩
  have hmem : (sentW0 hd0, 0) ∈ (RD4V4.In4 K P X Gn Vl).pieceSetR4 K 0 := by
    unfold PhiIn4.pieceSetR4
    rw [Finset.mem_product, Finset.mem_filter, hP]
    refine ⟨⟨mem_singleton_self _, ?_⟩, Finset.mem_range.mpr (by omega)⟩
    rw [cost_sentW0]; exact hHc
  let x0 : RD4V4.PcT (t := 0) K P X Gn Vl := ⟨(sentW0 hd0, 0), hmem⟩
  obtain ⟨hval, -, hf⟩ := hV (w, ρ) η.1
  have hPi : (RD4V4.In4 K P X Gn Vl).perm (w, ρ) = {0} := permBare_zero P w
  have hvalid := valid_sent hd0 K P X Gn Vl x0 rfl _ hf ((RD4V4.In4 K P X Gn Vl).perm (w, ρ))
    (by rw [hPi]; exact mem_singleton_self 0) (by rw [hPi]; simp)
  have hfeat : (sentW0 hd0).base.features ≠ [] := by
    simp [IRec.features, sentW0, wallRun]
  have hcs : ((AH.cstar d)⁻¹ - 1 : ℝ) ≠ 0 := by
    unfold AH.cstar
    rw [inv_inv]
    have : ((d : ℝ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (by exact_mod_cast hd0.ne'))
    intro h; apply this; linarith
  have hcert0 := hcert (w, ρ) (sentW0 hd0) η.1 (by rw [hP]; exact mem_singleton_self _) hfeat
    ⟨0, by erw [hval 0]; exact_mod_cast hcs⟩
  exact ⟨({x0}, ∅), singleton_piece_mem_issued K (RD4V4.In4 K P X Gn Vl) certEv 0 (w, ρ) η.1 η.2
    x0 hvalid hcert0⟩

theorem cycleSum_p1v (d : ℕ) (v : Unit) : cycleSum (RD4L.P1v d).GS d v = 0 := by
  unfold cycleSum
  have h0 : (Finset.univ.filter ((RD4L.P1v d).GS.Adj v)) = ∅ := by
    ext u
    simp [DirectedProblem.GS, RD4L.P1v]
  rw [h0]
  simp

/-- Every family has an admissible instance with `t = 0` and `0 < CH`. -/
theorem exists_t0_instance {d m : ℕ} (hd : 2 ≤ d) {Qd : Quadrature d m} (F : Fam4 d Qd) :
    ∃ (p : Par) (x : Instc d), InstOK4 F 0 p x ∧ x.t = 0 ∧ 0 < p.CH := by
  let p : Par := ⟨F.R₀, F.rb₀, F.bexp₀ F.rb₀, 1, 1 / 2, 1 / 2, 1 / 2, 2 * (d + 2), 1, (F.Creq : ℝ) + 1,
    (F.K2.Caux : ℝ) + 1, F.rb₀ + 2 + F.Cball⟩
  let x : Instc d := ⟨Unit, RD4L.P1v d, fun _ => 0, 1, 0, 1 / 4, 0⟩
  have hdq : (2 : ℚ) ≤ d := by exact_mod_cast hd
  refine ⟨p, x, ?_, rfl, by norm_num [p]⟩
  refine ⟨le_rfl, le_rfl, le_rfl, zero_lt_one, ?_, by norm_num [x], by norm_num [x],
    by simp [x, RD4L.P1v], by simp [x, admCard], ?_, le_rfl, le_rfl⟩
  · have hCr : (0 : ℝ) ≤ F.Creq := Nat.cast_nonneg _
    refine ⟨⟨by norm_num [p], by norm_num [p], ⟨by norm_num [p], by norm_num [p]⟩,
      ⟨by norm_num [p], by dsimp only [p]; nlinarith⟩, le_rfl, by norm_num [p], by simp [p],
      by simp [p], le_rfl⟩, by norm_num [p], by dsimp only [p]; linarith⟩
  · intro v
    rw [cycleSum_p1v d v]
    simp [ReadoutAsm.Instc.Dr, x]

/-- **The v4 owner Props `ConcreteA4` and `ConcreteD4` are jointly unsatisfiable at `tS = 0`.** -/
theorem concrete4_t0_incompat {d m : ℕ} (hd : 2 ≤ d) {Qd : Quadrature d m} (F : Fam4 d Qd)
    (hA : ConcreteA4 F 0) (hD : ConcreteD4 F 0) (p : Par) (x : Instc d) (hok : InstOK4 F 0 p x)
    (ht : x.t = 0) (hCH : 0 < p.CH) : False := by
  obtain ⟨hK, -, -, -, hAi⟩ := hA
  obtain ⟨-, hA2, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hA17, -, -, -, -, hA22⟩ := hAi p x hok
  obtain ⟨-, -, -, -, -, hDi⟩ := hD
  obtain ⟨-, -, -, hreq, -⟩ := hDi p x hok
  have hd0 : 0 < d := by omega
  obtain ⟨hZ, hV, -⟩ := hA22 ht hd0
  have hg : 1 ≤ (F.inst p x).K.g := by
    have h6 : 6 ≤ F.K2.g := hK.1.1
    show 1 ≤ F.K2.g
    omega
  have hHc : 1 ≤ (F.inst p x).K.Hc := by
    show 1 ≤ (F.inst p x).Hc
    refine le_trans ?_ hA2
    obtain ⟨-, -, -, -, -, hs0, hs1, -⟩ := hok
    have hL : 1 ≤ scaleL x.n x.s := AH.one_le_scaleL hs0 hs1
    unfold cutL
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by nlinarith)))
  have hne : Nonempty (RD4L.HdT (F.inst p x).K (F.inst p x).X (Tag := (F.inst p x).Tag)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := (F.inst p x).prob.measure_univ
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨η⟩ := hne
  let w : Word d x.t := fun i => absurd i.isLt (by omega)
  let ρ : Fin x.t → Fin m := fun i => absurd i.isLt (by omega)
  obtain ⟨c, hc⟩ := iss4_t0_nonempty hd0 (F.inst p x).K hg hHc x.P (F.inst p x).X (F.inst p x).Gn ht
    (F.inst p x).Vl (F.inst p x).certEv hZ hV hA17 w ρ η
  obtain ⟨hsite, -, -⟩ := hreq w ρ η
  obtain ⟨⟨j, i⟩, -⟩ := Option.isSome_iff_exists.mp (hsite c hc)
  exact absurd j.isLt (by omega)

/-- **Corollary**: no family satisfies `ConcreteA4 F 0 ∧ ConcreteD4 F 0` (so the binders `hA`, `hD` of
`Comp2.live_of_concrete4` cannot both be discharged). -/
theorem not_concreteA4_and_D4 {d m : ℕ} (hd : 2 ≤ d) {Qd : Quadrature d m} (F : Fam4 d Qd) :
    ¬ (ConcreteA4 F 0 ∧ ConcreteD4 F 0) := by
  rintro ⟨hA, hD⟩
  obtain ⟨p, x, hok, ht, hCH⟩ := exists_t0_instance hd F
  exact concrete4_t0_incompat hd F hA hD p x hok ht hCH


/-- `cutL 0 n s = 0`. -/
theorem cutL_zero (n : ℕ) (s : ℝ) : cutL 0 n s = 0 := by simp [cutL]

/-- **R-Q0**: under the frozen `ConcreteD4`, at an admissible instance with `Qlen = cutL CQ n s = 0`, every issued
cluster lies above the cap (no label of length `≥ 1` exists).  Vacuous since V41-7 (no admissible instance has
`Qlen = 0`, `ReadoutAsm4.qlen_one_le_of_instOK4`). -/
theorem concreteD4_req_Q0 {d m : ℕ} {Qd : Quadrature d m} {F : Fam4 d Qd} {tS : ℕ}
    (hD : ReadoutAsm4.ConcreteD4 F tS) (p : Par) (x : Instc d) (hok : InstOK4 F tS p x)
    (hQ : cutL p.CQ x.n x.s = 0) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (η : RD4L.HdT (F.inst p x).K (F.inst p x).X (Tag := (F.inst p x).Tag))
    (c : Finset (RD4V4.PcT (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl) ×
      Finset (RD4V4.NmT (F.inst p x).K x.P (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl))
    (hc : c ∈ RD4V4.iss4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
      (F.inst p x).certEv w ρ η) :
    cutL p.Ccap x.n x.s <
      RD4V4.auxCl x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl c := by
  classical
  obtain ⟨-, -, -, -, -, hDi⟩ := hD
  obtain ⟨-, -, -, hreq, -⟩ := hDi p x hok
  obtain ⟨hsite, henc1, hencN⟩ := hreq w ρ η
  obtain ⟨⟨j, i⟩, hji⟩ := Option.isSome_iff_exists.mp (hsite c hc)
  have hsub : {c} ⊆ ((F.inst p x).rq w ρ η).at
      (RD4V4.iss4 x.P x.t (F.inst p x).K (F.inst p x).X (F.inst p x).Gn (F.inst p x).Vl
        (F.inst p x).certEv w ρ η) j i := by
    intro c' hc'
    rw [Finset.mem_singleton] at hc'
    subst hc'
    unfold RD4L.ReqDatum.at
    rw [Finset.mem_filter]
    exact ⟨hc, hji⟩
  cases henc : ((F.inst p x).rq w ρ η).enc j i {c} with
  | some s =>
    have hs1 : 1 ≤ (s.1 : ℕ) := henc1 j i {c} s henc
    have hs0 : (s.1 : ℕ) < cutL p.CQ x.n x.s + 1 := s.1.isLt
    omega
  | none =>
    have := hencN j i {c} hsub (Finset.singleton_nonempty c) henc
    rwa [Finset.sum_singleton] at this

end CritFPTAS.ConcreteD4.N
