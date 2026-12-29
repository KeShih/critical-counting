import CritFPTAS.CA1V2I_N_wire
import CritFPTAS.CA1V2I_B

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH AH.N ReadoutAsm SC.Phi RD14L CA2
set_option maxHeartbeats 3600000
set_option linter.unusedSectionVars false
variable {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}

-- D0. No instances in this choice. This is the tail of RD14TargetStmt.
def Rate (d : ℕ) (Zfam : SCTransport.PathFam) (Cs Ch Dn : ℕ) (Cg C18 : ℝ)
    (B10 : ℝ → ℕ) (C10 : ℝ → ℕ → ℝ) : Prop :=
  (∀ c₀ B, 0 ≤ C10 c₀ B) ∧
  ∀ (V : Type) [Fintype V] [DecidableEq V] (m : ℕ) (P : DirectedProblem V d) (Qd : Quadrature d m)
    (n : ℕ) (s T : ℝ), admCard (Fintype.card V) n → 0 < s → s < 1 / 2 → 0 ≤ T →
  ∀ (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) (𝓜 : RDModel P Qd t H Qlen r₁ κ c B) (ξ : ℝ)
    (Sp St : Type) [Fintype Sp] (σf : 𝓜.ΦHid → Sp) (τf : 𝓜.ΦHid → St) (μ : St → Sp → ℝ)
    (EG : Word d t → Finset (ℕ × ℕ)) (ES : Word d t → Sp → St → Finset (ℕ × ℕ)),
    R10Inputs (𝓜.toReqSys ξ) P (Probe2A5.zWord P Zfam) Cs Ch Dn Cg C18 σf τf μ EG ES →
    R10Field 𝓜 ξ n s T B10 C10

theorem rates (hd : 2 ≤ d) (Z : SCTransport.PathFam) (hz : SCTransport.IsPathCost d Z)
    (a b c : ℕ) (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) :
    ∃ B C, Rate d Z a b c g u B C :=
  RD14L.rd14_r10 hd (SCB26.N.rd14_entropy_det hd (SCB26.N.muPhi2_disint hd))
    Z hz a b c g u hg hu

structure Prices (ε g u : ℝ) (L : Plan d) (Z : SCTransport.PathFam) : Prop where
  ok : L.K.Ok
  budget : Budget ε L
  tag : L.block.ε0 = L.lossTag / (2*L.Ctag)
  z : SCTransport.IsPathCost d Z
  geo : 0 ≤ g
  stat : 0 ≤ u
  rate : Rate d Z L.trialBase L.stepRadius L.multiplicity g u L.K.B10 L.K.C10

-- Extra projections of a fixed implementation, supplied before any verification.
structure Aux (D : Producers Q L p x) where
  count : Counting D
  rounds : Finset ℕ → ℕ
  bracket : Word d x.t → (Fin x.t → Fin m) → Source d x.t → Finset x.V → ℂ
  localVal : Word d x.t → (Fin x.t → Fin m) → D.kit.Ω → Part d x.t → ℂ → ℂ
  relative : D.kit.Name → Tape
  recorded : Word d x.t → List (List (Part d x.t))
  ban : Word d x.t → List (Part d x.t) → D.kit.Name → Prop

structure Data (hd : 2 ≤ d) (Q : Quadrature d m) where
  g : SlotData hd Q
  Z : ∀ ε : ℝ, 0 < ε → SCTransport.PathFam
  aux : ∀ ε h p x, Aux (g.make ε h p x)

variable (D : Producers Q L p x) (A : Aux D)
abbrev H (p : Par) (x : Instc d) := cutL p.CH x.n x.s
def keep (h : ℕ) (a : A3) (k b : ℕ) : Prop :=
  a.1+a.2.1+a.2.2 ≤ h ∧ k ≤ h ∧ b ≤ h
def mon (a : A3) (u : U3) : ℂ := u 0 ^ a.1 * u 1 ^ a.2.1 * u 2 ^ a.2.2

def Initial : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ u, ∀ σ ∈ indepSets x.P.G x.P.S,
    SC.KID.cPolAt x.P Q p.R w ρ u σ =
      (D.original.map fun s => mon (s.degree p.R) u * A.bracket w ρ s σ).sum
def Run : Prop :=
  ∀ w : Word d x.t, x.P.live w →
    let Pi := permanents x.P w
    D.finals Pi = (fun l : List (Replay d x.t) => l.flatMap (D.reduce Pi))^[A.rounds Pi]
      (D.original.map (D.start Pi))
def Walls : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ c ∈ lists D w, ∀ I ∈ c,
    I.recd.base.tkind = .wall → Adv.WallSlice4 D.tune (permanents x.P w) I.recd
def Grid : Prop :=
  D.tune = {L.block with Hc := H p x, M20 := D.M20} ∧ D.tune.Ok ∧ 1 ≤ D.M20 ∧
  ∀ w : Word d x.t, ∀ a ∈ D.finals (permanents x.P w), ∀ c ∈ D.split a,
    (c.flatMap (D.tags w)).length ≤ D.M20 ∧
    ∀ e ∈ c.flatMap (D.tags w), Disjoint e.1 e.2
def Graded : Prop :=
  ∀ I ∈ D.parts, I.cost = I.recd.base.cost D.tune.toV1 ∧ I.aux = I.recd.base.aux ∧
    I.intrinsic = I.recd.base.udeg ∧ I.aux ≤ L.K.Caux * I.cost ∧
    ∀ w : Word d x.t, x.P.live w → ∀ ρ η, ∀ μ ∈ (D.jet w ρ η I).support,
      (μ 0, μ 1, μ 2) = I.intrinsic ∧ μ 3 = I.cost ∧ μ 4 ≤ H p x ∧ μ 5 = I.aux
def TagPrice : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ I ∈ D.parts,
    I.recd.base.implicitShape = true →
    (((D.tags w I).map fun e => e.2.card).sum : ℝ) ≤
      L.Ctag * ((I.recd.base.pad D.tune.toV1).card : ℝ)
def LocalJet : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ η, ∀ I ∈ D.parts,
    DifferentiableOn ℂ (A.localVal w ρ η I) D.kit.dom ∧
    (∀ u z, ∀ v ∈ D.kit.dom, D.full w ρ η I u z v =
      mon I.intrinsic u * z^I.cost * A.localVal w ρ η I v) ∧
    ∀ b, keep (H p x) I.intrinsic I.cost b →
      coefRet I.intrinsic I.cost b (D.jet w ρ η I) =
        taylorCoef b (A.localVal w ρ η I)

-- Recorded occurrences keep list multiplicity. The key image takes a union.
open Classical in
def Keys : Prop :=
  ∀ w : Word d x.t, x.P.live w →
    (∀ i, D.key w i = (SCB25.bareVtx x.P w (procTime (D.kit.iv i)), A.relative i)) ∧
    (∀ c ∈ A.recorded w, (∀ I ∈ c, I ∈ D.parts) ∧
      (∀ i j, D.key w i = D.key w j → (A.ban w c i ↔ A.ban w c j)) ∧
      D.corrections w c = (univ.filter (A.ban w c)).image (D.key w))
open Classical in
def middle (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : D.kit.Ω) : RPol :=
  ((A.recorded w).map fun c =>
    (c.map (D.jet w ρ η)).prod *
      ∑ F ∈ univ.filter (fun F => sep D.kit.tpl F ∧ ∀ i ∈ F, ¬ A.ban w c i),
        ∏ i ∈ F, D.kit.weight w ρ η i).sum
abbrev PolyFam := Word d x.t → (Fin x.t → Fin m) → D.kit.Ω → RPol
def Exchange (f g : PolyFam D) : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ a k b, keep (H p x) a k b →
    Integrable (fun η => coefRet a k b (f w ρ η)) D.kit.μ ∧
    Integrable (fun η => coefRet a k b (g w ρ η)) D.kit.μ ∧
    (∫ η, coefRet a k b (f w ρ η) ∂D.kit.μ) =
      ∫ η, coefRet a k b (g w ρ η) ∂D.kit.μ

theorem link (h : Exchange D (jetSum D) (middle D A))
    (j : Exchange D (middle D A) (readSum D)) : Link D := by
  intro w hw ρ a k b ha hk hb
  obtain ⟨f,_,e⟩ := h w hw ρ a k b ⟨ha,hk,hb⟩
  obtain ⟨_,g,u⟩ := j w hw ρ a k b ⟨ha,hk,hb⟩
  exact ⟨f,g,e.trans u⟩

abbrev sys := D.kit.model.base.toReqSys p.ξ
structure Funding (Z : SCTransport.PathFam) (g u : ℝ) (C : Counting D) : Prop where
  path : C.Z = Probe2A5.zWord x.P Z
  ends : ∀ w σ τ, (1,1) ∈ C.stat w σ τ ∧ (2*x.t+1,1) ∈ C.stat w σ τ
  routed : Routed D C
  hlaw : (∀ h, 0 ≤ (sys D).hLaw h) ∧ ∑ h, (sys D).hLaw h ≤ 1
  succMeas : SuccMeas (sys D)
  geo : GeoCount x.P C.Z g C.geo
  n18 : StatN18 x.P C.Z u C.prob C.stat
  spin : SpinLawProb C.prob
  disint : SpinDisint (sys D).μΦ C.spin C.env C.prob
  statMeas : StatMeas C.spin C.env C.stat

variable {Z : SCTransport.PathFam} {ε g u : ℝ}
theorem funds {C : Counting D} (h : Funding D Z g u C) : Funds D g u C :=
  ⟨h.ends,h.hlaw,h.succMeas,charge D C h.routed,h.geo,h.n18,h.spin,h.disint,h.statMeas⟩

theorem r10 {C : Counting D} (hp : Prices ε g u L Z) (hx : OK L.K ε p x)
    (h : Funding D Z g u C) :
    R10Field D.kit.model.base p.ξ x.n x.s x.T L.K.B10 L.K.C10 := by
  obtain ⟨_,_,_,_,_,_,_,hs,hs',_,hc,_,ht,_⟩ := hx
  have hi := (funds D h).2
  rw [h.path] at hi
  exact hp.rate.2 x.V m x.P Q x.n x.s x.T hc hs hs' ht x.t _ _ _ _ _ _ D.kit.model.base
    p.ξ C.Sp C.St C.spin C.env C.prob C.geo C.stat hi

structure Outputs (hd : 2 ≤ d) (K : RDConst) (ε : ℝ) (p : Par) (x : Instc d)
    (𝓜 : Model Q p x) : Prop where
  cap : ConcreteA.cpolyDegA d x.t p.R ≤ 𝓜.base.degU
  kbd : SCB25.KBDBody hd x.P Q 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T
  hol : FieldHol 𝓜 K.rv
  deg : FieldDeg 𝓜
  names : RD4L.FieldNames 𝓜
  aux : FieldAux 𝓜 K.Caux
  r18 : RD12L.R18Shape 𝓜.base K.Cε ε
  r18hom : RD12L.R18HomShape 𝓜.base
  length : FieldLength 𝓜 K.Clen
  fore : FieldFore 𝓜
  envBd : FieldEnvBd 𝓜 K.Wmax
  bslBd : FieldBslBd 𝓜 K.Bmax
  locl : FieldLocl 𝓜
  pcent : FieldPcent 𝓜
  r19 : R19Int x.P Q x.n x.T x.t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19
  b26 : B26Int x.P Q x.n x.T x.t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26
  realSD : FieldRealSD 𝓜 p.ξ K.ru K.rz K.rvv K.re
  realQ : FieldRealQ 𝓜 K.ru K.rz K.rvv K.re
  normQ : FieldNormQ 𝓜 K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s
  measR : FieldMeasRest 𝓜 p.ξ
  measV : FieldMeasVals 𝓜

structure Each (hd : 2 ≤ d) (ε g u : ℝ) (Z : SCTransport.PathFam) : Prop where
  pref : Prefix D
  arrival : Arrival D
  initial : Initial D A
  run : Run D A
  grouped : Grouped D
  missing : Missing D
  origin : Provenance D
  walls : Walls D
  paid : Paid D
  graded : Graded D
  grid : Grid D
  tags : TagPrice D
  valued : Valued D
  agreement : Agreement D
  analytic : Analytic D
  localJet : LocalJet D A
  jetAt : JetAt D
  keys : Keys D A
  issue : Issuance D
  wall : CoveredWall D
  reach : Reach D
  funding : Funding D Z g u A.count
  product : Product D
  degree : D.kit.E0
  regroup : Exchange D (jetSum D) (middle D A)
  registers : Exchange D (middle D A) (readSum D)
  out : Outputs hd L.K ε p x D.kit.model

def Stage (Y : Data hd Q) : Prop :=
  ∀ ε h, Prices ε (Y.g.Cg ε h) (Y.g.C18 ε h) (Y.g.plan ε h) (Y.Z ε h) ∧
    ∀ p x, OK (Y.g.plan ε h).K ε p x →
      Each (Y.g.make ε h p x) (Y.aux ε h p x) hd ε (Y.g.Cg ε h) (Y.g.C18 ε h) (Y.Z ε h)

abbrev Design := ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m), Data hd Q
def Stage2 (F : Design) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m), Stage (F hd Q)

theorem checks (hp : Prices ε g u L Z) (hx : OK L.K ε p x)
    (h : Each D A hd ε g u Z) :
    Check hd ε g u D ∧ Fidelity D g u := by
  have fr := funds D h.funding
  have rt := r10 D hp hx h.funding
  have hg : D.tune.g = L.block.g := by rw [h.grid.1]
  have o := h.out
  have physical := physical_proof D (fun w hw i => congrArg Prod.fst ((h.keys w hw).1 i))
  have kid := kid_proof D hp.ok h.grouped h.agreement h.analytic o.hol o.deg o.cap
  exact ⟨⟨h.grouped,h.degree,
    ⟨h.paid,h.missing,h.reach,h.pref,physical,h.agreement,h.analytic,
      link D A h.regroup h.registers,A.count,fr⟩,h.valued,h.jetAt,
    ⟨kid,o.kbd,o.hol,o.deg,o.names,o.aux,o.r18,o.r18hom,o.length,o.fore,
      o.envBd,o.bslBd,o.locl,o.pcent,o.r19,o.b26,rt,o.realSD,o.realQ,o.normQ,o.measR,o.measV⟩⟩,
    ⟨hg,h.grid.2.2.1,h.origin,h.arrival,h.issue,h.wall,h.product,A.count,fr,h.funding.routed⟩⟩

theorem ready (Y : Data hd Q) (h : Stage Y) : Ready Y.g := by
  refine ⟨?_,fun ε he => (h ε he).1.budget,?_⟩
  · intro ε he
    obtain ⟨pr,b⟩ := h ε he
    exact ⟨pr.ok,pr.geo,pr.stat,fun p x hx => (checks _ _ pr hx (b p x hx)).1⟩
  · intro ε he p x hx
    exact (checks _ _ (h ε he).1 hx ((h ε he).2 p x hx)).2

theorem exportRead (Y : Data hd Q) (h : Stage Y) : ShortShared4.HReadPosStmt d hd Q :=
  CA2.deliverReady Y.g (ready Y h)
def family (F : Design) : CA2.Family := fun hd Q => (F hd Q).g
theorem target (F : Design) (s : Stage2 F) : CA2.Target (family F) :=
  fun hd Q => ready (F hd Q) (s hd Q)
open MSA MilestoneAAsm
theorem headline (F : Design) (s : Stage2 F) :
    MilestoneAHeadline κA pureFixed mirrorFixed := viaA (family F) (target F s)
#print axioms rates
#print axioms funds
#print axioms r10
#print axioms link
#print axioms checks
#print axioms ready
#print axioms exportRead
#print axioms target
#print axioms headline
end CritFPTAS.CA1V2J
end
