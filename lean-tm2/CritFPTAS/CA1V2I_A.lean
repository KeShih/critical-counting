import CritFPTAS.MilestoneAAssembly
import CritFPTAS.RD14LFinal
import CritFPTAS.SCB26Final
import CritFPTAS.ConcreteD4N_req_expand0
import CritFPTAS.RD4LFinal
import CritFPTAS.ShortShared4AH
import CritFPTAS.ReadoutAsmDefs
import CritFPTAS.d6phi4Defs
import CritFPTAS.ShortShared4MSA
import CritFPTAS.SCClkSibRestUncond

-- A/Outer.lean
noncomputable section
namespace CritFPTAS.CA2
open AH AH.N Finset SC.Phi
set_option maxHeartbeats 1300000
variable {V : Type} [Fintype V] [DecidableEq V] {d m t H Q r B : ℕ} {κ c : ℚ}
  {P : DirectedProblem V d} {Qd : Quadrature d m}
abbrev Labels (d t Q : ℕ) := Fin t → Fin (4+4) → ReqLab Q d
def mass (B : ℕ) (x : Labels d t Q) : ℂ :=
  ((∏ j, ∏ i, (reqLabLaw d B Q (x j i) : ℝ) : ℝ) : ℂ)
theorem mass_one : ∑ x : Labels d t Q, mass B x = 1 := by
  have h : ∑ s : ReqLab Q d, (reqLabLaw d B Q s : ℝ) = 1 := by
    exact_mod_cast reqLabLaw_sum d B Q
  unfold mass
  rw [← Complex.ofReal_sum, ← Fintype.prod_sum (fun (_ : Fin t) (y : Fin (4+4) → ReqLab Q d) =>
    ∏ i, (reqLabLaw d B Q (y i) : ℝ))]
  simp_rw [← Fintype.prod_sum (fun (_ : Fin (4+4)) (s : ReqLab Q d) => (reqLabLaw d B Q s : ℝ)), h]
  simp
def avg (B : ℕ) (Δ : Labels d t Q → RPol) := ∑ x, mass B x • Δ x
lemma avg0 {Δ : Labels d t Q → RPol} (h : ∀ x, rd5i_E0 (Δ x)) : rd5i_E0 (avg B Δ) := by
  unfold avg
  apply rd5i_E0_sum
  intro i _
  rw [MvPolynomial.smul_eq_C_mul]
  exact rd5i_E0_mul (rd5i_E0_C _) (h i)
lemma cap0 (n : ℕ) {A : RPol} (h : rd5i_E0 A) : truncE n A = A := by
  ext μ
  rw [rd5i_coeff_truncE]
  split
  · rfl
  · rename_i he
    by_contra hn
    have ha := h μ (MvPolynomial.mem_support_iff.mpr (Ne.symm hn))
    omega

variable (M : RDModel2 P Qd t H Q r κ c B)
abbrev Payload := Word d t → (Fin t → Fin m) → M.base.ΦHid → Labels d t Q → RPol
def book (a : RPol) (R : Finset Unit) : RPol := if () ∈ R then a else 1
def sep (D : Finset M.base.Name) := (D : Set M.base.Name).Pairwise fun a b =>
  Disjoint (M.base.pad a) (M.base.pad b)

abbrev pack (Δ : Payload M) : RDModel2 P Qd t H Q r κ c B where
  base := { M.base with
    Piece := Unit
    fPiece := inferInstance
    dPiece := inferInstance
    supp := fun _ => {0}
    csupp := fun _ => {0}
    Pl := Finset Unit × Finset M.base.Name
    fPl := inferInstance
    split := id
    valid := fun _ _ _ _ => True
    wrec := fun w ρ η => book (avg B (Δ w ρ η))
    forbids := fun _ _ _ _ _ => False
    permForb := fun _ _ _ _ => False
    wPl := fun w ρ η a => book (avg B (Δ w ρ η)) a.1 * ∏ n ∈ a.2, M.base.xImp w ρ η n
    PValid := fun _ _ _ a => sep M a.2
    issued := fun _ _ _ => {({()},∅)}
    Qb := fun w ρ η h x => 1 + Δ w ρ η x * MvPolynomial.C (M.base.Wof h 0) }
  fore := M.fore
  Wenv := M.Wenv
  Bsl := M.Bsl
variable (Δ : Payload M) (w : Word d t) (ρ : Fin t → Fin m) (η : M.base.ΦHid)
theorem candidate (ξ : ℝ) :
    ((pack M Δ).base.toPD ξ w ρ η).candidates = (pack M Δ).base.issued w ρ η := by
  classical
  let D := (pack M Δ).base.toPD ξ w ρ η
  ext ⟨R,F⟩
  rw [PlacementData.candidates, mem_filter]
  change _ ∧ D.IsCandidate (R,F) ↔ (R,F) ∈ ({({()},∅)} : Finset (Finset Unit × Finset M.base.Name))
  refine Iff.trans ?_ mem_singleton.symm
  constructor
  · rintro ⟨_,hne,_,_,_,hf⟩
    have hem : F = ∅ := eq_empty_of_forall_notMem fun a ha => by
      rcases hf a ha with h|⟨_,_,h⟩ <;> exact h
    subst F
    have hu : () ∈ R := by
      by_contra h
      exact hne (Prod.ext (eq_empty_of_forall_notMem (fun x => by cases x; exact h)) rfl)
    exact Prod.ext (by ext x; cases x; exact ⟨fun _ => mem_singleton_self (),fun _ => hu⟩) rfl
  · intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine ⟨mem_univ _, fun h => (singleton_ne_empty ()) (congrArg Prod.fst h), ?_, trivial, ?_, fun _ h => (notMem_empty _ h).elim⟩
    · intro A hA G hG hn hs
      have hg : G = ∅ := subset_empty.mp hG
      subst G
      by_cases h : () ∈ A
      · exact (hs (Prod.ext (Subset.antisymm hA (singleton_subset_iff.mpr h)) rfl)).elim
      · exact (hn (Prod.ext (eq_empty_of_forall_notMem fun a => by cases a; exact h) rfl)).elim
    · intro a ha
      exact (notMem_empty _ ha).elim

theorem request (cap : ℕ) (h0 : ∀ x, rd5i_E0 (Δ w ρ η x)) (h : M.base.Hd) :
    (∑ x : Labels d t Q, mass B x • (pack M Δ).base.Qb w ρ η h x) =
      truncE cap ((pack M Δ).base.Qiss w ρ η ((pack M Δ).base.Wof h) ((pack M Δ).base.ξof h)) := by
  let b : RPol := MvPolynomial.C (M.base.Wof h 0)
  have he : (pack M Δ).base.Qiss w ρ η ((pack M Δ).base.Wof h) ((pack M Δ).base.ξof h) =
      1 + avg B (Δ w ρ η) * b := by
    simp [RDModel.Qiss, RDModel.clSupp, pack, book, b, RDModel.Wof]
  rw [he,cap0 _ (rd5i_E0_add rd5i_E0_one (rd5i_E0_mul (avg0 h0) (rd5i_E0_C _)))]
  change (∑ x, mass B x • (1 + Δ w ρ η x * b)) = _
  simp only [smul_add, sum_add_distrib, ← sum_smul, mass_one, one_smul, avg, sum_mul, smul_mul_assoc]
  rfl

theorem book_union (a : RPol) (A D : Finset Unit) (hn : ¬ (() ∈ A ∧ () ∈ D)) :
    setE1 (book a (A ∪ D)) = setE1 (book a A) * setE1 (book a D) := by
  by_cases ha : () ∈ A
  · simp [book,ha, show () ∉ D from fun hb => hn ⟨ha,hb⟩]
  · simp [book,ha]

theorem laws (ξ : ℝ) (hm : 2 ≤ M.base.mξ)
    (hl : (∀ k, 0 ≤ M.base.Wp k) ∧ ∑ k, M.base.Wp k = 1 ∧
      ∑ k, (M.base.Wp k : ℂ) * M.base.Wv k = 1 ∧
      ∀ b, 2 ≤ b → b ≤ Fintype.card (Finset Unit × Finset M.base.Name) →
        ∑ k, (M.base.Wp k : ℂ) * M.base.Wv k ^ b = 0) :
    PlacementLawsCore ((pack M Δ).base.toPD ξ w ρ η) := by
  refine ⟨fun _ => singleton_nonempty _,fun _ => singleton_nonempty _,?_,?_,?_,
    trivial, fun _ _ _ => Iff.intro (fun _ => ⟨trivial,trivial⟩) (fun _ => trivial),?_,
    Function.bijective_id,fun _ _ h => False.elim h,hm,hl.1,hl.2.1,hl.2.2.1,hl.2.2.2⟩
  · change setE1 (book (avg B (Δ w ρ η)) ∅) = 1
    simp [book]
  · intro A B' hd
    have hn : ¬ (() ∈ A ∧ () ∈ B') := fun h => disjoint_left.mp (hd () h.1 () h.2) (mem_singleton_self _) (mem_singleton_self _)
    exact book_union _ A B' hn
  · intro a
    simp only [RDModel.toPD, pack, map_mul, map_prod]
    rfl
  · intro a
    exact ⟨fun h => ⟨trivial,h,fun _ _ hf => by rcases hf with hf|⟨_,_,hf⟩ <;> exact hf⟩,
      fun h => h.2.1⟩
#print axioms laws
#print axioms request
#print axioms candidate
end CritFPTAS.CA2
end

-- A/Targets.lean
noncomputable section
namespace CritFPTAS.CA2
open AH AH.N ReadoutAsm
set_option maxHeartbeats 1600000
variable {d m : ℕ} {Qd : Quadrature d m}

abbrev Model (Qd : Quadrature d m) (p : Par) (x : Instc d) :=
  RDModel2 x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B
structure SlotV (Qd : Quadrature d m) where
  K : RDConst
  tpl : ∀ (p : Par) (x : Instc d), Model Qd p x
  Δ : ∀ p x, Payload (tpl p x)

def OK (K : RDConst) (ε : ℝ) (p : Par) (x : Instc d) : Prop :=
  1 ≤ p.R ∧ 97 ≤ p.rb ∧ 2*p.rb + 2 ≤ p.bexp ∧ p.ε = ε ∧
  ReadoutAdm d K p.rb p.ξ p.κ p.c p.B p.CH p.CQ p.Ccap p.r₁ ∧ 1 ≤ p.CH ∧ 1 ≤ p.CQ ∧
  0 < x.s ∧ x.s < 1/2 ∧ x.P.S.card ≤ x.n ∧ admCard (Fintype.card x.V) x.n ∧
  x.P.DampSandwich x.Dr x.n ∧ 0 ≤ x.T ∧ 1 ≤ x.t

structure At (hd : 2 ≤ d) (K : RDConst) (ε : ℝ) (p : Par) (x : Instc d)
    (𝓜 : Model Qd p x) : Prop where
  kid : FieldKid 𝓜 p.R x.Dr p.rb p.bexp x.n x.T
  kbd : SCB25.KBDBody hd x.P Qd 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T
  hol : FieldHol 𝓜 K.rv
  deg : FieldDeg 𝓜
  phidef : RD4L.FieldPhidef 𝓜 x.Dr p.rb p.bexp x.n x.T
  rd4 : RD4L.FieldRd4 𝓜 p.ξ
  names : RD4L.FieldNames 𝓜
  xsplit : RD4L.FieldXsplit 𝓜
  reqexp : RD4L.FieldReqexp 𝓜 p.ξ p.Ccap x.n x.s
  cert : FieldCert 𝓜 p.ξ
  aux : FieldAux 𝓜 K.Caux
  r18 : RD12L.R18Shape 𝓜.base K.Cε ε
  r18hom : RD12L.R18HomShape 𝓜.base
  length : FieldLength 𝓜 K.Clen
  fore : FieldFore 𝓜
  envBd : FieldEnvBd 𝓜 K.Wmax
  bslBd : FieldBslBd 𝓜 K.Bmax
  locl : FieldLocl 𝓜
  pcent : FieldPcent 𝓜
  r19 : R19Int x.P Qd x.n x.T x.t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19
  b26 : B26Int x.P Qd x.n x.T x.t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26
  r10 : RD14L.R10Field 𝓜.base p.ξ x.n x.s x.T K.B10 K.C10
  hitsucc : FieldHitsucc 𝓜
  realSD : FieldRealSD 𝓜 p.ξ K.ru K.rz K.rvv K.re
  realQ : FieldRealQ 𝓜 K.ru K.rz K.rvv K.re
  oth : FieldOth 𝓜
  qdeg : FieldQdeg 𝓜 p.Ccap x.n x.s
  normQ : FieldNormQ 𝓜 K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s
  measR : FieldMeasRest 𝓜 p.ξ
  measV : FieldMeasVals 𝓜

def Goals (hd : 2 ≤ d) (S : SlotV Qd) (ε : ℝ) : Prop :=
  S.K.Ok ∧ ∀ (p : Par) (x : Instc d), OK S.K ε p x →
    At hd S.K ε p x (pack (S.tpl p x) (S.Δ p x))

def Spec (hd : 2 ≤ d) (Qd : Quadrature d m) : Prop :=
  ∃ S : ℝ → SlotV Qd, ∀ ε : ℝ, 0 < ε → Goals hd (S ε) ε

theorem join (hd : 2 ≤ d) (Qd : Quadrature d m) (h : Spec hd Qd) :
    ShortShared4.HReadPosStmt d hd Qd := by
  obtain ⟨S,hS⟩ := h
  refine ⟨1, fun R hR => ⟨97, fun rb hrb => ⟨2*rb+2, fun bexp hb ε he => ?_⟩⟩⟩
  obtain ⟨hK,g⟩ := hS ε he
  refine ⟨(S ε).K,hK,?_⟩
  intro ξ κ c B CH CQ Ccap r₁ adm hCH hCQ V fV dV P Dp n t s T hs hs' hn hv hDp ht ht'
  let p : Par := ⟨R,rb,bexp,ε,ξ,κ,c,B,CH,CQ,Ccap,r₁⟩
  let x : Instc d := ⟨V,P,Dp,n,t,s,T⟩
  have hA := g p x ⟨hR,hrb,hb,rfl,adm,hCH,hCQ,hs,hs',hn,hv,hDp,ht,ht'⟩
  let M := pack ((S ε).tpl p x) ((S ε).Δ p x)
  exact ⟨M, rdHyps2_of_shapes hd M (S ε).K ε ξ Ccap x.Dr rb bexp n s T R
    hA.kid hA.kbd hA.hol hA.deg hA.phidef hA.rd4
    hA.names hA.xsplit hA.reqexp hA.cert hA.aux hA.r18
    hA.r18hom hA.length hA.fore hA.envBd hA.bslBd hA.locl
    hA.pcent hA.r19 hA.b26 hA.r10 hA.hitsucc hA.realSD
    hA.realQ hA.oth hA.qdeg hA.normQ hA.measR hA.measV⟩
#print axioms join
end CritFPTAS.CA2
end

-- A/Engine.lean
noncomputable section
namespace CritFPTAS.CA2
open AH AH.N ReadoutAsm SC.Phi MeasureTheory Finset
set_option maxHeartbeats 1800000

abbrev Nout (Name : Type) [Fintype Name] := Fintype.card (Finset Unit × Finset Name)
abbrev Hidden (t H : ℕ) (Name : Type) [Fintype Name] :=
  RHidT t H (wK (Nout Name)) 2 Name Unit

-- Output data required from the local constructions. No moment, locality, or
-- correctness hypotheses are fields of this record.
structure Engine {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Q r : ℕ) (κ c : ℚ) (B : ℕ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  Name : Type
  [ft : Fintype Name]
  [de : DecidableEq Name]
  iv : Name → SchedInterval (t + 1) H
  kind : Name → NKind d
  shape : Name → ℕ × ℕ × ℕ
  coef : Word d t → (Fin t → Fin m) → Ω → Name → RPol
  fore : Word d t → Ω → Name → ℂ
  env : Word d t → Ω → ℕ → ℕ → ℝ
  bs : Word d t → Ω → ℕ → Fin d → ℂ
  phi : Word d t → (Fin t → Fin m) → ℕ × ℕ × ℕ → ℕ → ℂ → ℂ
  du : ℕ
  dz : ℕ
  dom : Set ℂ
  succ : Word d t → (Fin t → Fin m) → Ω → Fin t → Fin (4+4) → List (Fin (d+2)) → Prop
  delta : Word d t → (Fin t → Fin m) → Ω → Labels d t Q → RPol
  sd : Bool → Ω → (V × MoveType V d → Fin m) → Hidden t H Name → (Fin 6 → ℂ) →
    LocalScalar V d (readTable P H κ c B Q r).k ℂ
  E : Type
  [ng : NormedAddCommGroup E]
  [ip : InnerProductSpace ℂ E]
  u : E
  v : E
  op : Ω → (V × MoveType V d → Fin m) → Hidden t H Name → (Fin 6 → ℂ) →
    LabMatsK ℂ V d (readTable P H κ c B Q r).k (readLabKernel P H κ c B Q r).Lab E
  mark : Ω → (V × MoveType V d → Fin m) → Hidden t H Name →
    LabHitPred V d (readTable P H κ c B Q r).k (readLabKernel P H κ c B Q r).Lab
  scale : ℝ
attribute [instance] Engine.ms Engine.prob Engine.ft Engine.de Engine.ng Engine.ip

namespace Engine
variable {V : Type} [Fintype V] [DecidableEq V] {d m t H Q r B : ℕ} {κ c : ℚ}
  {P : DirectedProblem V d} {Qd : Quadrature d m}
  (A : Engine P Qd t H Q r κ c B)

def weight (w : Word d t) (ρ : Fin t → Fin m) (η : A.Ω) (n : A.Name) : RPol :=
  MvPolynomial.C (match A.kind n with
    | .D x => (1 - (d : ℂ) * (if slotChron w (procTime (A.iv n)) = some x then 1 else 0)) *
        A.bs w η (procTime (A.iv n)) x
    | _ => A.fore w η n) * A.coef w ρ η n

def trial (w : Word d t) (ρ : Fin t → Fin m) (η : A.Ω) (j : Fin t) (i : Fin (4+4)) (y : ReqLab Q d) :=
  firstPiece (List.ofFn y.2) ≠ [] ∧ A.succ w ρ η j i (firstPiece (List.ofFn y.2)) ∧
    ∀ s ∈ (List.ofFn y.2).splitOn (Fin.last (d + 1)), s ≠ [] → A.succ w ρ η j i s

abbrev tpl : RDModel2 P Qd t H Q r κ c B where
  base := {
    ΦHid := A.Ω, μΦ := A.μ, Piece := Unit, Name := A.Name, supp := fun _ => {0}
    pad := fun n => univ.filter fun i : Fin (t+1) => i.val ∈ (A.iv n).times
    csupp := fun _ => {0}, Pl := Finset Unit × Finset A.Name, split := id
    valid := fun _ _ _ _ => True, wrec := fun _ _ _ _ => 1, xImp := A.weight
    forbids := fun _ _ _ _ _ => False, permForb := fun _ _ _ _ => False
    wPl := fun _ _ _ _ => 1, PValid := fun _ _ _ _ => True
    Φv := A.phi, degU := A.du, degZ := A.dz, dom := A.dom
    nIv := fun n => some (A.iv n), nKind := A.kind, nShape := A.shape, coef := A.coef
    fore := fun _ _ => 0, Wenv := fun _ _ _ => 0, Bsl := fun _ _ _ => 0
    WK := wK (Nout A.Name), Wp := wP (Nout A.Name), Wv := wV (Nout A.Name)
    mξ := 2, Oth := Unit, othLaw := fun _ => 1
    issued := fun _ _ _ => ∅, succ := fun w ρ η _ => A.succ w ρ η
    hitb := fun w ρ η _ j x => ∃ i, A.trial w ρ η j i (x i)
    Qb := fun _ _ _ _ _ => 1, yS := A.sd false, yD := A.sd true
    EQ := A.E, uQ := A.u, vQ := A.v, MQ := A.op, hitQ := A.mark, scaleQ := A.scale }
  fore := A.fore
  Wenv := A.env
  Bsl := A.bs

abbrev model := pack A.tpl A.delta

def E0 := ∀ w ρ η x, rd5i_E0 (A.delta w ρ η x)
theorem ready (ξ Ccap : ℝ) (n : ℕ) (s : ℝ) (h : A.E0) :
    RD4L.FieldRd4 A.model ξ ∧ RD4L.FieldReqexp A.model ξ Ccap n s ∧ FieldCert A.model ξ ∧
    FieldHitsucc A.model ∧ FieldOth A.model ∧ FieldQdeg A.model Ccap n s ∧
    RD4L.FieldXsplit A.model := by
  refine ⟨fun w ρ η => laws A.tpl A.delta w ρ η ξ le_rfl (RD4L.w_law (Nout A.Name)),
    ?_,?_,?_,?_,?_,?_⟩
  · intro w _ ρ η g
    refine ⟨request A.tpl A.delta w ρ η (cutL Ccap n s) (h w ρ η) g,?_⟩
    exact (candidate A.tpl A.delta w ρ η ξ).symm.subset
  · intro w ρ η cl hcl _
    exact (candidate A.tpl A.delta w ρ η ξ).subset hcl
  · rintro w ρ η g j x ⟨i,hi,hs,_⟩
    exact ⟨i,hi,hs⟩
  · change (∀ _ : Unit, (0:ℝ) ≤ 1) ∧ ∑ _ : Unit, (1:ℝ) = 1
    simp
  · intro w ρ η g x μ hμ
    exact (rd5i_E0_add rd5i_E0_one (rd5i_E0_mul
      (h w ρ η x) (rd5i_E0_C (A.tpl.base.Wof g 0))) μ hμ).le.trans (Nat.zero_le _)
  · intro w ρ η i
    constructor
    · intro x hx a ha
      change A.kind i = .D x at hx
      change some (A.iv i) = some a at ha
      obtain rfl := Option.some.inj ha
      change A.weight w ρ η i = _
      unfold weight
      rw [hx]
    · intro hi
      change A.kind i = .O ∨ A.kind i = .P at hi
      change A.weight w ρ η i = _
      unfold weight
      rcases hi with h1|h1 <;> rw [h1]
#print axioms ready
end Engine

variable {d m : ℕ} {Qd : Quadrature d m}
abbrev Kit (Qd : Quadrature d m) := ∀ (p : Par) (x : Instc d),
  Engine x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B

def assemble (K : RDConst) (A : Kit Qd) : SlotV Qd :=
  ⟨K,fun p x => (A p x).tpl, fun p x => (A p x).delta⟩
def Build (hd : 2 ≤ d) (Qd : Quadrature d m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : RDConst, K.Ok ∧ ∃ A : Kit Qd,
    ∀ (p : Par) (x : Instc d), OK K ε p x → (A p x).E0 ∧ At hd K ε p x (A p x).model

theorem deliver (hd : 2 ≤ d) (Qd : Quadrature d m) (h : Build hd Qd) :
    ShortShared4.HReadPosStmt d hd Qd := by
  classical
  have f (ε : ℝ) : ∃ S : SlotV Qd, 0 < ε → Goals hd S ε := by
    by_cases he : 0 < ε
    · obtain ⟨K,hK,A,hA⟩ := h ε he
      exact ⟨assemble K A,fun _ => ⟨hK, fun p x hx => (hA p x hx).2⟩⟩
    obtain ⟨K,_,A,_⟩ := h 1 one_pos
    exact ⟨assemble K A, fun h' => (he h').elim⟩
  choose S hS using f
  exact join hd Qd ⟨S,hS⟩
#print axioms deliver
end CritFPTAS.CA2
end

-- A/Design.lean
noncomputable section
namespace CritFPTAS.CA2
open AH ReadoutAsm SC.Phi Finset
variable {V : Type} [Fintype V] [DecidableEq V] {d m t R : ℕ}
abbrev A3 := ℕ × ℕ × ℕ
abbrev U3 := Fin 3 → ℂ
abbrev Tape := List ℕ
abbrev Key (V : Type) := V × Tape

-- Separate scalar and path-independent level constants from horizons and local tables.
structure Plan (d : ℕ) where
  block : PhiConst2
  Cm : ℕ
  Cp : ℕ
  M : ℕ
  beta : ℝ
  lossW : ℝ
  lossTag : ℝ
  Ctag : ℝ
  site : ℕ
  charge : ℕ
  stepRadius : ℕ
  multiplicity : ℕ
  trialBase : ℕ
  atten : ℕ → ℝ
  K : RDConst

structure Source (d t : ℕ) where
  initial : Bool
  transition : Fin t → Option ℕ
  sides : Fin t → Fin d → Option Bool
  branch : Fin t → Tape
  centered : Finset (Fin t)
  need : Finset ℕ
  xdegree : ℕ
  wdegree : ℕ
  sign : Bool
  occurrence : Tape

def Source.degree (R : ℕ) (s : Source d t) : A3 :=
  ((s.need.biUnion fun i => Ico i (i+R)).card,s.xdegree,s.wdegree)

structure Step where
  rule : ℕ
  origin : ℕ
  leaf : ℕ × ℕ
  omitted : Finset (ℕ × ℕ)
  runs : List (ℕ × Bool × ℕ × Bool)
  extreme : Option (Bool × ℕ)
  choices : Tape

structure Replay (d t : ℕ) where
  src : Source d t
  work : List (Item d)
  steps : List Step
  walls : List (ℕ × ℕ)
  fixed : List (ℕ × ℕ)
  boundary : Tape

structure Part (d t : ℕ) where
  hist : Replay d t
  recd : IRec2 d
  intrinsic : A3
  receive : List (ℕ × ℕ × ℕ)
  roles : Tape
  decl : List Tape
  depends : Finset ℕ
  positive : List (ℕ × ℕ)
  signedStops : List (ℕ × ℕ × Bool)
  cost : ℕ
  aux : ℕ

structure Request (V : Type) (d : ℕ) where
  support : Finset V
  required : Finset V
  identifiers : Finset (Key V)
  code : List (Fin (d+2))
  site : V
  trial : Fin (4+4)
  test : Tape
  corrections : List (Key V)
  charge : ℕ

structure Event where
  channel : Fin 3
  center : ℕ
  level : ℕ
  window : ℕ
  serial : ℕ
def Event.radius (a : Event) := a.level + a.window

abbrev LocalKit (Qd : Quadrature d m) (p : Par) (x : Instc d) :=
  Engine x.P Qd x.t (cutL p.CH x.n x.s) (cutL p.CQ x.n x.s) p.r₁ p.κ p.c p.B

-- Each field is the signature of one producer, not a correctness assumption.
-- The right sides are to be defined in dependency order in the implementation.
structure Producers (Qd : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d) where
  tune : PhiConst2
  trace : Word d x.t → ℕ → Option x.V
  original : List (Source d x.t)
  start : Finset ℕ → Source d x.t → Replay d x.t
  reduce : Finset ℕ → Replay d x.t → List (Replay d x.t)
  finals : Finset ℕ → List (Replay d x.t)
  value : Word d x.t → (Fin x.t → Fin m) → Replay d x.t → Finset x.V → ℂ
  split : Replay d x.t → List (List (Part d x.t))
  parts : Finset (Part d x.t)
  compatible : Word d x.t → List (Part d x.t) → Prop
  classKey : List (Part d x.t) → Tape
  tags : Word d x.t → Part d x.t → List (Finset (Key x.V) × Finset (Key x.V))
  reads : Part d x.t → List (ℕ × Tape)
  emissions : Part d x.t → List (ℕ × Tape)
  M20 : ℕ
  horizon : ℕ
  rows : Word d x.t → List Tape
  kit : LocalKit Qd p x
  full : Word d x.t → (Fin x.t → Fin m) → kit.Ω → Part d x.t → U3 → ℂ → ℂ → ℂ
  jet : Word d x.t → (Fin x.t → Fin m) → kit.Ω → Part d x.t → RPol
  fiber : kit.Name → List (Part d x.t)
  key : Word d x.t → kit.Name → Key x.V
  corrections : Word d x.t → List (Part d x.t) → Finset (Key x.V)
  requests : Word d x.t → (Fin x.t → Fin m) → kit.Ω → List (Request x.V d)
  recipients : Word d x.t → kit.Ω → Finset Event
  route : Word d x.t → (Fin x.t → Fin m) → kit.Ω → Request x.V d → Event
  registers : Finset (Key x.V)
  depth : ℕ
  updates : Word d x.t → (Fin x.t → Fin m) → kit.Ω → Fin x.t →
    (Fin (4+4) → ReqLab (cutL p.CQ x.n x.s) d) → Tape → List (Tape × RPol)
  shadow : Word d x.t → (Fin x.t → Fin m) → kit.Ω → U3 → ℂ → ℂ → ℂ

variable {Qd : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
def permanents (P : DirectedProblem V d) (w : Word d t) := SCB25.piBare P w
def finalValue (D : Producers Qd L p x) (w : Word d x.t) (ρ : Fin x.t → Fin m)
    (u : U3) (a : Replay d x.t) : ℂ :=
  let δ := a.src.degree p.R
  (u 0 ^ δ.1 * u 1 ^ δ.2.1 * u 2 ^ δ.2.2) *
    ∑ I ∈ indepSets x.P.G x.P.S, (gibbsW x.P I : ℂ) * D.value w ρ a I
def Grouped (D : Producers Qd L p x) : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ (ρ : Fin x.t → Fin m) (u : U3),
    evalC3 (u 0) (u 1) (u 2) (Cpoly x.P Qd p.R x.t w ρ) =
      ((D.finals (permanents x.P w)).map (finalValue D w ρ u)).sum

abbrev Make (Qd : Quadrature d m) (L : Plan d) :=
  ∀ (p : Par) (x : Instc d), Producers Qd L p x

def Stage2 (hd : 2 ≤ d) (ε : ℝ) (L : Plan d) (f : Make Qd L) : Prop :=
  L.K.Ok ∧ ∀ p x, OK L.K ε p x →
    Grouped (f p x) ∧ (f p x).kit.E0 ∧ At hd L.K ε p x (f p x).kit.model

theorem cap (hd : 2 ≤ d) (Qd : Quadrature d m)
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : Plan d, ∃ f : Make Qd L, Stage2 hd ε L f) :
    ShortShared4.HReadPosStmt d hd Qd := by
  apply deliver hd Qd
  intro ε hε
  obtain ⟨L,f,hK,hf⟩ := h ε hε
  exact ⟨L.K,hK,fun p x => (f p x).kit,fun p x hx => (hf p x hx).2⟩
#print axioms cap
end CritFPTAS.CA2
end

-- A/Links.lean
noncomputable section
namespace CritFPTAS.CA2
open AH ReadoutAsm SC.Phi MeasureTheory Finset RD14L
set_option maxHeartbeats 1800000
variable {d m : ℕ} {Qd : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
  (D : Producers Qd L p x)

def lists (w : Word d x.t) : List (List (Part d x.t)) := by
  classical
  exact ((D.finals (permanents x.P w)).flatMap D.split).filter (fun c => decide (D.compatible w c))

-- Additional linkage. All functions below are on the very same loss and instance.
def Paid : Prop :=
  ∀ I ∈ D.parts, 0 < I.cost ∧ (I.recd.base.pad D.tune.toV1).card ≤ (L.site+1)*I.cost ∧
    I.depends.card ≤ (L.site+2)*(I.cost+I.aux)
def Missing : Prop :=
  ∀ w, (x.P.bareRun w).isSome → (lists D w).countP List.isEmpty = 1 ∧
    ∀ c ∈ lists D w, ∀ I ∈ c, I ∈ D.parts

def Reach : Prop :=
  ∀ w, (x.P.bareRun w).isSome → ∀ ρ η, ∀ i ∈ D.requests w ρ η,
    i.site ∈ i.required ∧ i.required ⊆ i.support ∧ 1 ≤ i.charge ∧
    i.support.card ≤ L.site*i.charge ∧ (D.route w ρ η i) ∈ D.recipients w η ∧
    (D.route w ρ η i).radius ≤ L.stepRadius * i.charge

def Prefix : Prop :=
  ∀ w w' : Word d x.t, ∀ j ≤ x.t, (∀ i < j, slotChron w i = slotChron w' i) →
    D.trace w j = D.trace w' j

def Physical : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ a b, D.key w a = D.key w b →
    ¬ Disjoint (D.kit.model.base.pad a) (D.kit.model.base.pad b)

def shadowAvg (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : U3) (z v : ℂ) :=
  ∫ η, D.shadow w ρ η u z v ∂D.kit.μ
def Agreement : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ u,
    shadowAvg D w ρ u 1 1 =
      ((D.finals (permanents x.P w)).map (finalValue D w ρ u)).sum

def Analytic : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ u z, ∀ v ∈ D.kit.dom,
    Integrable (fun η => D.shadow w ρ η u z v) D.kit.μ ∧
    D.kit.model.base.phiAt w ρ u z v =
      ((maskV x.P x.n x.T x.t w * cstar d * x.P.dampU x.Dr p.rb p.bexp x.t w : ℝ) : ℂ) *
        shadowAvg D w ρ u z v

open Classical in
def jetSum (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : D.kit.Ω) :=
  ((lists D w).map fun c => (c.map (D.jet w ρ η)).prod).sum

open Classical in
def readSum (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : D.kit.Ω) :=
  (1 + avg p.B (D.kit.delta w ρ η)) *
    ∑ F ∈ univ.filter (sep D.kit.tpl), ∏ a ∈ F, D.kit.weight w ρ η a

def Link : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ (a : A3) k b,
    a.1+a.2.1+a.2.2 ≤ cutL p.CH x.n x.s → k ≤ cutL p.CH x.n x.s → b ≤ cutL p.CH x.n x.s →
    Integrable (fun η => coefRet a k b (jetSum D w ρ η)) D.kit.μ ∧
    Integrable (fun η => coefRet a k b (readSum D w ρ η)) D.kit.μ ∧
    (∫ η, coefRet a k b (jetSum D w ρ η) ∂D.kit.μ) =
      ∫ η, coefRet a k b (readSum D w ρ η) ∂D.kit.μ

structure Counting (D : Producers Qd L p x) where
  Z : Word d x.t → ℝ
  Sp : Type
  [fin : Fintype Sp]
  St : Type
  spin : D.kit.Ω → Sp
  env : D.kit.Ω → St
  prob : St → Sp → ℝ
  geo : Word d x.t → Finset (ℕ × ℕ)
  stat : Word d x.t → Sp → St → Finset (ℕ × ℕ)
attribute [instance] Counting.fin

def Funds (Cg C18 : ℝ) (C : Counting D) : Prop :=
  (∀ w σ τ, (1,1) ∈ C.stat w σ τ ∧ (2*x.t+1,1) ∈ C.stat w σ τ) ∧
  R10Inputs (D.kit.model.base.toReqSys p.ξ) x.P C.Z L.trialBase L.stepRadius L.multiplicity
    Cg C18 C.spin C.env C.prob C.geo C.stat

def Linked (D : Producers Qd L p x) (Cg C18 : ℝ) : Prop :=
  Paid D ∧ Missing D ∧ Reach D ∧ Prefix D ∧ Physical D ∧ Agreement D ∧ Analytic D ∧ Link D ∧
    ∃ C : Counting D, Funds D Cg C18 C

def Work (hd : 2 ≤ d) (Qd : Quadrature d m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (L : Plan d) (Cg C18 : ℝ), 0 ≤ Cg ∧ 0 ≤ C18 ∧
    ∃ f : Make Qd L, Stage2 hd ε L f ∧
      ∀ p x, OK L.K ε p x → Linked (f p x) Cg C18

theorem done (hd : 2 ≤ d) (Qd : Quadrature d m) (h : Work hd Qd) :
    ShortShared4.HReadPosStmt d hd Qd := by
  apply cap hd Qd
  intro ε he
  obtain ⟨L,_,_,_,_,f,hf,_⟩ := h ε he
  exact ⟨L,f,hf⟩
#print axioms done
end CritFPTAS.CA2
end

-- A/Bridge.lean
noncomputable section
namespace CritFPTAS.CA2
open AH ReadoutAsm SC.Phi MeasureTheory Finset
set_option maxHeartbeats 2000000

open Classical in
lemma outer_sum {N : Type} [Fintype N] (P : Finset N → Prop) (c : RPol) (v : N → RPol) :
    (∑ a ∈ (univ : Finset (Finset Unit × Finset N)).filter (fun a => P a.2),
      book c a.1 * ∏ i ∈ a.2, v i) =
    (1+c) * ∑ F ∈ univ.filter P, ∏ i ∈ F, v i := by
  have hu : (univ : Finset (Finset Unit)) = {∅,{()}} := by decide +kernel
  simp only [sum_filter,Fintype.sum_prod_type]
  rw [hu,sum_insert (by simp),sum_singleton,add_mul,one_mul,mul_sum]
  simp only [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases h : P F <;> simp [h,book]

variable {d m : ℕ} {Qd : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
  (D : Producers Qd L p x)

open Classical in
theorem exactSum (w : Word d x.t) (ρ : Fin x.t → Fin m) (η : D.kit.Ω) :
    (∑ a ∈ univ.filter (D.kit.model.base.PValid w ρ η), D.kit.model.base.wPl w ρ η a) =
      readSum D w ρ η :=
  outer_sum (sep D.kit.tpl) (avg p.B (D.kit.delta w ρ η)) (D.kit.weight w ρ η)

def Valued : Prop :=
  ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ ρ η u z, ∀ v ∈ D.kit.dom,
    D.shadow w ρ η u z v = ((lists D w).map fun c =>
      (c.map fun i => D.full w ρ η i u z v).prod).sum
def JetAt : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ (a : A3) k b,
    a.1+a.2.1+a.2.2 ≤ cutL p.CH x.n x.s → k ≤ cutL p.CH x.n x.s → b ≤ cutL p.CH x.n x.s →
    taylorCoef b (D.kit.phi w ρ a k) =
      ((maskV x.P x.n x.T x.t w * cstar d * x.P.dampU x.Dr p.rb p.bexp x.t w : ℝ) : ℂ) *
        ∫ η, coefRet a k b (jetSum D w ρ η) ∂D.kit.μ

theorem toPhi (h : JetAt D) (l : Link D) :
    RD4L.FieldPhidef D.kit.model x.Dr p.rb p.bexp x.n x.T := by
  intro w hw ρ a k b ha hk hb
  obtain ⟨_,hi,he⟩ := l w hw ρ a k b ha hk hb
  have hj := h w hw ρ a k b ha hk hb
  rw [he] at hj
  simp_rw [exactSum D]
  exact ⟨hi,hj⟩

def Proposal (hd : 2 ≤ d) (Qd : Quadrature d m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (L : Plan d) (Cg C18 : ℝ), 0 ≤ Cg ∧ 0 ≤ C18 ∧
    ∃ f : Make Qd L, Stage2 hd ε L f ∧
      ∀ p x, OK L.K ε p x → Linked (f p x) Cg C18 ∧ Valued (f p x) ∧ JetAt (f p x)

theorem exportPos (hd : 2 ≤ d) (Qd : Quadrature d m) (h : Proposal hd Qd) :
    ShortShared4.HReadPosStmt d hd Qd := by
  apply done hd Qd
  intro ε he
  obtain ⟨L,a,b,ha,hb,f,hf,hL⟩ := h ε he
  exact ⟨L,a,b,ha,hb,f,hf,fun p x hx => (hL p x hx).1⟩
#print axioms exactSum
#print axioms toPhi
#print axioms exportPos
end CritFPTAS.CA2
end

-- A/Front.lean
noncomputable section
namespace CritFPTAS.CA2
open AH AH.N ReadoutAsm
set_option maxHeartbeats 2300000
variable {d m : ℕ} {Qd : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}

structure SlotData (hd : 2 ≤ d) (Qd : Quadrature d m) where
  plan : ∀ ε : ℝ, 0 < ε → Plan d
  Cg : ∀ ε : ℝ, 0 < ε → ℝ
  C18 : ∀ ε : ℝ, 0 < ε → ℝ
  make : ∀ (ε : ℝ) (h : 0 < ε), Make Qd (plan ε h)

structure Remaining (hd : 2 ≤ d) (K : RDConst) (ε : ℝ) (p : Par) (x : Instc d)
    (𝓜 : Model Qd p x) : Prop where
  kid : FieldKid 𝓜 p.R x.Dr p.rb p.bexp x.n x.T
  kbd : SCB25.KBDBody hd x.P Qd 𝓜.base.phiAt K.ρu K.ν K.rv K.CB x.n x.T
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
  r19 : R19Int x.P Qd x.n x.T x.t 𝓜.base.μΦ 𝓜.Wenv K.c19 K.C19
  b26 : B26Int x.P Qd x.n x.T x.t 𝓜.base.μΦ 𝓜.Bsl K.c26 K.C26
  r10 : RD14L.R10Field 𝓜.base p.ξ x.n x.s x.T K.B10 K.C10
  realSD : FieldRealSD 𝓜 p.ξ K.ru K.rz K.rvv K.re
  realQ : FieldRealQ 𝓜 K.ru K.rz K.rvv K.re
  normQ : FieldNormQ 𝓜 K.ru K.rz K.rvv K.re K.CQs p.Ccap x.n x.s
  measR : FieldMeasRest 𝓜 p.ξ
  measV : FieldMeasVals 𝓜

def Check (hd : 2 ≤ d) (ε Cg C18 : ℝ) (D : Producers Qd L p x) : Prop :=
  Grouped D ∧ D.kit.E0 ∧ Linked D Cg C18 ∧ Valued D ∧ JetAt D ∧
    Remaining hd L.K ε p x D.kit.model

def Correct {hd : 2 ≤ d} (G : SlotData hd Qd) : Prop :=
  ∀ (ε : ℝ) (h : 0 < ε), (G.plan ε h).K.Ok ∧ 0 ≤ G.Cg ε h ∧ 0 ≤ G.C18 ε h ∧
    ∀ p x, OK (G.plan ε h).K ε p x →
      Check hd ε (G.Cg ε h) (G.C18 ε h) (G.make ε h p x)

abbrev Family :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m), SlotData hd Qd

theorem complete {hd : 2 ≤ d} {ε Cg C18 : ℝ} (D : Producers Qd L p x)
    (hc : Check hd ε Cg C18 D) : At hd L.K ε p x D.kit.model := by
  obtain ⟨_,h0,hl,_,hj,r⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,lk,_⟩ := hl
  obtain ⟨rd4,reqexp,cert,hitsucc,oth,qdeg,xsplit⟩ :=
    D.kit.ready p.ξ p.Ccap x.n x.s h0
  have phidef := toPhi D hj lk
  exact ⟨r.kid,
    r.kbd,
    r.hol,
    r.deg,
    phidef,
    rd4,
    r.names,
    xsplit,
    reqexp,
    cert,
    r.aux,
    r.r18,
    r.r18hom,
    r.length,
    r.fore,
    r.envBd,
    r.bslBd,
    r.locl,
    r.pcent,
    r.r19,
    r.b26,
    r.r10,
    hitsucc,
    r.realSD,
    r.realQ,
    oth,
    qdeg,
    r.normQ,
    r.measR,
    r.measV⟩

theorem propose {hd : 2 ≤ d} (G : SlotData hd Qd) (h : Correct G) : Proposal hd Qd := by
  intro ε he
  obtain ⟨hk,hg,hn,hp⟩ := h ε he
  refine ⟨G.plan ε he,G.Cg ε he,G.C18 ε he,hg,hn,G.make ε he,⟨hk,?_⟩,?_⟩
  · intro p x hx
    have hc := hp p x hx
    exact ⟨hc.1,hc.2.1,complete _ hc⟩
  · intro p x hx
    obtain ⟨_,_,hl,hv,hj,_⟩ := hp p x hx
    exact ⟨hl,hv,hj⟩

theorem finish {hd : 2 ≤ d} (G : SlotData hd Qd) (h : Correct G) :
    ShortShared4.HReadPosStmt d hd Qd := exportPos hd Qd (propose G h)
#print axioms complete
#print axioms propose
#print axioms finish
end CritFPTAS.CA2
end

-- A/Audit.lean
noncomputable section
namespace CritFPTAS.CA2
open AH AH.N ReadoutAsm SC.Phi Finset RD14L
set_option maxHeartbeats 2000000
variable {d m : ℕ} {Qd : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
  (D : Producers Qd L p x)

def Provenance : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ a ∈ D.finals (permanents x.P w),
    ∀ c ∈ D.split a, D.compatible w c →
      (c.map fun I => I.recd.base.udeg).sum = a.src.degree p.R ∧
      ∀ I ∈ c, I.recd.base.FromFinal I.hist.work ∧
        (I.recd.base.tkind = .wall →
          ∃ o ∈ permanents x.P w, I.recd.base.term.s ≤ o ∧ o ≤ I.recd.base.term.e)

def Arrival : Prop :=
  ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ j ≤ x.t,
    D.trace w j = some (SCB25.bareVtx x.P w j)

def AtTrial (w : Word d x.t) (j : Fin x.t) (i : Request x.V d) : Prop :=
  if i.trial.val < 4 then D.trace w (Fin.rev j).val = some i.site
  else j.val = 0 ∧ D.trace w x.t = some i.site

def Issuance : Prop :=
  ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ ρ η,
    (∀ i ∈ D.requests w ρ η, i.code.length = i.charge ∧ i.charge ≤ cutL p.CQ x.n x.s ∧
      Fin.last (d+1) ∉ i.code ∧ ∃ j : Fin x.t, AtTrial D w j i) ∧
    ∀ j b s, D.kit.succ w ρ η j b s ↔
      ∃ i ∈ D.requests w ρ η, AtTrial D w j i ∧ i.trial = b ∧ i.code = s

def CoveredWall : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ η, ∀ c ∈ lists D w,
    (c.map Part.cost).sum ≤ cutL p.CH x.n x.s →
    (∃ (a : A3) (k b : ℕ), a.1+a.2.1+a.2.2 ≤ cutL p.CH x.n x.s ∧
      k ≤ cutL p.CH x.n x.s ∧ b ≤ cutL p.CH x.n x.s ∧
      coefRet a k b (c.map (D.jet w ρ η)).prod ≠ 0) →
    ∀ I ∈ c, I.recd.base.tkind = .wall →
      ∃ i ∈ D.requests w ρ η, ∃ o ∈ permanents x.P w,
        I.recd.base.term.s ≤ o ∧ o ≤ I.recd.base.term.e ∧ SCB25.bareVtx x.P w o ∈ i.required

abbrev Idx (p : Par) (x : Instc d) := ReqIdx x.t (cutL p.CQ x.n x.s) d
open Classical in
def Routed (C : Counting D) : Prop :=
  ∃ token : Event → ℕ × ℕ,
    (∀ e, (token e).2 = e.radius) ∧
    ∀ w : Word d x.t, (x.P.bareRun w).isSome → ∀ ρ η h q, 1 ≤ q →
      let Y := (D.kit.model.base.toReqSys p.ξ).succSet w ρ η h q
      ∃ ch : Idx p x → ℕ × ℕ,
        (∀ y ∈ Y, (∃ i ∈ D.requests w ρ η, AtTrial D w y.1 i ∧ i.trial = y.2.1 ∧
          i.code = List.ofFn y.2.2.2 ∧ ch y = token (D.route w ρ η i)) ∧
          (ch y ∈ C.geo w ∨ ch y ∈ C.stat w (C.spin η) (C.env η)) ∧
          (ch y).2 ≤ L.stepRadius*q) ∧
        ∀ e, (Y.filter fun y => ch y = e).card ≤ (1+q)^L.multiplicity * L.trialBase^q

theorem charge (C : Counting D) (hr : Routed D C) :
    SuccCharge (D.kit.model.base.toReqSys p.ξ) x.P L.trialBase L.stepRadius L.multiplicity
      C.spin C.env C.geo C.stat := by
  obtain ⟨_,_,f⟩ := hr
  intro w hw ρ η h q hq
  obtain ⟨ch,hc,hm⟩ := f w hw ρ η h q hq
  exact ⟨ch,fun y hy => (hc y hy).2,hm⟩

def Product : Prop :=
  ∀ w : Word d x.t, x.P.live w → ∀ ρ η (X : Labels d x.t (cutL p.CQ x.n x.s)),
    let advance := fun (states : List (Tape × RPol)) (j : Fin x.t) =>
      states.flatMap fun s => (D.updates w ρ η j (X j) s.1).map fun b => (b.1,s.2*b.2)
    let out := (List.finRange x.t).reverse.foldl advance [([],1)]
    1 + D.kit.delta w ρ η X = ((out.filter fun b => b.1.isEmpty).map Prod.snd).sum

def Fidelity (Cg C18 : ℝ) : Prop :=
  D.tune.g = L.block.g ∧ 1 ≤ D.M20 ∧ Provenance D ∧ Arrival D ∧ Issuance D ∧ CoveredWall D ∧ Product D ∧
    ∃ C : Counting D, Funds D Cg C18 C ∧ Routed D C

def Budget (ε : ℝ) (A : Plan d) : Prop :=
  1 ≤ A.block.g ∧ 1 ≤ A.charge ∧ 2*A.charge ≤ A.K.Creq ∧
    0 < A.lossW ∧ A.lossW ≤ ε/64 ∧ 0 < A.lossTag ∧ A.lossTag ≤ ε/64 ∧
    0 < A.Ctag ∧ 0 < A.beta ∧ 1 ≤ A.M ∧
    ∀ B, 0 < A.atten B ∧ A.atten B ≤ 1/(16*((B:ℝ)+1))

def Ready {hd : 2 ≤ d} (G : SlotData hd Qd) : Prop :=
  Correct G ∧ (∀ ε h, Budget ε (G.plan ε h)) ∧ ∀ (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (G.plan ε h).K ε p x → Fidelity (G.make ε h p x) (G.Cg ε h) (G.C18 ε h)

def Target (F : Family) : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Qd : Quadrature d m), Ready (F hd Qd)

theorem deliverReady {hd : 2 ≤ d} (G : SlotData hd Qd) (h : Ready G) :
    ShortShared4.HReadPosStmt d hd Qd := finish G h.1
#print axioms charge
#print axioms deliverReady
end CritFPTAS.CA2
end

-- A/Down.lean
noncomputable section
namespace CritFPTAS.CA2
open AH ShortShared4
variable {d : ℕ} (F : Family)

theorem toMSA (hd : 2 ≤ d) (h : Target F) : MSA.LiveIn d hd := by
  obtain ⟨m,⟨q⟩⟩ := AH.exists_quadrature d
  have hw := h hd q
  exact liveInPos_of_sibRest_readPos hd q (SCClkSib.sibRest_uncond hd) (deliverReady (F hd q) hw)

theorem toLive (hd : 2 ≤ d) (h : Target F) :
    ∃ (r : ℕ) (_tab : LocalTable d r) (tabsF : TableCon d) (c : AlgConsts)
      (contactInt : ContactIntProcT d) (compress : CompressProcT d),
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (nbl : V → List V) (hnbl : ∀ v u, u ∈ nbl v ↔ G.Adj v u) (hnodup : ∀ v, (nbl v).Nodup)
        (hdeg : ∀ v, (nbl v).length ≤ d + 1) (order : List V), (∀ v, v ∈ order) → order.Nodup →
        ∀ ε : ℚ, 0 < ε → ε ≤ 1 →
        |((fptasEstT c tabsF (dampRound (d := d)) compress (LOT.linOracleMin (d := d)) contactInt
            G nbl hnbl hnodup hdeg order ε : ℚ) : ℝ) / Z G (lamc d) Finset.univ - 1| ≤ ε := by
  obtain ⟨m,⟨q⟩⟩ := AH.exists_quadrature d
  have hw := h hd q
  exact live_of_sibRestPos hd q (SCClkSib.sibRest_uncond hd) (deliverReady (F hd q) hw)

#print axioms toMSA
#print axioms toLive
end CritFPTAS.CA2
end

namespace CritFPTAS.MilestoneAAsm
open MSA
theorem viaA (f : CA2.Family) (h : CA2.Target f) :
    MilestoneAHeadline κA pureFixed mirrorFixed := by
  apply milestoneA_of_readout
  intro d hd
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  exact ⟨m,Q,CA2.deliverReady (f hd Q) (h hd Q)⟩
#print axioms viaA
end CritFPTAS.MilestoneAAsm
