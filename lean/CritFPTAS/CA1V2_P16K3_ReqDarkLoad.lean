import CritFPTAS.CA1V2_P16K3_ReqLandG9
import CritFPTAS.CA1V2_P16K3_ReqDarkMatrix
import CritFPTAS.CA1V2_P16K3_ReqRoleMatrix

/-! After deleting the selected matrix role, a unique matrix role lacks an
incoming matrix edge. Its mark and row id determine the missing wiring. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K SC.Words
open altAgy altAgyR2 altAgy.W2 Principal.Mixed ReqSelf ReqRead ConcreteD
open P16K2Skeptic.DartCX ArrowForest ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d m t : ℕ}

open P7K.S2w

def isMat (u : ReqRole.Atom d t) : Prop :=
  ∃ q, u.row = some q ∧ q.1.ch = .mat

def load (γ : CanonComp d t) (b : Pick d t) := encode γ \ {primary b.owner}

def ringTail (γ : CanonComp d t) (b : Pick d t) := (load γ b).filter isMat

def ringSet (γ : CanonComp d t) := (encode γ).filter isMat

private theorem sender {x : Instc d} {w : Word d x.t} {u : List (D4.Declaration x.V)}
    {q : D4.Inc d} (hr : ReqScalar.Resolved x w u q) (hm : q.1.ch = .mat)
    {k i : ℕ} (hk : q.1.tgt = some k) (hi : q.2.rcv = some i) :
    q = ({(unw q).1 with tgt := some k}, {(unw q).2 with out := .mat, rcv := some i}) := by
  obtain ⟨rs,r,hr,ha⟩ := hr
  have hes : unw q = r := (unw_arrow ha).trans hr
  have hm' : r.1.ch = .mat := by rw [←hes]; exact hm
  rw [D4.arrows,if_pos hm'] at ha
  obtain ⟨s,_,hs⟩ := List.mem_filterMap.mp ha
  rw [hes,matchInput_some hs]
  rw [matchInput_some hs] at hk hi
  obtain rfl := Option.some.inj hk
  obtain rfl := Option.some.inj hi
  rfl

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (v : ℂ) (G : Finset (CanonPart d x.t))
  (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
local notation "L₀" => (plan hd Q ε h)
local notation "F₀" => (canonPart L₀ p)
local notation "σ₀" => (D0.small hd ε / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "P₀" => (PlacedRoot hd Q ε h p x w η a v α₀ G)
local notation "W₀" => (plain hd Q ε h p x w η a α₀)
local notation "Y₀" => (CanonComp d x.t)
local notation "A₀" => (ReqRole.Atom d x.t)
local notation "B₀" => (ReqRead.Kernel.Atom d)
local notation "K₀" => (ReqRead.Kernel.atom hd Q ε h p x w)
local notation "O₀" => (others hd Q ε h p x w η a α₀)
local notation "T₀" => (tilt hd Q ε h x)
variable (D : Finset (ReqRole.Atom d x.t)) (R : ReqRole.Atom d x.t → ReqRole.Atom d x.t → Prop)
  (W A : ReqRole.Atom d x.t → ℝ)
  (S : Finset (CanonComp d x.t)) (z : CanonComp d x.t → Pick d x.t)
local notation "U₁" => (fun γ => primary (Pick.owner (z γ)))
local notation "X₁" => (fun γ => O₀ γ (z γ))

variable {γ γ' : CanonComp d x.t} {b b' : Pick d x.t}

include hx hw in
theorem matrix_target {u : A₀} (hc : ReqSelf.goodSelf hd Q ε h p x w η γ)
    (hu : u ∈ encode γ) (hm : isMat u) :
    ∃ y ∈ encode γ, isMat y ∧ sends u y := by
  let D := (encode γ).filter isMat
  have pre (y : D) : ∃ z : D, sends z.val y.val := by
    obtain ⟨hy,q,hq,hm⟩ := mem_filter.mp y.property
    obtain ⟨z,⟨hz,hs,hzm⟩,_⟩ := matrix_recv hd Q ε h p x w η hx hw hc hy hq hm
    exact ⟨⟨z,mem_filter.mpr ⟨hz,hzm⟩⟩,hs⟩
  choose f hf using pre
  have hi : Injective f := by
    intro y z heq
    have hy := hf y
    rw [heq] at hy
    exact Subtype.ext (receiver_unique hd Q ε h x w η hx hw hc
      (mem_filter.mp y.property).1 (mem_filter.mp z.property).1 hy (hf z))
  obtain ⟨y,hy⟩ := (Finite.injective_iff_surjective.mp hi) ⟨u,mem_filter.mpr ⟨hu,hm⟩⟩
  have he := hf y
  rw [hy] at he
  exact ⟨y.val,(mem_filter.mp y.property).1,(mem_filter.mp y.property).2,he⟩

theorem matrix_sender (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .mat)
    {u : A₀} (hu : sends (primary b.owner) u)
    {q : D4.Inc d} (hq : u.row = some q) :
    b.row = ({(unw b.row).1 with tgt := some u.mark},
      {(unw b.row).2 with out := .mat, rcv := some q.2.rid}) := by
  obtain ⟨y,hy,ht,hr⟩ := hu
  obtain rfl := Option.some.inj (hy.symm.trans (root_row hd Q ε h p x w η a v G hz hj.1))
  have ha := forecast_actual hd Q ε h p x w η a v G hz hj.1 rfl
    (k := b.home.recd.base.kDeg) (l := b.home.recd.base.lCont)
    (g := b.home.recd.base.Gst) rfl
  obtain ⟨c,hc,hi⟩ := ha.decorate
  have hm : b.row ∈ c.flatMap ReqLayout.back := by
    refine List.mem_flatMap.mpr ⟨b.home,hi,?_⟩
    rw [(hz.terminal hj.1).1]
    exact List.mem_cons_self
  exact sender (ReqScalar.resolved hc _ hm) hj.2 ht (hr q hq)

theorem matrix_irrefl (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .mat) :
    ¬sends (primary b.owner) (primary b.owner) := by
  rintro ⟨q,hq,_,hr⟩
  have hr' : b.row.2.rcv = some b.row.2.rid := by
    obtain rfl := Option.some.inj (hq.symm.trans (root_row hd Q ε h p x w η a v G hz hj.1))
    exact hr (clip b.row) hq
  obtain ⟨c,hc,hi⟩ := hz.placed
  have hq : b.row ∈ D4.rows b.home.recd := by
    have hm : b.row ∈ ReqLayout.back b.home := by
      rw [(hz.terminal hj.1).1]
      exact List.mem_cons_self
    exact List.mem_of_mem_drop hm
  exact (ReqLand.matrix_pair hc (hi _ hz.mem) hq hj.2 (hi _ hz.mem) hq hr').1 rfl

include hx hw in
theorem matrix_missing (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .mat) :
    ∃ y ∈ load γ b, isMat y ∧ sends (primary b.owner) y ∧
      ∀ z ∈ load γ b, isMat z → ¬sends z y := by
  have hmem := root_in hd Q ε h p x w η a v G hz
  have hm : isMat (primary b.owner) :=
    ⟨_,root_row hd Q ε h p x w η a v G hz hj.1,hj.2⟩
  obtain ⟨y,hy,hm',he⟩ := matrix_target hd Q ε h p x w η hx hw hz.self hmem hm
  have hne : y ≠ primary b.owner := by
    rintro rfl
    exact matrix_irrefl hd Q ε h p x w η a v G hz hj he
  refine ⟨y,mem_sdiff.mpr ⟨hy,mt mem_singleton.mp hne⟩,hm',he,?_⟩
  intro z hz' hmz hez
  obtain ⟨q,hq,hqm⟩ := hm'
  apply (mem_sdiff.mp hz').2
  exact mem_singleton.mpr ((matrix_recv hd Q ε h p x w η hx hw hz.self hy hq hqm).unique
    ⟨(mem_sdiff.mp hz').1,hez,hmz⟩ ⟨hmem,he,hm⟩)

include hx hw in
theorem matrix_row_eq (hz : P₀ γ b) (hj : b.stop = none ∧ b.row.1.ch = .mat)
    (hz' : P₀ γ' b') (hj' : b'.stop = none ∧ b'.row.1.ch = .mat)
    (hq : unw b.row = unw b'.row) (he : ringTail γ b = ringTail γ' b') :
    b.row = b'.row := by
  obtain ⟨y,hy,⟨q,hq',hqm⟩,hs,hf⟩ :=
    matrix_missing hd Q ε h p x w η a v G hx hw hz hj
  have hym : y ∈ ringTail γ b := mem_filter.mpr ⟨hy,q,hq',hqm⟩
  rw [he] at hym
  obtain ⟨u,⟨hu,hs',hm⟩,_⟩ := matrix_recv hd Q ε h p x w η hx hw hz'.self
    (mem_sdiff.mp (mem_filter.mp hym).1).1 hq' hqm
  have hu' : u = primary b'.owner := by
    by_contra hn
    have hu' : u ∈ ringTail γ b := by
      rw [he]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,mt mem_singleton.mp hn⟩,hm⟩
    exact hf u (mem_filter.mp hu').1 hm hs'
  rw [hu'] at hs'
  exact (matrix_sender hd Q ε h p x w η a v G hz hj hs hq').trans <| by
    rw [hq]
    exact (matrix_sender hd Q ε h p x w η a v G hz' hj' hs' hq').symm

include hx hw in
theorem matrix_primary_eq
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    {r : ReqRead.Kernel.Atom d} {q : D4.Inc d} {k l g : ℕ} {c : Header d x.t}
    (he : ∀ γ ∈ S, K₀ (z γ).entry = r ∧ unw (z γ).row = q ∧
      grades (z γ).home = (k,l,g) ∧ ReqRole.header (F₀ (z γ).home) = c)
    {γ β : Y₀} (hγ : γ ∈ S) (hβ : β ∈ S)
    (heq : ringTail γ (z γ) = ringTail β (z β)) : U₁ γ = U₁ β := by
  obtain ⟨hr,hq,hg,hc⟩ := he γ hγ
  obtain ⟨hr',hq',hg',hc'⟩ := he β hβ
  have hrow := matrix_row_eq hd Q ε h p x w η a v G hx hw
    (hz γ hγ) (hj γ hγ) (hz β hβ) (hj β hβ) (hq.trans hq'.symm) heq
  have ha := forecast_actual hd Q ε h p x w η a v G (hz γ hγ) (hj γ hγ).1 hr hg
  have hb := forecast_actual hd Q ε h p x w η a v G (hz β hβ) (hj β hβ).1 hr' hg'
  have hm : U₁ γ = U₁ β := by
    change primary (z γ).owner = primary (z β).owner
    rw [←show F₀ (z γ).home = (z γ).owner from (hz γ hγ).canon _ (hz γ hγ).mem,
      ←show F₀ (z β).home = (z β).owner from (hz β hβ).canon _ (hz β hβ).mem]
    apply ha.primary_eq hb (hc.trans hc'.symm)
    rw [(single_role L₀ p ((hz γ hγ).terminal (hj γ hγ).1).1).2,
      (single_role L₀ p ((hz β hβ).terminal (hj β hβ).1).1).2,hrow]
  exact hm

include hx hw in
theorem matrix_load_inj
    (hz : ∀ γ ∈ S, P₀ γ (z γ))
    (hj : ∀ γ ∈ S, (z γ).stop = none ∧ (z γ).row.1.ch = .mat)
    {r : ReqRead.Kernel.Atom d} {q : D4.Inc d} {k l g : ℕ} {c : Header d x.t}
    (he : ∀ γ ∈ S, K₀ (z γ).entry = r ∧ unw (z γ).row = q ∧
      grades (z γ).home = (k,l,g) ∧ ReqRole.header (F₀ (z γ).home) = c) :
    Set.InjOn (fun γ => load γ (z γ)) (S : Set Y₀) := by
  intro γ hγ β hβ heq
  have hm := matrix_primary_eq hd Q ε h p x w η a v G hx hw S z hz hj he hγ hβ
    (congrArg (fun X : Finset A₀ => X.filter isMat) heq)
  apply ReqRole.injective hd Q ε h p x w η hx hw (hz γ hγ).self (hz β hβ).self
  have hh (δ : Y₀) (hh : δ ∈ S) : load δ (z δ) ∪ {U₁ δ} = encode δ :=
    sdiff_union_of_subset (singleton_subset_iff.mpr (root_in hd Q ε h p x w η a v G (hz δ hh)))
  change load γ (z γ) = load β (z β) at heq
  exact (hh γ hγ).symm.trans ((congrArg₂ (· ∪ ·) heq
    (congrArg (fun y => ({y} : Finset A₀)) hm)).trans (hh β hβ))
end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
