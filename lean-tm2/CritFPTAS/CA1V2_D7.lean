import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_D5
import CritFPTAS.CA1V2_D6
import CritFPTAS.d6phi2Final
import CritFPTAS.RD4LFinal

/-!
# CA-1 v2, D7. Common hidden law and numerical names

The first seven fields of `CA2.Engine` are `Ω ms μ prob Name ft de`, each
applied to `L p x` (CA1V2I_A.lean:241–251). The first projection is the
unchanged D6 sample, including its Z12 trials. The remaining coordinates
are the cover grid, private Fourier uniforms, physical signs, descriptor
phases and typed collision variables, in this order.

Numerical names retain the resolved leaves used in the static forecast.
Only their exclusion geometry and a vertex address a physical sign.
The numerical draw in `CA2.Hidden` stays separate.
See CA1V2-design.md:69–89 and CA1V2A-design.md:96–105.
-/

noncomputable section
namespace CritFPTAS.CA1V2J
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi

variable {d t : ℕ}

namespace D7

/-! ## The finite alphabet before assigning any phases -/

/-- The subintervals are ordered from the first stopped word to the
terminal. Each leaf records its departure and actual side slot, even for
two leaves at the same pivot (CA1V2_D4.lean:368–403). -/
structure Numerical (d : ℕ) where
  key : NameKey d
  cores : List (ℕ × ℕ)
  leaves : List (ℕ × Option ℕ)
  deriving DecidableEq

def project (K : PhiConst2) (I : Part d t) : Numerical d :=
  let a := I.recd.base
  ⟨I.recd.key K, (a.str ++ [a.term]).map fun r => (r.s, r.e),
    (D4.rows I.recd).filterMap fun q => q.2.nm.map fun _ => (q.1.pos, q.1.slot)⟩

/-- Numerical support of the two schedule classes (readout.md:11,29–34).
No slot choice of the current path, permanent set or receiver is tested. -/
def legal (t H C : ℕ) (k : NameKey d) : Prop :=
  (k.schedIv t H).isSome ∧ 1 ≤ k.k ∧ k.G ≤ k.len ∧ k.len ≤ k.G + k.l + C * k.k ∧
    match k.kind with
    | .D _ => k.st + k.off = k.site ∧ k.site < t ∧ k.G ≤ k.off
    | _ => k.off + 1 = k.len

variable (L : Plan d) (p : Par) (x : Instc d)

/-- Project only after the individual grade cutoff. Equal projections
give one numerical index. The source parts remain available in full
for the sum over the fibre (SCPhi2Read.lean:68–86). -/
def candidates : Finset (Part d x.t) :=
  (parts L p x).filter fun I => I.recd.base.implicitShape = true ∧ I.cost ≤ H p x

open Classical in
def names : Finset (Numerical d) :=
  ((candidates L p x).image (project (D6.Grid L p x))).filter fun n =>
    legal x.t (H p x) L.K.Clen n.key

/-- The two signs of a displacement use even and odd codes. -/
def signed : ℤ → ℕ
  | .ofNat n => 2*n
  | .negSucc n => 2*n+1

/-- Physical exclusion data (packets.md:108). Use the signed offsets of
CA1B.relative, erasing degrees, the D slot and the internal leaf labels.
The ordered cores and fixed margins determine all padded subintervals.
The mark count separates the two variable-length sections. -/
def spelling (g : ℕ) (n : Numerical d) : Tape :=
  let i := n.key.st + n.key.off
  let r := CA1B.relative () i n.key
  let dir := decide (∃ s, n.key.kind = NK.D s)
  [dir.toNat, r.len, r.off, ell0, g, signed r.start, signed r.site, r.marks.length] ++
    r.marks.map signed ++
    n.cores.flatMap fun a => [signed ((a.1 : ℤ) - i), signed ((a.2 : ℤ) - i)]

/-- Use all vertices for each possible tape. Allocating the table never
tests whether the actual continuation realizes that tape. -/
def signKeys : Finset (Key x.V) :=
  univ ×ˢ (names L p x).image (spelling L.block.g)

abbrev SignAddr := {a // a ∈ signKeys L p x}

/-- All possible physical and incidence tags of D4 (CA1V2_D4.lean:437–451). -/
def tagKeys (x : Instc d) : Finset (Key x.V) :=
  (univ.image D4.physical) ∪ (univ.image D4.phase)

abbrev Tag (x : Instc d) := {a // a ∈ tagKeys x}

/-- This exact index also selects the independent trial in D6.Sample. -/
abbrev ReadAddr := Hid2.ArdT (D6.hidden x L p).toV2

/-- A physical centre and local spelling, including its role. Allow
the full private read horizon and every public instruction length. -/
abbrev Descriptor :=
  x.V × ReqLab (max (horizon L p x) (cutL p.CQ x.n x.s)) d

/-- Disjoint support, correction, read and auxiliary identifier spaces
(packets.md:46,51,98,121). Two actions at the same vertex can refer to
different types of identifiers. -/
abbrev Identifier :=
  x.V ⊕ SignAddr L p x ⊕ ReadAddr L p x ⊕ Descriptor L p x

/-! ## Orders before projection and clipping -/

/-- Count even the inactive alternatives in a split, including the
complete read menu. Identical occurrences are counted separately. -/
def syntaxCount (c : List (Part d x.t)) : ℕ :=
  c.length + (c.flatMap (reads L p x)).length + (c.flatMap (emissions x)).length +
    (c.flatMap fun I => D4.rows I.recd).length

/-- Each of the eight strings at every raw departure has at most Q+1
separator-delimited pieces. Use a set of identifiers per piece, so a
fixed identifier can contribute once per piece even before rejecting
repetitions across the simultaneous string (packets.md:46,70–72).
Take the maximum with the full pre-grid syntax count. -/
def occurrences : ℕ :=
  max (D5.preGridMax L p x fun _ => syntaxCount L p x)
    (x.t * (4+4) * (cutL p.CQ x.n x.s + 1))

/-- Allow both creation and conjugate factors before cancellation. -/
def order : ℕ := 2 * occurrences L p x + 3

abbrev GridPoint (K : PhiConst2) := Fin (2*K.M20+1) × Fin (2*K.M20+1)
abbrev Cover := Tag x → GridPoint (D6.Grid L p x)

/-- One sample per test of a joint prescription, plus a spare uniform.
Each visited test occupies at least one bit in D5.trie. Continuous
frequencies never occur in the address (shortening.md:145–159). -/
abbrev Fourier := ReadAddr L p x → Fin (horizon L p x + 1) → ℝ

abbrev Signs := SignAddr L p x → Fin 2
abbrev Phases := Descriptor L p x → Fin (order L p x)
abbrev Collisions := Identifier L p x → Fin (wK (occurrences L p x))
abbrev Extra :=
  Cover L p x × Fourier L p x × Signs L p x × Phases L p x × Collisions L p x

/-! ## Coordinate laws -/

def discrete {α : Type} [MeasurableSpace α] (w : α → ℝ) : Measure α :=
  Measure.sum fun i => ENNReal.ofReal (w i) • Measure.dirac i

theorem discrete_prob {α : Type} [MeasurableSpace α] [Fintype α] (w : α → ℝ)
    (hn : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) : IsProbabilityMeasure (discrete w) :=
  HasSum.isProbabilityMeasure_sum_dirac (d := id) hn (hs ▸ hasSum_fintype w)

def uniform (n : ℕ) : Measure (Fin n) := discrete fun _ => (n : ℝ)⁻¹

theorem uniform_prob {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (uniform n) := by
  apply discrete_prob _ (fun _ => by positivity)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

open SCAn.A20

def coverPoint (K : PhiConst2) : Measure (GridPoint K) :=
  discrete (a20Wt K.ε0 (a20C K.ε0) K.M20)

theorem cover_nonneg (K : PhiConst2) (hK : K.Ok) (a : GridPoint K) :
    0 ≤ a20Wt K.ε0 (a20C K.ε0) K.M20 a :=
  div_nonneg (hK.a20pos _ _) (by positivity)

theorem coverPoint_prob (K : PhiConst2) (hK : K.Ok) :
    IsProbabilityMeasure (coverPoint K) :=
  discrete_prob _ (cover_nonneg K hK) (a20Wt_sum _ _ (a20C_pos hK.1.2.2.2.2) _)

def coverLaw : Measure (Cover L p x) :=
  Measure.pi fun _ => coverPoint (D6.Grid L p x)

def fourierLaw : Measure (Fourier L p x) :=
  Measure.pi fun _ => Measure.pi fun _ => Hid2.unitLaw

def signLaw : Measure (Signs L p x) := Measure.pi fun _ => uniform 2

def phaseLaw : Measure (Phases L p x) := Measure.pi fun _ => uniform (order L p x)

def collisionLaw : Measure (Collisions L p x) :=
  Measure.pi fun _ => discrete (wP (occurrences L p x))

def extraLaw : Measure (Extra L p x) :=
  (coverLaw L p x).prod ((fourierLaw L p x).prod ((signLaw L p x).prod
    ((phaseLaw L p x).prod (collisionLaw L p x))))

theorem extraLaw_prob (hK : (D6.Grid L p x).Ok) :
    IsProbabilityMeasure (extraLaw L p x) := by
  have := coverPoint_prob _ hK
  have := N2.unitLaw_prob
  have := uniform_prob (by decide : 0 < 2)
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  have hw := RD4L.w_law (occurrences L p x)
  have := discrete_prob _ hw.1 hw.2.1
  unfold extraLaw coverLaw fourierLaw signLaw phaseLaw collisionLaw
  infer_instance

/-! ## The problem restricted to `G[S]` (Revision 6)

The active set of the source is that of the graph `G[S]` (projection.md:96–98: "`z ∈ 𝒜 ⟺
h(u_{zv}) = 1, h(u_{vz}) = 0` for every `v ∼ z`"; the spin law lives on independent subsets of
`S`), and the physical outputs read the cube only on the darts of `G[S]` (`incTags x.P.GS`,
CA1V2_D8.lean:211). `PS x` is `x.P` with graph `x.P.GS` and the slots filtered to `S`; it has the
same `S`, root, independent sets, Gibbs weights, spin law and redraw kernel (bridging lemmas
below), so only the active set changes. -/

/-- The directed problem of `x` restricted to `G[S]`. -/
def PS (x : Instc d) : DirectedProblem x.V d where
  G := x.P.GS
  decAdj := inferInstance
  S := x.P.S
  root := x.P.root
  root_mem := x.P.root_mem
  slots v q j := (x.P.slots v q j).bind fun u => if v ∈ x.P.S ∧ u ∈ x.P.S then some u else none
  slot_adj v q j u h := by
    obtain ⟨u₀, h₀, hif⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at hif with hS
    · have hu : u₀ = u := Option.some.inj hif
      subst hu
      obtain ⟨ha, hq⟩ := x.P.slot_adj v q j u₀ h₀
      exact ⟨⟨ha, hS.1, hS.2⟩, hq⟩
  slot_inj v q j k u hj hk := by
    obtain ⟨u₁, h₁, hif₁⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨u₂, h₂, hif₂⟩ := Option.bind_eq_some_iff.mp hk
    split_ifs at hif₁ hif₂
    have e₁ : u₁ = u := Option.some.inj hif₁
    have e₂ : u₂ = u := Option.some.inj hif₂
    rw [e₁] at h₁
    rw [e₂] at h₂
    exact x.P.slot_inj v q j k u h₁ h₂
  slot_cover v q u hu hadj hq hroot hpred := by
    obtain ⟨j, hj⟩ := x.P.slot_cover v q u hu hadj.1 hq hroot fun a ha => (hpred a ha).1
    exact ⟨j, by simp [hj, hadj.2.1, hu]⟩

theorem PS_G (x : Instc d) : (PS x).G = x.P.GS := rfl

theorem PS_S (x : Instc d) : (PS x).S = x.P.S := rfl

theorem PS_root (x : Instc d) : (PS x).root = x.P.root := rfl

/-- The independent subsets of `S` are the same for `G` and `G[S]`. -/
theorem indepSets_PS (x : Instc d) :
    indepSets (PS x).G (PS x).S = indepSets x.P.G x.P.S := by
  ext I
  show I ∈ x.P.S.powerset.filter (IsIndep x.P.GS) ↔ I ∈ x.P.S.powerset.filter (IsIndep x.P.G)
  rw [mem_filter, mem_filter, mem_powerset]
  unfold IsIndep
  constructor
  · rintro ⟨hI, hind⟩
    exact ⟨hI, fun a ha b hb hab => hind a ha b hb ⟨hab, hI ha, hI hb⟩⟩
  · rintro ⟨hI, hind⟩
    exact ⟨hI, fun a ha b hb hab => hind a ha b hb hab.1⟩

theorem Z_PS (x : Instc d) (lam : ℝ) :
    CritFPTAS.Z (PS x).G lam (PS x).S = CritFPTAS.Z x.P.G lam x.P.S := by
  unfold CritFPTAS.Z
  rw [indepSets_PS]

theorem gibbsW_PS (x : Instc d) : AH.gibbsW (PS x) = AH.gibbsW x.P := by
  funext I
  unfold AH.gibbsW
  rw [Z_PS]

theorem spinLaw_PS (x : Instc d) : Hid2.spinLaw (PS x) = Hid2.spinLaw x.P := by
  funext σ
  unfold Hid2.spinLaw
  rw [indepSets_PS, gibbsW_PS]

theorem redrawK_PS (x : Instc d) (A : Finset x.V) :
    Hid2.redrawK (PS x) A = Hid2.redrawK x.P A := by
  funext σ σ'
  unfold Hid2.redrawK
  rw [indepSets_PS, gibbsW_PS]

/-- The active set of `PS x` tests the darts of `G[S]` only. -/
theorem mem_act_PS (x : Instc d) (h : ℝ → ℝ) (u : x.V × x.V → ℝ) (z : x.V) :
    z ∈ Hid2.act (PS x) h u ↔ ∀ v, x.P.GS.Adj z v → h (u (z, v)) = 1 ∧ h (u (v, z)) = 0 := by
  unfold Hid2.act
  rw [mem_filter]
  exact ⟨fun hz => hz.2, fun hz => ⟨mem_univ _, hz⟩⟩

/-- The joint law on the tuned status keys and pre-cut read universe (Revision 6: the problem
restricted to `G[S]`, `PS x`). -/
abbrev sampleLaw : Measure (D6.Sample L p x) :=
  Hid2.muPhi2 (D6.Grid L p x) (PS x) (D6.hidden x L p).toV2

theorem sampleLaw_prob (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) :
    IsProbabilityMeasure (sampleLaw L p x) :=
  muPhi2_isProb _ hK (PS x) hd _ (fun _ => le_max_left 1 _)

end D7

variable (L : Plan d) (p : Par) (x : Instc d)

abbrev Ω : Type := D6.Sample L p x × D7.Extra L p x

abbrev ms : MeasurableSpace (Ω L p x) := inferInstance

open Classical in
/-- Totalize arbitrary plans outside the dimension and grid hypotheses.
At every tuned grid the same product is used on all paths, including
failed prefixes (CA1V2-design.md:122). -/
def μ : Measure (Ω L p x) :=
  if 2 ≤ d ∧ (D6.Grid L p x).Ok then
    (D7.sampleLaw L p x).prod (D7.extraLaw L p x)
  else
    Measure.dirac
      ((∅, ∅, fun _ => false, fun _ => (false, 0), fun _ => 0, fun _ => 0, fun _ => 0),
        (fun _ => (0, 0)), (fun _ _ => 0), (fun _ => 0),
        (fun _ => ⟨0, Nat.succ_pos _⟩), (fun _ => ⟨0, Nat.succ_pos _⟩))

theorem prob : IsProbabilityMeasure (μ L p x) := by
  unfold μ
  split
  · next h =>
      have := D7.sampleLaw_prob L p x h.1 h.2
      have := D7.extraLaw_prob L p x h.2
      infer_instance
  · infer_instance

attribute [instance] prob

abbrev Name : Type := {n // n ∈ D7.names L p x}

abbrev ft : Fintype (Name L p x) := inferInstance

abbrev de : DecidableEq (Name L p x) := inferInstance

namespace D7

/-! ## Projections of the common law -/

theorem μ_eq (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) :
    μ L p x = (sampleLaw L p x).prod (extraLaw L p x) := by
  unfold μ
  exact if_pos ⟨hd, hK⟩

/-- The D6 spin, redraw, environment and trial tuple has its original law. -/
theorem sample_preserving (hd : 2 ≤ d) (hK : (D6.Grid L p x).Ok) :
    MeasurePreserving Prod.fst (μ L p x) (sampleLaw L p x) := by
  rw [μ_eq L p x hd hK]
  have := extraLaw_prob L p x hK
  exact measurePreserving_fst

abbrev cover (η : Ω L p x) : Cover L p x := η.2.1
abbrev fourier (η : Ω L p x) : Fourier L p x := η.2.2.1
abbrev signs (η : Ω L p x) : Signs L p x := η.2.2.2.1
abbrev phases (η : Ω L p x) : Phases L p x := η.2.2.2.2.1
abbrev collisions (η : Ω L p x) : Collisions L p x := η.2.2.2.2.2

def sign (η : Ω L p x) (a : SignAddr L p x) : ℂ := unitRoot 2 (signs L p x η a)

def phase (η : Ω L p x) (a : Descriptor L p x) : ℂ :=
  unitRoot (order L p x) (phases L p x η a)

def W (η : Ω L p x) (a : Identifier L p x) : ℂ :=
  wV (occurrences L p x) (collisions L p x η a)

/-! ## Finite moments in measure form -/

theorem integral_discrete {α : Type} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) (f : α → ℂ) :
    (∫ i, f i ∂discrete w) = ∑ i, (w i : ℂ) * f i := by
  rw [discrete, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  exact sum_congr rfl fun i _ => by rw [ENNReal.toReal_ofReal (hw i), Complex.real_smul]

open SCAn.A20

theorem cover_moment (K : PhiConst2) (hK : K.Ok) {m n : ℕ}
    (hm : m ≤ K.M20) (hn : n ≤ K.M20) :
    (∫ a, a20X (a20C K.ε0) K.M20 a ^ m * a20Y K.ε0 K.M20 a ^ n ∂coverPoint K) =
      (a20Mom m n : ℂ) := by
  rw [coverPoint, integral_discrete _ (cover_nonneg K hK)]
  exact a20_grid_moments _ _ (a20C_pos hK.1.2.2.2.2) _ hm hn

theorem collision_moment {N b : ℕ} (hb : b ≤ N) :
    (∫ k, wV N k ^ b ∂discrete (wP N)) = if b ≤ 1 then 1 else 0 := by
  obtain ⟨hn, hs, h1, h2⟩ := RD4L.w_law N
  rw [integral_discrete _ hn]
  match b with
  | 0 => simp [← Complex.ofReal_sum, hs]
  | 1 => simpa using h1
  | n+2 =>
    rw [if_neg (by omega : ¬ n+2 ≤ 1)]
    exact h2 _ (by omega) hb

theorem phase_moment {b : ℕ} (hb : b ≤ occurrences L p x) :
    (∫ k, unitRoot (order L p x) k ^ b *
        (1 + (starRingEnd ℂ) (unitRoot (order L p x) k)) ∂uniform (order L p x)) =
      if b ≤ 1 then 1 else 0 := by
  rw [uniform, integral_discrete _ (fun _ => by positivity), ← Finset.mul_sum,
    Complex.ofReal_inv, Complex.ofReal_natCast]
  exact register_phase_identity _ _ (by unfold order; omega) (by unfold order; omega)

/-- R15 on the physical key space. Both sets count keys once, even
when several scheduled names or several exclusion tests give that key. -/
theorem sign_moment (D F : Finset (SignAddr L p x)) :
    (∫ s, (∏ a ∈ D, (1 + unitRoot 2 (s a))) *
      (∏ a ∈ F, -(starRingEnd ℂ) (unitRoot 2 (s a))) ∂signLaw L p x) =
      if F ⊆ D then (-1 : ℂ) ^ F.card else 0 := by
  have := uniform_prob (by decide : 0 < 2)
  rw [signLaw, integral_fintype Integrable.of_finite, ← name_phase_identity 2 le_rfl D F,
    Finset.mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Complex.real_smul, measureReal_def, Measure.pi_singleton]
  simp only [uniform, discrete, Measure.sum_smul_dirac_singleton, prod_const, card_univ,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ ((2 : ℕ) : ℝ)⁻¹),
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast]

/-! ## Numerical support and physical addressing -/

theorem mem_names (n : Numerical d) :
    n ∈ names L p x ↔
      (∃ I ∈ candidates L p x, project (D6.Grid L p x) I = n) ∧
        legal x.t (H p x) L.K.Clen n.key := by
  classical
  rw [names, mem_filter, mem_image]

theorem name_legal (n : Name L p x) : legal x.t (H p x) L.K.Clen n.val.key :=
  ((mem_names L p x n.val).mp n.property).2

/-- Extract the actual interval. This also works when H=0 since the
corresponding name type is then empty. -/
def scheduled (n : Name L p x) : SchedInterval (x.t + 1) (H p x) :=
  (n.val.key.schedIv x.t (H p x)).get (name_legal L p x n).1

theorem scheduled_spec (n : Name L p x) :
    n.val.key.schedIv x.t (H p x) = some (scheduled L p x n) :=
  (Option.some_get (name_legal L p x n).1).symm

/-- The same address can be formed at arrival and by a later correction. -/
def address (v : x.V) (n : Name L p x) : SignAddr L p x :=
  ⟨(v, spelling L.block.g n.val), mem_product.mpr
    ⟨mem_univ _, mem_image_of_mem _ n.property⟩⟩

end D7

end CritFPTAS.CA1V2J
end
