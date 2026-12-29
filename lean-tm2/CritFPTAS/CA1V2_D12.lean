import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_D10
import CritFPTAS.CA1V2_D11

/-!
# CA-1 v2, D12. Local readings on the public table

CA1V2-design.md:87–97 and CA1V2A-design.md:103,127–133.

The scalar lookup uses the arrival, the appropriate reverse report and,
for S, the current move. Its finite table is independent of the hidden draw.
The operator applies D11's sparse columns to the spelling grade and the
register bank. The terminal vector restores the grade at the empty bank.

Use `sd Q L p x`, `E L p x`, `ng L p x`, `ip L p x`, `u L p x`, `v L p x`,
`op Q L p x`, `mark L p x` and `scale L p x` in CA2.Engine.
-/

noncomputable section
namespace CritFPTAS.CA1V2J

open AH ReadoutAsm CA2 SC.Phi Finset

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)

namespace D12

abbrev Table := readTable x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁
abbrev Reports := Fin (Table p x).k → TrialReport x.V d
abbrev Lab := (readLabKernel x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁).Lab
abbrev Hd := Hidden x.t (H p x) (Name L p x)
abbrev Interval := SchedInterval (x.t+1) (H p x)

/-! ## The two reverse trials (AHRDLabel.lean:85–119) -/

/-- Raw index of the real departure processing a scheduled time. The
terminal is processed by the second block at raw zero (packets.md:3). -/
def depart {t : ℕ} (ht : 1 ≤ t) (τ : Fin (t+1)) : Fin t :=
  if h : τ.val < t then Fin.rev ⟨τ.val,h⟩ else ⟨0,ht⟩

/-- The incoming dart and past report use the same time convention,
including after the last real letter (AHDummy.lean:104). -/
def reverseView (pre : Option x.V) (c : x.V) (ℓ : Letter d) (o : Reports p x)
    (τ : Fin (x.t+1)) : D11.Context x :=
  if τ.val < x.t then
    let r := o (rdRevIdx x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁)
    ⟨τ.val,c,pre,some ℓ,r⟩
  else
    let r := o (rdDumRevIdx x.P (H p x) p.κ p.c p.B (cutL p.CQ x.n x.s) p.r₁)
    ⟨τ.val,(dummyTarget x.P pre c ℓ).getD c,some c,none,patchReport pre c ℓ r⟩

open Classical in
def hit (g : D11.Context x) : ℕ :=
  min (if revVerified x.P g.pre g.past then g.past.length - 1 else 0) (H p x)

/-! ## The finite table of local coefficients

Index the table by the observed window. To evaluate D9 at a row, use
the first live completion in D11's fixed enumeration. The actual path
itself is a completion on supported inputs. The locality argument for
P23 compares the values on completions, preserving the entire D9 fibre.
-/

abbrev Window (x : Instc d) := x.V × Option x.V × Option (Letter d) × TrialReport x.V d

/-- At zero length no address is requested. At positive length the
first address is the arrival itself (AHRevTable.lean:184–198). -/
def window (dir : Bool) (b : ℕ) (g : D11.Context x) : Window x :=
  (g.site,g.pre,if dir then none else g.current,
    if b = 0 then [] else g.past.take (b+1))

def observe {k : ℕ} (w : Word d k) (current : Option (Letter d))
    (r : TrialReport x.V d) : Option (Window x) :=
  (x.P.run w).map fun st =>
    (st.cur,st.pred,current,r.map fun e => (e.1,x.P.pastType w e.1))

/-- Re-read exactly the given addresses at the indicated arrival.
In the directional case even the test of the current letter is absent. -/
def row (dir : Bool) (i : ℕ) (r : TrialReport x.V d) (w : Word d x.t) :
    Option (Window x) :=
  if h : i < x.t then
    let j := Fin.rev ⟨i,h⟩
    observe x (stepHist x.t w j).2 (if dir then none else some (w j)) r
  else observe x w none r

open Classical in
def lookup (dir : Bool) (b : ℕ) (g : D11.Context x) : Option (Word d x.t) :=
  let a := window x dir b g
  (D11.liveWords x).find? fun w => decide (row x dir g.clock a.2.2.2 w = some a)

def priorities (Hh : D11.Priorities x m) (w : Word d x.t) : Fin x.t → Fin m :=
  fun j => Hh (depKey x.P w j)

def names (a : Interval p x) : Finset (Name L p x) :=
  univ.filter fun n => some (iv L p x n) = some a

def phase (h : Hd L p x) (n : Name L p x) : RPol :=
  1 + MvPolynomial.C (unitRoot 2 (h.2.2.1 n))

variable (η : Ω L p x) (Hh : D11.Priorities x m) (h : Hd L p x)

/-- The class sum of AHRDModel.lean:279, with CA2.Engine.weight at
the D9 inputs. The sign in coef and the numerical phase are separate. -/
def classSum (a : Interval p x) (w : Word d x.t) : RPol :=
  ∑ n ∈ names L p x a,
    let f := match kind L p x n with
      | .D k => (1 - (d : ℂ) * (if slotChron w (procTime (iv L p x n)) = some k then 1 else 0)) *
          bs L p x w η (procTime (iv L p x n)) k
      | _ => fore L p x w η n
    (MvPolynomial.C f * coef Q L p x w (priorities x Hh w) η n) * phase L p x h n

/-- Reverse length m−1 at the last padded site (readout.md:43). -/
def sInc (a : Interval p x) (g : D11.Context x) : RPol :=
  let b := a.len - 1
  let X := ((lookup x false b g).map (classSum Q L p x η Hh h a)).getD 0
  if a.len = 1 then MvPolynomial.C (((pm p.ξ 1 : ℝ) : ℂ))⁻¹ * X
  else if hit p x g = b then
    MvPolynomial.C (((pm p.ξ a.len * qRev d p.κ p.c b : ℝ) : ℂ))⁻¹ * X
  else 0

/-- Keep the slot forecast with the coefficient throughout the lookup.
The gap-zero term uses just the arrival (readout.md:72–87). -/
def directional (a : Interval p x) (k : Fin d) (n : Name L p x)
    (w : Word d x.t) : RPol :=
  MvPolynomial.C (bs L p x w η (procTime a) k) *
    (coef Q L p x w (priorities x Hh w) η n * phase L p x h n)

def dTerm (a : Interval p x) (g : D11.Context x) (k : Fin d) (n : Name L p x) : RPol :=
  let b := (shape L p x n).2.2
  let X := ((lookup x true b g).map (directional Q L p x η Hh h a k n)).getD 0
  if b = 0 then X
  else if hit p x g = b then MvPolynomial.C (((qRev d p.κ p.c b : ℝ) : ℂ))⁻¹ * X
  else 0

/-- Only the difference multiplier uses the chosen slot (AHRDv2Model.lean:111). -/
def dInc (a : Interval p x) (g : D11.Context x) : RPol :=
  let slot := g.current.map fun ℓ => ℓ.1 ℓ.2
  ∑ k : Fin d, MvPolynomial.C (1 - (d : ℂ) * (if slot = some k then 1 else 0)) *
    (MvPolynomial.C (((pm p.ξ a.len : ℝ) : ℂ))⁻¹ *
      ∑ n ∈ (names L p x a).filter (fun n => kind L p x n = .D k),
        dTerm Q L p x η Hh h a g k n)

def increment (dir : Bool) (a : Interval p x) (g : D11.Context x) : RPol :=
  if dir then dInc Q L p x η Hh h a g else sInc Q L p x η Hh h a g

end D12

/-- Group the scheduled factors by raw departure for the path product
(AHRDModel.lean:314 and AHRDv2Model.lean:117). -/
def sd : Bool → Ω L p x → (x.V × MoveType x.V d → Fin m) →
    Hidden x.t (H p x) (Name L p x) → (Fin 6 → ℂ) →
    LocalScalar x.V d (D12.Table p x).k ℂ :=
  fun dir η Hh h y i pre c ℓ o =>
    if hi : i < x.t then
      let j := Fin.rev ⟨i,hi⟩
      let tm := D12.depart (Nat.zero_lt_of_lt hi)
      MvPolynomial.aeval y
        (∏ a ∈ ((retained h.1).filter (fun a => a.cls = dir)).filter
          (fun a => tm (procTime a) = j),
          (1 + D12.increment Q L p x η Hh h dir a
            (D12.reverseView p x pre c ℓ o (procTime a))))
    else 1

namespace D12

/-! ## The register matrix (CA1V2_D11.lean:713–758) -/

section Sparse
variable {S : Type} [Fintype S] [DecidableEq S]

/-- Every occurrence in the column is a separate summand, including
coincident targets. Compare AHCounter.lean:104–112. -/
def vector (y : Fin 6 → ℂ) (c : List (S × RPol)) : EuclideanSpace ℂ S :=
  (c.map fun r => MvPolynomial.aeval y r.2 • EuclideanSpace.single r.1 (1 : ℂ)).sum

def matrix (y : Fin 6 → ℂ) (f : S → List (S × RPol)) :
    EuclideanSpace ℂ S →L[ℂ] EuclideanSpace ℂ S :=
  ∑ s, (EuclideanSpace.proj s).smulRight (vector y (f s))

theorem matrix_apply (y : Fin 6 → ℂ) (f : S → List (S × RPol)) (z : EuclideanSpace ℂ S) :
    matrix y f z = ∑ s, z s • vector y (f s) := by
  simp only [matrix, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

theorem matrix_single (y : Fin 6 → ℂ) (f : S → List (S × RPol)) (s : S) :
    matrix y f (EuclideanSpace.single s 1) = vector y (f s) := by
  rw [matrix_apply, Finset.sum_eq_single s]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

end Sparse

abbrev Register := EuclideanSpace ℂ (D11.State L p x)

/-- The spelling grade is part of D11.State. Its update in D11.shift
includes both the proposal inverse and the attenuation per letter. -/
def transition (η : Ω L p x) (Hh : D11.Priorities x m) (y : Fin 6 → ℂ)
    (i : ℕ) (pre : Option x.V) (c : x.V) (ℓ : Letter d) (X : Lab p x) (o : Reports p x) :
    Register L p x →L[ℂ] Register L p x :=
  matrix y (D11.localStep Q L p x η (L.atten p.B : ℂ) Hh i pre c ℓ X
    (D11.tableReports p x o))

/-! ## Grade restoration and the scalar summand (CA1V2A-design.md:131–133) -/

/-- A common bound for the sum of the absolute restoration weights.
It depends on the spelling cap alone once the attenuation is fixed. -/
def budget (N : ℕ) (α : ℝ) : ℝ :=
  ((N : ℝ) + 1) * (max 1 |α⁻¹|) ^ N

def S₀ : ℝ := budget (depth L p x) (L.atten p.B)

def initial : Register L p x := EuclideanSpace.single (D11.start L p x) 1

/-- The final functional reads all grades at the blank bank. Restoring
α⁻ᵍ here leaves every path of total spelling g with its original weight. -/
def restore {B : Type} [Fintype B] [DecidableEq B] (N : ℕ) (α : ℝ) (empty : B) :
    EuclideanSpace ℂ (Fin (N+1) × B) :=
  ∑ g : Fin (N+1), ((α : ℂ)⁻¹ ^ g.val) • EuclideanSpace.single (g,empty) (1 : ℂ)

def terminal : Register L p x :=
  (S₀ L p x : ℂ)⁻¹ • restore (depth L p x) (L.atten p.B) (D11.blank L p x)

def left : ℂ := Real.sqrt (3/5)
def right : ℂ := Real.sqrt (2/5)

def W₀ (h : Hd L p x) : ℂ := wV (Nout (Name L p x)) (h.2.1 0)

section Blocks
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

abbrev Space (F : Type) := WithLp 2 (ℂ × F)

def diagonal (a : ℂ) (M : F →L[ℂ] F) : Space F →L[ℂ] Space F :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ F
  e.symm.toContinuousLinearMap.comp
    (((a • ContinuousLinearMap.id ℂ ℂ).prodMap M).comp e.toContinuousLinearMap)

theorem diagonal_apply (a : ℂ) (M : F →L[ℂ] F) (z : Space F) :
    diagonal a M z = WithLp.toLp 2 (a * z.fst, M z.snd) := rfl

/-- Weight the two blocks once, at the first chronological departure. -/
def block (W : ℂ) (i : ℕ) (M : F →L[ℂ] F) : Space F →L[ℂ] Space F :=
  if i = 0 then diagonal ((1-W)/3) ((W/2) • M) else diagonal 1 M

end Blocks
end D12

/-- Scalar and register summands with the Hilbert product norm. -/
abbrev E : Type := D12.Space (D12.Register L p x)

abbrev ng : NormedAddCommGroup (E L p x) := inferInstance

abbrev ip : InnerProductSpace ℂ (E L p x) := inferInstance

def u : E L p x :=
  WithLp.toLp 2 (D12.left, D12.right • D12.initial L p x)

def v : E L p x :=
  WithLp.toLp 2 (D12.left / (D12.S₀ L p x : ℂ), D12.right • D12.terminal L p x)

/-- The register product acts on the input vector in chronological
order under AH.labJointProd (AHHit.lean:624). -/
def op : Ω L p x → (x.V × MoveType x.V d → Fin m) →
    Hidden x.t (H p x) (Name L p x) → (Fin 6 → ℂ) →
    LabMatsK ℂ x.V d (D12.Table p x).k (D12.Lab p x) (E L p x) :=
  fun η Hh h y i pre c ℓ X o =>
    D12.block (D12.W₀ L p x h) i (D12.transition Q L p x η Hh y i pre c ℓ X o)

/-- U4 sees the same eight trials as the matrix, before the extra
canonical format and separation checks on selected writes. -/
def mark : Ω L p x → (x.V × MoveType x.V d → Fin m) →
    Hidden x.t (H p x) (Name L p x) →
    LabHitPred x.V d (D12.Table p x).k (D12.Lab p x) :=
  fun η _ _ i pre c ℓ X o =>
    D11.localHit L p x η i pre c ℓ X (D11.tableReports p x o)

def scale : ℝ := 5 * D12.S₀ L p x

end CritFPTAS.CA1V2J
end
