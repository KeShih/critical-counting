import CritFPTAS.CA1V2_P22K_A1_3t
import CritFPTAS.CA1V2_P22K_A1_3t_Local

/-! # P22K. Retiming the occurrence list on a supported report (packets.md:106–123)

Use a permutation extending the time map on the observed vertices. Its only use
outside these vertices is to make the elementary retiming operations injective.
The actual replay lists are rebuilt by D3, including all frontier data.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {d m t : ℕ}

def span (σ : Equiv.Perm ℕ) (z : ℕ × ℕ) : ℕ × ℕ := (σ z.1, σ z.2)

def recTime (σ : Equiv.Perm ℕ) (r : SC.Phi.Rec d) : SC.Phi.Rec d :=
  {r with s := σ r.s, e := σ r.e, wint := r.wint.map (span σ)}

def paired (σ : Equiv.Perm ℕ) (n : ℕ) := Nat.pair (σ n.unpair.1) n.unpair.2

def rid (d : ℕ) (σ : Equiv.Perm ℕ) (n : ℕ) := σ (n/(d+5)) * (d+5) + n%(d+5)

def row (σ : Equiv.Perm ℕ) (r : RowD) : RowD :=
  {r with pos := σ r.pos, tgt := r.tgt.map σ, decl := r.decl.map (paired σ),
          wit := r.wit.map (paired σ)}

def outTime (σ : Equiv.Perm ℕ) : OutK → OutK
  | .dset i => .dset (σ i)
  | .dstr i => .dstr (σ i)
  | o => o

def rx (σ : Equiv.Perm ℕ) (u : RowX d) : RowX d :=
  {u with rid := rid d σ u.rid, wd := σ u.wd, out := outTime σ u.out,
          rcv := u.rcv.map (rid d σ), nm := u.nm.map fun n => { n with tr := σ n.tr }}

def inc (σ : Equiv.Perm ℕ) (q : D4.Inc d) : D4.Inc d := (row σ q.1, rx σ q.2)

def base (σ : Equiv.Perm ℕ) (I : IRec d) : IRec d :=
  {I with str := I.str.map (recTime σ), strPiv := I.strPiv.map σ,
          term := recTime σ I.term, tmark := σ I.tmark, rows := I.rows.map (row σ)}

def recd (σ : Equiv.Perm ℕ) (I : IRec2 d) : IRec2 d := ⟨base σ I.base, I.rx.map (rx σ)⟩

structure HistShift (k : ℕ) (a b : CA2.Replay d t) : Prop where
  src : b.src = srcShift k a.src
  work : b.work = a.work.map (shI k)
  fixed : b.fixed = a.fixed.map (spanShift k)
  blockers : D4.blockers b = (D4.blockers a).image (· + k)
  steps : List.Forall₂ (StepShift k) a.steps b.steps

def Hist (σ : Equiv.Perm ℕ) (I : Part d t) (b : CA2.Replay d t) : Prop :=
  (∃ k : ℕ, σ I.recd.base.first = I.recd.base.first + k ∧ HistShift k I.hist b) ∨
  (∃ k : ℕ, I.recd.base.first = σ I.recd.base.first + k ∧ HistShift k b I.hist)

structure Rel (σ : Equiv.Perm ℕ) (I J : Part d t) : Prop where
  hist : Hist σ I J.hist
  recEq : J.recd = recd σ I.recd
  roles : J.roles = I.roles

def Matches (σ : Equiv.Perm ℕ) (c c' : List (Part d t)) : Prop :=
  ∃ cs, List.Perm cs c' ∧ List.Forall₂ (Rel σ) c cs

structure Pass (L : Plan d) (p : Par) (x : Instc d)
    (v w : Word d x.t) (q : D11.Record L p x) (σ : Equiv.Perm ℕ) : Prop where
  liveV : x.P.live v
  liveW : x.P.live w
  record : q ∈ D11.records L p x v
  agree : Dictionary.Agrees x w v (D11.required L p x v q.parts q.neg)
  verdict : Dictionary.verdict L p x w v q ≠ 0
  sign : q.neg ⊆ chosen L p x w univ
  clock : ∀ i ≤ x.t, D6.vertex x v i ∈ D11.required L p x v q.parts q.neg →
    σ i ≤ x.t ∧ Reports.raw x v i = Reports.raw x w (σ i)
  outside : ∀ i, x.t < i → σ i = i

abbrev Deck (d t : ℕ) := Path.Index d t × List (CA2.Replay d t)

def grouped (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (z : Deck d x.t) : Prop :=
  let P := permanents x.P w
  let a := Path.replayAt L p x P z.1
  z.1 ∈ Path.indices L p x P ∧
    ∃ bs ∈ D4.group L.block.g a a.work [], z.2 = bs.map (D4.restrictTo L.block.g p.R a)

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

def Histories : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ),
  ∃ (T U : Deck d x.t → Deck d x.t),
    ∀ (q : D11.Record L₀ p x), Pass L₀ p x v w q σ →
    ∀ i, (i,q.parts) ∈ Occurrence.placed L₀ p x v →
      let z := (i,q.parts.map Part.hist)
      U (T z) = z ∧ grouped L₀ p x w (T z) ∧
      ∃ hs, List.Perm hs (T z).2 ∧ List.Forall₂ (Hist σ) q.parts hs

def Wires : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ)
    (q : D11.Record L₀ p x), Pass L₀ p x v w q σ →
    ∀ z, grouped L₀ p x w z →
    (∃ hs, List.Perm hs z.2 ∧ List.Forall₂ (Hist σ) q.parts hs) →
    ∃ c, c.map Part.hist = z.2 ∧ c ∈ D4.decorate L₀ p x w z.2 ∧ Matches σ q.parts c

def Valid : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ)
    (q : D11.Record L₀ p x), Pass L₀ p x v w q σ →
    ∀ z, grouped L₀ p x w z → ∀ c : D11.Parts x, c.map Part.hist = z.2 →
    c ∈ D4.decorate L₀ p x w z.2 → Matches σ q.parts c →
    D4.valid L₀ x w c ∧ D9.allRecorded c

def Corrections : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ)
    (q : D11.Record L₀ p x), Pass L₀ p x v w q σ →
    ∀ c ∈ recorded L₀ p x w, Matches σ q.parts c → q.neg ∈ D11.subsets L₀ p x w c

def Observations : Prop :=
  OK (L₀).K ε p x → ∀ (v w : Word d x.t) (σ : Equiv.Perm ℕ)
    (q : D11.Record L₀ p x), Pass L₀ p x v w q σ →
    ∀ c ∈ recorded L₀ p x w, Matches σ q.parts c → q.neg ∈ D11.subsets L₀ p x w c →
      D11.required L₀ p x w c q.neg = D11.required L₀ p x v q.parts q.neg ∧
      (D11.footprints L₀ p x w c q.neg).toFinset =
        (D11.footprints L₀ p x v q.parts q.neg).toFinset ∧
      D11.demands L₀ p x w ⟨c,q.neg⟩ = D11.demands L₀ p x v q

def Success : Prop :=
  OK (L₀).K ε p x → ∀ (v : Word d x.t) (c : D11.Parts x),
    c ∈ D8.placements L₀ p x v → ∀ I ∈ c, ∀ ρ : Fin x.t → Fin m,
      (D4.localLayer Q (L₀).block.g p.R (D3.draw v ρ) I.hist).isSome

end
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit
end
