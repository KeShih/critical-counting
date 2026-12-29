import CritFPTAS.CA1V2_P22K_A1_2_Window

/-!
# CA-1 v2, P22K-A1_2. `A1_2t` from four factor transports; the emission factor

Status report: `scratch/p7k-status/P22-A1_2.md`.

`D8.scalar` is the product of the replay, cover, emission and row factors (CA1V2_D8.lean:607),
and a jet twin has the grades of its source. So `A1_2t` splits into four transports between
jet twins, each under the hypotheses of `A1_2t` (packaged in `Setting`):

* `FacReplay` (open): `D8.replayFactor`. Needs a shifted lock-step of `D4.localLayer`
  (A1_1 at an offset) with the window transport of draws and spins, and the reindexing of the
  side-permutation average `D3.Beta` by a permutation of `Fin t`.
* `FacCover` (**proved** in `CA1V2_P22K_A1_2_Local.lean`, `facCover`): `D8.coverFactor`. The tag
  keys are physical (`D4.declarations`), read on the window.
* `FacEmit` (**proved** here, `facEmit`): `D8.emit`.
* `FacRows` (open): the product of `D8.row`. Needs the cap transport of P22.Dictionary/altAgy
  and the D6 representation at the shifted index.

Proved here: `a1_2t_of_factors : FacReplay → FacCover → FacEmit → FacRows → A1_2t`, and
`facEmit : FacEmit`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-- The hypotheses of `A1_2t` for one pair of parts. -/
def Setting {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t)
    (I J : CA2.Part d x.t) (k : ℕ) : Prop :=
  OK (plan hd Q ε h).K ε p x ∧ x.P.live a ∧ x.P.live b ∧
    (∃ (w v : Word d x.t) (n : ℕ) (hn : n ≤ x.t) (s : Code d) (tr : Trial),
      x.P.live w ∧ x.P.live v ∧ trialKind tr = .rcd ∧ s.length ≤ cutL p.CQ x.n x.s ∧
      D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) tr s = true ∧
      D11.canonical s ∧ D11.pieces s = [s] ∧
      (∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
        Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0) ∧
      ((a = v ∧ b = w) ∨ (a = w ∧ b = v)) ∧
      (∃ q ∈ D11.matching (plan hd Q ε h) p x a (Reports.snap x w n hn s) s, I ∈ q.parts) ∧
      (∃ r ∈ D11.matching (plan hd Q ε h) p x b (Reports.snap x w n hn s) s, J ∈ r.parts)) ∧
    Anchored x a b I k ∧ JetTwin k I J ∧ SucceedTogether Q (plan hd Q ε h) p x a b I J

/-- **FacReplay.** -/
def FacReplay : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t) (I J : CA2.Part d x.t) (k : ℕ),
    Setting hd Q ε h p x u a b I J k → ∀ f : D11.Priorities x m,
      D8.replayFactor (plan hd Q ε h) p x a u.fixed Q (prio x a f) I =
        D8.replayFactor (plan hd Q ε h) p x b u.fixed Q (prio x b f) J

/-- **FacCover.** -/
def FacCover : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t) (I J : CA2.Part d x.t) (k : ℕ),
    Setting hd Q ε h p x u a b I J k →
      D8.coverFactor (plan hd Q ε h) p x a u.fixed I =
        D8.coverFactor (plan hd Q ε h) p x b u.fixed J

/-- **FacEmit.** -/
def FacEmit : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t) (I J : CA2.Part d x.t) (k : ℕ),
    Setting hd Q ε h p x u a b I J k →
      D8.emit (plan hd Q ε h) p x a u.fixed I = D8.emit (plan hd Q ε h) p x b u.fixed J

/-- **FacRows.** -/
def FacRows : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
    (u : Trace.Base (plan hd Q ε h) p x) (a b : Word d x.t) (I J : CA2.Part d x.t) (k : ℕ),
    Setting hd Q ε h p x u a b I J k → ∀ v : ℂ,
      ((D4.rows I.recd).map fun q => D8.row (plan hd Q ε h) p x a u.fixed I.recd q v).prod =
        ((D4.rows J.recd).map fun q => D8.row (plan hd Q ε h) p x b u.fixed J.recd q v).prod

/-! ## Assembly -/

theorem setting_of {d m : ℕ} {hd : 2 ≤ d} {Q : Quadrature d m} {ε : ℝ} {h : 0 < ε} {p : Par}
    {x : Instc d} (hx : OK (plan hd Q ε h).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {u : Trace.Base (plan hd Q ε h) p x} {n : ℕ} {hn : n ≤ x.t} {s : Code d} {tr : Trial}
    (hb : trialKind tr = .rcd) (hl : s.length ≤ cutL p.CQ x.n x.s)
    (hh : D11.hit (plan hd Q ε h) p x u.fixed (Reports.snap x w n hn s) tr s = true)
    (hc : D11.canonical s) (hp : D11.pieces s = [s]) {v : Word d x.t} (hv : x.P.live v)
    (hq : ∃ q ∈ D11.matching (plan hd Q ε h) p x v (Reports.snap x w n hn s) s,
      Dictionary.verdict (plan hd Q ε h) p x w v q ≠ 0)
    {a b : Word d x.t} (hab : (a = v ∧ b = w) ∨ (a = w ∧ b = v))
    {q : D11.Record (plan hd Q ε h) p x}
    (hqm : q ∈ D11.matching (plan hd Q ε h) p x a (Reports.snap x w n hn s) s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {r : D11.Record (plan hd Q ε h) p x}
    (hrm : r ∈ D11.matching (plan hd Q ε h) p x b (Reports.snap x w n hn s) s)
    {J : CA2.Part d x.t} (hJ : J ∈ r.parts) {k : ℕ} (hk : Anchored x a b I k)
    (ht : JetTwin k I J) (hs : SucceedTogether Q (plan hd Q ε h) p x a b I J) :
    Setting hd Q ε h p x u a b I J k := by
  have ha : x.P.live a := by rcases hab with ⟨rfl,_⟩|⟨rfl,_⟩ <;> assumption
  have hb' : x.P.live b := by rcases hab with ⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  exact ⟨hx,ha,hb',⟨w,v,n,hn,s,tr,hw,hv,hb,hl,hh,hc,hp,hq,hab,⟨q,hqm,hI⟩,⟨r,hrm,hJ⟩⟩,hk,ht,hs⟩

/-- Jets of jet twins with equal scalars are equal. -/
theorem jet_eq_of_scalar {d m : ℕ} {Q : Quadrature d m} {L : Plan d} {p : Par} {x : Instc d}
    {a b : Word d x.t} {ρa ρb : Fin x.t → Fin m} {η : Ω L p x} {I J : CA2.Part d x.t} {k : ℕ}
    (ht : JetTwin k I J)
    (hs : D8.scalar L p x a η Q ρa I = D8.scalar L p x b η Q ρb J) :
    jet Q L p x a ρa η I = jet Q L p x b ρb η J := by
  simp only [jet,hs,ht.intrinsic,ht.cost,ht.aux]

/-- **Assembly.** The four factor transports give `A1_2t`. -/
theorem a1_2t_of_factors (hR : FacReplay) (hC : FacCover) (hE : FacEmit) (hW : FacRows) :
    A1_2t := by
  intro d m hd Q ε h p x hx w hw u n hn s tr hb hl hh hc hp v hv hq a b hab q hqm I hI r hrm J hJ
    k hk ht hs f
  have H := setting_of hx hw hb hl hh hc hp hv hq hab hqm hI hrm hJ hk ht hs
  apply jet_eq_of_scalar ht
  funext z
  simp only [D8.scalar]
  rw [hR hd Q ε h p x u a b I J k H f, hC hd Q ε h p x u a b I J k H,
    hE hd Q ε h p x u a b I J k H, hW hd Q ε h p x u a b I J k H z]

/-! ## The emission factor -/

section Emit
variable {d : ℕ} (k : ℕ)

private theorem emission_core (q : D4.Inc d) :
    D5.emission (rowCore q.1, rxCore q.2) = D5.emission q := rfl

private theorem emission_shift (q : D4.Inc d) :
    D5.emission (rowShift k q.1, rxShift k q.2) =
      (D5.emission q).map fun e => (e.1 + k, e.2) := by
  rcases q with ⟨r,u⟩
  unfold D5.emission rxShift
  cases u.nm <;> rfl

theorem rows_core (R : IRec2 d) :
    D4.rows (recdCore R) = (D4.rows R).map fun q => (rowCore q.1, rxCore q.2) := by
  simp only [D4.rows,recdCore]
  rw [List.zip_map]
  rfl

theorem rows_shift (R : IRec2 d) :
    D4.rows (recdShift k R) = (D4.rows R).map fun q => (rowShift k q.1, rxShift k q.2) := by
  simp only [D4.rows,recdShift,irecShift]
  rw [List.zip_map]
  rfl

theorem emissions_core (R : IRec2 d) :
    (D4.rows (recdCore R)).filterMap D5.emission = (D4.rows R).filterMap D5.emission := by
  rw [rows_core,List.filterMap_map]
  rfl

theorem emissions_shift (R : IRec2 d) :
    (D4.rows (recdShift k R)).filterMap D5.emission =
      ((D4.rows R).filterMap D5.emission).map fun e => (e.1 + k, e.2) := by
  rw [rows_shift,List.filterMap_map,List.map_filterMap]
  exact List.filterMap_congr rfl fun q _ => emission_shift k q

end Emit

/-- **FacEmit**, proved. The emission positions are named rows, which lie in the pad of the
part (`P7.placement_info`), hence in its window (`window_vertex`). -/
theorem facEmit : FacEmit := by
  intro d m hd Q ε h p x u a b I J k H
  obtain ⟨hx,ha,hb,⟨w,v,n,hn,s,tr,-,-,-,-,-,-,-,-,-,⟨q,hqm,hI⟩,⟨r,hrm,hJ⟩⟩,hk,ht,-⟩ := H
  have hg : 2 ≤ (plan hd Q ε h).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  have he : (D4.rows J.recd).filterMap D5.emission =
      ((D4.rows I.recd).filterMap D5.emission).map fun e => (e.1 + k, e.2) := by
    rw [← emissions_core J.recd,ht.recd,emissions_core,emissions_shift]
  have hrec := records_of_matching _ p x hqm
  have hpl := placement_of_records _ p x hrec
  have hwf := wf4_of_records _ p x (by omega) hrec hI
  have hlist : (emissions x J).map (D5.emEnc x b) = (emissions x I).map (D5.emEnc x a) := by
    change ((D4.rows J.recd).filterMap D5.emission).map (D5.emEnc x b) =
      ((D4.rows I.recd).filterMap D5.emission).map (D5.emEnc x a)
    rw [he,List.map_map]
    apply List.map_congr_left
    intro e hme
    obtain ⟨q',hq',hqe⟩ := List.mem_filterMap.mp hme
    obtain ⟨-,hpos,hpad⟩ := P7.placement_info _ p x a hx.1 hg hpl hI hq'
    unfold D5.emission at hqe
    obtain ⟨nm,hnm,rfl⟩ := Option.map_eq_some_iff.mp hqe
    have hin := hpad (by simp [hnm])
    simp only [IRec.pad,padIv,mem_Icc,ell0] at hin
    have hgg : (plan hd Q ε h).block.toV1.g = (plan hd Q ε h).block.g := rfl
    have hv := window_vertex _ p x (by omega) ha hb hqm hrm hI hk (τ := q'.1.pos)
      (by unfold lo; omega)
      (by unfold hi; apply le_min hpos; change q'.1.pos ≤ _ ; omega)
    have hv' : SCB25.bareVtx x.P b (q'.1.pos + k) = SCB25.bareVtx x.P a q'.1.pos := hv
    simp only [Function.comp,D5.emEnc]
    rw [hv']
  unfold D8.emit
  rw [hlist]

#print axioms a1_2t_of_factors
#print axioms facEmit

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
