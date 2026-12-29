import CritFPTAS.CA1V2_P16K3_ReqGlobal
import CritFPTAS.CA1V2_P16K3_ReqRoutes
import CritFPTAS.CA1V2_P16K3_ReqParts

/-! Passage from actual Z4 costs to a fixed set of emitting partners. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
open Finset AH ReadoutAsm CA2 SC.Phi SC.Proj SCShort D8 P8 P16 P16K altAgy altNamed altAgyR2
open Probe2Layout Probe2Layout.PTree
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (ht : 1 ≤ x.t) (w : Word d x.t)
  (hw : (x.P.bareRun w).isSome) (η : D6.Sample (plan hd Q ε h) p x) (b : ℕ → ℝ)
local notation "a₂" => (aZ2 hd ε)
local notation "r₀" => (D0.small hd ε / 128)
local notation "L₀" => (plan hd Q ε h)
local notation "C₁" => (C_z4Row hd ε h)
local notation "C₂" => (factor hd ε * C_Z2_D0 hd ε h)
local notation "c₈" => (cZ8 hd ε (CgZ4 hd ε))
local notation "e₈" => (epsZ8 hd ε)
local notation "F₀" => (raw hd Q ε h p x ht w hw η)
local notation "N₀" => (range (x.t+1))
local notation "L₁" => (ShortLabel (d-1))
local notation "U₁" => (W2.CanonPart d x.t)
local notation "a₀" => (P7.ask x w hd)
local notation "L₂" => (ReqRich.label hd Q ε h p x)
local notation "V₁" => (menuPrice hd Q ε h x w)
local notation "D₀" => (canonDeliveries x w)
local notation "E₀" => (edgePrice hd Q ε h p x w)
local notation "W₀" => (ReqRich.edgeW hd Q ε h p x w)
local notation "Z₀" => (zPrice hd Q ε h p x w)
local notation "b₀" => (fun _ : ℕ => (rate hd ε h)⁻¹)
local notation "N₁" => (targets hd Q ε h p x)
local notation "f₀" => (W2.canonPart L₀ p)

variable (e : P7.Entry d)
local notation "A₀" => (P7.ask x w hd e)

/-- All incidences of an actual directional record are unnamed,
including those whose issuing role is a stop on the stretch. -/
theorem directional_rows {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) : q.2.nm = none := by
  have hd' := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs, wired, hf, hw', -, he⟩ := P7K.S1.mem_decorate.mp hd'
  rw [he] at hI
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hI
  obtain ⟨F,hF,hwF⟩ := P7K.S3w.forall₂_mem hw' hG
  obtain ⟨H,_,hfH⟩ := P7K.S3w.forall₂_mem hf hF
  obtain ⟨qs,hqs,rfl⟩ := P7K.S1.mem_wire.mp hwF
  obtain ⟨s,-,front,hfront,back,hback,rfl⟩ := P7K.S1.mem_frames.mp hfH
  change D4.kind (D4.terminal H) = .D at hD
  change q ∈ D4.rows (D4.project (D4.project (D4.skeleton p.R H s) (front ++ back)).base qs) at hq
  rw [P7K.S1.rows_project] at hq
  dsimp only at hqs
  rw [P7K.S1.rows_project] at hqs
  obtain ⟨r,hr,ha⟩ := P7K.S3w.forall₂_mem (P7K.S3w.product_map_iff.mp hqs) hq
  rw [(P7K.S3w.arrows_same ha).nm]
  rcases List.mem_append.mp hr with hr|hr
  · obtain ⟨ij,_,hij⟩ := P7K.S3w.forall₂_mem
      (List.forall₂_map_left_iff.mp (P7K.S1.mem_product.mp hfront)) hr
    simp only [D4.stopped] at hij
    split at hij
    · obtain ⟨r0, _, rfl⟩ := List.mem_map.mp hij
      rfl
    · simp at hij
  · obtain ⟨v,htv⟩ : ∃ v, D4.terminal H = .wd v := by
      cases ht : D4.terminal H with
      | wd v => exact ⟨v,rfl⟩
      | ob => rw [ht] at hD; contradiction
    rw [htv] at hD
    obtain ⟨i,hi⟩ : ∃ i, v.st = .CD i := by
      cases ht : v.st <;> simp [D4.kind,kindOf,ht] at hD ⊢
    simp only [D4.terminalRows,htv,hi] at hback
    obtain ⟨q₀,hq₀,rfl⟩ := List.mem_map.mp hback
    rw [List.mem_singleton.mp hr]
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hq₀
    rfl

def emitters (G : Finset U₁) := G.filter fun u => u.core.recd.base.tkind ≠ .D

theorem target_mem {c : List (Part d x.t)} {u : U₁} (hu : u ∈ N₁ c) :
    ∃ I ∈ c, f₀ I = u := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact ⟨c.get i,List.get_mem ..,rfl⟩

theorem target_emission (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {G : Finset U₁} (hG : G ⊆ N₁ c) : ∀ u ∈ G, emission x u := by
  intro u hu
  obtain ⟨I,hI,rfl⟩ := target_mem hd Q ε h p x (hG hu)
  exact emission_of_mem hd Q ε h p x w hc hr hI

theorem target_empty {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {u : U₁} (hu : u ∈ N₁ c) (hD : u.core.recd.base.tkind = .D) :
    D₀ u = ∅ := by
  obtain ⟨I,hI,rfl⟩ := target_mem hd Q ε h p x hu
  exact canonDeliveries_empty_of_no_nm x w _ (fun _ hq =>
    directional_rows hd Q ε h p x w hc hI hD hq)

theorem no_edge {u : U₁} (hz : D₀ u = ∅) : W₀ e u = 0 := by
  unfold ReqRich.edgeW
  dsimp only
  cases L₂ A₀ <;> simp [hz]

/-- Adding any number of pure directional records to the emitter
set changes neither the denominator of the edge ratio nor its value. -/
theorem freeze_sum {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {G : Finset U₁} (hs : emitters x (N₁ c) ⊆ G) (ht' : G ⊆ N₁ c) :
    (∑ u ∈ N₁ c, W₀ e u) = ∑ u ∈ G, W₀ e u := by
  symm
  refine sum_subset ht' fun u hu hnu => no_edge hd Q ε h p x w e (target_empty hd Q ε h p x w hc hu ?_)
  exact Classical.byContradiction fun hnd => hnu (hs (mem_filter.mpr ⟨hu,hnd⟩))

theorem freeze_edge {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {G : Finset U₁} (hs : emitters x (N₁ c) ⊆ G) (ht' : G ⊆ N₁ c) (u : U₁) :
    E₀ (N₁ c) e u = E₀ G e u := by
  unfold edgePrice
  rw [freeze_sum hd Q ε h p x w e hc hs ht']

theorem freeze_cost {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {G : Finset U₁} (hs : emitters x (N₁ c) ⊆ G) (ht' : G ⊆ N₁ c) :
    (∑ u ∈ N₁ c, E₀ (N₁ c) e u) = ∑ u ∈ G, E₀ G e u := by
  rw [edgePrice_sum,edgePrice_sum,freeze_sum hd Q ε h p x w e hc hs ht']

theorem edge_menuPrice (G : Finset U₁) {ℓ : L₁} (hl : L₂ A₀ = some ℓ) :
    (∑ u ∈ G, E₀ G e u) ≤ V₁ G A₀ ℓ := by
  refine le_min ?_ ?_
  · refine (sum_le_sum fun u _ => edgePrice_le hd Q ε h p x w G e u).trans_eq ?_
    refine sum_congr rfl fun u _ => ?_
    unfold ReqRich.edgeW
    dsimp only
    rw [hl]
    rfl
  · refine (edgePrice_sum_uniform hd Q ε h p x w G e).trans_eq ?_
    unfold ReqRich.uniform base
    rw [hl]
    exact (mul_assoc ..).symm

theorem freeze_zPrice (hx : OK (L₀).K ε p x) (z : W2.Placed hd Q ε h p x w)
    (hc : z.1.2 ∈ D8.placements L₀ p x w)
    {G : Finset U₁} (hs : emitters x (N₁ z.1.2) ⊆ G) (ht' : G ⊆ N₁ z.1.2) :
    Z₀ z.1.2 b₀ e = ∑ u ∈ G, E₀ G e u := by
  rw [← freeze_cost hd Q ε h p x w e hc hs ht',
    edgePrice_sum_eq hd Q ε h p x w z.1.2 (W2.placed_canon_get_injective hd Q ε h p x w hx z)]

theorem directional_index_eq (e' : P7.Entry d)
    (hn : e.2.2.nm = none) (hn' : e'.2.2.nm = none)
    (hp : e.2.1.pos = e'.2.1.pos) (hs : e.2.1.slot = e'.2.1.slot) :
    (A₀).idx = (a₀ e').idx := by
  simp only [P7.ask,D6.index,hn,hn',hp,hs]

theorem directional_price (e' : P7.Entry d)
    (he : issued hd Q ε h p x w η e) (he' : issued hd Q ε h p x w η e')
    (hn : e.2.2.nm = none) (hn' : e'.2.2.nm = none)
    (hp : e.2.1.pos = e'.2.1.pos) (hs : e.2.1.slot = e'.2.1.slot)
    (ℓ : L₁) (G : Finset U₁) :
    (inside hd ε x A₀ ℓ ↔ inside hd ε x (a₀ e') ℓ) ∧
    V₁ G A₀ ℓ = V₁ G (a₀ e') ℓ := by
  have hi := directional_index_eq hd x w e e' hn hn' hp hs
  have hρ : e.2.1.rho = e'.2.1.rho := by rw [he.2.2.1,he'.2.2.1,hi]
  refine ⟨?_,menuPrice_eq hd Q ε h x w G A₀ (a₀ e') rfl hi hp hρ hn hn' ℓ⟩
  have hρ' : (A₀).inc.1.rho = (a₀ e').inc.1.rho := hρ
  simp only [inside,D8.tree,hi,hρ']
  rfl

include ht hw in
theorem live_inside (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    (hm : e ∈ P7.ordered x c) (hz : e.2.1.term = .z4)
    (hu : rowUsed hd Q ε h p x w η v e) :
    issued hd Q ε h p x w η e ∧ ∃ ℓ, L₂ A₀ = some ℓ ∧ inside hd ε x A₀ ℓ := by
  have ha := (active_iff hd Q ε h p x w η hu.1).mpr hz
  refine ⟨issued_of_mem hd Q ε h p x w η hc hr ha hm,?_⟩
  obtain ⟨B,hB,hsp,hne⟩ := hu.2 hz
  obtain ⟨ℓ,hl,hf⟩ := ReqRich.live_label hd Q ε h p x ht w hw η hη A₀ rfl hB hsp hv hne
  exact ⟨ℓ,hl,hf.1,hf.2.1⟩

def qualified (e : P7.Entry d) : Prop :=
  e.2.2.nm = none ∧ issued hd Q ε h p x w η e ∧
    ∃ ℓ, L₂ (a₀ e) = some ℓ ∧ inside hd ε x (a₀ e) ℓ

include ht hw in
theorem qualified_of_part (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ)
    (hr : 1 ≤ p.R) {c : List (Part d x.t)} (hc : c ∈ D8.placements L₀ p x w)
    {I : Part d x.t} (hI : I ∈ c) (hD : I.recd.base.tkind = .D)
    (hP : partW hd Q ε h p x w η a v H (f₀ I) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) (hz : q.1.term = .z4) :
    qualified hd Q ε h p x w η (I.recd,q) := by
  refine ⟨directional_rows hd Q ε h p x w hc hI hD hq,?_⟩
  have hm : (I.recd,q) ∈ P7.ordered x c :=
    List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩
  exact live_inside hd Q ε h p x ht w hw η _ hη hv hr hc hm hz
    (partW_splive hd Q ε h p x w η a v H hP q hq)

def actualLabel (e : P7.Entry d) : L₁ :=
  (L₂ (a₀ e)).getD .forecast

include ht hw in
theorem displays_of_part (hη : η.1 ∈ indepSets x.P.G x.P.S) {v : ℂ} (hv : v ∈ dom L₀)
    (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ)
    {I : Part d x.t} (hP : partW hd Q ε h p x w η a v H (f₀ I) ≠ 0)
    {q : D4.Inc d} (hq : q ∈ D4.rows I.recd) (hz : q.1.term = .z4)
    (hm : q.1.ch = .mat) (hs : ∃ s : Fin d, P7K.S1.Geo.LegShape x w q.1.pos s q.1) :
    ReqRich.displays x (a₀ (I.recd,q)) (actualLabel hd Q ε h p x w (I.recd,q)) := by
  obtain ⟨B,hB,hsp,hne⟩ := (partW_splive hd Q ε h p x w η a v H hP q hq).2 hz
  obtain ⟨ℓ,hl,hf⟩ := ReqRich.live_label hd Q ε h p x ht w hw η hη (a₀ (I.recd,q)) rfl hB hsp hv hne
  rw [actualLabel,hl,Option.getD_some]
  exact hf.2.2.2 hm hs

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead.Kernel
