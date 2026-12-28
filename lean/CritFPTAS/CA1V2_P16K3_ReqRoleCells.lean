import CritFPTAS.CA1V2_P16K3_ReqRoleAccounts
import CritFPTAS.CA1V2_P16K3_ReqRoleRecord
import CritFPTAS.CA1V2_P16K3_ReqRoleSpineSum
import CritFPTAS.CA1V2_P16K3_ReqRoleSupport

/-! On an actual collection of components, take the union of all occurring
bare labels. This one finite set is used for every position, including
positions which do not have any marked paths. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open SCGen D0.Time ReqLand P16K2Skeptic.DartCX altAgy altAgy.W2 Mode
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {d m k : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
    (v : ℂ) (hx : OK (plan hd Q ε h).K ε p x)
    (ht : 1 ≤ x.t) (hw : x.P.live w) (hs : SampleGood hd Q ε h p x η)
    (A : Finset (CanonComp d x.t))
    (hA : ∀ γ ∈ A, ReqSelf.goodSelf hd Q ε h p x w η γ ∧
      ∃ (a : D7.Cover (plan hd Q ε h) p x) (v : ℂ) (H : Fin (x.t+1) → ℝ)
        (E : P7.Entry d → CanonPart d x.t → ℝ),
        compWeight (ReqRead.partW hd Q ε h p x w η a v H) E γ ≠ 0)
local notation "L₀" => (plan hd Q ε h)
local notation "G₀" => (Cluster.blocks adj (A.image encode))
local notation "D₀" => (verts G₀)
local notation "U₀" => (Pool.rows D₀)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "K₀" => (D0.Req.Cgeom hd ε h)
local notation "Y₀" => (ReqLedger.y P₀ (D0.Role.orbit P₀ B₀ K₀) ν₀)
local notation "H₀" => (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η a v H₀)
local notation "Q₀" => (quote hd Q ε h p x w η a v)
local notation "u₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x u₀ w η a)
local notation "λ₀" => (fun z : Atom d x.t => (P₀).σ * receiverSize z)
local notation "g₀" => (fun i : Fin (x.t+1) => fun u => i ∈ ReqRole.g L₀ u)
variable (V : Atom d x.t → ℝ) (hV : ∀ z, 0 ≤ V z)
    (f : Atom d x.t → Part d x.t)
    (hf : ∀ z ∈ (verts (Cluster.blocks adj (A.image encode))), Eligible (plan hd Q ε h) p x w (ReqRead.partW hd Q ε h p x w η a v (ReqStop.charge hd Q ε h p x w η (D0.Link.alpha hd ε h))) (f z) z ∧ V z = (quote hd Q ε h p x w η a v) (f z) z)
    (hd' : (D0.tube hd ε h) * ReqSeries.Dstar (ReqFine.rates hd ε h) ≤ 1/2) (hy : (ReqLedger.y (ReqFine.rates hd ε h) (D0.Role.orbit (ReqFine.rates hd ε h) (ReqFine.C0 hd ε h) (D0.Req.Cgeom hd ε h)) (D0.tube hd ε h)) ≤ 1/2) (he : 0 ≤ (scoreEOf hd Q ε h p x (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) w η a))

theorem in_cells {d t : ℕ} {G : Finset (Finset (Atom d t))}
    {J : Type*} [Fintype J] {mark : J → Atom d t → Prop} {need : Prop}
    {r : Fin (k+1)} {j : J} {u : Fin (k+1) → Atom d t}
    (hu : u ∈ cells G mark need k r j) :
    (∀ i, u i ∈ verts G) ∧ mark j (u 0) ∧ spine (ordinary G) need k r u := by
  obtain ⟨hm,_,hj,hr⟩ := mem_filter.mp hu
  exact ⟨Fintype.mem_piFinset.mp hm,hj,hr⟩

include hx hw hA

theorem pool_lt : ∀ q ∈ U₀, q.1.pos < x.t := by
  refine Pool.rows_lt (w := w) ?_
  intro z hz q hq
  obtain ⟨B,hB,hz⟩ := mem_biUnion.mp hz
  obtain ⟨γ,hγ,hc,_⟩ := block_real A hB
  obtain ⟨hg,b,ξ,H,E,hp⟩ := hA γ hγ
  exact encoded_supported hd Q ε h p x w η hx hw hg hp (hc.1 hz) hq

include hf

theorem path_parts {need : Prop} {r : Fin (k+1)} {u : Fin (k+1) → Atom d x.t}
    (hu : ∀ i, u i ∈ D₀) (hs : spine (ordinary G₀) need k r u) :
    ∀ i, ∃ c ∈ D8.placements L₀ p x w, f (u i) ∈ c ∧
      (f (u i)).recd.base.tkind ≠ .wall ∧ u i ∈ ReqRole.atoms (canonPart L₀ p (f (u i))) := by
  obtain ⟨_,_,q,hq,_⟩ := spine_shape hd Q ε h p x w η hx hw A
    (fun _ hγ => (hA _ hγ).1) hs
  intro i
  obtain ⟨⟨⟨c,hc,hi⟩,_,ha⟩,_⟩ := hf (u i) (hu i)
  have hdc := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  exact ⟨c,hc,hi,fun hk => Option.some_ne_none (q i)
    ((hq i).2.symm.trans ((row_empty hdc hi ha).mpr hk)),ha⟩

include ht hs hd' hy he hV

theorem site_bill :
    (∑ i, tally G₀ V λ₀ (g₀ i) False ^ 2) ≤ (4*Y₀)^2 * E₀ := by
  have hU := pool_lt hd Q ε h p x w η hx hw A hA
  have hfix : ∀ q ∈ U₀, core q = q := fun _ hq => Pool.fixed hq
  have hK := zero_le_one.trans (D0.Req.Cgeom_bound hd ε h (reqScale_ge hd ε h)).1
  have hP := ReqFine.rates_ready hd ε h
  have hB := ReqFine.C0_nn hd ε h
  refine tally_menu G₀ V λ₀ hV hP (D0.tube_pos hd ε h).le hB hK hd' hy he g₀ False
    (fun _ r j u C => Anchored L₀ x w f C r u j) ?_ ?_
  · intro k r j u hu
    obtain ⟨hu,hj,hsp⟩ := in_cells hu
    have hparts := path_parts hd Q ε h p x w η a v hx hw A hA V f hf hu hsp
    exact record_marked hd Q ε h p x w η hx hw A hA P₀ f hsp hparts
      (dimensions hd Q ε h p x w hx.1 P₀ rfl rfl f u hparts) hj
  intro k r C _
  let N (j) := (cells G₀ g₀ False k r j).filter (fun u => Anchored L₀ x w f C r u j)
  have hrec (j) (u) (hu : u ∈ N j) := (mem_filter.mp hu).2
  have hva (j) (u) (hu : u ∈ N j) := (in_cells (mem_filter.mp hu).1).1
  have hsp (j) (u) (hu : u ∈ N j) := (in_cells (mem_filter.mp hu).1).2.2
  let S j := labels (N j) U₀
  have hbare := x.P.sdl_bareLive_of_live w hw
  refine paid_sites hd Q ε h p x w η a ht hbare hU hfix hP rfl hB
    (C := C) (r := r) he S ?_ (shiftMap x.t ((C 0).anchor.getD 0)) ?_
    (fun j => ∑ u ∈ N j, value V λ₀ u) ?_ ?_
  · intro j ℓ hℓ
    obtain ⟨u,_,h⟩ := sample_label hd Q ε h p x w η hx hw A hA
      (hsp j) (fun u hu => (hrec j u hu).1) hℓ
    exact ⟨u,h⟩
  · intro j ℓ hℓ
    exact anchored_label x w (hrec j) hℓ _ rfl
  · exact fun j => sum_nonneg fun u _ =>
      prod_nonneg fun i _ => mul_nonneg (hV (u i)) (Real.exp_pos _).le
  · intro j μ hμ
    exact spine_sum hd Q ε h p x w η a v hx hw hs V (A := A) (fun _ hγ => (hA _ hγ).1)
      (hsp j) (fun u hu => (hrec j u hu).1) (fun u hu i => hf _ (hva j u hu i))
      (fun u hu i q hq => Pool.mem_rows.mpr ⟨_,hva j u hu i,q,hq,rfl⟩) μ hμ

theorem pair_bill : tally G₀ V λ₀ (fun _ => True) True ≤ 4*Y₀ * E₀ := by
  have hU := pool_lt hd Q ε h p x w η hx hw A hA
  have hfix : ∀ q ∈ U₀, core q = q := fun _ hq => Pool.fixed hq
  have hK := zero_le_one.trans (D0.Req.Cgeom_bound hd ε h (reqScale_ge hd ε h)).1
  have hP := ReqFine.rates_ready hd ε h
  have hB := ReqFine.C0_nn hd ε h
  refine tally_pair G₀ V λ₀ hV hP (D0.tube_pos hd ε h).le hB hK hd' hy he
    (fun _ r u C => Recorded L₀ x w f C r u) ?_ ?_
  · intro k r u hu
    obtain ⟨hu,_,hsp⟩ := in_cells hu
    have hparts := path_parts hd Q ε h p x w η a v hx hw A hA V f hf hu hsp
    exact record_plain hd Q ε h p x w η hx hw A hA P₀ f hsp hparts
      (dimensions hd Q ε h p x w hx.1 P₀ rfl rfl f u hparts)
  intro k r C _
  let N := (cells G₀ (fun (_ : Unit) _ => True) True k r ()).filter
    (fun u => Recorded L₀ x w f C r u)
  have hrec (u) (hu : u ∈ N) := (mem_filter.mp hu).2
  have hva (u) (hu : u ∈ N) := (in_cells (mem_filter.mp hu).1).1
  have hsp (u) (hu : u ∈ N) := (in_cells (mem_filter.mp hu).1).2.2
  have hbare := x.P.sdl_bareLive_of_live w hw
  refine paid_pairs hd Q ε h p x w η a ht hbare hU hfix hP rfl hB
    (C := C) (r := r) he (labels N U₀) ?_ _ ?_
  · intro ℓ hℓ
    obtain ⟨u,_,h⟩ := sample_label hd Q ε h p x w η hx hw A hA hsp hrec hℓ
    exact ⟨u,h⟩
  · intro μ hμ
    exact spine_sum hd Q ε h p x w η a v hx hw hs V (A := A) (fun _ hγ => (hA _ hγ).1)
      hsp hrec (fun u hu i => hf _ (hva u hu i))
      (fun u hu i q hq => Pool.mem_rows.mpr ⟨_,hva u hu i,q,hq,rfl⟩) μ hμ

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Fibre
end
