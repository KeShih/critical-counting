import CritFPTAS.CA1V2_P16K3_ReqRoleG1
import CritFPTAS.CA1V2_P16K3_ReqLandWall

/-! # Incoming scalar sums in a fixed mode

First sum the prices of all roles with the same clipped row. A specified
receiving address then makes the map to bare rows injective. Apply G1 once
per address and retain the length decay.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open altAgy altAgy.W2 ReqLand D0.Time SC.Hrel
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ} {x : Instc d} {L : Plan d} {w : Word d x.t} {p : Par}
  (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) (hw : (x.P.bareRun w).isSome)
set_option quotPrecheck false in
local notation "C₀" => (g4 d (L.block.Dc+1) (extPrice d))

include h hw in
theorem sum_ports {α : Type} (M : Mode) (S : Finset (Atom d x.t))
    (q : Atom d x.t → D4.Inc d) (W : Atom d x.t → ℝ) (A : Finset α)
    (gate : α → D4.Inc d → Prop) (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ u ∈ S, Supported x w (q u) ∧ M.Shape L x w (q u) ∧ D4.demand (q u).1 = true)
    (hfibre : ∀ r ∈ S.image q, (∑ u ∈ S with q u = r, W u) ≤ K * nominal d M.m)
    (hmem : ∀ u ∈ S, ∃ a ∈ A, gate a (q u))
    (hinj : ∀ a ∈ A, Set.InjOn core {r | gate a r})
    (hgeo : ∀ a ∈ A, (∃ k : Key x.V, ∀ r, gate a r → D4.tagOf x r.1 = some k) ∨
      (∃ (y : D4.Inc d) (z : Socket), ∀ r, gate a r → z.touch x w (L.block.Dc+1) r y)) :
    ∑ u ∈ S, W u ≤ A.card * (K * (C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m))) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · rw [sum_empty]
    have : 0 ≤ C₀ := (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
    positivity
  have hdm := (hS u hu).2.2
  have hch := (hS u hu).2.1.ch
  have hh : M.ch = .phys ∨ M.ch = .aux := by
    rw [D4.demand,hch] at hdm
    exact of_decide_eq_true hdm
  have hn : M.ch ≠ .fore := by rcases hh with e|e <;> simp [e]
  have hm : M.ch ≠ .mat := by rcases hh with e|e <;> simp [e]
  let T (a : α) := (S.image q).filter (gate a)
  have cover : S.image q = A.biUnion T := by
    ext r
    constructor
    · intro hr
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
      obtain ⟨a,ha,hg⟩ := hmem u hu
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_image_of_mem _ hu,hg⟩⟩
    · intro hr
      obtain ⟨a,_,hg⟩ := mem_biUnion.mp hr
      exact (mem_filter.mp hg).1
  have hmenu (a : α) (ha : a ∈ A) :
      ∑ _r ∈ T a, nominal d M.m ≤ C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m) := by
    have hs (r : ↥(T a)) : Supported x w r.val ∧ M.Shape L x w r.val := by
      obtain ⟨u,hu,he⟩ := mem_image.mp (mem_filter.mp r.property).1
      rw [← he]
      exact ⟨(hS u hu).1,(hS u hu).2.1⟩
    let pos : ↥(T a) → Fin x.t := fun r => ⟨r.val.1.pos,(hs r).1.pos⟩
    have hme : M.Menu L x w pos Subtype.val (fun _ => nominal d M.m) := by
      refine ⟨fun _ => by unfold nominal; positivity,?_,
        fun i _ => ⟨(hs i).1,(hs i).2,rfl⟩,fun _ _ _ => le_rfl,fun hf => (hn hf).elim⟩
      intro i _ j _ he
      exact Subtype.ext (hinj a ha (mem_filter.mp i.property).2 (mem_filter.mp j.property).2 he)
    have hx : ∑ _i : ↥(T a), nominal d M.m ≤
        C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m) := by
      rcases hgeo a ha with ⟨k,hk⟩|⟨y,z,hz⟩
      · exact Menu.scalar_key hd ε h hw hme hn hm k univ
          (fun i _ _ => hk _ (mem_filter.mp i.property).2)
      · exact Menu.scalar_socket hd ε h hw hme hn hm y z univ
          (fun i _ _ => hz _ (mem_filter.mp i.property).2)
    simpa only [sum_const,card_univ,Fintype.card_coe] using hx
  rw [← sum_fiberwise_of_maps_to (s := S) (t := S.image q) (g := q)
    (fun u hu => mem_image_of_mem q hu)]
  refine (sum_le_sum hfibre).trans ?_
  rw [cover]
  refine (SCArms.N.geo_cnt_sum_biUnion_le A T (fun _ => K * nominal d M.m)
    (fun _ => mul_nonneg hK
    (show 0 ≤ nominal d M.m by unfold nominal; positivity))).trans ?_
  refine le_trans (b := ∑ _a ∈ A, K * (C₀ * Real.exp (-(64 * D0.beta hd ε) * M.m)))
    (sum_le_sum fun a ha => ?_) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hmenu a ha) hK
  · rw [sum_const,nsmul_eq_mul]

/-- Wall branch of (10b) at one sending mode. An address is a declaration
identifier plus a key. Different histories over one clipped row have
already been summed by `hfibre`. -/
theorem wall_sum (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (x : Instc d) (w : Word d x.t) (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    (M : Mode) (S : Finset (Atom d x.t)) (q : Atom d x.t → D4.Inc d)
    (W : Atom d x.t → ℝ) (z : Atom d x.t) (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ u ∈ S, Supported x w (q u) ∧ M.Shape (plan hd Q ε h) x w (q u) ∧
      D4.demand (q u).1 = true)
    (hfibre : ∀ r ∈ S.image q, (∑ u ∈ S with q u = r, W u) ≤ K * nominal d M.m)
    (hmem : ∀ u ∈ S, u.row = some (q u) ∧ sends u z ∧
      ∃ γ, ReqSelf.goodSelf hd Q ε h p x w η γ ∧ u ∈ ReqRole.encode γ ∧ z ∈ ReqRole.encode γ)
    (hrow : z.row = none) :
    ∑ u ∈ S, W u ≤ ((2 * P25.Volume.cap d (plan hd Q ε h).block.Dc *
      (1 + z.span + stretchWidth z) : ℕ) : ℝ) *
      (K * (g4 d ((plan hd Q ε h).block.Dc+1) (extPrice d) *
        Real.exp (-(64 * D0.beta hd ε) * M.m))) := by
  let L := plan hd Q ε h
  let A := wallPorts L p x w z
  let gate : (ℕ × Key x.V) → D4.Inc d → Prop := fun a r =>
    D4.tagOf x r.1 = some a.2 ∧ r = wallRestore z a.1 (core r)
  have hmem' (u) (hu : u ∈ S) : ∃ a ∈ A, gate a (q u) := by
    obtain ⟨hq,he,γ,hγ,hu',hz⟩ := hmem u hu
    exact wall_mem hd Q ε h x w η hx hw hγ hu' hz he hq (hS u hu).2.2 hrow
  have hinj (a) (_ : a ∈ A) : Set.InjOn core {r | gate a r} := by
    intro r hr s hs he
    exact hr.2.trans ((congrArg (wallRestore z a.1) he).trans hs.2.symm)
  have hbare : (x.P.bareRun w).isSome := x.P.sdl_bareLive_of_live w hw
  refine (sum_ports hd ε h hbare M S q W A gate K hK hS hfibre hmem' hinj
    (fun a _ => Or.inl ⟨a.2,fun _ h => h.1⟩)).trans ?_
  have hdc : 1 ≤ L.block.Dc := Nat.succ_le_succ (Nat.zero_le _)
  have hC : 0 ≤ g4 d (L.block.Dc+1) (extPrice d) :=
    (show (0:ℝ) ≤ 2 by norm_num).trans (g4_ge _ _ _)
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (wall_card hd hx.1 (P1.g_two hd Q ε h) hdc z))
    (mul_nonneg hK (mul_nonneg hC (Real.exp_pos _).le))

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
end
