import CritFPTAS.CA1V2_P16K3_ReqRoleCoupon

/-! # Capped contacts of fixed required modes

A common finite carrier of bare rows can serve all coordinates. Positive
mass selects the current mode. A receiving port admitted by one row is
admitted by every row with that mode. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open ReqLand D0.Time SC.Hrel
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d}
    {M N : Mode} {z : Socket} {u v : D4.Inc d} {a b : Atom d x.t}

theorem Shape.matrix_length (hs : M.Shape L x w u) : M.m = M.R + M.T - M.a := by
  have h := hs.length.symm
  rw [MatJoint.length,hs.main,hs.test,hs.common] at h
  exact h

theorem Shape.single_length (hs : M.Shape L x w u) (hu : Supported x w u)
    (hm : M.ch ≠ .mat) : M.m = M.R := by
  have hd := scalar_degree hu (by rw [hs.ch]; exact hm)
  rw [hs.send,hs.length,Mode.sendLen,if_neg hm] at hd
  exact hd.symm

theorem Shape.socket_depth (hs : M.Shape L x w u) (hz : M.Fits z) : z.depth ≤ M.m := by
  rw [← hs.length]
  exact socket_length (hs.fits_iff.mp hz)

theorem Shape.named (hs : M.Shape L x w u) : u.2.nm ≠ none ↔ M.role ≠ none := by
  rw [hs.nm]
  simp [Mode.nm]

theorem Shape.route_fits (hs : N.Shape L x w v) (hr : Route L x w a b u v z) :
    N.Fits z := hs.fits_iff.mpr hr.valid

theorem Shape.route_g9 (hs : M.Shape L x w u) (hr : Route L x w a b u v z)
    (hn : M.role ≠ none) (hm : M.ch ≠ .mat) :
    z.depth ≤ L.block.S9 * (M.m + L.block.K9) := by
  have hch : u.1.ch ≠ .mat := by rw [hs.ch]; exact hm
  have he := hr.named (hr.source.resolve_left hch) (hs.named.mpr hn)
  exact he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    ((send_length u).trans_eq hs.length) _))

theorem Shape.route_matrix (hs : M.Shape L x w u) (ht : N.Shape L x w v)
    (hr : Route L x w a b u v z) (hm : M.ch = .mat) :
    N.ch = .mat ∧ z = .main N.outLen ∧ M.m ≤ M.sendLen + M.outLen := by
  obtain ⟨hc,_,hz,hl⟩ := hr.matrix (hs.ch.trans hm)
  rw [ht.out] at hz
  rw [hs.length,hs.send,hs.out] at hl
  exact ⟨ht.ch.symm.trans hc,hz,hl⟩

variable {Λ Γ : Type} [Fintype Λ] [Fintype Γ]
    {p : Λ → Fin x.t} {q : Λ → D4.Inc d} {μ : Λ → ℝ}
    {r : Γ → Fin x.t} {f : Γ → D4.Inc d} {ν : Γ → ℝ}

structure Menu (M : Mode) (L : Plan d) (x : Instc d) (w : Word d x.t)
    (p : Λ → Fin x.t) (q : Λ → D4.Inc d) (μ : Λ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ μ i
  inj : Set.InjOn (fun i => core (q i)) {i | 0 < μ i}
  live : ∀ i, 0 < μ i → Supported x w (q i) ∧ M.Shape L x w (q i) ∧
    (q i).1.pos = (p i).val
  bound : M.ch ≠ .fore → ∀ i, 0 < μ i → μ i ≤ nominal d M.m
  fore : M.ch = .fore → ∀ j : Fin x.t, ∑ i ∈ univ.filter (fun i => p i = j), μ i ≤ 1

namespace Menu

theorem slots (h : M.Menu L x w p q μ) (i : Λ) (hi : 0 < μ i) :
    (q i).1.pos ≤ x.t ∧ ∃ s, core (q i) ∈ D4.atSlot L x w
      ((q i).1.pos - M.offset) (q i).1.pos (M.nm d ((q i).1.pos - M.offset)) s := by
  obtain ⟨hu,hs,_⟩ := h.live i hi
  exact ⟨hu.pos.le,hs.slot⟩

variable (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
include hd hw

/-- Count the complete arms before taking any prescribed prefix. -/
theorem full_ext (h : M.Menu L x w p q μ) (hn : M.ch ≠ .fore)
    (side : Bool) (hs : M.ch ≠ .mat → side = true) :
    HExt d (extPrice d) (fun i => MatJoint.arm x side (q i)) μ := by
  by_cases hm : M.ch = .mat
  · refine matrix_code_ext hd hw side μ q M.offset (M.nm d) M.slotCode M.R M.T M.a
      h.nn h.inj h.slots ?_
    intro i hi
    obtain ⟨_,e,_⟩ := h.live i hi
    have hb := h.bound hn i hi
    rw [e.matrix_length] at hb
    exact ⟨e.ch.trans hm,e.slotCode (by rw [e.ch]; exact hn),e.main,e.test,e.common,hb⟩
  rw [hs hm]
  refine scalar_ext hd hw μ q M.offset (M.nm d) M.slotCode M.R h.nn h.inj h.slots ?_
  intro i hi
  obtain ⟨hu,e,_⟩ := h.live i hi
  have hn' : (q i).1.ch ≠ .fore := by rw [e.ch]; exact hn
  have hm' : (q i).1.ch ≠ .mat := by rw [e.ch]; exact hm
  have hsc : D4.demand (q i).1 := by
    have hstop := hu.chan
    cases hc : (q i).1.ch <;> simp [hc,D4.demand] at hn' hm' hstop ⊢
  have hb := h.bound hn i hi
  rw [e.single_length hu hm] at hb
  exact ⟨hsc,e.slotCode hn',e.main,hb⟩

theorem send_ext (h : M.Menu L x w p q μ) (hn : M.ch ≠ .fore) :
    HExt d (extPrice d) (fun i => sendPath x (q i)) μ := by
  refine ext_prefix (x := x) h.nn
    (full_ext hd hw h hn (if M.ch = .mat then false else true) (fun he => if_neg he)) ?_
  intro i hi
  simpa only [sendSide,(h.live i hi).2.1.ch] using send_prefix x (q i)

theorem recv_ext (h : M.Menu L x w p q μ) (hz : M.Fits z) :
    HExt d (extPrice d) (fun i => z.recv x w (q i)) μ := by
  by_cases hf : M.ch = .fore
  · refine fore_ext hd hw p μ _ h.nn ?_ (h.fore hf)
    intro i hi
    obtain ⟨_,e,hp⟩ := h.live i hi
    rw [Socket.recv,if_pos (e.ch.trans hf),hp]
  have hb : M.ch ≠ .mat → z.side = true := by
    intro hm
    cases z <;> simp [Socket.side,Fits,hm] at hz ⊢
  refine ext_prefix (x := x) h.nn (full_ext hd hw h hf z.side hb) ?_
  intro i hi
  exact recv_prefix x w (q i) z (by rw [(h.live i hi).2.1.ch]; exact hf)

theorem sends (h : M.Menu L x w p q μ) (hn : M.ch ≠ .fore) :
    TimeGeo.Arms x w (extPrice d) M.sendLen p μ (fun i => sendPath x (q i)) := by
  refine send_arms h.nn ?_ (send_ext hd hw h hn)
  intro i hi
  obtain ⟨hu,e,hp⟩ := h.live i hi
  exact ⟨hu,by rw [e.ch]; exact hn,hp,e.send⟩

theorem receives (h : M.Menu L x w p q μ) (hz : M.Fits z) :
    TimeGeo.Arms x w (extPrice d) z.depth p μ (fun i => z.recv x w (q i)) := by
  refine recv_arms h.nn ?_ (recv_ext hd hw h hz)
  intro i hi
  obtain ⟨hu,e,hp⟩ := h.live i hi
  exact ⟨hu,e.fits_iff.mp hz,hp⟩

theorem pivot (h : M.Menu L x w p q μ) (j : Fin x.t) :
    ∑ i ∈ univ.filter (fun i => p i = j), μ i ≤ extPrice d :=
  ReqRole.pivot_mass (receives hd hw h (z := .main 0) (Nat.zero_le _)) j

theorem arc (h : M.Menu L x w p q μ) (h' : N.Menu L x w r f ν)
    (hn : M.ch ≠ .fore) (hz : N.Fits z) {A : Λ → Γ → ℝ}
    (hA : ∀ i j, A i j ≠ 0 → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧
      z.touch x w (L.block.Dc+1) (q i) (f j)) :
    TimeGeo.Arc x w (L.block.Dc+1) (extPrice d) M.sendLen z.depth p r μ ν A := by
  refine socket_arc h.nn h'.nn ?_ ?_ (send_ext hd hw h hn) (recv_ext hd hw h' hz) hA
  · intro i hi
    obtain ⟨hu,e,hp⟩ := h.live i hi
    exact ⟨hu,by rw [e.ch]; exact hn,hp,e.send⟩
  · intro j hj
    obtain ⟨hu,e,hp⟩ := h'.live j hj
    exact ⟨hu,e.fits_iff.mp hz,hp⟩

end Menu

namespace Pool

variable {t : ℕ} {F : Finset (Atom d t)}

/-- Common labels for all coordinates of a diagram. -/
def rows (F : Finset (Atom d t)) : Finset (D4.Inc d) :=
  F.biUnion fun e => e.row.toFinset.image core

theorem mem_rows : u ∈ rows F ↔ ∃ a ∈ F, ∃ q, a.row = some q ∧ core q = u := by
  simp [rows]

theorem fixed (hu : u ∈ rows F) : core u = u := by
  obtain ⟨_,_,y,_,rfl⟩ := mem_rows.mp hu
  exact Classical.byContradiction fun hn => hn (show core (core y) = core y from rfl)

theorem support {F : Finset (Atom d x.t)}
    (hs : ∀ a ∈ F, ∀ y, a.row = some y → Supported x w y)
    (hu : u ∈ rows F) : Supported x w u := by
  obtain ⟨a,ha,y,hy,rfl⟩ := mem_rows.mp hu
  exact core_supported (hs a ha y hy)

theorem rows_lt {F : Finset (Atom d x.t)}
    (hs : ∀ a ∈ F, ∀ y, a.row = some y → Supported x w y) :
    ∀ u ∈ rows F, u.1.pos < x.t :=
  fun _ hu => (support hs hu).pos

def pivot (x : Instc d) (U : Finset (D4.Inc d))
    (ht : ∀ u ∈ U, u.1.pos < x.t) (i : ↥U) : Fin x.t :=
  ⟨i.val.1.pos,ht i.val i.property⟩

theorem menu {U : Finset (D4.Inc d)} (ht : ∀ u ∈ U, u.1.pos < x.t)
    (hfix : ∀ u ∈ U, core u = u)
    {μ : ↥U → ℝ} (hn : ∀ i, 0 ≤ μ i)
    (hl : ∀ i, 0 < μ i → Supported x w i.val ∧ M.Shape L x w i.val)
    (hb : M.ch ≠ .fore → ∀ i, 0 < μ i → μ i ≤ nominal d M.m)
    (hf : M.ch = .fore → ∀ j : Fin x.t,
      ∑ i ∈ univ.filter (fun i => pivot x U ht i = j), μ i ≤ 1) :
    M.Menu L x w (pivot x U ht) Subtype.val μ := by
  refine ⟨hn,?_,fun i hi => ⟨(hl i hi).1,(hl i hi).2,rfl⟩,hb,hf⟩
  intro i _ j _ he
  apply Subtype.ext
  exact (hfix _ i.property).symm.trans (he.trans (hfix _ j.property))

/-- Assign zero outside the current support. The forecast weight is
supplied by the terminal valuation. -/
def mass (M : Mode) (B : Finset (D4.Inc d)) (V : D4.Inc d → ℝ) (u : D4.Inc d) : ℝ :=
  if u ∈ B then if M.ch = .fore then V u else nominal d M.m else 0

theorem mass_menu {B U : Finset (D4.Inc d)} (ht : ∀ u ∈ U, u.1.pos < x.t)
    (hfix : ∀ u ∈ U, core u = u)
    (hl : ∀ u ∈ B, Supported x w u ∧ M.Shape L x w u)
    {V : D4.Inc d → ℝ} (hn : ∀ u ∈ B, 0 ≤ V u)
    (hf : M.ch = .fore → ∀ j : Fin x.t,
      ∑ i ∈ univ.filter (fun i : ↥U => pivot x U ht i = j),
        (if i.val ∈ B then V i.val else 0) ≤ 1) :
    M.Menu L x w (pivot x U ht) Subtype.val (fun i => mass M B V i.val) := by
  refine menu ht hfix ?_ ?_ ?_ ?_
  · intro i
    unfold mass
    split
    · next h =>
      split
      · exact hn _ h
      · unfold nominal
        positivity
    · exact le_rfl
  · intro i hi
    apply hl
    by_contra hz
    simp [mass,hz] at hi
  · intro h i hi
    by_cases hz : i.val ∈ B
    · simp [mass,hz,h]
    · simp [mass,hz] at hi
  · intro h j
    simpa only [mass,h,if_true] using hf h j

end Pool

/-- An indicator for a fixed geometric contact. No multiplicity is
charged for rows witnessing the same pair of labels. -/
def contact (L : Plan d) (x : Instc d) (w : Word d x.t) (z : Socket)
    (q : Λ → D4.Inc d) (f : Γ → D4.Inc d) (μ : Λ → ℝ) (ν : Γ → ℝ)
    (i : Λ) (j : Γ) : ℝ :=
  if 0 < μ i ∧ 0 < ν j ∧ z.touch x w (L.block.Dc+1) (q i) (f j) then 1 else 0

omit [Fintype Λ] [Fintype Γ] in
theorem contact_nn (i : Λ) (j : Γ) : 0 ≤ contact L x w z q f μ ν i j := by
  unfold contact
  split <;> simp

omit [Fintype Λ] [Fintype Γ] in
theorem contact_one {i : Λ} {j : Γ} (hi : 0 < μ i) (hj : 0 < ν j)
    (hr : Route L x w a b (q i) (f j) z) :
    contact L x w z q f μ ν i j = 1 :=
  if_pos ⟨hi,hj,hr.touch⟩

theorem Menu.contact_arc (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (h : M.Menu L x w p q μ) (h' : N.Menu L x w r f ν)
    (hn : M.ch ≠ .fore) (hz : N.Fits z) :
    TimeGeo.Arc x w (L.block.Dc+1) (extPrice d) M.sendLen z.depth p r μ ν
      (contact L x w z q f μ ν) := by
  refine Menu.arc hd hw h h' hn hz ?_
  intro i j he
  unfold contact at he ⊢
  split at he
  · next hs => exact ⟨hs.1,hs.2.1,(if_pos hs).le,hs.2.2⟩
  · contradiction

theorem Shape.route_source (hs : M.Shape L x w u) (hr : Route L x w a b u v z) :
    M.ch ≠ .fore := by
  intro hf
  have he := hs.ch.trans hf
  have hh := hr.source
  simp [he,D4.demand] at hh

theorem Shape.fore_zero (hs : M.Shape L x w u) (hu : Supported x w u)
    (hf : M.ch = .fore) : M.m = 0 := by
  rw [← hs.length]
  exact ReqLand.fore_zero hu (hs.ch.trans hf)

/-- An actual edge fixes a port for the entire pair of modes. -/
theorem Menu.arc_of_route (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
    (h : M.Menu L x w p q μ) (h' : N.Menu L x w r f ν)
    (hs : M.Shape L x w u) (ht : N.Shape L x w v) (hr : Route L x w a b u v z) :
    TimeGeo.Arc x w (L.block.Dc+1) (extPrice d) M.sendLen z.depth p r μ ν
      (contact L x w z q f μ ν) :=
  Menu.contact_arc hd hw h h' (hs.route_source hr) (ht.route_fits hr)

section Spine
variable {k : ℕ} {b₀ : Fin (k+1)} {π : Fin (k+1) → Fin (k+1)}
    {ms : Fin (k+1) → Mode} {ports : Fin (k+1) → Socket}
    {rows : Fin (k+1) → D4.Inc d} {nodes : Fin (k+1) → Atom d x.t}
    {weights : Fin (k+1) → Λ → ℝ}
    (hd : 2 ≤ d) (hw : (x.P.bareRun w).isSome)
include hd hw

/-- Both scalar and matrix rings allow an incoming stem whose final
edge sees only a prefix. Only the edges along a matrix ring use full
main legs as receivers. -/
theorem ring_arcs
    (hm : ∀ i, (ms i).Menu L x w p q (weights i))
    (hπ : ∀ i, b₀ ≤ i → b₀ ≤ π i)
    (hs : ∀ i, Supported x w (rows i))
    (ht : ∀ i, (ms i).Shape L x w (rows i))
    (he : ∀ i, Route L x w (nodes i) (nodes (π i)) (rows i) (rows (π i)) (ports i))
    (hstem : ∀ i, i < b₀ → D4.demand (rows i).1)
    (hring : (∀ i, b₀ ≤ i → D4.demand (rows i).1) ∨
      (b₀.val < k ∧ ∀ i, b₀ ≤ i → (rows i).1.ch = .mat)) :
    (∀ i, TimeGeo.Arc x w (L.block.Dc+1) (extPrice d)
      (ms i).sendLen (ports i).depth p p (weights i) (weights (π i))
      (contact L x w (ports i) q q (weights i) (weights (π i)))) ∧
    (∀ i, (ms i).sendLen ≤ (ms i).m) ∧
    (∀ i, (ports i).depth ≤ (ms (π i)).m) ∧
    (∀ i, i < b₀ → (ms i).sendLen = (ms i).m) ∧
    (∀ i, b₀ ≤ i → (ms (π i)).outLen ≤ (ports i).depth) ∧
    (∀ i, b₀ ≤ i → (ms i).m ≤ (ms i).sendLen + (ms i).outLen) ∧
    (b₀ = Fin.last k → (ms b₀).sendLen = (ms b₀).m) ∧
    ((rows 0).2.nm ≠ none → 0 < b₀ →
      (ports 0).depth ≤ L.block.S9 * ((ms 0).m + L.block.K9)) := by
  obtain ⟨hR,hT,hP,hO,hM,hB⟩ := ring_depths hπ hs he hstem hring
  refine ⟨fun i => Menu.arc_of_route hd hw (hm i) (hm _) (ht i) (ht _) (he i),
    fun i => ?_,fun i => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,
    fun hi => ?_,fun hn hp => ?_⟩
  · rw [← (ht i).send,← (ht i).length]
    exact hR i
  · rw [← (ht (π i)).length]
    exact hT i
  · rw [← (ht i).send,← (ht i).length]
    exact hP i hi
  · rw [← (ht (π i)).out]
    exact hO i hi
  · rw [← (ht i).length,← (ht i).send,← (ht i).out]
    exact hM i hi
  · rw [← (ht b₀).send,← (ht b₀).length]
    exact hB hi
  · rw [← (ht 0).length]
    exact ((he 0).named (hstem 0 hp) hn).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (send_length _) _))

/-- Forecast roots have no outgoing contact. The incoming edge and
every earlier edge have depth bounded by the sum of the mode lengths. -/
theorem fore_arcs
    (hm : ∀ i, (ms i).Menu L x w p q (weights i))
    (hs : ∀ i, Supported x w (rows i))
    (ht : ∀ i, (ms i).Shape L x w (rows i))
    (he : ∀ i, i < Fin.last k →
      Route L x w (nodes i) (nodes (π i)) (rows i) (rows (π i)) (ports i))
    (hstem : ∀ i, i < Fin.last k → D4.demand (rows i).1)
    (hfore : (rows (Fin.last k)).1.ch = .fore) :
    (ms (Fin.last k)).m = 0 ∧
    (∀ i, i < Fin.last k → TimeGeo.Arc x w (L.block.Dc+1) (extPrice d)
      (ms i).m (ports i).depth p p (weights i) (weights (π i))
      (contact L x w (ports i) q q (weights i) (weights (π i)))) ∧
    (∀ j, ∑ i ∈ univ.filter (fun i => p i = j), weights (Fin.last k) i ≤ 1) ∧
    (∀ i, i < Fin.last k → (ports i).depth ≤ ∑ t, (ms t).m) := by
  have hf := (ht (Fin.last k)).ch.symm.trans hfore
  refine ⟨(ht _).fore_zero (hs _) hf,?_,(hm _).fore hf,?_⟩
  · intro i hi
    have hne : (rows i).1.ch ≠ .mat := by
      intro hmat
      have h := hstem i hi
      simp [D4.demand,hmat] at h
    have hlen : (ms i).sendLen = (ms i).m :=
      (ht i).send.symm.trans ((scalar_degree (hs i) hne).trans (ht i).length)
    rw [← hlen]
    exact Menu.arc_of_route hd hw (hm i) (hm _) (ht i) (ht _) (he i hi)
  · intro i hi
    refine ((ht (π i)).socket_depth ((ht _).route_fits (he i hi))).trans ?_
    exact single_le_sum (f := fun t => (ms t).m) (fun _ _ => Nat.zero_le _) (mem_univ (π i))

end Spine

/-- Transfer a bound on an arbitrary set of distinct forecast rows at one
pivot to the common carrier, without a multiplicity factor. -/
theorem Pool.fiber_le {B U : Finset (D4.Inc d)} (ht : ∀ u ∈ U, u.1.pos < x.t)
    {V : D4.Inc d → ℝ} (j : Fin x.t)
    (hb : ∀ S : Finset (D4.Inc d), (∀ u ∈ S, u ∈ B ∧ u.1.pos = j.val) →
      ∑ u ∈ S, V u ≤ 1) :
    ∑ i ∈ univ.filter (fun i : ↥U => Pool.pivot x U ht i = j),
      (if i.val ∈ B then V i.val else 0) ≤ 1 := by
  let S := (univ.filter (fun i : ↥U => Pool.pivot x U ht i = j)).filter (fun i => i.val ∈ B)
  rw [← sum_filter]
  change ∑ i ∈ S, V i.val ≤ 1
  have ha := hb (S.image Subtype.val) (by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hi,hB⟩ := mem_filter.mp hi
    exact ⟨hB,congrArg Fin.val (mem_filter.mp hi).2⟩)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at ha
  exact ha

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.Mode
end
