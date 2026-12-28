import CritFPTAS.CA1V2_P22K_FacRows_Rep

/-!
# CA-1 v2, P22K-A1_2, `FacRows`. Numerical depths of twin rows

Status report: `scratch/p7k-status/P22-FacRows.md`.

The K4 coefficients read the natural chain `D.J` of a slot only below the stop
(`P23.depth_mem`), so `D8.link` and `D8.heat` agree on slots with the same root, cut and chain
prefix (`link_agree`, `heat_agree`). The chain of the slot of a twin row is read on the region
of `Ctx` (`Sync.slot_J`), and the stop gap of a stopped row lies inside the pad
(`Ctx.gap_le`). Hence `D8.atDepth` agrees at the two indices for every depth and deformation
(`Sync.atDepth`). Also proved: the multiplier, the successor test and the vacancy factor.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.FR
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux
open D10 (Trial Code)
open Probe2Layout SC.Phi.K4 SC.Proj
open private P23.depth_mem from CritFPTAS.CA1V2_P23_Window
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ## Locality of the K4 coefficients in the natural chain -/

theorem k4_agree {n : ℕ} (K : PhiConst2) (hω : 0 ≤ K.omegaK4) (g : ℕ)
    {f f' : ℕ → Fin (n+1)} (h : ∀ k, k+2 ≤ g → f k = f' k) :
    k4a K.Lblk K.Bbuf K.omegaK4 g f = k4a K.Lblk K.Bbuf K.omegaK4 g f' ∧
    ∀ (T : PTree n) (st : Pos n → Prop),
      k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g T f st =
      k4case2 K.Lblk K.bblk K.Bbuf K.omegaK4 g T f' st := by
  let a := la K.Lblk (lamK K.omegaK4 g K.Bbuf)
  have hp (i : ℕ) (hi : i ≤ a) : chainPath f i = chainPath f' i := by
    apply List.map_congr_left
    exact fun k hk => h k (P23.depth_mem hω (lt_of_lt_of_le (List.mem_range.mp hk) hi))
  refine ⟨hp a le_rfl, ?_⟩
  intro T st
  have hm (k : ℕ) (hk : k ≤ a / K.Lblk) : k * K.Lblk ≤ a :=
    (Nat.mul_le_mul_right K.Lblk hk).trans (Nat.div_mul_le_self _ _)
  have hr : (∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f k) ↔
      ∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f' k :=
    exists_congr fun k => and_congr_right fun hk => by simp only [notRegAt, hp _ (hm k hk)]
  have he : (∃ j ≤ a, exitsAt T f j) ↔ ∃ j ≤ a, exitsAt T f' j :=
    exists_congr fun j => and_congr_right fun hj => by simp only [exitsAt, hp j hj]
  have hs : (∃ k ≤ a / K.Lblk, st (chainPath f (k * K.Lblk))) ↔
      ∃ k ≤ a / K.Lblk, st (chainPath f' (k * K.Lblk)) :=
    exists_congr fun k => and_congr_right fun hk => by rw [hp _ (hm k hk)]
  have h1 := or_congr hr he
  unfold k4case2
  dsimp only
  by_cases h0 : a = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0, if_neg h0]
    by_cases h2 : (∃ k ≤ a / K.Lblk, notRegAt K.Lblk K.bblk T f k) ∨ ∃ j ≤ a, exitsAt T f j
    · rw [if_pos h2, if_pos (h1.mp h2)]
    · rw [if_neg h2, if_neg (fun h' => h2 (h1.mpr h'))]
      by_cases h3 : ∃ k ≤ a / K.Lblk, st (chainPath f (k * K.Lblk))
      · rw [if_pos h3, if_pos (hs.mp h3)]
      · rw [if_neg h3, if_neg (fun h' => h3 (hs.mpr h'))]

section Slots
variable (x : Instc d) (K : PhiConst2) {D E : D8.SlotD x.V d} (hu : D.u = E.u) (hc : D.c = E.c)
include hu hc

theorem marks_eq (pins : D8.Mask d) (pm : D8.Dart x → Bool) :
    D8.marks x D pins pm = D8.marks x E pins pm := by
  funext γ
  simp only [D8.marks, D8.occEdgeD, D8.zVD, hu, hc]

theorem zVD_eq : D8.zVD D = D8.zVD E := by
  funext z
  simp only [D8.zVD, hu, hc]

omit hu in
theorem T0D_eq : D8.T0D D = D8.T0D E := by simp only [D8.T0D, hc]

omit hu in
theorem sigTD_eq (σ : Finset x.V) : D8.sigTD D σ = D8.sigTD E σ := by simp only [D8.sigTD, hc]

omit hu in
theorem layout_eq (s : D8.Deform d) : D8.layout x K D s = D8.layout x K E s := by
  cases s <;> simp only [D8.layout, D8.T0D, hc]

omit hu in
theorem terminals_eq (s : D8.Deform d) : D8.terminals x K D s = D8.terminals x K E s := by
  simp only [D8.terminals, layout_eq x K hc s, hc]

end Slots

theorem output_agree (L : Plan d) (p : Par) (x : Instc d) (η : Ω L p x) {r q : RowD}
    (hch : r.ch = q.ch) (hph : r.phase = q.phase) (hio : r.matIO = q.matIO) (hl : r.legs = q.legs)
    (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c) (pins : D8.Mask d) (z : Pos (d-1))
    (pm : D8.Dart x → Bool) (R : (D8.Dart x → Bool) → ℂ) :
    D8.output L p x η r D pins z pm R = D8.output L p x η q E pins z pm R := by
  have h1 : D8.output L p x η r D pins z pm R = D8.output L p x η r E pins z pm R := by
    rcases D with ⟨u, c, J⟩
    rcases E with ⟨u', c', J'⟩
    dsimp only at hu hc
    subst hu hc
    rfl
  rw [h1]
  unfold D8.output
  rw [hch, hph, hio, hl]


theorem link_agree (x : Instc d) (K : PhiConst2) (hω : 0 ≤ K.omegaK4)
    (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c)
    (s : D8.Deform d) (pm : D8.Dart x → Bool) (σ : Finset x.V) (g : ℕ)
    (h : ∀ k, k+2 ≤ g → D.J k = E.J k) :
    D8.link x K D s
      (D8.marks x D (D8.terminals x K D s ∪ D8.terminals x K D none) pm) σ g =
    D8.link x K E s
      (D8.marks x E (D8.terminals x K E s ∪ D8.terminals x K E none) pm) σ g := by
  obtain ⟨ha, hcse⟩ := k4_agree K hω g h
  rw [terminals_eq x K hc s, terminals_eq x K hc none, marks_eq x hu hc]
  unfold D8.link
  rw [T0D_eq x hc, sigTD_eq x hc, hu]
  cases s with
  | none => simp only [SCShort.z4UOrig, k4U, hcse, ha]
  | some sv => simp only [SCShort.z4U, hcse, ha]

theorem heat_agree (x : Instc d) (K : PhiConst2) (hω : 0 ≤ K.omegaK4)
    (D E : D8.SlotD x.V d) (hu : D.u = E.u) (hc : D.c = E.c)
    (s : D8.Deform d) (pins : D8.Mask d) (σ : Finset x.V) (g : Option ℕ) (z : Pos (d-1))
    (h : ∀ t ∈ g, ∀ k, k+2 ≤ t → D.J k = E.J k) :
    D8.heat x K D s pins σ g z = D8.heat x K E s pins σ g z := by
  funext pm
  unfold D8.heat
  rw [terminals_eq x K hc none, T0D_eq x hc, sigTD_eq x hc, hu]
  have hm : D8.marks x D (pins ∪ D8.terminals x K E none)
      (fun e => if e.2 = D8.zVD D z then false else pm e) =
      D8.marks x E (pins ∪ D8.terminals x K E none)
      (fun e => if e.2 = D8.zVD E z then false else pm e) := by
    have hz : D8.zVD D z = D8.zVD E z := by simp only [D8.zVD, hu, hc]
    rw [hz, marks_eq x hu hc]
  rw [hm]
  cases g with
  | none =>
    cases s <;> simp only [SCShort.z4KOrig, SCShort.z4K]
  | some g =>
    obtain ⟨ha, hcse⟩ := k4_agree K hω g (h g rfl)
    cases s <;> simp only [SCShort.z4KOrig, SCShort.z4K, k4C, hcse, ha]

/-! ## Row data of twin rows -/

namespace Ctx
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} (C : Ctx L p x a b I J k q r)
include C

theorem inPad : P16.altAgy.W2.InPad L I := by
  obtain ⟨z, hz, hzc⟩ := List.mem_map.mp ((P21.Occurrence.placed_map L p x a).symm ▸ C.placedA :
    C.A.parts ∈ (P21.Occurrence.placed L p x a).map Prod.snd)
  exact P16.altAgy.W2.inPad_of_placed C.hr C.hg
    (show (z.1, C.A.parts) ∈ P21.Occurrence.placed L p x a by rw [← hzc]; exact hz) C.hI

omit C in
private theorem beq_add (u v k : ℕ) : (u + k == v + k) = (u == v) := by
  by_cases h : u = v <;> simp [h]

theorem gap : D5.stopGap J.recd.base r.1.pos = D5.stopGap I.recd.base q.1.pos := by
  obtain ⟨-, -, hs, ht, -⟩ := C.baseEq
  have he : J.recd.base.strPiv.tail ++ [J.recd.base.tmark] =
      (I.recd.base.strPiv.tail ++ [I.recd.base.tmark]).map (· + k) := by
    rw [hs, ht, List.map_append]
    cases I.recd.base.strPiv <;> rfl
  unfold D5.stopGap
  rw [he, hs, C.pos, List.zip_map]
  simp only [List.find?_map]
  simp [Function.comp_def, Option.map_map, beq_add, Nat.add_sub_add_right]

theorem gap_le : q.1.pos + D5.stopGap I.recd.base q.1.pos ≤ I.recd.base.last + L.block.g - 1 := by
  have hu := (C.loc.rows q C.hq).2
  have hg := C.g1
  simp only [D5.stopGap]
  cases h : (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [I.recd.base.tmark])).find?
      (fun y => y.1 == q.1.pos) with
  | none => simp only [Option.map_none, Option.getD_none]; omega
  | some y =>
    have hm : y.2 ∈ I.recd.base.marks := by
      have hh := (List.of_mem_zip (List.mem_of_find?_eq_some h)).2
      rcases List.mem_append.mp hh with hh|hh
      · exact mem_insert_of_mem (List.mem_toFinset.mpr (List.tail_subset _ hh))
      · rw [List.mem_singleton.mp hh]; exact mem_insert_self _ _
    have hy := C.inPad.marks_sub _ hm
    simp only [IRec.pad, padIv, mem_Icc, ell0] at hy
    have hgg : L.block.toV1.g = L.block.g := rfl
    simp only [Option.map_some, Option.getD_some]
    omega

theorem successor : D8.successor x b r.1 = D8.successor x a q.1 := by
  have hpi := C.pos_in
  simp only [D8.successor, C.pos, C.slot, C.chron hpi.1 (by omega) C.pos_le]

theorem multiplier : D8.multiplier x b r = D8.multiplier x a q := by
  have hn : r.2.nm.isNone = q.2.nm.isNone := by rw [C.nm, Option.isNone_map]
  simp only [D8.multiplier, hn, C.successor]

theorem vacancy (η : Ω L p x) :
    D8.vacancy L p x b η r.1.pos = D8.vacancy L p x a η q.1.pos := by
  have hpi := C.pos_in
  simp only [D8.vacancy, C.pos, C.vtx hpi.1 (by omega)]

theorem mainLeg : D4.mainLeg r.1 = D4.mainLeg q.1 := by simp only [D4.mainLeg, C.legs]

theorem endpoint (K K' : Option ℕ → ℂ) (h0 : K none = K' none)
    (h1 : ∀ hh (ps : Bool), q.1.alt = some (hh, ps) → K (some hh) = K' (some hh)) :
    D8.endpoint x b r.1 K = D8.endpoint x a q.1 K' := by
  unfold D8.endpoint
  rw [C.alt, C.successor]
  cases hal : q.1.alt with
  | none => exact h0
  | some y =>
    obtain ⟨hh, ps⟩ := y
    simp only []
    rw [h1 hh ps hal, h0]

end Ctx

/-! ## The slots and the numerical depths -/

namespace Sync
variable {L : Plan d} {p : Par} {x : Instc d} {a b : Word d x.t} {I J : CA2.Part d x.t}
  {k : ℕ} {q r : D4.Inc d} {C : Ctx L p x a b I J k q r} {i j : D6.Index d x.t}
  (S : Sync C i j)
include S

theorem slot_u (n : ℕ) : (D8.slot x b j n).u = (D8.slot x a i n).u := S.org_v

theorem slot_c (n : ℕ) : (D8.slot x b j n).c = (D8.slot x a i n).c := by
  simp only [D8.slot, S.cut]

theorem chain_eq (c : SCCutsPre.Cut x.V (d-1+1)) (m : ℕ)
    (hm : origin x a i + 2 + m ≤ Ctx.HI L I q) :
    D8.chain c (D6.vertex x b) (origin x b j) m = D8.chain c (D6.vertex x a) (origin x a i) m := by
  have hl := S.org_in.1
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [D8.chain]
    rw [ih (by omega), S.moved, show origin x a i + k + 2 + m = origin x a i + 2 + m + k by omega,
      C.vtx (by omega) (by omega)]

theorem slot_J (n m : ℕ) (hm : origin x a i + 2 + m ≤ Ctx.HI L I q) :
    (D8.slot x b j n).J m = (D8.slot x a i n).J m := by
  have hl := S.org_in.1
  have hc := S.slot_c n
  simp only [D8.slot] at hc ⊢
  rw [hc]
  change D8.nextIdx _ (D6.vertex x b (origin x b j + 2 + m))
      (D8.chain _ (D6.vertex x b) (origin x b j) m) =
    D8.nextIdx _ (D6.vertex x a (origin x a i + 2 + m))
      (D8.chain _ (D6.vertex x a) (origin x a i) m)
  rw [S.chain_eq _ m (by omega), S.moved,
    show origin x a i + k + 2 + m = origin x a i + 2 + m + k by omega, C.vtx (by omega) hm]

/-- **Numerical depths of twin rows**, at every depth and deformation, given the stop gap
of the channel inside the region. -/
theorem atDepth (hω : 0 ≤ (D6.Grid L p x).omegaK4) (η : Ω L p x) (n : ℕ) (s : D8.Deform d) :
    D8.atDepth L p x b η J.recd r.1 j n s = D8.atDepth L p x a η I.recd q.1 i n s := by
  have hpi := C.pos_in
  have hor := S.ohi
  have hu := S.slot_u n
  have hc := S.slot_c n
  have hst := S.status η
  have hpm : D6.observed x L p η.1 = D6.observed x L p η.1 := rfl
  unfold D8.atDepth
  rw [C.ch]
  cases hch : q.1.ch with
  | fore =>
    simp only [C.vacancy η, S.depth, S.stat]
    cases s with
    | none => rfl
    | some sv =>
      simp only [D8.terminals, D8.layout, D8.T0D, D8.sigTD, hc, hst, marks_eq x hu hc]
  | stop =>
    rw [C.gap, hst]
    have hg := C.gap_le
    exact link_agree x _ hω _ _ hu hc s _ _ _ fun m hm => S.slot_J n m (by
      have := C.last_le_hi; omega)
  | phys | aux | mat =>
    have hT : D8.terminals x (D6.Grid L p x) (D8.slot x b j n) s =
        D8.terminals x (D6.Grid L p x) (D8.slot x a i n) s := by
      simp only [D8.terminals, D8.layout, D8.T0D, hc]
    have hN : SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x b j n) s) =
        SC.Proj.nodes (D8.layout x (D6.Grid L p x) (D8.slot x a i n) s) := by
      simp only [D8.layout, D8.T0D, hc]
    dsimp only
    rw [hN, hT, hst, C.mainLeg]
    refine sum_congr rfl fun z _ => ?_
    have ha : D8.arm x (D8.slot x b j n) z = D8.arm x (D8.slot x a i n) z := by
      simp only [D8.arm, hu, hc]
    rw [ha]
    split
    · apply C.endpoint
      · rw [output_agree L p x η C.ch C.phase C.matIO C.legs _ _ hu hc,
          heat_agree x _ hω _ _ hu hc s _ _ none z (fun t ht => by simp at ht)]
      · intro hh ps hal
        rw [output_agree L p x η C.ch C.phase C.matIO C.legs _ _ hu hc,
          heat_agree x _ hω _ _ hu hc s _ _ (some hh) z (fun t ht m hm => S.slot_J n m (by
            have h1 := C.alt_le_hi
            have h2 : t = hh := (Option.some.inj ht).symm
            have h3 : Ctx.altLen q = hh := by simp [Ctx.altLen, hal]
            omega))]
    · rfl

end Sync

end CritFPTAS.CA1V2J.P22.K.A1.P2.FR
end
