import CritFPTAS.CA1V2_P16K3_ArrowDart
import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry

/-! Both endpoints of an active matrix contact lie in the capped
columns of the same dart. Shortening a pinned path to its first visit
of its endpoint preserves the unshifted geometry. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P16K2Skeptic.DartCX P22.K.A2.CX ConcreteC
open ConcreteCA1.L (CmT)
open private P25.altAgy.RowsZ4Bounds.arms_leg_len_le
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I J : Part d x.t} {q f : D4.Inc d}
  {u v : CanonPart d x.t}

theorem Context.row_shape (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (ht : q.1.ch ≠ .stop) :
    ∃ wd name s q₀, q₀ ∈ D4.atSlot L x w wd q.1.pos name s ∧ S3w.Same q₀ q := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := hc.frame_of hI hq
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨h₀,_⟩ | ⟨wd,name,s,hu,_⟩
  · exact (ht (hs.ch.trans h₀)).elim
  exact ⟨wd,name,s,q₀,by rw [hs.pos]; exact hu,hs⟩

theorem Context.label_data (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) :
    G9.ShortSpec x q.1 ∧ ∃ s, Geo.LegShape x w q.1.pos s q.1 := by
  obtain ⟨wd,name,s,q₀,h₀,he⟩ := hc.row_shape hI hq (by intro e; simp [D4.short,e] at hs)
  have h₁ : D4.short q₀.1 = true := by unfold D4.short at hs ⊢; rwa [he.ch] at hs
  exact ⟨G9.ShortSpec.of_same he (G9.atSlot_spec h₀ h₁),s,
    Geo.LegShape.of_eq x w (Geo.atSlot_shape x w h₀).1 he.legs he.matIO he.ch⟩

theorem Context.leg_bound {s : Fin d} {pin : Bool} {A : List x.V}
    (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (ha : A ∈ D4.arms x w q.1.pos s pin) (hm : A.map vEnc ∈ q.1.legs) :
    A.length ≤ q.1.traj + 3 := by
  have hw := hc.wf I hI
  have he := hw.2.2.2.1 q.1 (List.of_mem_zip hq).1
  have hl := P25.altAgy.RowsZ4Bounds.arms_leg_len_le x w _ _ _ ha
  rw [List.length_map] at hl
  exact hl.trans (Nat.add_le_add_right
    ((P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hm).trans he.ge) _)

theorem Context.main_mem (hc : Context L p x w c) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) : D4.mainLeg q.1 ∈ q.1.legs := by
  have hlen := (hc.label_data hI hq hs).1.1
  unfold D4.mainLeg
  cases h : q.1.legs with
  | nil => simp [h] at hlen
  | cons => simp

theorem Context.leg_cap (hd : 2 ≤ d) (η : D6.Sample L p x) (hc : Context L p x w c)
    (hM : 1 ≤ L.M) (ho : isOpt L p x c) (hJ : J ∈ c)
    (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    (Y : List ℕ) (hy : Y = D4.mainLeg f.1 ∨ Y = D4.testLeg f.1)
    (hne : unitFixedRow L p x w hd η (J.recd, f) ≠ 0) :
    f.1.pos ≤ x.t ∧ ((Y.length - 3 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm f.1.pos := by
  have hs : D4.short f.1 = true := by simp [D4.short,hmat]
  obtain ⟨_,s,hsh⟩ := hc.label_data hJ hf hs
  have hleg : Y ∈ f.1.legs := by
    rcases hy with rfl|rfl
    · exact hc.main_mem hJ hf hs
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact hc.main_mem hJ hf hs
  have ht : Y.length - 3 ≤ D4.lowRange L f.1 := by
    obtain ⟨pin,A,hA,he⟩ := hsh.legs _ hleg
    rw [he] at hleg ⊢
    have hlen := hc.leg_bound hJ hf hA hleg
    rw [List.length_map]
    unfold D4.lowRange SCStops.Ng
    let N := 1 + SCStops.gOf 3 (f.1.traj + (f.1.alt.map Prod.fst).getD 0)
    have hn : A.length - 3 ≤ N := by unfold N SCStops.gOf; omega
    exact hn.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _))
  have hdec := hc.decorate (List.ne_nil_of_mem hJ)
  obtain ⟨s',hslot,_⟩ := matrix_label hdec hJ hf hmat
  have hz := (ho J hJ).2.2.2 f hf
  cases hi : D6.index x J.recd f with
  | none => simp [unitFixedRow,hi] at hne
  | some idx =>
    obtain ⟨hf',hR⟩ := S1.physical_index (x := x) (w := w) (unnamed ho hJ hf) hslot hi
    constructor
    · cases idx with
      | inl idx => contradiction
      | inr idx =>
        simp only [D6.physical,Option.some.injEq,Prod.mk.injEq] at hf'
        have hh : idx.1.val = f.1.pos := hf'.1
        rw [← hh]
        exact Nat.le_of_lt_succ idx.1.isLt
    let rp := D6.actual x w L (D6.observed x L p η).status
    have hp : rp.F.pos idx = f.1.pos := by
      change ((D6.physical x w idx).map Prod.fst).getD idx.st = _
      rw [hf']
      rfl
    have hbefore : unitBefore L p x w η J.recd f.1 idx ≠ 0 := by
      intro he
      exact hne (by simp [unitFixedRow,hi,hz,he])
    by_contra! hlt
    let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm f.1.pos
    let S := (min (rp.F.R idx : ℕ∞) H).toNat
    let ρ := D6.cap x w L rp idx
    have hρ : (ρ : ℕ∞) ≤ H := by
      unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
      rw [hp]
      exact (ENat.natCast_toNat_le_self _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hS : (S : ℕ∞) ≤ H := (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
    have h₁ : ρ < Y.length - 3 := by exact_mod_cast hρ.trans_lt hlt
    have h₂ : S < Y.length - 3 := by exact_mod_cast hS.trans_lt hlt
    have zero (n : ℕ) (hn : n < Y.length - 3) : unitAtDepth L p x w η J.recd f.1 idx n none = 0 := by
      rcases hy with rfl|rfl
      · exact depth_zero η J.recd f.1 hmat f.2 idx n (by omega)
      exact test_zero η J.recd f.1 hmat hsh f.2 idx n hn
    have h1 := zero ρ h₁
    have h2 := zero S h₂
    apply hbefore
    simp only [unitBefore,hmat]
    split
    · split
      · exact h1
      · rfl
    · let g := SCStops.gOf 3 (f.1.traj + (f.1.alt.map Prod.fst).getD 0)
      let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
      let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
      exact u2_zero (fun n => unitAtDepth L p x w η J.recd f.1 idx n none)
        ρ S ℓ (D4.lowRange L f.1) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) h1 h2 f.1.term

theorem Context.test_path (hc : Context L p x w c) (hw : x.P.live w)
    (hJ : J ∈ c) (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    (hj : f.1.pos ≤ x.t) :
    ∃ B ∈ Walks.pfrom x.P.GS (D6.vertex x w f.1.pos),
      B.map vEnc <+: D4.testLeg f.1 ∧ lastSite x (D4.testLeg f.1) = B.getLast?.getD x.P.root := by
  have hs : D4.short f.1 = true := by simp [D4.short,hmat]
  have hm : D4.testLeg f.1 ∈ f.1.legs := by
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact hc.main_mem hJ hf hs
  obtain ⟨_,s,ha⟩ := hc.label_data hJ hf hs
  obtain ⟨pin,B,hB,he⟩ := ha.legs _ hm
  have hleg := leg_of_arm hw hj hB
  obtain ⟨k,hk,hnd,hke⟩ := hleg.simple_take
  refine ⟨B.take k, Walks.mem_pfrom.mpr ⟨?_,hnd,hleg.chain.take k⟩,?_,?_⟩
  · rw [List.head?_take, if_neg (by omega), hleg.head]
  · rw [he]
    exact (List.take_prefix k B).map _
  · rw [hke,he,lastSite,List.getLast?_map]
    cases B.getLast? <;> simp [vDec_vEnc]

theorem Context.port_key (hc : Context L p x w c) (hCm : L.Cm = CmT)
    (hJ : J ∈ c) (hf : f ∈ D4.rows J.recd) (hmat : f.1.ch = .mat)
    {Y : List ℕ} (hy : Y = D4.mainLeg f.1 ∨ Y = D4.testLeg f.1)
    {z : D8.Dart x} (hz : z ∈ SC.Cover.incTags x.P.GS (lastSite x Y))
    (hcap : f.1.pos ≤ x.t ∧ ((Y.length - 3 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm f.1.pos)
    {A : List x.V} (hA : A ∈ Walks.pfrom x.P.GS (D6.vertex x w f.1.pos))
    (hpref : A.map vEnc <+: Y) (hend : lastSite x Y = A.getLast?.getD x.P.root) :
    ∃ r ∈ range (Fintype.card x.V), (⟨f.1.pos,A⟩ : Key x) ∈ keys x w r ∧
      (⟨f.1.pos,A⟩ : Key x) ∈ inKeys x w r z := by
  obtain ⟨hhead,hnd,hch⟩ := Walks.mem_pfrom.mp hA
  have hj := mem_range.mpr (Nat.lt_succ_of_le hcap.1)
  have hlen := List.length_pos_iff.mpr (Walks.ne_nil_of_head hhead)
  have hmax := List.Nodup.length_le_card hnd
  have hl : A.length = A.length - 1 + 1 := by omega
  refine ⟨A.length - 1,mem_range.mpr (by omega),mem_sigma.mpr ⟨hj,mem_filter.mpr ⟨hA,hl⟩⟩,
    mem_biUnion.mpr ⟨A.getLast?.getD x.P.root,?_,mem_sigma.mpr ⟨?_,?_⟩⟩⟩
  · rw [hend] at hz
    simp only [mem_insert,mem_singleton]
    exact (mem_filter.mp hz).2.2.imp Eq.symm Eq.symm
  · refine mem_filter.mpr ⟨hj,?_⟩
    have hh := hpref.length_le
    rw [List.length_map] at hh
    rw [hCm] at hcap
    exact (ENat.natCast_le_natCast.mpr
      (by omega : A.length - 1 - 2 ≤ Y.length - 3)).trans hcap.2
  · refine (SCGeom.mem_armsTo _).mpr ⟨⟨hhead,hnd,hch,?_⟩,hl,?_⟩
    · intro _ heq
      obtain ⟨_,_,hsh⟩ := hc.label_data hJ hf (by simp [D4.short,hmat])
      have hfirst := P1b.earlier_first hsh hy
      have hl' : 1 < A.length := by
        by_contra! hn'
        rw [List.getElem?_eq_none hn'] at heq
        contradiction
      have hlen' : 1 < (A.map vEnc).length := by simpa
      have hno := hfirst.resolve_left (not_le.mpr (hlen'.trans_le hpref.length_le))
      apply hno
      obtain ⟨l,h⟩ := hpref
      rw [← h, List.getElem?_append_left hlen', List.getElem?_map, heq]
      rfl
    · rw [List.getLast?_eq_some_getLast (Walks.ne_nil_of_head hhead)]
      rfl

/-- Simultaneous eligible column keys and the directed meeting of their
two simple paths. Only these two rows need to have nonzero coefficients. -/
theorem Context.contact_keys (hd : 2 ≤ d) (η : D6.Sample L p x) (hc : Context L p x w c)
    (hM : 1 ≤ L.M) (hCm : L.Cm = CmT) (ho : isOpt L p x c) (hw : x.P.live w)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c)
    {z : D8.Dart x} {e : D4.Inc d} (hp : Parent u v)
    (hf : MatrixEnd u f) (he : MatrixEnd v e)
    (hq : outPort x e = z)
    (hnf : unitFixedRow L p x w hd η (u.core.recd, f) ≠ 0)
    (hne : unitFixedRow L p x w hd η (v.core.recd, e) ≠ 0) :
    ∃ r ∈ range (Fintype.card x.V), ∃ s ∈ range (Fintype.card x.V),
    ∃ a ∈ keys x w r, ∃ b ∈ keys x w s,
      a ∈ inKeys x w r z ∧ b ∈ inKeys x w s z ∧
      meeting x w (L.block.Dc + 1) a b ∧
      a.1 = e.1.pos ∧ b.1 = f.1.pos ∧
      D4.mainLeg e.1 = a.2.map vEnc ∧ b.2.map vEnc <+: D4.testLeg f.1 ∧
      lastSite x (D4.testLeg f.1) = b.2.getLast?.getD x.P.root := by
  obtain ⟨_,g,hg,_,hiq,hun,hta,htb⟩ := hc.matrix_link ho hu hv hp hf
  have hge := hc.end_unique ho hv hg he
  subst g
  rw [hiq,hq] at htb
  rw [hq] at hta
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hA := hc.leg_cap hd η hM ho hI he.1.1 he.2 (D4.mainLeg e.1) (Or.inl rfl) hne
  have hB := hc.leg_cap hd η hM ho hJ hf.1.1 hf.2 (D4.testLeg f.1) (Or.inr rfl) hnf
  obtain ⟨_,_,A,hA',hmain,_⟩ :=
    matrix_label (hc.decorate (List.ne_nil_of_mem hI)) hI he.1.1 he.2
  obtain ⟨h₁,h₂,h₃,_⟩ := P2cx.isArm hw hA.1 hA'
  have ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w e.1.pos) :=
    Walks.mem_pfrom.mpr ⟨h₁,h₂,h₃⟩
  have heq : lastSite x (D4.mainLeg e.1) = A.getLast?.getD x.P.root := by
    rw [hmain,lastSite,List.getLast?_map]
    cases A.getLast? <;> simp [vDec_vEnc]
  obtain ⟨B,hb,hpref,hl⟩ := hc.test_path hw hJ hf.1.1 hf.2 hB.1
  obtain ⟨r,hr,hka,hia⟩ := hc.port_key hCm hI he.1.1 he.2 (Y := D4.mainLeg e.1) (.inl rfl) hta hA ha
    (by rw [hmain]) heq
  obtain ⟨s,hs,hkb,hib⟩ := hc.port_key hCm hJ hf.1.1 hf.2 (Y := D4.testLeg f.1) (.inr rfl) htb hB hb hpref hl
  refine ⟨r,hr,s,hs,_,hka,_,hkb,hia,hib,?_,rfl,rfl,hmain,hpref,hl⟩
  have hdis : x.P.GS.edist (lastSite x (D4.testLeg f.1)) (lastSite x (D4.mainLeg e.1)) ≤
      ((L.block.Dc+1 : ℕ) : ℕ∞) := (G9.incTags_edist htb hta).trans (by simp)
  rw [heq,hl] at hdis
  rw [hmain] at hun
  rcases hun with ⟨hlt,h⟩|⟨hlt,h⟩
  · exact Or.inr (genuine hw hlt hA.1 hb ha (earlier_prefix hpref (List.prefix_refl _) h) hdis)
  · rw [SimpleGraph.edist_comm] at hdis
    exact Or.inl (genuine hw hlt hB.1 ha hb (earlier_prefix (List.prefix_refl _) hpref h) hdis)


end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
