import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Fibre

/-!
# P21. Uniqueness and admissibility across cuts

For the separated lists the position of the gap is recoverable from the
two record lists. This prevents double counting even when the block lists
are allowed to vary.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Extraction
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4 Transport Transport.Triple
open CritFPTAS.CA1V2J.P21.Path Slice
open private P12.restrict_inj from CritFPTAS.CA1V2_P12_Group
open private Transport.Triple.nodup from CritFPTAS.CA1V2_P21_Transport
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {U V U' V' : List (Block d)} {B B' : Block d} {a b : Replay d x.t}
  {s s' : Triple d x.t} {I : Part d x.t}

theorem separate_unbanned (u : Separate L p x w U B V) (n : Name L p x)
    (he : D7.project (D6.Grid L p x) u.2.val.mid = n.val) :
    ¬ ban L p x w u.2.val.rest n := by
  let s := u.2.val
  have hr : Ready L x w s := u.2.property.2.1
  have hmid : s.mid ∈ s.all := by simp [Triple.all]
  have hne : s.mid ∉ s.rest :=
    (List.nodup_cons.mp (List.nodup_middle.mp (Transport.Triple.nodup hr.1))).1
  have hw := hr.1.1 _ hmid
  have hn := ne_wall_of_implicitShape hr.2.1
  have hp : n.val.key.padPos = s.mid.recd.base.pad L.block.toV1 := by
    rw [← he]
    exact (IRec2.pad_eq_key (D6.Grid L p x) s.mid.recd (hw.1.2.1.resolve_right hn)).symm
  rintro (ho|⟨J,hJ,hf⟩)
  · rw [hp] at ho
    have h := hw.2.2
    rw [if_neg hn] at h
    exact ho h
  have hsub : s.rest.Sublist s.all :=
    ((List.Sublist.refl s.after).cons s.mid).append_left s.before
  have hj := hsub.subset hJ
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmid
  obtain ⟨j,hj'⟩ := List.mem_iff_get.mp hj
  have hij : i ≠ j := by
    rintro rfl
    exact hne ((hj'.symm.trans hi) ▸ hJ)
  rcases hf with h|h|h
  · rw [hp,← hi,← hj'] at h
    exact h (hr.1.2.2.1 i (mem_univ _) j (mem_univ _) hij)
  · change ¬ Disjoint n.val.key.markSet J.recd.base.forb at h
    have hk : n.val = D7.project (D6.Grid L p x) s.mid := he.symm
    rw [hk,← hi,← hj'] at h
    exact h (hr.1.2.2.2.1 j (mem_univ _) i (mem_univ _))
  · rw [← he] at h
    exact hr.2.2 J hj h

private theorem shape_rest (h : Pair L p x w a b U B V s)
    (hf : Gap.Fits L.block.g (permanents x.P w) U B V) :
    (∀ I ∈ s.before, I.recd.base.last + L.block.g < s.mid.recd.base.first) ∧
    (∀ I ∈ s.after, s.mid.recd.base.last + L.block.g < I.recd.base.first) := by
  obtain ⟨hm,hm',_⟩ := shape (c := [s.mid]) h.2.2.2 List.mem_cons_self h.1.2.1
  rw [hm,hm']
  constructor
  · intro I hi
    have hh : I.hist ∈ U.map (restrictTo L.block.g p.R a) := h.1.1 ▸ List.mem_map_of_mem hi
    obtain ⟨C,hC,he⟩ := List.mem_map.mp hh
    rw [(shape h.2.2.1 (List.mem_append_left _ hi) he.symm).2.1]
    exact hf.2.1 _ hC
  · intro I hi
    have hh : I.hist ∈ V.map (restrictTo L.block.g p.R a) := h.1.2.2 ▸ List.mem_map_of_mem hi
    obtain ⟨C,hC,he⟩ := List.mem_map.mp hh
    rw [(shape h.2.2.1 (List.mem_append_right _ hi) he.symm).1]
    exact hf.2.2 _ hC

private theorem before_filter (h : Pair L p x w a b U B V s)
    (hf : Gap.Fits L.block.g (permanents x.P w) U B V) :
    s.before = s.rest.filter (fun I => decide (I.recd.base.last < s.mid.recd.base.first)) := by
  obtain ⟨hl,hr⟩ := shape_rest h hf
  have ht (I) (hi : I ∈ s.all) := (h.2.1.1.1 _ hi).1.2.2.1
  have hm := ht s.mid (by simp [Triple.all])
  rw [Triple.rest,List.filter_append]
  have he : s.after.filter (fun I => decide (I.recd.base.last < s.mid.recd.base.first)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro I hi
    have := hr _ hi
    have ht' := ht _ (by exact List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    simp only [decide_eq_true_eq]
    omega
  rw [he,List.append_nil]
  symm
  apply List.filter_eq_self.mpr
  intro I hi
  exact decide_eq_true (lt_of_le_of_lt (Nat.le_add_right _ _) (hl _ hi))

theorem separate_unique (h : Pair L p x w a b U B V s) (h' : Pair L p x w a b U' B' V' s')
    (hf : Gap.Fits L.block.g (permanents x.P w) U B V)
    (hf' : Gap.Fits L.block.g (permanents x.P w) U' B' V')
    (he : s.rest = s'.rest) (hm : s.mid = s'.mid) :
    U = U' ∧ B = B' ∧ V = V' ∧ s = s' := by
  have hl : s.before = s'.before := by
    rw [before_filter h hf,before_filter h' hf',he,hm]
  have hr : s.after = s'.after := (List.append_inj he (congrArg List.length hl)).2
  have hs : s = s' := by cases s; cases s'; congr
  subst s'
  have hi := P12.restrict_inj L.block.g p.R a
  exact ⟨List.map_injective_iff.mpr hi (h.1.1.symm.trans h'.1.1),
    P12.restrict_inj L.block.g p.R b (h.1.2.1.symm.trans h'.1.2.1),
    List.map_injective_iff.mpr hi (h.1.2.2.symm.trans h'.1.2.2),rfl⟩

theorem grades {u v : Replay d x.t} (h : s' = s.move u v) :
    D8.uGrade s.all = D8.uGrade s'.rest + s'.mid.intrinsic ∧
    D8.zGrade s.all = D8.zGrade s'.rest + s'.mid.cost := by
  subst s'
  simp only [D8.uGrade,D8.zGrade,Triple.all,Triple.rest,Triple.move,List.map_append,
    List.map_map,List.map_cons,List.sum_append,List.sum_cons,Function.comp_def,part]
  constructor <;> ac_rfl

structure Position (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) where
  left : List (Block d)
  mid : Block d
  right : List (Block d)
  free : D4.kind mid.terminal ≠ .wall
  gap : Gap.Fits L.block.g (permanents x.P w) left mid right

abbrev Input (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) :=
  Σ q : Position L p x w, Joint L p x w q.left q.mid q.right

abbrev Output (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) :=
  Σ q : Position L p x w, Separate L p x w q.left q.mid q.right

def erase (u : Output L p x w) : Occurrence.Tag d x.t × (Path.Index d x.t × Part d x.t) :=
  ((u.2.1.1.val,u.2.2.val.rest),(u.2.1.2.val,u.2.2.val.mid))

theorem erase_inj : Function.Injective (erase (L := L) (p := p) (x := x) (w := w)) := by
  rintro ⟨⟨U,B,V,hk,hf⟩,⟨⟨i,j⟩,⟨s,h⟩⟩⟩ ⟨⟨U',B',V',hk',hf'⟩,⟨⟨i',j'⟩,⟨s',h'⟩⟩⟩ he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  obtain ⟨hi,hr⟩ := Prod.mk.inj h₁
  obtain ⟨hj,hm⟩ := Prod.mk.inj h₂
  change i.val = i'.val at hi
  change j.val = j'.val at hj
  change Pair L p x w (replayAt L p x (permanents x.P w) i.val)
    (replayAt L p x ∅ j.val) U B V s at h
  change Pair L p x w (replayAt L p x (permanents x.P w) i'.val)
    (replayAt L p x ∅ j'.val) U' B' V' s' at h'
  rw [← hi,← hj] at h'
  obtain ⟨rfl,rfl,rfl,rfl⟩ := separate_unique h h' hf hf' hr hm
  have hi' : i = i' := Subtype.ext hi
  have hj' : j = j' := Subtype.ext hj
  subst i' j'
  rfl

theorem factor_all (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t) :
    let P := permanents x.P w
    ∃ e : Input L p x w ≃ Output L p x w, ∀ i,
      (e i).1 = i.1 ∧ Slice.Cut L p x P i.1.mid i.2.1.val (e i).2.1.1.val (e i).2.1.2.val ∧
      (e i).2.2.val = i.2.2.val.move (replayAt L p x P (e i).2.1.1.val)
        (replayAt L p x ∅ (e i).2.1.2.val) := by
  choose e he using fun q : Position L p x w => Triple.factor hd hr hg q.free q.gap
  exact ⟨Equiv.sigmaCongrRight e,fun i => ⟨rfl,he i.1 i.2⟩⟩


private theorem marked_unique (h : Ready L x w s) (he : s.all = s'.all)
    (hm : s.mid.recd.base.tmark = s'.mid.recd.base.tmark) : s = s' := by
  have hv := h.1
  have nd := Transport.Triple.nodup hv
  have nd' : s'.all.Nodup := he ▸ nd
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hu,_⟩ := hv
  have hmid : s.mid = s'.mid := by
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (show s.mid ∈ s.all by simp [Triple.all])
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp (show s'.mid ∈ s.all by rw [he]; simp [Triple.all])
    have hij := hu i (mem_univ _) j (mem_univ _) (by
      change (s.all.get i).recd.base.tmark = (s.all.get j).recd.base.tmark
      rw [hi,hj,hm])
    exact hi.symm.trans ((congrArg _ hij).trans hj)
  have h₁ : s.mid ∉ s.before := fun h =>
    (List.nodup_cons.mp (List.nodup_middle.mp nd)).1 (List.mem_append_left _ h)
  have h₂ : s'.mid ∉ s'.before := fun h =>
    (List.nodup_cons.mp (List.nodup_middle.mp nd')).1 (List.mem_append_left _ h)
  have hl : s.before = s'.before := by
    rcases List.append_eq_append_iff.mp he with ⟨_|⟨b,bs⟩,hb,hh⟩|⟨_|⟨b,bs⟩,hb,hh⟩
    · simpa using hb.symm
    · apply (h₂ _).elim
      rw [hb,← hmid,(List.cons.inj hh).1]
      simp
    · simpa using hb
    · apply (h₁ _).elim
      rw [hb,hmid,(List.cons.inj hh).1]
      simp
  have hr : s.after = s'.after :=
    (List.cons.inj (List.append_inj he (congrArg List.length hl)).2).2
  cases s; cases s'; congr

def original (i : Input L p x w) : Occurrence.Tag d x.t := (i.2.1.val,i.2.2.val.all)

theorem original_inj {i j : Input L p x w} (he : original i = original j)
    (hm : D7.project (D6.Grid L p x) i.2.2.val.mid =
      D7.project (D6.Grid L p x) j.2.2.val.mid) : i = j := by
  rcases i with ⟨⟨U,B,V,_,_⟩,⟨i,⟨s,h⟩⟩⟩
  rcases j with ⟨⟨U',B',V',_,_⟩,⟨j,⟨s',h'⟩⟩⟩
  obtain ⟨hi,hr⟩ := Prod.mk.inj he
  change i.val = j.val at hi
  have eq : s = s' := marked_unique h.2.1 hr (congrArg (fun n => n.key.site) hm)
  change Triple.Full L p x w (replayAt L p x (permanents x.P w) j.val) U' B' V' s' at h'
  rw [← hi,← eq] at h'
  obtain ⟨rfl,rfl,rfl⟩ := unique h.1 h'.1
  have hij : i = j := Subtype.ext hi
  subst j s'
  rfl

abbrev Marked (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (n : Name L p x) :=
  {i : Input L p x w // D8.zGrade i.2.2.val.all ≤ H p x ∧
    D7.project (D6.Grid L p x) i.2.2.val.mid = n.val}

abbrev Admissible (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (n : Name L p x) :=
  {z : Occurrence.Tag d x.t × (Path.Index d x.t × Part d x.t) //
    z.1 ∈ Occurrence.placed L p x w ∧ z.2 ∈ Occurrence.localPositions L p x n ∧
    ¬ ban L p x w z.1.2 n ∧ D8.zGrade z.1.2 + z.2.2.cost ≤ H p x}

section Plan
variable {m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- A single cut has the correct fibre, height and exclusion test. -/
theorem eligible (hx : OK (L₀).K ε p x) {w : Word d x.t} (hw : x.P.live w)
    {n : Name L₀ p x} (i : Marked L₀ p x w n) (z : Output L₀ p x w)
    (hq : z.1 = i.val.1)
    (hm : z.2.2.val = i.val.2.2.val.move
      (replayAt L₀ p x (permanents x.P w) z.2.1.1.val) (replayAt L₀ p x ∅ z.2.1.2.val)) :
    (erase z).2 ∈ Occurrence.localPositions L₀ p x n ∧
    ¬ ban L₀ p x w (erase z).1.2 n ∧
    D8.zGrade (erase z).1.2 + (erase z).2.2.cost ≤ H p x := by
  rcases i with ⟨⟨q,i⟩,hz,hn⟩
  rcases z with ⟨q',z⟩
  change q' = q at hq
  subst q'
  obtain ⟨n',hn',hf⟩ := Fibre.admitted hd Q ε h p x hx hw i z hm hz
  have he : n' = n := Subtype.ext (hn'.symm.trans hn)
  subst n'
  refine ⟨hf,separate_unbanned z n ?_,(grades hm).2.ge.trans hz⟩
  change z.2.val = i.2.val.move _ _ at hm
  rw [hm]
  exact hn

end Plan

end CritFPTAS.CA1V2J.P21.Extraction
end
