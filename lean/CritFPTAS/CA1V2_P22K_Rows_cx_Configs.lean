import CritFPTAS.CA1V2_P22K_Rows_cx_Menu

/-! # P22K. Independent choices and their simultaneous spelling -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe)
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
open scoped Classical
variable {n : ℕ} {b : Trial} {D : Finset (Des L p x)}
  {k : Fin x.t} {u : Trace.Base L p x}

def atoms (w : Word d x.t) (n : ℕ) (b : Trial) (j : Des L p x) : Finset (Atom L p x) :=
  ((((D11.probes L p x).toList.flatMap fun a => (D11.modes (trialKind b)).flatMap fun m =>
    (List.range n).map fun i => (⟨j,a,m,i⟩ : Atom L p x))).toFinset).filter fun z => z.allowed w n b

@[simp] theorem mem_atoms {j : Des L p x} {z : Atom L p x} :
    z ∈ atoms w n b j ↔ z.j = j ∧ z.allowed w n b := by
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h₁)
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨rfl,h₂⟩
  · rintro ⟨rfl,h⟩
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨z.a,mem_toList.mpr h.2.1,List.mem_flatMap.mpr ⟨z.mode,h.1,List.mem_map.mpr
        ⟨z.i,List.mem_range.mpr (by have := h.2.2.2.1; omega),rfl⟩⟩⟩),h⟩

abbrev Config (L : Plan d) (p : Par) (x : Instc d) := Des L p x → Option (Atom L p x)

def options (w : Word d x.t) (n : ℕ) (b : Trial) (D : Finset (Des L p x)) (j : Des L p x) :=
  if j ∈ D then Finset.insertNone (atoms w n b j) else {none}

def configs (w : Word d x.t) (n : ℕ) (b : Trial) (D : Finset (Des L p x)) :
    Finset (Config L p x) := Fintype.piFinset (options w n b D)

def Fits (w : Word d x.t) (n : ℕ) (b : Trial) (D : Finset (Des L p x)) (zs : List (Atom L p x)) :=
  (zs.map Atom.j).Nodup ∧ ∀ z ∈ zs, z.j ∈ D ∧ z.allowed w n b

def pick (zs : List (Atom L p x)) : Config L p x :=
  fun j => zs.find? fun z => decide (z.j = j)

variable {zs ys : List (Atom L p x)} {f : Config L p x}

theorem mem_configs :
    f ∈ configs w n b D ↔ ∀ j z, f j = some z → z.j = j ∧ j ∈ D ∧ z.allowed w n b := by
  rw [configs,Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  by_cases hj : j ∈ D <;> cases he : f j <;> simp [options,hj]

theorem pick_some {j : Des L p x} {z : Atom L p x} (h : pick zs j = some z) :
    z.j = j ∧ z ∈ zs :=
  by
    unfold pick at h
    have he := List.find?_some h
    exact ⟨of_decide_eq_true he,List.mem_of_find?_eq_some h⟩

theorem pick_iff (hn : (zs.map Atom.j).Nodup) (j : Des L p x) (z : Atom L p x) :
    pick zs j = some z ↔ z.j = j ∧ z ∈ zs := by
  refine ⟨pick_some,?_⟩
  rintro ⟨rfl,hz⟩
  cases he : pick zs z.j with
  | none =>
    have := List.find?_eq_none.mp he z hz
    simp at this
  | some y =>
    obtain ⟨hy,hym⟩ := pick_some he
    exact congrArg some (List.inj_on_of_nodup_map hn hym hz hy)

theorem pick_mem (h : Fits w n b D zs) : pick zs ∈ configs w n b D := by
  apply mem_configs.mpr
  intro j z hz
  obtain ⟨rfl,hz'⟩ := pick_some hz
  exact ⟨rfl,h.2 z hz'⟩

theorem perm_of_pick (h : Fits w n b D zs) (h' : Fits w n b D ys)
    (he : pick zs = pick ys) : zs.Perm ys := by
  apply List.perm_ext_iff_of_nodup (List.Nodup.of_map _ h.1) (List.Nodup.of_map _ h'.1) |>.mpr
  intro z
  simpa using ((pick_iff h.1 z.j z).symm.trans
    ((congrArg (fun g : Config L p x => g z.j = some z) he).to_iff.trans (pick_iff h'.1 z.j z)))

theorem Fits.perm (h : Fits w n b D zs) (hp : zs.Perm ys) : Fits w n b D ys ∧
    pick zs = pick ys := by
  have hh : Fits w n b D ys := ⟨(hp.map _).nodup_iff.mp h.1,fun z hz => h.2 z (hp.symm.subset hz)⟩
  refine ⟨hh,?_⟩
  funext j
  apply Option.ext
  intro z
  rw [pick_iff h.1,pick_iff hh.1,hp.mem_iff]

theorem represent (hf : f ∈ configs w n b D) :
    ∃ zs, Fits w n b D zs ∧ pick zs = f := by
  let zs := D.toList.filterMap f
  have H := mem_configs.mp hf
  have sub (z) (hz : z ∈ zs) : f z.j = some z ∧ z.j ∈ D ∧ z.allowed w n b := by
    obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hz
    rw [(H _ _ he).1]
    exact ⟨he,(H _ _ he).2⟩
  have hn : (zs.map Atom.j).Nodup := by
    have e : zs.map Atom.j = D.toList.filter fun j => (f j).isSome := by
      unfold zs
      generalize D.toList = l
      induction l with
      | nil => rfl
      | cons j l ih =>
        cases he : f j with
        | none => simp [he,ih]
        | some z => simp [he,ih,(H j z he).1]
    rw [e]
    exact (nodup_toList _).filter _
  refine ⟨zs,⟨hn, fun z hz => (sub z hz).2⟩,?_⟩
  funext j
  apply Option.ext
  intro z
  rw [pick_iff hn]
  constructor
  · rintro ⟨rfl,hz⟩
    exact (sub z hz).1
  · intro h
    exact ⟨(H _ _ h).1,List.mem_filterMap.mpr ⟨j,mem_toList.mpr (H _ _ h).2.1,h⟩⟩

theorem sorted_map {α β : Type} [DecidableEq β] (l : List α) (g : α → β)
    (hn : (l.map g).Nodup) :
    ∃ l' : List α, (l.map g).toFinset.toList = l'.map g ∧ l'.Perm l := by
  change Relation.Comp (fun a b => a = List.map g b) List.Perm (l.map g).toFinset.toList l
  rw [List.eq_map_comp_perm]
  exact List.toFinset_toList hn

/-- A configuration fits if its cost including separators fits. The cost
is invariant under permutation of the list used to display it. -/
def Affordable (w : Word d x.t) (n : ℕ) (b : Trial) (D : Finset (Des L p x))
    (f : Config L p x) : Prop :=
  ∀ ts, Fits w n b D ts → pick ts = f →
    (List.intercalate [Fin.last (d+1)] (ts.map (Atom.word w n))).length ≤ cutL p.CQ x.n x.s

theorem length_interleave (l : List (Code d)) :
    (List.intercalate [Fin.last (d+1)] l).length =
      (l.map List.length).sum + (l.length - 1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : l = []
    · simp [h]
    rw [List.intercalate_cons_of_ne_nil h,List.length_append,List.length_append,ih,
      List.length_singleton,List.map_cons,List.sum_cons,List.length_cons]
    have := List.length_pos_of_ne_nil h
    omega

theorem affordable_empty : Affordable w n b D (fun _ => none) := by
  intro ts ht hp
  have he : ts = [] := by
    by_contra hn
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ hn
    have := (pick_iff ht.1 z.j z).mpr ⟨rfl,hz⟩
    rw [hp] at this
    contradiction
  simp [he]

theorem affordable_of_label {a : Label p x} (h : Fits w n b D zs)
    (hc : Encodes w n b (List.ofFn a.2) zs) : Affordable w n b D (pick zs) := by
  intro ts ht hp
  have he := (perm_of_pick ht h hp).map (Atom.word w n)
  rw [length_interleave,(he.map List.length).sum_eq,he.length_eq,← length_interleave,hc.2.1,
    ← hc.1.2.2.2,List.length_ofFn]
  exact Nat.le_of_lt_succ a.1.isLt

theorem encode_available (hw : x.P.live w) (h₁ : AV1 w u D)
    (h₂ : Affordable w (D10.time k b) b D f)
    (hf : f ∈ configs w (D10.time k b) b D) (hne : f ≠ fun _ => none) :
    ∃ (a : Label p x) (ys : List (Atom L p x)), Fits w (D10.time k b) b D ys ∧
      pick ys = f ∧ Encodes w (D10.time k b) b (List.ofFn a.2) ys := by
  let n := D10.time k b
  obtain ⟨zs,hz,rfl⟩ := represent hf
  have hword (z) (hm : z ∈ zs) :
      z.code w n = some (z.word w n) ∧ z.word w n ≠ [] ∧ Fin.last (d+1) ∉ z.word w n := by
    obtain ⟨t,ht,ht',ht'',_⟩ := h₁ k b z (hz.2 z hm).1 (hz.2 z hm).2
    simp only [Atom.word,n,ht,Option.getD_some]
    exact ⟨trivial,ht',ht''⟩
  have hn : (zs.map (Atom.word w n)).Nodup := by
    apply List.Nodup.map_on _ (List.Nodup.of_map _ hz.1)
    intro z hm y hy he
    apply atom_inj hw (Reports.time_le x k b) (hz.2 z hm).2 (hz.2 y hy).2 (hword z hm).1
    rw [he]
    exact (hword y hy).1
  obtain ⟨ys,he,hp⟩ := sorted_map zs _ hn
  obtain ⟨hy,hy'⟩ := hz.perm hp.symm
  let cs := ys.map (Atom.word w n)
  have hn' : cs ≠ [] := by
    intro hc
    have : ys = [] := List.map_eq_nil_iff.mp hc
    exact hne (by rw [hy',this]; rfl)
  have hm (t) (ht : t ∈ cs) : t ≠ [] ∧ Fin.last (d+1) ∉ t := by
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp ht
    exact (hword z (hp.subset hz')).2
  let s := List.intercalate [Fin.last (d+1)] cs
  have hs : D11.pieces s = cs := List.splitOn_intercalate _ (fun t ht => (hm t ht).2) hn'
  have hl : s.length ≤ cutL p.CQ x.n x.s := h₂ ys hy hy'.symm
  let a : Label p x := ⟨⟨s.length,Nat.lt_succ_of_le hl⟩,s.get⟩
  have ha : List.ofFn a.2 = s := List.ofFn_get _
  refine ⟨a,ys,hy,hy'.symm,?_⟩
  rw [ha]
  refine ⟨?_,hs.symm,fun z h => ⟨(hy.2 z h).2,(hword z (hp.subset h)).1⟩⟩
  unfold D11.canonical
  dsimp only
  rw [hs]
  refine ⟨hn',fun h => (hm _ h).1 rfl,?_,rfl⟩
  unfold cs
  rw [List.toFinset_eq_of_perm _ _ (hp.map _),he]

theorem encode (hw : x.P.live w) (h₁ : AV1 w u D) (h₂ : AV2 w D)
    (hf : f ∈ configs w (D10.time k b) b D) (hne : f ≠ fun _ => none) :
    ∃ (a : Label p x) (ys : List (Atom L p x)), Fits w (D10.time k b) b D ys ∧
      pick ys = f ∧ Encodes w (D10.time k b) b (List.ofFn a.2) ys :=
  encode_available hw h₁ (fun ys h _ => h₂ k b ys h.2 h.1) hf hne

theorem enc_label {a a' : Label p x}
    (h : Fits w n b D zs) (h' : Fits w n b D ys)
    (he : pick zs = pick ys)
    (hc : Encodes w n b (List.ofFn a.2) zs)
    (hc' : Encodes w n b (List.ofFn a'.2) ys) : a = a' := by
  have hp := (perm_of_pick h h' he).map (Atom.word w n)
  rw [hc.2.1,hc'.2.1] at hp
  have he' := List.toFinset_eq_of_perm _ _ hp
  apply A2.label_inj
  exact hc.1.2.2.2.trans ((congrArg (List.intercalate [Fin.last (d+1)])
    (hc.1.2.2.1.trans ((congrArg Finset.toList he').trans hc'.1.2.2.1.symm))).trans
      hc'.1.2.2.2.symm)

end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
