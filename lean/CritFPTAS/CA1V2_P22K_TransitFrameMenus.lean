import CritFPTAS.CA1V2_P22K_TransitClock
import CritFPTAS.CA1V2_P22K_FacReplay_cx
import CritFPTAS.CA1V2_P22_Caps
import CritFPTAS.CA1V2_P7K_S1_Frames
import CritFPTAS.CA1V2_P7K_S3w_Struct
/-! # Moving potential labels and rows through a supported report -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
open Finset AH AH.N ReadoutAsm CA2 SC.Phi P21 SC.Phi.N.lemmaB_inj_aux
open P7K
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d t : ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {v w : Word d x.t} {q : D11.Record L p x} {σ : Equiv.Perm ℕ}
  {I : Part d x.t} {r : RowD} {i j a b R : ℕ}


private theorem window_subset {ls : List RowD} {u : RowD} (hu : u ∈ ls) :
    u.suppWin ⊆ (ls.map RowD.suppWin).foldr (· ∪ ·) ∅ := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  induction ls with
  | nil => cases hu
  | cons y ys ih =>
    rcases List.mem_cons.mp hu with rfl|h
    · exact subset_union_left
    · exact (ih h).trans subset_union_right

/-- Data used from a report for an individual frame row. -/
structure RowInfo (L : Plan d) (x : Instc d) (v w : Word d x.t)
    (σ : Equiv.Perm ℕ) (I : Part d x.t) (r : RowD) : Prop where
  raw : Reports.raw x v r.pos = Reports.raw x w (σ r.pos)
  linear : σ r.pos + I.recd.base.first = σ I.recd.base.first + r.pos
  alt : ∀ j c, r.alt = some (j,c) → r.pos+j ≤ x.t → σ r.pos+j ≤ x.t
  cap : r.term = .z4 → ∀ R n : ℕ, n ≤ r.rho →
    (Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t r.pos ≤ n ↔
     Geo3.rhoN4 x.P.GS (D6.vertex x w) R L.Cm L.Cp x.t (σ r.pos) ≤ n)

theorem rowInfo_of_wired (P : Pass L p x v w q σ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hI : I ∈ q.parts)
    {u u' : D4.Inc d} (h : S3w.Same u u') (hu : u' ∈ D4.rows I.recd) :
    RowInfo L x v w σ I u.1 := by
  suffices RowInfo L x v w σ I u'.1 by
    obtain ⟨a,b,c,d'⟩ := this
    rw [h.pos] at a b
    rw [h.pos,h.alt] at c
    rw [h.pos,h.term,h.rho] at d'
    exact ⟨a,b,c,d'⟩
  have hpl := placement_of_records L p x P.record
  have hp := (coverLocal_of_placement L p x v hr hg hpl hI).rows u' hu
  have ht := (P7.placement_info L p x v hr hg hpl hI hu).2.1
  obtain ⟨ht',he,hl,_⟩ := P.window (by omega) hI (i := u'.1.pos) (by omega) (by omega)
  refine ⟨he,hl,?_,?_⟩
  · intro j c hj htx
    have hs : D11.sites x v (Icc u'.1.pos (u'.1.pos+j)) ⊆
        D11.required L p x v q.parts q.neg := by
      intro z hz
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
      by_cases h0 : k = u'.1.pos
      · subst k
        exact required_window L p x (by omega) P.record hI (by omega) (by omega)
      have hwin : k ∈ u'.1.suppWin := by
        have := mem_Icc.mp hk
        simp only [RowD.suppWin,hj,mem_Icc]
        omega
      have hc : k ∈ D11.core L p x v q.parts q.neg := by
        refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
          ⟨I,hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
            ⟨mem_union_left _ (mem_union_left _ (mem_union_right _ ?_)),
              mem_range.mpr (Nat.lt_succ_of_le ((mem_Icc.mp hk).2.trans htx))⟩))⟩))
        exact window_subset (List.of_mem_zip hu).1 hwin
      refine mem_union_left _ (mem_image_of_mem _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨k,hc,?_⟩))))
      have := mem_Icc.mp hk
      simp only [D11.band,mem_Icc]
      omega
    have hlin := P.interval htx hs (left_mem_Icc.mpr (Nat.le_add_right _ _))
      (right_mem_Icc.mpr (Nat.le_add_right _ _))
    have := P.le htx
    omega
  · intro hz R n hn
    refine (Dictionary.row_cap L p x w v hr hg P.liveW P.liveV q P.record P.agree
      P.verdict I hI u' hu ht' (congrArg Prod.fst he) R n ?_).2
    unfold D11.reach
    simp only [hz]
    omega

theorem rowInfo_of_frame (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {F W : D4.Frame d x.t} {ms rs : List (D4.Inc d)} {ds : List (D4.Declaration x.V)}
    (hI : I ∈ q.parts) (hW : W ∈ D4.wire x v ds rs F) (he : I = D4.emit L x v ms W)
    (u : D4.Inc d) (hu : u ∈ D4.rows F.recd) : RowInfo L x v w σ I u.1 := by
  obtain ⟨l,hl,rfl⟩ := S1.mem_wire.mp hW
  obtain ⟨u',hu',harr⟩ := S3w.forall₂_mem_left (S3w.product_map_iff.mp hl) hu
  apply rowInfo_of_wired P hr hg hI (S3w.arrows_same harr)
  rw [he]
  change u' ∈ D4.rows (D4.project F.recd.base l)
  rwa [S1.rows_project]

private theorem slot_eq (he : Reports.raw x v i = Reports.raw x w j) (s : Fin d) :
    D4.slotRoot x v i s = D4.slotRoot x w j s := by
  have hv : SCB25.bareVtx x.P v i = SCB25.bareVtx x.P w j := congrArg Prod.fst he
  have hp : D6.previous x v i = D6.previous x w j := congrArg (fun u => u.2.1) he
  unfold D6.previous D6.vertex at hp
  unfold D4.slotRoot
  dsimp only
  rw [hp,hv]

private theorem arms_eq (he : Reports.raw x v i = Reports.raw x w j) (s : Fin d) (pin : Bool) :
    D4.arms x v i s pin = D4.arms x w j s pin := by
  have hv : SCB25.bareVtx x.P v i = SCB25.bareVtx x.P w j := congrArg Prod.fst he
  unfold D4.arms
  rw [slot_eq he,hv]

private theorem outputs_mem (he : Reports.raw x v i = Reports.raw x w (σ i)) (s : Fin d)
    (h : r ∈ D4.vacant i s .fore :: D4.outputs x v i s) :
    row σ r ∈ D4.vacant (σ i) s .fore :: D4.outputs x w (σ i) s := by
  rcases List.mem_cons.mp h with rfl|h
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  unfold D4.outputs D4.inputs at h ⊢
  rw [← arms_eq he,← arms_eq he]
  obtain ⟨path,hp,hu⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨path,hp,?_⟩
  rcases List.mem_cons.mp hu with rfl|hu
  · exact List.mem_cons_self
  obtain ⟨z,hz,hu⟩ := List.mem_flatMap.mp hu
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨z,hz,?_⟩)
  rcases List.mem_cons.mp hu with rfl|hu
  · exact List.mem_cons_self
  obtain ⟨⟨e,t⟩,hmem,hu⟩ := List.mem_filterMap.mp hu
  refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨(e,t),hmem,?_⟩)
  dsimp only at hu ⊢
  split at hu
  · contradiction
  · rename_i hne
    cases hu
    rw [if_neg hne]
    rfl

private theorem rid_eq (σ : Equiv.Perm ℕ) (i j : ℕ) (h : j < d+5) :
    rid d σ (i * (d+5) + j) = σ i * (d+5) + j := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  unfold rid
  rw [Nat.add_comm (i * (d+5)) j, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h, zero_add]

def retimeName (σ : Equiv.Perm ℕ) (name : Option (TieName d)) :=
  name.map fun n => {n with tr := σ n.tr}

private theorem annotate_eq (name : Option (TieName d))
    (hlin : σ r.pos - σ i = r.pos - i) :
    inc σ (D4.annotate i name r) = D4.annotate (σ i) (retimeName σ name) (row σ r) := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  have hj : (name.map fun n => D4.roleNo n.role).getD 0 < d+5 := by
    rcases name with _|⟨_,_,role,_⟩
    · simp
    · cases role <;> simp [D4.roleNo]
  cases name <;> simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some] at hj <;>
    simp only [inc,rx,row,D4.annotate,retimeName,hlin,
    Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,Option.isSome_none,
    Option.isSome_some,outTime] <;> rw [rid_eq _ _ _ hj]

private def correction (L : Plan d) (dir : Bool) (gap R : ℕ) (r : RowD) : List RowD :=
  match r.ch with
  | .fore =>
    (if dir then [] else [{r with term := .shortJ}]) ++
    ((List.range R).flatMap fun j => [{r with term := .n16A j}, {r with term := .n16E j}])
  | .stop => (List.range R).map fun j => {r with term := .u4E gap j}
  | _ =>
    let n := D4.lowRange L r
    {r with term := .u2lo, qry := n} ::
      ((List.range' n (R - n)).map fun j => {r with term := .u2hi j})

private theorem corr_eq (L : Plan d) (dir : Bool) (gap R : ℕ) (r : RowD) (σ : Equiv.Perm ℕ) :
    correction L dir gap R (row σ r) = (correction L dir gap R r).map (row σ) := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  cases hc : r.ch <;> cases dir <;>
    simp [correction,row,hc,List.map_flatMap,D4.lowRange,Function.comp_def]

private def changeRows (dir : Bool) (cap : ℕ) (r : RowD) : List RowD :=
  (if dir then [cap] else List.range (cap+1)).map fun k =>
    {r with term := .z4, rho := k}

private def capAt (L : Plan d) (x : Instc d) (v : Word d x.t) (R i : ℕ) :=
  Geo3.rhoN4 x.P.GS (D6.vertex x v) R L.Cm L.Cp x.t i

private theorem change_mem {dir : Bool} {u : RowD} (h : RowInfo L x v w σ I u)
    (hr : u ∈ changeRows dir (capAt L x v R r.pos) r) :
    row σ u ∈ changeRows dir (capAt L x w R (σ r.pos)) (row σ r) := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  refine List.mem_map.mpr ⟨k,?_,rfl⟩
  have hc : ∀ n ≤ k, (capAt L x v R r.pos ≤ n ↔ capAt L x w R (σ r.pos) ≤ n) :=
    fun n hn => h.cap rfl R n hn
  have hd : k ≤ capAt L x v R r.pos → k ≤ capAt L x w R (σ r.pos) := by
    intro hk
    by_contra! hlt
    have := (hc _ hlt.le).mpr le_rfl
    omega
  cases dir
  · simp only [Bool.false_eq_true, if_false,List.mem_range,Nat.lt_succ_iff] at hk ⊢
    exact hd hk
  · simp only [if_true,List.mem_singleton] at hk ⊢
    exact le_antisymm (hd hk.le) ((hc _ le_rfl).mp hk.ge)

private theorem terms_mem {s : Fin d} {dir : Bool} {gap : ℕ} {u : RowD}
    (h : RowInfo L x v w σ I u) (hr : u ∈ D4.terms L x v s dir gap r) :
    row σ u ∈ D4.terms L x w s dir gap (row σ r) := by
  have hp : u.pos = r.pos := by obtain ⟨_,_,_,rfl⟩ := S1.mem_terms hr; rfl
  have he := h.raw
  rw [hp] at he
  have hd : D4.depth x w (σ r.pos) s = D4.depth x v r.pos s := by
    unfold D4.depth
    rw [slot_eq he]
  let R := D4.depth x v r.pos s
  let t := {r with traj := legsEdgeCount r}
  change u ∈ t :: (correction L dir gap R t ++ changeRows dir (capAt L x v R r.pos) t) at hr
  change row σ u ∈ row σ t :: (correction L dir gap (D4.depth x w (σ r.pos) s) (row σ t) ++
    changeRows dir (capAt L x w (D4.depth x w (σ r.pos) s) (σ r.pos)) (row σ t))
  rw [hd,corr_eq]
  rcases List.mem_cons.mp hr with rfl|hr
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ ?_
  rcases List.mem_append.mp hr with hr|hr
  · exact List.mem_append_left _ (List.mem_map_of_mem hr)
  · exact List.mem_append_right _ (change_mem (r := t) h hr)

private theorem alt_mem {dir : Bool} {u : RowD} (σ : Equiv.Perm ℕ)
    (h : ∀ j c, u.alt = some (j,c) → u.pos+j ≤ x.t → σ u.pos+j ≤ x.t)
    (hr : u ∈ D4.alternatives x.t dir r) :
    row σ u ∈ D4.alternatives x.t dir (row σ r) := by
  obtain ⟨a,rfl,hx⟩ := S1.mem_alternatives hr
  rcases hx with rfl|⟨rfl,hs,j,c,rfl,hj,ht⟩
  · exact List.mem_cons_self
  have h' : σ r.pos+j ≤ x.t := h j c rfl ht
  apply List.mem_cons_of_mem
  rw [show D4.short (row σ r) = true from hs, if_pos (show (true && true) = true from rfl)]
  refine List.mem_flatMap.mpr ⟨j,List.mem_range'_1.mpr ⟨hj,?_⟩,?_⟩
  · change j < 1 + (x.t - σ r.pos)
    omega
  · cases c
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self

private theorem slot_mem {s : Fin d} {u : D4.Inc d} {wd : ℕ} {n : Option (TieName d)}
    (h : RowInfo L x v w σ I u.1) (hd : σ i - σ wd = i - wd)
    (hu : u ∈ D4.atSlot L x v wd i n s) :
    inc σ u ∈ D4.atSlot L x w (σ wd) (σ i) (retimeName σ n) s := by
  have hp := (S1.atSlot_row hu).2.1
  have he := h.raw
  rw [hp] at he
  obtain ⟨l,hl,t,ht,rfl⟩ := S1.mem_atSlot hu
  obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
  have htm := terms_mem (u := t) h ht
  have hpt : t.pos = i := hp
  rw [annotate_eq n (by rw [hpt]; exact hd)]
  have hdir : (retimeName σ n).isNone = n.isNone := by cases n <;> rfl
  unfold D4.atSlot
  dsimp only
  rw [hdir]
  refine List.mem_map.mpr ⟨row σ t,List.mem_flatMap.mpr
    ⟨row σ a,List.mem_flatMap.mpr ⟨row σ l,outputs_mem he s hl,?_⟩,htm⟩,rfl⟩
  apply alt_mem σ _ ha
  obtain ⟨_,_,_,rfl⟩ := S1.mem_terms ht
  exact h.alt

private theorem stopped_mem (hv : x.P.live v) (hw : x.P.live w)
    {u : D4.Inc d} {ij : D2.Span} (h : RowInfo L x v w σ I u.1)
    (hd : σ ij.2 - σ ij.1 = ij.2 - ij.1)
    (hu : u ∈ D4.stopped L x v ij) :
    inc σ u ∈ D4.stopped L x w (span σ ij) := by
  unfold D4.stopped at hu ⊢
  dsimp only [span] at hu ⊢
  split at hu
  · rename_i hlt
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    have hp : r.pos = ij.1 := by obtain ⟨_,_,_,rfl⟩ := S1.mem_terms hr; rfl
    have he : Reports.raw x v ij.1 = Reports.raw x w (σ ij.1) := hp ▸ (show
      Reports.raw x v r.pos = Reports.raw x w (σ r.pos) from h.raw)
    obtain ⟨hlt',he'⟩ := Dictionary.key_of_raw x w v hw hv hlt he
    have hl := ReplayCx.letter_eq x v w he'
    rw [dif_pos hlt',hl,hd,annotate_eq none (by simp [hp])]
    exact List.mem_map.mpr ⟨row σ r,terms_mem (u := r) h hr,rfl⟩
  · contradiction

private theorem front_mem (hv : x.P.live v) (hw : x.P.live w)
    {B : IRec d} {front : List (D4.Inc d)}
    (hinfo : ∀ u ∈ front, RowInfo L x v w σ I u.1)
    (ht : σ B.tmark + I.recd.base.first = σ I.recd.base.first + B.tmark)
    (hfr : front ∈ D4.product (D4.stopMenus L x v B)) :
    front.map (inc σ) ∈ D4.product (D4.stopMenus L x w (base σ B)) := by
  have hp (i) (hi : i ∈ B.strPiv) : σ i + I.recd.base.first = σ I.recd.base.first + i := by
    obtain ⟨u,hu,he⟩ := S3w.forall₂_mem_left (S3w.front_facts hfr) hi
    rw [← he.2.2.1]
    exact (hinfo u hu).linear
  have he : (base σ B).strPiv.zip ((base σ B).strPiv.tail ++ [(base σ B).tmark]) =
      (B.strPiv.zip (B.strPiv.tail ++ [B.tmark])).map (span σ) := by
    have hh : (base σ B).strPiv.tail ++ [(base σ B).tmark] =
        (B.strPiv.tail ++ [B.tmark]).map σ := by
      simp only [base,List.map_append,List.map_cons,List.map_nil,List.map_tail]
    rw [hh]
    change (B.strPiv.map σ).zip _ = _
    rw [List.zip_map]
    rfl
  unfold D4.stopMenus at hfr ⊢
  rw [he,S3w.product_map_iff,List.forall₂_map_left_iff,List.forall₂_map_right_iff]
  refine S3w.forall₂_imp (S3w.product_map_iff.mp hfr) ?_
  intro ij hij u hu hm
  have hi := hp _ (List.of_mem_zip hij).1
  have hj : σ ij.2 + I.recd.base.first = σ I.recd.base.first + ij.2 := by
    rcases List.mem_append.mp (List.of_mem_zip hij).2 with h|h
    · exact hp _ (List.tail_subset _ h)
    · rwa [List.mem_singleton.mp h]
  exact stopped_mem hv hw (hinfo u hu) (by omega) hm

private structure SideEq (f g : ℕ) (a b : Side d) : Prop where
  piv : b.piv + f = g + a.piv
  lab : b.lab = a.lab

private inductive StateEq (f g : ℕ) : WSt d → WSt d → Prop where
  | cd {i j : ℕ} : j + f = g + i → StateEq f g (.CD i) (.CD j)
  | cp {a b : Side d} : SideEq f g a b → StateEq f g (.CP a) (.CP b)
  | co {a b a' b' : Side d} : SideEq f g a a' → SideEq f g b b' → StateEq f g (.CO a b) (.CO a' b')
  | u1 {a b : Side d} : StateEq f g (.U1 a) (.U1 b)
  | u2 {i j : ℕ} {a b : FM} : StateEq f g (.U2 i a) (.U2 j b)
  | u3 {a b : Side d} {i j : ℕ} : StateEq f g (.U3 a i) (.U3 b j)

private theorem StateEq.symm {f g : ℕ} {a b : WSt d} (h : StateEq f g a b) :
    StateEq g f b a := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  have aux {a b : Side d} (h : SideEq f g a b) : SideEq g f b a :=
    ⟨by have := h.piv; omega,h.lab.symm⟩
  cases h with
  | cd he => exact .cd (by omega)
  | cp h => exact .cp (aux h)
  | co a b => exact .co (aux a) (aux b)
  | u1 => exact .u1
  | u2 => exact .u2
  | u3 => exact .u3

private inductive LastEq (f g : ℕ) : Item d → Item d → Prop where
  | ob {i j a b : ℕ} {s t : List (SC.Phi.Rec d)} : a + f = g + i → LastEq f g (.ob i j s) (.ob a b t)
  | wd {u v : WWord d} : v.s + f = g + u.s → v.hist = u.hist → StateEq f g u.st v.st →
      LastEq f g (.wd u) (.wd v)

private theorem LastEq.symm {f g : ℕ} {a b : Item d} (h : LastEq f g a b) :
    LastEq g f b a := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  cases h with
  | ob he => exact .ob (by omega)
  | wd he hh hs => exact .wd (by omega) hh.symm hs.symm

private theorem LastEq.mark {f g : ℕ} {a b : Item d} (h : LastEq f g a b) :
    D4.mark b + f = g + D4.mark a := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  cases h with
  | ob he => exact he
  | @wd u v he _ hs =>
    generalize hu : u.st = t at hs
    generalize hv : v.st = t' at hs
    cases hs <;> simp only [D4.mark,hu,hv,WSt.cdPiv,Option.getD_none,Option.getD_some] <;>
      assumption

private theorem last_shift {x y : CA2.Replay d t} {f g k : ℕ} (hx : x.work ≠ [])
    (hfg : g = f + k) (hs : HistShift k x y) :
    LastEq f g (D4.terminal x) (D4.terminal y) := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  unfold D4.terminal
  rw [hs.work,List.getLast?_map,List.getLast?_eq_some_getLast hx]
  simp only [Option.getD_some,Option.map_some]
  cases x.work.getLast hx with
  | ob => exact .ob (by omega)
  | wd u =>
    refine .wd (by change u.s+k+f=g+u.s; omega) rfl ?_
    change StateEq f g u.st (shSt k u.st)
    have aux (a : Side d) : SideEq f g a (shS k a) :=
      ⟨by change a.piv+k+f=g+a.piv; omega,rfl⟩
    cases u.st with
    | U1 => exact .u1
    | U2 => exact .u2
    | U3 => exact .u3
    | CD => exact .cd (by omega)
    | CO a b => exact .co (aux a) (aux b)
    | CP a => exact .cp (aux a)

private theorem last_eq {y : CA2.Replay d x.t} (hs : Hist σ I y) (hy : y.work ≠ []) :
    LastEq I.recd.base.first (σ I.recd.base.first) (D4.terminal I.hist) (D4.terminal y) := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  rcases hs with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · exact last_shift (fun he => hy (by simp [h.work,he])) hk h
  · exact (last_shift hy hk h).symm

private theorem centered_iff {y : CA2.Replay d x.t} (hs : Hist σ I y) {i j : Fin x.t}
    (he : j.val + I.recd.base.first = σ I.recd.base.first + i.val) :
    j ∈ y.src.centered ↔ i ∈ I.hist.src.centered := by
  refine Classical.byContradiction fun contra => contra ?_
  clear contra
  rcases hs with ⟨k,hk,h⟩|⟨k,hk,h⟩
  · rw [h.src]
    exact ReplayCx.centered_eq _ (by omega)
  · rw [h.src]
    exact (ReplayCx.centered_eq _ (by omega)).symm

private theorem side_mem {y : CA2.Replay d x.t} {u z : WWord d} {a b : Side d} {role : Role}
    (hv : x.P.live v) (hw : x.P.live w) (hs : Hist σ I y)
    (hab : SideEq I.recd.base.first (σ I.recd.base.first) a b)
    (hstart : z.s + I.recd.base.first = σ I.recd.base.first + u.s)
    (hz : z.s = σ u.s) (hh : z.hist = u.hist)
    {r : D4.Inc d} (h : RowInfo L x v w σ I r.1)
    (hu : r ∈ D4.sideMenu L x v I.hist u role a) :
    inc σ r ∈ D4.sideMenu L x w y z role b := by
  unfold D4.sideMenu at hu ⊢
  split at hu
  · rename_i hlt
    obtain ⟨l,hl,hr⟩ := List.mem_flatMap.mp hu
    have hp := (S1.atSlot_row hr).2.1
    have he := h.raw
    have hlin := h.linear
    rw [hp] at he hlin
    have hbp := hab.piv
    have hb : b.piv = σ a.piv := by omega
    obtain ⟨hlt',he'⟩ := Dictionary.key_of_raw x w v hw hv hlt he
    have hcen : (⟨σ a.piv,hlt'⟩ : Fin x.t) ∈ y.src.centered ↔
        (⟨a.piv,hlt⟩ : Fin x.t) ∈ I.hist.src.centered := centered_iff hs hlin
    have hlab := ReplayCx.letter_eq x v w he'
    have hd : σ a.piv - σ u.s = a.piv - u.s := by omega
    have hslot := slot_mem h hd hr
    simp only [hb,dif_pos hlt',hlab,hab.lab,hz,hh,hcen]
    exact List.mem_flatMap.mpr ⟨l,hl,hslot⟩
  · contradiction

private theorem pair_ok {f g : ℕ} {a b c e : Side d} {r s : RowD}
    (ha : SideEq f g a c) (hb : SideEq f g b e)
    (h : D4.pairOK x a b r s) :
    D4.pairOK x c e (row σ r) (row σ s) := by
  refine ⟨?_,h.2⟩
  intro hce
  rw [ha.lab,hb.lab]
  exact h.1 (by have := ha.piv; have := hb.piv; omega)

private theorem back_mem {y : CA2.Replay d x.t} {s : Fin d} {back : List (D4.Inc d)}
    (hv : x.P.live v) (hw : x.P.live w) (hs : Hist σ I y)
    (hlast : LastEq I.recd.base.first (σ I.recd.base.first) (D4.terminal I.hist) (D4.terminal y))
    (hm : D4.mark (D4.terminal y) = σ (D4.mark (D4.terminal I.hist)))
    (h : ∀ u ∈ back, RowInfo L x v w σ I u.1)
    (hb : back ∈ D4.terminalRows L x v I.hist s) :
    back.map (inc σ) ∈ D4.terminalRows L x w y s := by
  classical
  unfold D4.terminalRows at hb ⊢
  generalize h1 : D4.terminal I.hist = t at hlast hm hb
  generalize h2 : D4.terminal y = t' at hlast hm ⊢
  cases hlast with
  | ob => simp at hb; simp [hb]
  | @wd u z he hh hstate =>
    simp only [D4.mark] at hb hm ⊢
    generalize hu : u.st = a at hstate hm hb
    generalize hz : z.st = b at hstate hm ⊢
    cases hstate with
    | u1 | u2 | u3 => simp at hb
    | cd hi =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      simp only [WSt.cdPiv,Option.getD_some] at hm
      simp only [List.map_cons,List.map_nil,hm]
      exact List.mem_map.mpr ⟨_,slot_mem (h r List.mem_cons_self) (by simp) hr,rfl⟩
    | cp ha =>
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
      simp only [WSt.cdPiv,Option.getD_none] at hm
      exact List.mem_map.mpr ⟨_,side_mem hv hw hs ha he hm hh (h r List.mem_cons_self) hr,rfl⟩
    | co ha hb' =>
      simp only [WSt.cdPiv,Option.getD_none] at hm
      obtain ⟨r,hr,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨q,hq,hb⟩ := List.mem_filterMap.mp hb
      split at hb
      · rename_i hok
        cases hb
        refine List.mem_flatMap.mpr ⟨_,side_mem hv hw hs ha he hm hh
          (h r List.mem_cons_self) hr,?_⟩
        refine List.mem_filterMap.mpr ⟨_,side_mem hv hw hs hb' he hm hh
          (h q (List.mem_cons_of_mem _ List.mem_cons_self)) hq,?_⟩
        exact if_pos (pair_ok (σ := σ) ha hb' hok)
      · contradiction

/-- Transport the decoration choices after identifying the new skeleton. -/
theorem frame_mem_of_skeleton (P : Pass L p x v w q σ) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {y : CA2.Replay d x.t} {F W : D4.Frame d x.t} {ms rs : List (D4.Inc d)}
    {ds : List (D4.Declaration x.V)} (hI : I ∈ q.parts)
    (hF : F ∈ D4.frames L p x v I.hist) (hW : W ∈ D4.wire x v ds rs F)
    (he : I = D4.emit L x v ms W) (hH : Hist σ I y) (hy : y.work ≠ [])
    (hsk : ∀ s : Fin d, D4.skeleton p.R y s = base σ (D4.skeleton p.R I.hist s)) :
    (⟨y,recd σ F.recd⟩ : D4.Frame d x.t) ∈ D4.frames L p x w y := by
  obtain ⟨s,hs,front,hfr,back,hbk,rfl⟩ := S1.mem_frames.mp hF
  have hi := rowInfo_of_frame P hr hg hI hW he
  simp only [S1.rows_project] at hi
  have heq := last_eq hH hy
  have hmark : D4.mark (D4.terminal y) = σ (D4.mark (D4.terminal I.hist)) :=
    congrArg IRec.tmark (hsk s)
  have hkind : D4.kind (D4.terminal y) = D4.kind (D4.terminal I.hist) :=
    congrArg IRec.tkind (hsk s)
  have ht := heq.mark
  rw [hmark] at ht
  refine S1.mem_frames.mpr ⟨s,?_,front.map (inc σ),?_,back.map (inc σ),?_,?_⟩
  · unfold D4.slots
    rwa [hkind]
  · rw [hsk]
    exact front_mem P.liveV P.liveW (fun u hu => hi u (List.mem_append_left _ hu)) ht hfr
  · exact back_mem P.liveV P.liveW hH heq hmark
      (fun u hu => hi u (List.mem_append_right _ hu)) hbk
  · rw [hsk,← List.map_append]
    simp only [recd,base,D4.project,List.map_map]
    rfl

#print axioms window_subset
#print axioms slot_eq
#print axioms arms_eq
#print axioms outputs_mem
#print axioms rid_eq
#print axioms annotate_eq
#print axioms corr_eq
#print axioms change_mem
#print axioms terms_mem
#print axioms alt_mem
#print axioms slot_mem
#print axioms stopped_mem
#print axioms front_mem
#print axioms StateEq.symm
#print axioms LastEq.symm
#print axioms LastEq.mark
#print axioms last_shift
#print axioms last_eq
#print axioms centered_iff
#print axioms side_mem
#print axioms pair_ok
#print axioms back_mem
#print axioms rowInfo_of_wired
#print axioms rowInfo_of_frame
#print axioms frame_mem_of_skeleton
end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Wire
end
