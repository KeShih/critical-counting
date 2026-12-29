import CritFPTAS.CA1V2_P16_alt_agy_OptShortSum
import CritFPTAS.CA1V2_P16K3_LinkSites
import CritFPTAS.CA1V2_P7K_S3w_Base

/-! The single short block with all permitted directional corrections.
The terminal landing on its own incoming stretch is unique for the
chosen arm, alternative, terminal term and ordered list of stop terms. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
open ConcreteC (vEnc vDec)
open LinkForm (Stop spans code issue extra stopRow free_pivot_mem)
open private LinkForm.front_unique from CritFPTAS.CA1V2_P16K3_LinkForm

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d t : ℕ}

def HasShort (I : Part d t) : Prop :=
  ∃ q ∈ D4.rows I.recd, D4.short q.1 = true

def Menu (L : Plan d) (x : Instc d) (w : Word d x.t) (j : ℕ) (s : Fin d) (r : RowD) : Prop :=
  (r.term = .static ∨ r.term = .u2lo ∨
    ∃ a, D4.lowRange L r ≤ a ∧ a < D4.depth x w j s ∧ r.term = .u2hi a) ∧
  r.qry = if r.term = .u2lo then D4.lowRange L r else 0

def AltOK (t j : ℕ) (alt : Option (ℕ × Bool)) : Prop :=
  alt = none ∨ ∃ h b, 1 ≤ h ∧ j + h ≤ t ∧ alt = some (h,b)

def phys (x : Instc d) (j : ℕ) (s : Fin d) (path : List x.V)
    (alt : Option (ℕ × Bool)) : RowD :=
  let z := path.getLast?.getD x.P.root
  { D4.vacant j s .phys with
    site := some (vEnc z), legs := [path.map vEnc], tag := some (Nat.pair 0 (vEnc z)),
    alt := alt, traj := (legEdges (path.map vEnc)).toFinset.card }

def source (L : Plan d) (x : Instc d) (j : ℕ) (s : Fin d)
    (path : List x.V) (alt : Option (ℕ × Bool)) (c : CTerm) : D4.Inc d :=
  let r := phys x j s path alt
  D4.annotate j none { r with term := c, qry := if c = .u2lo then D4.lowRange L r else 0 }

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}
    {j : ℕ} {s : Fin d} {q : D4.Inc d}

theorem atSlot_phys (hq : q ∈ D4.atSlot L x w j j none s)
    (hch : q.1.ch = .phys) (hne : q.1.term ≠ .z4) :
    ∃ path ∈ D4.arms x w j s false, AltOK x.t j q.1.alt ∧
      q = source L x j s path q.1.alt q.1.term ∧ Menu L x w j s q.1 := by
  unfold D4.atSlot at hq
  dsimp only at hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨r₁, hr₁, hr₂⟩ := List.mem_flatMap.mp hr
  obtain ⟨r₀, hr₀, hr₁⟩ := List.mem_flatMap.mp hr₁
  have hch0 : r₀.ch = .phys :=
    ((terms_ch' L x w s true 0 hr₂).trans (alternatives_ch' x.t true hr₁)).symm.trans hch
  rcases List.mem_cons.mp hr₀ with rfl | hr₀_out
  · cases hch0
  · obtain ⟨path, hpath, rfl⟩ := (outputs_phys_iff x w j s r₀).mp ⟨hr₀_out, hch0⟩
    have halt_spec : ∃ alt : Option (ℕ × Bool),
        (alt = none ∨ ∃ h_alt b, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, b)) ∧
        r₁ = { D4.vacant j s .phys with
          site := some (vEnc (path.getLast?.getD x.P.root)),
          legs := [path.map vEnc],
          tag := some (Nat.pair 0 (vEnc (path.getLast?.getD x.P.root))),
          alt := alt } := by
      unfold D4.alternatives at hr₁
      rcases List.mem_cons.mp hr₁ with rfl | hr₁
      · exact ⟨none, Or.inl rfl, rfl⟩
      · split_ifs at hr₁ with hds
        · obtain ⟨h_alt, hh_mem, hh_in⟩ := List.mem_flatMap.mp hr₁
          have hh_rng := List.mem_range'_1.mp hh_mem
          have hh_ge : 1 ≤ h_alt := hh_rng.1
          have hh_le : j + h_alt ≤ x.t := by
            have hlt : h_alt < 1 + (x.t - j) := hh_rng.2
            omega
          rcases List.mem_cons.mp hh_in with rfl | hh_in
          · exact ⟨some (h_alt, true), Or.inr ⟨h_alt, true, hh_ge, hh_le, rfl⟩, rfl⟩
          · rcases List.mem_singleton.mp hh_in with rfl
            exact ⟨some (h_alt, false), Or.inr ⟨h_alt, false, hh_ge, hh_le, rfl⟩, rfl⟩
        · cases hr₁
    obtain ⟨alt, halt_ok, hr₁_eq⟩ := halt_spec
    have hbase : { r₁ with traj := legsEdgeCount r₁ } = phys x j s path alt := by
      rw [hr₁_eq, legsEdgeCount_phys_val]; rfl
    subst r₁
    let u := phys x j s path alt
    let n := D4.lowRange L u
    let R := D4.depth x w j s
    refine ⟨path, hpath, ?_⟩
    unfold D4.terms at hr₂
    dsimp only at hr₂
    rw [hbase] at hr₂
    rcases List.mem_cons.mp hr₂ with rfl | hr₂
    · exact ⟨halt_ok, rfl, Or.inl rfl, rfl⟩
    rcases List.mem_append.mp hr₂ with hc | hc
    · rw [legsEdgeCount_phys_val] at hc
      change r ∈ ({ u with term := .u2lo, qry := n } ::
          (List.range' n (R - n)).map (fun a => { u with term := .u2hi a })) at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨halt_ok, rfl, Or.inr (Or.inl rfl), rfl⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
      have hlim : n ≤ a ∧ a < R := by
        obtain ⟨b, hb, rfl⟩ := List.mem_range'.mp ha
        simp only [Nat.one_mul]
        omega
      exact ⟨halt_ok, rfl, Or.inr (Or.inr ⟨a, hlim.1, hlim.2, rfl⟩), rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc
      exact (hne rfl).elim

private theorem wire_last {ds : List (D4.Declaration x.V)} {rs : List (D4.Inc d)}
    {front us : List (D4.Inc d)} {qb q₀ : D4.Inc d}
    (h : List.Forall₂ (fun u v => u ∈ D4.arrows x w ds rs v) (front ++ [qb]) (us ++ [q₀]))
    (hc : ∀ u ∈ front, u.1.ch = .stop) :
    us = front ∧ qb ∈ D4.arrows x w ds rs q₀ := by
  induction front generalizing us with
  | nil =>
    cases us with
    | nil => cases h with | cons h _ => exact ⟨rfl,h⟩
    | cons v vs => simpa using h.length_eq
  | cons u us' ih =>
    cases us with
    | nil => simpa using h.length_eq
    | cons v vs =>
      cases h with
      | cons h hs =>
        have hv := (P7K.S3w.arrows_same h).ch.symm.trans (hc _ List.mem_cons_self)
        simp [D4.arrows, D4.demand, hv] at h
        obtain ⟨he, ht⟩ := ih hs fun u hu => hc _ (List.mem_cons_of_mem _ hu)
        exact ⟨congrArg₂ List.cons h.symm he, ht⟩

def Lands (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (I : Part d x.t) (front : List (D4.Inc d)) (q₀ qb : D4.Inc d) : Prop :=
  qb ∈ D4.arrows x w
    (D4.declarations L x w I.hist (D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
      (front ++ [q₀]))) (front ++ [q₀]) q₀

private theorem origin {front : List (D4.Inc d)} {qb : D4.Inc d}
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hD : I.recd.base.tkind = .D)
    (hrows : D4.rows I.recd = front ++ [qb])
    (hc : ∀ u ∈ front, u.1.ch = .stop) :
    I = D4.emit L x w [] ⟨I.hist,
      D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (front ++ [qb])⟩ ∧
    ∃ q₀ ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none I.recd.base.tslot,
      Lands L p x w I front q₀ qb := by
  have hn := single_opt_no_mat L p x w hdec hD
  unfold D4.decorate at hdec
  obtain ⟨fs, hfs, hdec⟩ := List.mem_flatMap.mp hdec
  obtain ⟨F, hF, rfl⟩ : ∃ F ∈ D4.frames L p x w I.hist, fs = [F] := by
    simpa [D4.product] using hfs
  obtain ⟨wired, hwired, he⟩ := List.mem_filterMap.mp hdec
  obtain ⟨G, hG, rfl⟩ : ∃ G ∈ D4.wire x w _ _ F, wired = [G] := by
    simpa [D4.product] using hwired
  dsimp only at he
  split at he
  swap
  · cases he
  have hGI : D4.emit L x w (D4.matrix [G]) G = I := (List.cons.inj (Option.some.inj he)).1
  have hGr : D4.rows G.recd = D4.rows I.recd := by rw [← hGI]; rfl
  have hmat : D4.matrix [G] = [] := by
    unfold D4.matrix
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.filter_eq_nil_iff, beq_iff_eq]
    rwa [hGr]
  rw [hmat] at hGI
  obtain ⟨qs, hqs, hGeq⟩ := List.mem_map.mp hG
  have hqeq : qs = front ++ [qb] := by rw [← hrows, ← hGr, ← hGeq]; exact rows_project_eq'.symm
  obtain ⟨s, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨us, _, hF⟩ := List.mem_flatMap.mp hF
  obtain ⟨back, hb, hFeq⟩ := List.mem_map.mp hF
  have hI : I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist s) (front ++ [qb])⟩ := by
    rw [← hGI, ← hGeq, ← hFeq, hqeq]; rfl
  have hr : I.recd = D4.project (D4.skeleton p.R I.hist s) (front ++ [qb]) :=
    (congrArg Part.recd hI).trans (emit_nil_recd ..)
  have hs : I.recd.base.tslot = s := by rw [hr]; rfl
  have hk : D4.kind (D4.terminal I.hist) = .D := by rw [hr] at hD; exact hD
  obtain ⟨q₀, hm, rfl⟩ : ∃ q₀ ∈ D4.atSlot L x w I.recd.base.tmark I.recd.base.tmark none s,
      back = [q₀] := by
    unfold D4.terminalRows at hb
    cases htm : D4.terminal I.hist with
    | ob => rw [htm] at hk; cases hk
    | wd u =>
      rw [htm] at hk hb
      dsimp only at hb
      cases hst : u.st with
      | CD j =>
        rw [hst] at hb
        obtain ⟨q₀, hm, rfl⟩ := List.mem_map.mp hb
        have htm' : I.recd.base.tmark = j := by
          rw [hr]; simp [D4.project, D4.skeleton, D4.mark, htm, hst, WSt.cdPiv]
        exact ⟨q₀, htm'.symm ▸ hm, rfl⟩
      | _ => simp [D4.kind, kindOf, hst] at hk
  have hw : List.Forall₂ (fun u v => u ∈ D4.arrows x w (D4.declarations L x w I.hist F.recd)
        (us ++ [q₀]) v) (front ++ [qb]) (us ++ [q₀]) := by
    have ht := List.forall₂_map_right_iff.mp (mem_product_iff_forall₂'.mp hqs)
    simpa [← hFeq, hqeq, rows_project_eq'] using ht
  obtain ⟨rfl, ha⟩ := wire_last hw hc
  unfold Lands
  rw [hs]
  refine ⟨hI, q₀, hm, ?_⟩
  rw [← hFeq] at ha
  exact ha

end

/-- The wired terminal and the full membership and geometric data of the
unwired arm. The terminal tag is independent of all front tags. -/
structure Rows (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (I : Part d x.t) (front : List (D4.Inc d)) (qb : D4.Inc d) : Prop where
  rows : D4.rows I.recd = front ++ [qb]
  length : front.length = I.recd.base.strPiv.length
  stops : List.Forall₂ (Stop x w) front (spans I)
  emit : I = D4.emit L x w [] ⟨I.hist,
    D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (front ++ [qb])⟩
  channel : qb.1.ch = .phys
  menu : Menu L x w I.recd.base.tmark I.recd.base.tslot qb.1
  pos : qb.1.pos = I.recd.base.tmark
  slot : qb.1.slot = some I.recd.base.tslot.val
  alt : AltOK x.t I.recd.base.tmark qb.1.alt
  nm : qb.2.nm = none
  out : qb.2.out = .dstr I.recd.base.tmark
  tgt : qb.1.tgt = some I.recd.base.tmark
  arm : ∃ path ∈ D4.arms x w I.recd.base.tmark I.recd.base.tslot false,
    qb.1.legs = [path.map vEnc] ∧ D4.mainLeg qb.1 = path.map vEnc ∧
    qb.1.traj = (legEdges (path.map vEnc)).toFinset.card ∧
    Lands L p x w I front
      (source L x I.recd.base.tmark I.recd.base.tslot path qb.1.alt qb.1.term) qb ∧
    ∃ i rest k n, I.recd.base.strPiv = i :: rest ∧
      qb.1.wit = some (Nat.pair k n) ∧ i ≤ k ∧ k < I.recd.base.tmark ∧
      (path.getLast?.getD x.P.root = SCB25.bareVtx x.P w k ∨
        path.getLast?.getD x.P.root ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1)
          (SCB25.bareVtx x.P w) k (k+1))

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}
  {front : List (D4.Inc d)} {qb : D4.Inc d}

theorem Rows.recd (h : Rows L p x w I front qb) :
    I.recd = D4.project (D4.skeleton p.R I.hist I.recd.base.tslot) (front ++ [qb]) :=
  (congrArg Part.recd h.emit).trans (emit_nil_recd ..)

theorem Rows.baseRows (h : Rows L p x w I front qb) :
    I.recd.base.rows = front.map Prod.fst ++ [qb.1] := by
  rw [h.recd]; simp [D4.project]

theorem rows_of_decorate (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hfp : D4.filterPair L x w I.recd I.recd) (hopt : isOptPart L p x I)
    (hshort : HasShort I) : ∃ front qb, Rows L p x w I front qb := by
  obtain ⟨_, front, _, qb, hrs, hlen, hst, hc, _, _, hb⟩ :=
    single_classD_decorate_structure L p x w hdec hopt.1
  rcases hb with ⟨hfore, _⟩ | ⟨hphys, i, rest, k, n, z, hsp, hp, hsite, htgt, _, hwit, hout, hgeo⟩
  · obtain ⟨q, hq, hch⟩ := hshort
    rw [hrs] at hq
    rcases List.mem_append.mp hq with hq | hq
    · simp [D4.short, hc _ hq] at hch
    · rcases List.mem_singleton.mp hq with rfl; simp [D4.short, hfore] at hch
  have hqb : qb ∈ D4.rows I.recd := by rw [hrs]; simp
  obtain ⟨hemit, q₀, hq₀, harr⟩ := origin hdec hopt.1 hrs hc
  have hs := P7K.S3w.arrows_same harr
  obtain ⟨path, hpath, halt, hsrc, hmenu⟩ := atSlot_phys hq₀ (hs.ch.symm.trans hphys)
    (fun he => hopt.2.2.2 qb hqb (hs.term.trans he))
  have hpathsite : path.getLast?.getD x.P.root = z := by
    have ha := hs.site.symm.trans hsite
    rw [hsrc] at ha
    change some (vEnc (path.getLast?.getD x.P.root)) = some (vEnc z) at ha
    simpa only [ConcreteC.vDec_vEnc] using congrArg (vDec x.P) (Option.some.inj ha)
  have hlt : k < I.recd.base.tmark := by
    have hsc := hfp qb hqb htgt
    rw [if_neg (by rw [hphys]; decide)] at hsc
    unfold D4.scalarTest at hsc
    obtain ⟨k', n', hwit', hsh⟩ := hsc
    rw [hwit, Option.some.injEq, Nat.pair_eq_pair] at hwit'
    rcases hwit' with ⟨rfl, rfl⟩
    rw [hout] at hsh
    dsimp only at hsh
    rw [hp] at hsh
    have hk : k ≤ I.recd.base.tmark := by rcases hgeo with h | h <;> omega
    rcases hsh with h | h <;> omega
  have ha : q₀ = source L x I.recd.base.tmark I.recd.base.tslot path qb.1.alt qb.1.term := by
    rw [hs.alt, hs.term]; exact hsrc
  have hstops : List.Forall₂ (Stop x w) front (spans I) := by
    have hsub : ∀ q ∈ front, q.1.term ≠ .z4 :=
      fun q hq => hopt.2.2.2 q (hrs.symm ▸ List.mem_append_left _ hq)
    change List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) front (spans I) at hst
    clear * - hst hsub
    generalize spans I = zs at hst ⊢
    induction hst with
    | nil => exact .nil
    | cons hm _ ih =>
      exact .cons (LinkForm.stop_of_mem hm (hsub _ List.mem_cons_self))
        (ih fun _ hq => hsub _ (List.mem_cons_of_mem _ hq))
  refine ⟨front, qb, hrs, hlen, hstops, hemit, hphys, ?_, hp, ?_, ?_, ?_, hout, htgt,
    path, hpath, ?_, ?_, ?_, ?_, i, rest, k, n, hsp, hwit, ?_, hlt, ?_⟩
  · have hlow : D4.lowRange L qb.1 = D4.lowRange L q₀.1 := by
      unfold D4.lowRange; rw [hs.traj, hs.alt]
    unfold Menu; rw [hs.term, hs.qry, hlow]; exact hmenu
  · rw [hs.slot, ha]; rfl
  · rw [hs.alt]; exact halt
  · rw [hs.nm, ha]; rfl
  · rw [hs.legs, ha]; rfl
  · unfold D4.mainLeg; rw [hs.legs, ha]; rfl
  · rw [hs.traj, ha]; rfl
  · rwa [← ha]
  · rcases hgeo with h | h <;> exact h.1
  · rw [hpathsite]
    rcases hgeo with h | h
    · exact Or.inl h.2.2
    · exact Or.inr h.2.2

end


theorem structure_rows (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hfp : D4.filterPair L x w I.recd I.recd)
    (hopt : isOptPart L p x I) (hshort : HasShort I) :
    FreeIso L p x idx I ∧ 0 < I.recd.base.tmark ∧ I.recd.base.tmark < x.t ∧
    (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) ∧
    (∀ i ∈ I.recd.base.strPiv, 0 < i ∧ i < I.recd.base.tmark) ∧
    ∃ front qb, Rows L p x w I front qb := by
  have hF : FreeIso L p x idx I := ⟨hidx, hsp, by rw [hopt.1]; decide⟩
  obtain ⟨front, qb, h⟩ := rows_of_decorate hdec hfp hopt hshort
  obtain ⟨B, u, _, hb, ht, hh, htu, _⟩ := free_one_part hd hr hg hF
  have hk := hopt.1
  rw [h.recd] at hk
  change D4.kind (D4.terminal I.hist) = .D at hk
  rw [htu] at hk
  obtain ⟨j, hj⟩ : ∃ j, u.st = .CD j := by
    cases hs : u.st <;> simp [D4.kind, kindOf, hs] at hk ⊢
  have hp := empty_single_cd_pivots hd L p x hr hg hidx hb ht hj
  dsimp only at hp
  have hj' : I.recd.base.tmark = j := by rw [h.recd, hh]; exact hp.2.2.1
  refine ⟨hF, ?_, ?_, ?_, ?_, front, qb, h⟩
  · rw [hj']; exact hp.1
  · rw [hj']; exact hp.2.1
  · rw [hj', h.recd, hh]; exact hp.2.2.2.1
  · rw [hj', h.recd, hh]; exact hp.2.2.2.2

/-- The geometric decomposition in the order used by the static short estimate. -/
theorem part_structure (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices L p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split L p x (P21.Path.replayAt L p x ∅ idx))
    (hdec : [I] ∈ D4.decorate L p x w [I.hist])
    (hfp : D4.filterPair L x w I.recd I.recd)
    (hopt : isOptPart L p x I) (hshort : HasShort I) :
    FreeIso L p x idx I ∧
    ∃ (b : D4.Block d) (v : WWord d) (j : ℕ) (front : List (D4.Inc d)) (q₀ q_back : D4.Inc d)
      (path : List x.V) (alt : Option (ℕ × Bool)) (i_s : ℕ) (rest : List ℕ) (k n : ℕ) (z : x.V),
      [b] ∈ D4.group L.block.g (P21.Path.replayAt L p x ∅ idx)
        (P21.Path.replayAt L p x ∅ idx).work [] ∧
      I.hist = D4.restrictTo L.block.g p.R (P21.Path.replayAt L p x ∅ idx) b ∧
      b.terminal = .wd v ∧ v.st = .CD j ∧ D4.terminal I.hist = .wd v ∧
      0 < j ∧ j < x.t ∧ I.recd.base.tmark = j ∧
      I.recd.base.strPiv = i_s :: rest ∧
      (I.recd.base.strPiv ++ [j]).Pairwise (· < ·) ∧
      D4.rows I.recd = front ++ [q_back] ∧
      List.Forall₂ (Stop x w) front (I.recd.base.strPiv.zip (I.recd.base.strPiv.tail ++ [j])) ∧
      path ∈ D4.arms x w j I.recd.base.tslot false ∧
      (alt = none ∨ ∃ h_alt bp, 1 ≤ h_alt ∧ j + h_alt ≤ x.t ∧ alt = some (h_alt, bp)) ∧
      path.getLast?.getD x.P.root = z ∧
      q₀ = source L x j I.recd.base.tslot path alt q_back.1.term ∧
      q_back.1.ch = .phys ∧ Menu L x w j I.recd.base.tslot q_back.1 ∧ q_back.1.pos = j ∧
      q_back.1.slot = some I.recd.base.tslot.val ∧ q_back.1.alt = alt ∧
      q_back.1.legs = [path.map vEnc] ∧ D4.mainLeg q_back.1 = path.map vEnc ∧
      q_back.1.traj = (legEdges (path.map vEnc)).toFinset.card ∧
      q_back.2.nm = none ∧ q_back.2.out = .dstr j ∧
      q_back.1.wit = some (Nat.pair k n) ∧ i_s ≤ k ∧ k < j ∧
      (z = SCB25.bareVtx x.P w k ∨
        z ∈ SC.Cover.strSet x.P.GS (L.block.Dc - 1) (SCB25.bareVtx x.P w) k (k + 1)) ∧
      I = D4.emit L x w [] ⟨I.hist, D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
        (front ++ [q_back])⟩ ∧
      q_back ∈ D4.arrows x w
        (D4.declarations L x w I.hist (D4.project (D4.skeleton p.R I.hist I.recd.base.tslot)
          (front ++ [q₀]))) (front ++ [q₀]) q₀ ∧ q_back.1.tgt = some j := by
  obtain ⟨hF, hp, ht, hpw, _, front, qb, h⟩ :=
    structure_rows hd L p x hr hg w hidx hsp hdec hfp hopt hshort
  obtain ⟨B, u, _, hb, hterm, hh, htu, _, _, _, _, _, htm, _⟩ := free_one_part hd hr hg hF
  have hk := hopt.1
  rw [h.recd] at hk
  change D4.kind (D4.terminal I.hist) = .D at hk
  rw [htu] at hk
  have hj : u.st = .CD I.recd.base.tmark := by
    rw [htm]; cases hs : u.st <;> simp [D4.kind, kindOf, hs, P12.pivot, WSt.cdPiv] at hk ⊢
  obtain ⟨path, hpath, hlegs, hleg, htraj, ha, i, rest, k, n, hsp', hwit, hik, hkj, hz⟩ := h.arm
  exact ⟨hF, B, u, I.recd.base.tmark, front, _, qb, path, qb.1.alt, i, rest, k, n, _,
    hb, hh, hterm, hj, htu, hp, ht, rfl, hsp', hpw, h.rows, h.stops, hpath, h.alt, rfl, rfl,
    h.channel, h.menu, h.pos, h.slot, rfl, hlegs, hleg, htraj, h.nm, h.out, hwit,
    hik, hkj, hz, h.emit, ha, h.tgt⟩

/-! ### Fixed-profile encoding -/

theorem unique_of_hist_tslot_leg_alt_tags {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I₁ I₂ : Part d x.t}
    {f₁ f₂ : List (D4.Inc d)} {q₁ q₂ : D4.Inc d}
    (h₁ : Rows L p x w I₁ f₁ q₁) (h₂ : Rows L p x w I₂ f₂ q₂)
    (hh : I₁.hist = I₂.hist)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (hl : I₁.recd.base.rows.getLast?.map D4.mainLeg = I₂.recd.base.rows.getLast?.map D4.mainLeg)
    (ha : I₁.recd.base.rows.getLast?.map RowD.alt = I₂.recd.base.rows.getLast?.map RowD.alt)
    (ht : LinkForm.tags I₁ = LinkForm.tags I₂) : I₁ = I₂ := by
  obtain ⟨path₁, _, _, hleg₁, _, hw₁, _⟩ := h₁.arm
  obtain ⟨path₂, _, _, hleg₂, _, hw₂, _⟩ := h₂.arm
  have hj : I₁.recd.base.tmark = I₂.recd.base.tmark := by
    rw [h₁.recd, h₂.recd, hh, hs]; rfl
  have hz : spans I₁ = spans I₂ := by
    unfold spans
    rw [h₁.recd, h₂.recd, hh, hs]; rfl
  unfold LinkForm.tags at ht
  rw [h₁.rows, h₂.rows, List.map_append, List.map_append, List.map_singleton,
    List.map_singleton] at ht
  have hfr := LinkForm.front_unique h₁.stops (hz.symm ▸ h₂.stops) (List.append_inj_left' ht rfl)
  have htm : q₁.1.term = q₂.1.term := (List.cons.inj (List.append_inj_right' ht rfl)).1
  rw [h₁.baseRows, h₂.baseRows, List.getLast?_concat, List.getLast?_concat,
    Option.map_some, Option.map_some, Option.some.injEq] at hl ha
  rw [hleg₁, hleg₂] at hl
  have hp : path₁ = path₂ := by
    have := congrArg (List.map (vDec x.P)) hl
    simpa only [List.map_map, Function.comp_def, ConcreteC.vDec_vEnc, List.map_id'] using this
  have hq : q₁ = q₂ := by
    unfold Lands at hw₁ hw₂
    rw [hh, hs, hj, hp, hfr, htm, ha] at hw₁
    have ht₂ : I₂.recd.base.tmark = (D4.skeleton p.R I₂.hist I₂.recd.base.tslot).tmark := by
      conv_lhs => rw [h₂.recd]
      rfl
    exact singleShortStatic_land_unique L p x w I₂.hist I₂.recd.base.tslot f₂
      (source L x I₂.recd.base.tmark I₂.recd.base.tslot path₂ q₂.1.alt q₂.1.term)
      ht₂ rfl hw₁ hw₂
  refine h₁.emit.trans (Eq.trans ?_ h₂.emit.symm)
  rw [hh, hs, hfr, hq]

theorem unique_of_idx_tslot_leg_alt_tags (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} {I₁ I₂ : Part d x.t}
    (hF₁ : FreeIso L p x idx I₁) (hF₂ : FreeIso L p x idx I₂)
    {f₁ f₂ : List (D4.Inc d)} {q₁ q₂ : D4.Inc d}
    (h₁ : Rows L p x w I₁ f₁ q₁) (h₂ : Rows L p x w I₂ f₂ q₂)
    (hs : I₁.recd.base.tslot = I₂.recd.base.tslot)
    (hl : I₁.recd.base.rows.getLast?.map D4.mainLeg = I₂.recd.base.rows.getLast?.map D4.mainLeg)
    (ha : I₁.recd.base.rows.getLast?.map RowD.alt = I₂.recd.base.rows.getLast?.map RowD.alt)
    (ht : LinkForm.tags I₁ = LinkForm.tags I₂) : I₁ = I₂ := by
  obtain ⟨B₁, u₁, _, _, ht₁, hh₁, _, _, hw₁, _⟩ := free_one_part hd hr hg hF₁
  obtain ⟨B₂, u₂, _, _, ht₂, hh₂, _, _, hw₂, _⟩ := free_one_part hd hr hg hF₂
  have he := hw₁.symm.trans hw₂
  have heq : B₁ = B₂ := by
    cases B₁; cases B₂
    simp only [D4.Block.mk.injEq]
    exact ⟨List.append_inj_left' he rfl, ht₁.trans
      ((congrArg Item.wd (List.cons.inj (List.append_inj_right' he rfl)).1).trans ht₂.symm)⟩
  apply unique_of_hist_tslot_leg_alt_tags h₁ h₂ _ hs hl ha ht
  rw [hh₁, hh₂, heq]

section
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {I : Part d x.t}
  {front : List (D4.Inc d)} {qb : D4.Inc d} {z : P12.Profile d} {j : Fin x.t}

theorem Rows.gaps (_h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z) :
    (spans I).map (fun ij => ij.2 - ij.1) = List.ofFn z.2.2.2.1 := by
  have hzip : ∀ (xs : List ℕ) (m : ℕ),
      (xs.zip (xs.tail ++ [m])).map (fun ij => ij.2 - ij.1) = P12.gaps m xs := by
    intro xs m
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases xs with
      | nil => simp [P12.gaps]
      | cons b xs =>
        simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.map_cons, P12.gaps]
        exact congrArg (List.cons (b - a)) ih
  exact (hzip _ _).trans hfit.2.symm

theorem Rows.length_eq (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z) :
    front.length = z.1 := by
  have he := congrArg List.length (h.gaps hfit)
  rwa [List.length_map, List.length_ofFn, ← h.stops.length_eq] at he

theorem Rows.code_eq (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (idx : P21.Path.Index d x.t) (i : Fin z.1) :
    code z (idx, I) i = (front[i.val]'(by rw [h.length_eq hfit]; exact i.isLt)).1.term := by
  have hi : i.val < front.length := by rw [h.length_eq hfit]; exact i.isLt
  unfold LinkForm.code LinkForm.tags
  dsimp only
  rw [h.rows, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega),
    List.getElem_append_left hi]
  rfl

theorem Rows.ofFn_code (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (idx : P21.Path.Index d x.t) :
    List.ofFn (code z (idx, I)) = front.map (fun q => q.1.term) := by
  apply List.ext_getElem (by simp [h.length_eq hfit])
  intro i hi hi'
  rw [List.getElem_ofFn, List.getElem_map, h.code_eq hfit]

theorem Rows.tags (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (idx : P21.Path.Index d x.t) :
    LinkForm.tags I = List.ofFn (code z (idx, I)) ++ [qb.1.term] := by
  rw [h.ofFn_code hfit, LinkForm.tags, h.rows, List.map_append]
  rfl

theorem Rows.issue_val (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    (htm : I.recd.base.tmark = j.val) (i : Fin z.1) :
    (issue z j i).val = I.recd.base.strPiv[i.val]'(by
      rw [← h.length, h.length_eq hfit]; exact i.isLt) := by
  have hi : i.val < front.length := by rw [h.length_eq hfit]; exact i.isLt
  have hip : i.val < I.recd.base.strPiv.length := h.length ▸ hi
  have issue_recover (xs : List ℕ) (j n : ℕ) (hp : (xs ++ [j]).Pairwise (· < ·))
      (hn : n < xs.length) : j - ((P12.gaps j xs).drop n).sum = xs[n] := by
    induction xs generalizing n with
    | nil => simp at hn
    | cons a xs ih =>
      cases n with
      | zero =>
        have hj : a < j := (List.pairwise_cons.mp hp).1 j (by simp)
        rw [List.drop_zero, (P12.gaps_spec j _ hp).2.2]
        simp only [List.head?_cons, Option.getD_some, List.getElem_cons_zero]
        omega
      | succ n =>
        exact ih n (List.pairwise_cons.mp hp).2 (Nat.lt_of_succ_lt_succ hn)
  have hk : (issue z j i).val = I.recd.base.strPiv[i.val] := by
    change j.val - ((List.ofFn z.2.2.2.1).drop i.val).sum = _
    rw [hfit.2, ← htm]
    exact issue_recover _ _ _ hpw hip
  exact hk

/-- Each profile coordinate points to the actual issuing pivot. -/
theorem Rows.issue_spec (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    (htm : I.recd.base.tmark = j.val) (idx : P21.Path.Index d x.t) (i : Fin z.1) :
    let k := issue z j i
    let g := z.2.2.2.1 i
    let c := code z (idx, I) i
    (k.val, k.val + g) ∈ spans I ∧ 0 < g ∧ k.val + g ≤ j.val ∧
      D5.stopGap I.recd.base k.val = g ∧
      front[i.val]'(by rw [h.length_eq hfit]; exact i.isLt) = stopRow x w k c ∧
      c ∈ insert CTerm.static (extra x w z j i) := by
  dsimp only
  have hi : i.val < front.length := by rw [h.length_eq hfit]; exact i.isLt
  have his : i.val < (spans I).length := h.stops.length_eq ▸ hi
  have hk := h.issue_val hfit hpw htm i
  let ij := (spans I)[i.val]
  have hstop : Stop x w front[i.val] ij := h.stops.get hi his
  have hij : ij ∈ spans I := List.getElem_mem his
  have hki : ij.1 = (issue z j i).val := by
    refine Eq.trans ?_ hk.symm
    exact congrArg Prod.fst (List.getElem_zip (l := I.recd.base.strPiv)
      (l' := I.recd.base.strPiv.tail ++ [I.recd.base.tmark]) (i := i.val) (h := his))
  have hgj : ij.2 - ij.1 = z.2.2.2.1 i := by
    have hg := congrArg (fun l => l[i.val]?) (h.gaps hfit)
    simp only [List.getElem?_ofFn, dif_pos i.isLt, List.getElem?_map,
      List.getElem?_eq_getElem his, Option.map_some, Option.some.injEq] at hg
    exact hg
  obtain ⟨hgap, hlt, hle⟩ := stopGap_of_pairwise (a := ij.1) (b := ij.2) hpw hij
  have hkg : (issue z j i).val + z.2.2.2.1 i = ij.2 := by omega
  rw [hkg, ← htm, h.code_eq hfit]
  refine ⟨by rwa [← hki], by omega, hle, by rw [← hki, hgap, hgj], ?_⟩
  obtain ⟨hpos, hrow, htag⟩ := hstop
  have hfin : (⟨ij.1, hpos⟩ : Fin x.t) = issue z j i := Fin.ext hki
  rw [hfin, hki] at hrow
  rw [hfin, hgj, hki] at htag
  refine ⟨hrow, mem_insert.mpr ?_⟩
  rcases htag with hs | ⟨r, hr, he⟩
  · exact Or.inl hs
  exact Or.inr (mem_image.mpr ⟨r, mem_range.mpr hr, he.symm⟩)

theorem Rows.front_eq (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    (htm : I.recd.base.tmark = j.val) (idx : P21.Path.Index d x.t) :
    front = List.ofFn fun i => stopRow x w (issue z j i) (code z (idx, I) i) := by
  refine List.ext_getElem (by simp [h.length_eq hfit]) fun i hi hi' => ?_
  rw [List.getElem_ofFn]
  exact (h.issue_spec hfit hpw htm idx ⟨i, h.length_eq hfit ▸ hi⟩).2.2.2.2.1

theorem Rows.code_marked (h : Rows L p x w I front qb) (hfit : P12.FitsProfile I z)
    (idx : P21.Path.Index d x.t) (hb : qb.1.term = .static)
    (hu : ∃ q ∈ D4.rows I.recd, q.1.term ≠ .static) :
    ∃ i, code z (idx, I) i ≠ .static := by
  obtain ⟨q, hq, ht⟩ := hu
  have hm : q.1.term ∈ LinkForm.tags I := List.mem_map.mpr ⟨q, hq, rfl⟩
  rw [h.tags hfit idx, hb] at hm
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp ((List.mem_append.mp hm).resolve_right (by simpa using ht))
  exact ⟨i, fun he => ht (hi.symm.trans he)⟩

end

/-- Fixing the source arm, alternative and terminal term leaves the
ordinary ordered link menu with no additional terminal multiplicity. -/
theorem code_spec (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    (z : P12.Profile d) (j : Fin x.t) (idx : P21.Path.Index d x.t) (s : Fin d)
    (leg : List ℕ) (alt : Option (ℕ × Bool)) (tb : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ y ∈ S, FreeIso L p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L p x w [y.2.hist] ∧
      D4.filterPair L x w y.2.recd y.2.recd ∧ isOptPart L p x y.2 ∧ HasShort y.2 ∧
      P12.FitsProfile y.2 z ∧ y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      y.2.recd.base.rows.getLast?.map D4.mainLeg = some leg ∧
      y.2.recd.base.rows.getLast?.map RowD.alt = some alt ∧
      y.2.recd.base.rows.getLast?.map RowD.term = some tb) :
    Set.InjOn (code z) (S : Set (P21.Path.Index d x.t × Part d x.t)) ∧
      (∀ y ∈ S, ∀ i, code z y i ∈ insert CTerm.static (extra x w z j i)) := by
  constructor
  · intro y hy y' hy' he
    obtain ⟨hF, hd₁, hf₁, ho, hn, hfit, hi, _, hs, hl, ha, ht⟩ := hS y hy
    obtain ⟨hF', hd₂, hf₂, ho', hn', hfit', hi', _, hs', hl', ha', ht'⟩ := hS y' hy'
    obtain ⟨_, _, h₁⟩ := rows_of_decorate hd₁ hf₁ ho hn
    obtain ⟨_, _, h₂⟩ := rows_of_decorate hd₂ hf₂ ho' hn'
    have hind := hi.trans hi'.symm
    refine Prod.ext hind (unique_of_idx_tslot_leg_alt_tags hd L p x hr hg w hF
      (by rw [hind]; exact hF') h₁ h₂ (hs.trans hs'.symm)
      (hl.trans hl'.symm) (ha.trans ha'.symm) ?_)
    rw [h₁.baseRows, List.getLast?_concat, Option.map_some, Option.some.injEq] at ht
    rw [h₂.baseRows, List.getLast?_concat, Option.map_some, Option.some.injEq] at ht'
    rw [h₁.tags hfit y.1, h₂.tags hfit' y'.1, ht, ht']
    exact congrArg (fun c => List.ofFn c ++ [tb]) he
  · intro y hy i
    obtain ⟨hF, hd', hfp, ho, hn, hf, _, htm, _⟩ := hS y hy
    obtain ⟨_, _, _, hp, _, front, qb, hh⟩ :=
      structure_rows hd L p x hr hg w hF.1 hF.2.1 hd' hfp ho hn
    exact (hh.issue_spec hf hp htm y.1 i).2.2.2.2.2

section
variable (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
  (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
  (z : P12.Profile d) (j : Fin x.t)
  (S : Finset (P21.Path.Index d x.t × Part d x.t))
  (hS : ∀ y ∈ S, FreeIso L p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L p x w [y.2.hist] ∧
    D4.filterPair L x w y.2.recd y.2.recd ∧ isOptPart L p x y.2 ∧ HasShort y.2 ∧ P12.FitsProfile y.2 z ∧ y.2.recd.base.tmark = j.val)
  (hne : S.Nonempty)
include hd hr hg hS hne

theorem issue_sites :
    Function.Injective (fun i => (issue z j i).castSucc) ∧
      ∀ y ∈ S, ∀ i, (issue z j i).castSucc ∈ Fibre.footprint L [y.2] := by
  have hs (y : P21.Path.Index d x.t × Part d x.t) (hy : y ∈ S) :
      StrictMono (fun i => (issue z j i).castSucc) ∧
        ∀ i, (issue z j i).castSucc ∈ Fibre.footprint L [y.2] := by
    obtain ⟨hF, hdec, hfp, hopt, hns, hfit, htm⟩ := hS y hy
    obtain ⟨_, _, _, hp, _, front, qb, hrows⟩ :=
      structure_rows hd L p x hr hg w hF.1 hF.2.1 hdec hfp hopt hns
    have hk := hrows.issue_val hfit hp htm
    constructor
    · intro i i' hi
      change (issue z j i).val < (issue z j i').val
      rw [hk i, hk i']
      exact List.pairwise_iff_getElem.mp (List.pairwise_append.mp hp).1 i.val i'.val
        (by rw [← hrows.length, hrows.length_eq hfit]; exact i.isLt)
        (by rw [← hrows.length, hrows.length_eq hfit]; exact i'.isLt) hi
    · intro i
      exact free_pivot_mem hd hr hg hF (issue z j i) (by rw [hk i]; exact List.getElem_mem _)
  obtain ⟨y, hy⟩ := hne
  exact ⟨(hs y hy).1.injective, fun y hy => (hs y hy).2⟩

theorem issue_sites' :
    Function.Injective (fun i => (Sum.inl (issue z j i).castSucc : Site' x)) ∧
      ∀ y ∈ S, ∀ i, Sum.inl (issue z j i).castSucc ∈ footprint' L x [y.2] := by
  obtain ⟨hinj, hmem⟩ := issue_sites hd L p x hr hg w z j S hS hne
  refine ⟨fun _ _ he => hinj (Sum.inl.inj he), ?_⟩
  intro y hy i
  rw [footprint'_eq_union]
  exact mem_union_left _ (mem_image_of_mem Sum.inl (hmem y hy i))

end

section
variable {m : ℕ}

/-! ### Window and pad control for short singletons -/


theorem site (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hopt : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I)
    {h_alt : ℕ}
    (hh_eq : (I.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt)
    {t : Fin (x.t + 1)} (ht : t ∈ Fibre.footprint (plan hd Q ε h) [I]) :
    t.val ∈ I.recd.base.pad (plan hd Q ε h).block.toV1 ∪
      Icc (I.recd.base.tmark + 1) (I.recd.base.tmark + h_alt) := by
  classical
  let L₀ := plan hd Q ε h
  have hg : 2 ≤ L₀.block.g := two_le_plan_g hd Q ε h
  obtain ⟨hF, _, _, j, front, _, q_back, _, alt, _, _, _, _, _,
    _, _, _, _, _, _, hjt, htm, _, _, _, hfa_front, _, _, _, _,
    _, _, hqb_pos, _, hqb_alt, _, _, _, _, _, _, _, _, _, hIeq, _, htgt⟩ :=
    part_structure hd L₀ p x hr hg w hidx hsp hdec hfp hopt hshort
  have hrows_list : I.recd.base.rows = front.map Prod.fst ++ [q_back.1] := by
    rw [hIeq, emit_nil_recd]; simp [D4.project]
  rw [hrows_list, List.getLast?_append_of_ne_nil _ (by simp)] at hh_eq
  have hh_val : (alt.map Prod.fst).getD 0 = h_alt := by
    have : (q_back.1.alt.map Prod.fst).getD 0 = h_alt := by simpa using hh_eq
    rwa [hqb_alt] at this
  obtain ⟨B, v, ha, _, _, _, _, _, hw, hterm, hstr, _, hmark, _, _, _, _⟩ :=
    free_one_part hd hr hg hF
  have hin := (P23.sentinel_valid L₀ p x (n := rounds L₀ p x ∅) hr hg ha).1
  have hfirst : I.recd.base.first ≤ v.s := by
    have hgap := P3.Barrier.all_gaps hin.gap hin.lohi
    have hgp : ∀ ys : List (Item d), ys.Pairwise (fun x₁ x₂ => x₁.hi + L₀.block.g < x₂.lo) →
        (SC.Phi.words ys).Pairwise (fun u₁ u₂ => u₁.e < u₂.s) := by
      intro ys hp
      induction ys with
      | nil => simp [SC.Phi.words]
      | cons y ys ih =>
        obtain ⟨hf, htl⟩ := List.pairwise_cons.mp hp
        cases y with
        | ob => exact ih htl
        | wd u0 =>
          refine List.pairwise_cons.mpr ⟨fun v' hv' => ?_, ih htl⟩
          obtain ⟨z', hz', hzu⟩ := List.mem_filterMap.mp hv'
          cases z' <;> simp at hzu
          subst hzu
          exact lt_of_le_of_lt (Nat.le_add_right ..) (hf _ hz')
    have hpw := hgp _ hgap
    have ho : ∀ u ∈ B.stretch ++ [v], u.s ≤ u.e := fun u hu =>
      hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp (hw.symm ▸ hu))
    rw [hw] at hpw
    rw [IRec.first, hstr, hterm]
    cases hb : B.stretch with
    | nil => exact le_rfl
    | cons u us =>
      rw [hb] at hpw ho
      exact (ho u (by simp)).trans ((List.pairwise_append.mp hpw).2.2 u (by simp) v (by simp)).le
  have hlast : I.recd.base.last = v.e := by rw [IRec.last, hterm]
  have hv : v ∈ SC.Phi.words (P21.Path.replayAt L₀ p x ∅ idx).work := by rw [hw]; simp
  have hvp : v.s ≤ P12.pivot v ∧ P12.pivot v ≤ v.e := by
    have hlo : v.s ≤ v.e := hin.lohi _ (SC.Phi.N.lemmaN_mem_words.mp hv)
    have hpos := (hin.pos v hv).2
    unfold WWord.StPos at hpos
    unfold P12.pivot
    cases hs : v.st <;> simp [hs, WSt.cdPiv] at hpos ⊢ <;> omega
  have hpad (u : ℕ) (hul : v.s ≤ u) (hur : u ≤ v.e) :
      u ∈ I.recd.base.pad (plan hd Q ε h).block.toV1 := by
    change u ∈ Icc (I.recd.base.first - 1) (I.recd.base.last + L₀.block.g - 1)
    exact mem_Icc.mpr (by omega)
  simp only [Fibre.footprint, List.map_singleton, List.foldr_cons, List.foldr_nil, union_empty,
    Fibre.sites, mem_insert, mem_filter, mem_univ, true_and] at ht
  rcases ht with rfl | ht
  · apply mem_union_left
    change min x.t I.recd.base.term.s ∈ _
    rw [hterm]
    rw [min_eq_right (by omega : v.s ≤ x.t)]
    exact hpad _ le_rfl (hvp.1.trans hvp.2)
  have hf : ∀ q ∈ front, q.1.suppWin = ∅ ∧ q.1.tgt = none := by
    intro q hq
    obtain ⟨_, _, _, he, _⟩ := forall2_mem_left'' hfa_front hq
    rw [he]
    exact ⟨rfl,rfl⟩
  rcases mem_union.mp ht with h | h
  · rcases mem_union.mp h with h | h
    · exact mem_union_left _ h
    apply mem_union_right
    unfold IRec.wins at h
    rw [hrows_list, List.map_append, List.map_singleton, List.foldr_append, List.foldr_cons,
      List.foldr_nil, union_empty] at h
    have hfn : ∀ l : List RowD, (∀ r ∈ l, r.suppWin = ∅) →
        List.foldr (· ∪ ·) q_back.1.suppWin (l.map RowD.suppWin) = q_back.1.suppWin := by
      intro l hl
      induction l with
      | nil => rfl
      | cons r ls ih =>
        simp only [List.map_cons, List.foldr_cons, hl r List.mem_cons_self, empty_union]
        exact ih fun r' hr' => hl r' (List.mem_cons_of_mem _ hr')
    have hm : ∀ r ∈ front.map Prod.fst, r.suppWin = ∅ := by
      intro r hr
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      exact (hf _ hq).1
    rw [hfn _ hm, RowD.suppWin, hqb_alt, hqb_pos] at h
    rw [htm, ← hh_val]
    cases alt with
    | none => exact False.elim ((notMem_empty _) h)
    | some p' => cases p'; exact h
  · apply mem_union_left
    unfold IRec.tgts at h
    rw [hrows_list, List.mem_toFinset, List.mem_filterMap] at h
    obtain ⟨r, hr, ht⟩ := h
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
      rw [(hf _ hq).2] at ht
      cases ht
    · rw [List.mem_singleton.mp hr, htgt] at ht
      rw [← Option.some.inj ht, ← htm, hmark]
      exact hpad _ hvp.1 hvp.2

/-- Only the terminal alternative can contribute a window beyond the pad. -/
theorem footprint_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (hr : 1 ≤ p.R) (w : Word d x.t)
    {idx : P21.Path.Index d x.t} (hidx : idx ∈ P21.Path.indices (plan hd Q ε h) p x ∅)
    {I : Part d x.t} (hsp : [I] ∈ split (plan hd Q ε h) p x (P21.Path.replayAt (plan hd Q ε h) p x ∅ idx))
    (hdec : [I] ∈ D4.decorate (plan hd Q ε h) p x w [I.hist])
    (hfp : D4.filterPair (plan hd Q ε h) x w I.recd I.recd)
    (hopt : isOptPart (plan hd Q ε h) p x I) (hshort : HasShort I)
    {h_alt : ℕ}
    (hh_eq : (I.recd.base.rows.getLast?.map fun q => (q.alt.map Prod.fst).getD 0) = some h_alt) :
    let L₀ := plan hd Q ε h
    let k := I.recd.base.kDeg
    let l := I.recd.base.lCont
    let G := I.recd.base.Gst
    let padB := G + (D0.span d (D0.small hd ε) + 2 * L₀.block.g + 4) * k + l + (L₀.block.g + 1)
    (footprint' L₀ x [I]).card ≤ padB + h_alt := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  have hF : FreeIso L₀ p x idx I := ⟨hidx, hsp, by rw [hopt.1]; decide⟩
  have hpad_le := free_pad_card_le hd Q ε h p x hr hF
  have hmat_empty : matDarts x [I] = ∅ := single_opt_matDarts_empty L₀ p x w hdec hopt.1
  rw [footprint'_eq_union, hmat_empty, image_empty, union_empty,
    card_image_of_injective _ Sum.inl_injective]
  have hsub : (Fibre.footprint L₀ [I]).image Fin.val ⊆ I.recd.base.pad L₀.block.toV1 ∪
      Icc (I.recd.base.tmark + 1) (I.recd.base.tmark + h_alt) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hn
    exact site hd Q ε h p x hr w hidx hsp hdec hfp hopt hshort hh_eq ht
  rw [← card_image_of_injOn (fun _ _ _ _ he => Fin.ext he)]
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hpad_le ?_))
  rw [Nat.card_Icc]
  omega

end

end CritFPTAS.CA1V2J.P16.P16K3.ShortForm
end
