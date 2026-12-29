import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12
import CritFPTAS.CA1V2_P12_alt_codex_Charge

/-! # P12. A fixed absolute final work list and the conserved input degree

The restoration and sentinel arguments below adapt the parallel P12
codex2 proof of profile_words. Here we also keep track of the input
degree and the number of original words throughout the clean replay. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21.Path D4
variable {d t g : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## The normalized profile determines the absolute free words

The shift calculation is the one for the W3 tree in SCWordsN_w3_tree.
The bounds on the working intervals prevent truncation of coordinates.
-/

private def RecPosOK {d : ℕ} (r : SC.Phi.Rec d) : Prop :=
  r.s ≤ r.e ∧ ∀ I ∈ r.wint, r.s ≤ I.1 ∧ I.1 ≤ I.2 ∧ I.2 ≤ r.e

private def WordPosOK {d : ℕ} (w : WWord d) : Prop :=
  RecPosOK w.toRec ∧ w.StPos

private theorem wordPosOK_of_inv_wi {d g : ℕ} {c : List (Item d)} {w : WWord d}
    (hI : Inv g c) (hW : ∀ x ∈ words c, SC.Phi.N.lemmaN_WI x) (hw : w ∈ words c) :
    WordPosOK w := by
  have hmem : Item.wd w ∈ c := SC.Phi.N.lemmaN_mem_words.mp hw
  have hse : w.s ≤ w.e := hI.lohi (Item.wd w) hmem
  exact ⟨⟨hse, (hW w hw).1.2.1⟩, (hI.pos w hw).2⟩

private theorem recShift_toRec {d : ℕ} (δ : ℤ) (w : WWord d) :
    (w.shift δ).toRec = recShift δ w.toRec := rfl

private theorem toNat_add_shift {a : ℕ} {δ₁ δ₂ : ℤ} (h1 : 0 ≤ (a : ℤ) + δ₁) :
    (((a : ℤ) + δ₁).toNat + δ₂).toNat = ((a : ℤ) + (δ₁ + δ₂)).toNat := by
  rw [Int.toNat_of_nonneg h1, add_assoc]

private theorem recShift_add {d : ℕ} (δ₁ δ₂ : ℤ) {r : SC.Phi.Rec d} (hr : RecPosOK r)
    (h1 : 0 ≤ (r.s : ℤ) + δ₁) :
    recShift δ₂ (recShift δ₁ r) = recShift (δ₁ + δ₂) r := by
  cases r with
  | mk s e N osp deg l jn sc stg rn hist wint =>
      rcases hr with ⟨hse, hwi⟩
      dsimp only at h1 hse hwi
      simp only [recShift, List.map_map, SC.Phi.Rec.mk.injEq, true_and]
      refine ⟨toNat_add_shift h1, toNat_add_shift (by omega), ?_⟩
      refine List.map_congr_left fun I hI => ?_
      obtain ⟨hI1, hI2, -⟩ := hwi I hI
      exact Prod.ext (toNat_add_shift (by omega)) (toNat_add_shift (by omega))

private theorem side_shift_add {d : ℕ} (δ₁ δ₂ : ℤ) {x : Side d} (h1 : 0 ≤ (x.piv : ℤ) + δ₁) :
    (x.shift δ₁).shift δ₂ = x.shift (δ₁ + δ₂) := by
  cases x
  simp only [Side.shift, Side.mk.injEq, and_true]
  exact toNat_add_shift h1

private theorem wword_shift_add {d : ℕ} (δ₁ δ₂ : ℤ) {w : WWord d} (hw : WordPosOK w)
    (h1 : 0 ≤ (w.s : ℤ) + δ₁) :
    (w.shift δ₁).shift δ₂ = w.shift (δ₁ + δ₂) := by
  rcases w with ⟨r, st, mk⟩
  obtain ⟨hr, hsp⟩ := hw
  have h1' : 0 ≤ (r.s : ℤ) + δ₁ := h1
  show WWord.mk (recShift δ₂ (recShift δ₁ r)) ((st.shift δ₁).shift δ₂) mk =
    WWord.mk (recShift (δ₁ + δ₂) r) (st.shift (δ₁ + δ₂)) mk
  congr 1
  · exact recShift_add δ₁ δ₂ hr h1'
  · unfold WWord.StPos at hsp
    cases st with
    | U1 x =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega)]
    | U2 i Lf =>
        dsimp only at hsp
        simp only [WSt.shift, toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | U3 x i =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega),
          toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]
    | CO x y =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega),
          side_shift_add δ₁ δ₂ (x := y) (by omega)]
    | CP x =>
        dsimp only at hsp
        simp only [WSt.shift, side_shift_add δ₁ δ₂ (x := x) (by omega)]
    | CD i =>
        dsimp only at hsp
        simp only [WSt.shift, toNat_add_shift (a := i) (δ₁ := δ₁) (δ₂ := δ₂) (by omega)]

private theorem shift_descOf {d : ℕ} {w : WWord d} (hw : WordPosOK w) (b : ℤ) :
    (descOf w).shift b = w.shift (b - (w.s : ℤ)) := by
  unfold descOf
  rw [wword_shift_add _ _ hw (by omega)]
  congr 1; omega


private theorem restore {w : WWord d} (hw : WordPosOK w) :
    (descOf w).shift w.s = w := by
  rw [shift_descOf hw, sub_self]
  rcases w with ⟨⟨s,e,N,b,c,l,j,m,f,a,r,z⟩,st,mk⟩
  have side (x : Side d) : x.shift 0 = x := by cases x; simp [Side.shift]
  have st0 : st.shift 0 = st := by cases st <;> simp [WSt.shift, side]
  simp [WWord.shift,st0]

private theorem restore_end {v u : WWord d} (hv : WordPosOK v) (hu : WordPosOK u)
    (he : v.e = u.e) (hd : descOf v = descOf u) : v = u := by
  have hh := congrArg (fun w : WWord d => w.e) hd
  change ((v.e : ℤ) + - (v.s : ℤ)).toNat = ((u.e : ℤ) + - (u.s : ℤ)).toNat at hh
  have h1 := hv.1.1
  have h2 := hu.1.1
  have hs : v.s = u.s := by omega
  exact (restore hv).symm.trans (by rw [hd,hs]; exact restore hu)

private theorem desc_pivot {v : WWord d} (hv : WordPosOK v) :
    pivot (descOf v) + v.s = pivot v := by
  have hp := hv.2
  unfold WWord.StPos at hp
  cases hs : v.st <;> simp [pivot,descOf,WWord.shift,hs,WSt.shift,WSt.cdPiv] at hp ⊢
  omega

private theorem restore_list {vs us : List (WWord d)}
    (hv : ∀ w ∈ vs, WordPosOK w) (hu : ∀ w ∈ us, WordPosOK w)
    (he : vs.map pivot = us.map pivot) (hd : vs.map descOf = us.map descOf) : vs = us := by
  induction vs generalizing us with
  | nil => simpa using he.symm
  | cons v vs ih =>
    cases us with
    | nil => simp at he
    | cons u us =>
      simp only [List.map_cons,List.cons.injEq] at he hd
      have a := hv v List.mem_cons_self
      have b := hu u List.mem_cons_self
      have hs := desc_pivot a
      rw [he.1,hd.1] at hs
      have hsu : v.s = u.s := Nat.add_left_cancel (hs.trans (desc_pivot b).symm)
      exact congrArg₂ List.cons ((restore a).symm.trans (by rw [hd.1,hsu]; exact restore b))
        (ih (fun _ h => hv _ (List.mem_cons_of_mem _ h))
          (fun _ h => hu _ (List.mem_cons_of_mem _ h)) he.2 hd.2)

private theorem gaps_injective {j : ℕ} {s t : List ℕ}
    (hs : (s ++ [j]).Pairwise (· < ·)) (ht : (t ++ [j]).Pairwise (· < ·))
    (hgap : gaps j s = gaps j t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [gaps]
  | cons a s ih =>
    cases t with
    | nil => simp [gaps] at hgap
    | cons b t =>
      have he := (gaps_spec j _ hs).2.2
      have he' := (gaps_spec j _ ht).2.2
      simp only [List.cons_append,List.pairwise_cons] at hs ht
      have ha := hs.1 j (by simp)
      have hb := ht.1 j (by simp)
      rw [hgap,he'] at he
      simp only [List.head?_cons,Option.getD_some] at he
      exact congrArg₂ List.cons (by omega) (ih hs.2 ht.2 (List.cons.inj hgap).2)

variable {L : Plan d} {p : Par} {x : Instc d} {I J : Part d x.t}
    {n n' : Name L p x} {a b : Replay d x.t} {z : Profile d}

private theorem end_from_iv (hg : 2 ≤ L.block.g) (hI : D9.fits L p x n I) :
    (iv L p x n).start.val + (iv L p x n).len = I.recd.base.last + L.block.g := by
  obtain ⟨hs,hl,_,_⟩ := D9.iv_data L p x n
  rw [← hI.2.2.1] at hs hl
  change (iv L p x n).start.val = I.recd.base.padStart at hs
  change (iv L p x n).len = I.recd.base.last + L.block.g - 1 + 1 - I.recd.base.padStart at hl
  have hp : 1 ≤ (iv L p x n).len := (iv L p x n).data.property.1
  omega

private theorem final_pos (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x ∅) : ∀ v ∈ words a.work, WordPosOK v := by
  have hi := (P23.sentinel_valid L p x (n:=rounds L p x ∅) hr hg ha).1
  obtain ⟨hs,he⟩ := P23.sentinel_reach L p x (n:=rounds L p x ∅) ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
  have hok := P3.initial_ok hs hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  exact fun _ hv => wordPosOK_of_inv_wi hi
    (SC.Phi.N.lemmaN_reach SC.Phi.N.lemmaI hok hg he) hv


private theorem split_block (hc : [I] ∈ split L p x a) :
    ∃ B, [B] ∈ group L.block.g a a.work [] ∧ I.hist = restrictTo L.block.g p.R a B := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  have he := menu_hist L p x (mem_toList.mp (List.mem_filter.mp hm).1)
  have hl := congrArg List.length he
  simp only [List.length_map,List.length_singleton] at hl
  obtain ⟨B,rfl⟩ := List.length_eq_one_iff.mp hl.symm
  exact ⟨B,hbs,(List.cons.inj he).1⟩

private theorem result_data (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x ∅) (hc : [I] ∈ split L p x a)
    (hi : D9.fits L p x n I) (hz : FitsProfile I z) :
    ∃ v, I.recd.base.term = v.toRec ∧ I.recd.base.str = (stretch I.hist).map WWord.toRec ∧
      words a.work = stretch I.hist ++ [v] ∧ P23.Clean a ∧
      (∀ i ∈ D2.support p.R a.src, ∃ u ∈ words a.work, i ∈ Icc u.s u.e) ∧
      (iv L p x n).start.val + (iv L p x n).len = v.e + L.block.g ∧
      ((stretch I.hist).map pivot ++ [pivot v]).Pairwise (· < ·) ∧
      List.ofFn z.2.2.2.2 = descOf v :: (stretch I.hist).map descOf ∧
      List.ofFn z.2.2.2.1 = gaps (pivot v) ((stretch I.hist).map pivot) := by
  have hk := hi.1
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hk
  obtain ⟨v,hv,he,hstr₀,ht,hp,hm⟩ := split_marks hc List.mem_cons_self hk.1.1.1
  obtain ⟨B,hB,hist⟩ := split_block hc
  have hterm : B.terminal = .wd v := by
    rw [hist] at hv
    change (B.stretch.map Item.wd ++ [B.terminal]).getLast?.getD _ = _ at hv
    simpa using hv
  have hstr : stretch I.hist = B.stretch := by
    rw [hist]
    change words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]
    simp [words,List.filterMap_map]
  obtain ⟨hw,_,hclean,hs⟩ := P23.single_free hd L p x hr hg ha hB hterm
  obtain ⟨_,l,r,hseg⟩ := P21.split_segment hc List.mem_cons_self hk.1.1.1
  rw [he] at hseg
  have ha' := (P23.sentinel_valid L p x (n:=rounds L p x ∅) hr hg ha).1
  have hord := pivot_order ha' hseg
  rw [List.map_append,List.map_singleton] at hord
  obtain ⟨⟨u,hu,hdsc⟩,hgap⟩ := hz
  cases Item.wd.inj (hv.symm.trans hu)
  rw [hp,hm] at hgap
  refine ⟨v,ht,hstr₀,by rw [hstr,hw],hclean,hs,?_,hord,hdsc,hgap⟩
  rw [end_from_iv hg hi,IRec.last,ht]

private theorem profile_words (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x ∅) (hc : [I] ∈ split L p x a)
    (hi : D9.fits L p x n I) (hz : FitsProfile I z)
    (hb : b ∈ finals L p x ∅) (hc' : [J] ∈ split L p x b)
    (hi' : D9.fits L p x n' J) (hz' : FitsProfile J z)
    (hiv : iv L p x n = iv L p x n') :
    words a.work = words b.work := by
  obtain ⟨v,_,_,hw,_,_,he,ho,hdsc,hgap⟩ := result_data hd hr hg ha hc hi hz
  obtain ⟨u,_,_,hw',_,_,he',ho',hdsc',hgap'⟩ := result_data hd hr hg hb hc' hi' hz'
  have hv := final_pos hr hg ha
  have hu := final_pos hr hg hb
  rw [hw] at hv
  rw [hw'] at hu
  rw [hiv,he'] at he
  obtain ⟨heq,hd'⟩ := List.cons.inj (hdsc.symm.trans hdsc')
  have hvu := restore_end (hv v (by simp)) (hu u (by simp)) (Nat.add_right_cancel he.symm) heq
  subst u
  have hp := gaps_injective ho ho' (hgap.symm.trans hgap')
  rw [hw,hw',restore_list (fun w h => hv w (List.mem_append_left _ h))
    (fun w h => hu w (List.mem_append_left _ h)) hp hd']


/-! ## There are only the two original, empty obstacles -/

private theorem support_window {ys : List (Item d)}
    (hi : Inv g ys) (ht : ∀ y ∈ ys, y.hi ≤ t) {i : ℕ}
    (hm : ∃ w ∈ words ys, i ∈ Icc w.s w.e) : g < i ∧ i + g < t := by
  obtain ⟨w,hw,h⟩ := hm
  have hv := SC.Phi.N.lemmaN_mem_words.mp hw
  obtain ⟨l,r⟩ := mem_Icc.mp h
  have hh := P3.separated hi.gap hi.lohi
  constructor
  · obtain ⟨a,b,c,he⟩ := hi.head
    obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp he
    rw [hu] at hh hv
    have h₁ : b + g < w.s :=
      (List.pairwise_cons.mp hh).1 (.wd w) (by simpa using hv)
    omega
  · obtain ⟨a,b,c,he⟩ := hi.last
    obtain ⟨u,hu⟩ := List.getLast?_eq_some_iff.mp he
    have hb : b ≤ t := ht (.ob a b c) (by rw [hu]; simp)
    have hab : a ≤ b := hi.lohi (.ob a b c) (by rw [hu]; simp)
    rw [hu] at hh hv
    have h₁ : w.e + g < a := (List.pairwise_append.mp hh).2.2
      (.wd w) (by simpa using hv) (.ob a b c) List.mem_cons_self
    omega

private theorem obstacles_old (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {f : ℕ} (ha : a ∈ P23.sentinel L p x f) (hc : P23.Clean a)
    {l r : ℕ} {att : List (SC.Phi.Rec d)} (hm : Item.ob l r att ∈ a.work) :
    Item.ob l r att ∈ (start L p x ∅ a.src).work := by
  induction f generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact hm
  | succ f ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨m,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hmove : m ∈ D3.moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',v,hv⟩ := P23.clean_advance hg hi hmove hn ht hc
      let layer : D3.Layer d := ⟨b.work,fun _ _ => 0,[]⟩
      apply ih hb hc'
      rcases P3.Cut.old_or_result (l:=layer) hmove hm with h|h
      · exact h
      · rw [hv] at h; contradiction
    · rw [List.mem_singleton] at h
      subst a
      exact ih hb hc hm



section Degree
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux D2 P3 P3.Barrier D3

/-! Degree projection of the decoder, adapted from the private
calculation in CA1V2_P4, lines 307–403. -/
private def deg : Item d → ℕ
  | .wd v => v.deg
  | .ob .. => 0

private def Added (b : Item d) (v : WWord d) (c : Item d) (l r : Bool) (y : Item d) :=
  ∀ u, y = .wd u → u.deg = v.deg + (if r then deg c else 0) + (if l then deg b else 0)

section
variable {b c y : Item d} {v : WWord d} {l r : Bool} {es : List (Ev d)}

private theorem cl_add {a : SC.Phi.Rec d} {xs : List (Side d)}
    (ha : a.deg = v.deg) (hy : clNew b a v.mrk xs l r c = some y) :
    Added b v c l r y := by
  unfold clNew at hy
  split at hy
  · contradiction
  dsimp only at hy
  split at hy
  · intro u hu
    subst y
    cases b <;> cases c <;> cases l <;> cases r <;> simp [attNew] at hy
  · obtain ⟨st,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    intro u hu
    obtain rfl := Item.wd.inj hu
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jw,SC.Phi.Rec.absorb,ha,deg]

private theorem run_deg (dir : Dir) (a : SC.Phi.Rec d) (xs : List (Side d)) (o : ROut d) :
    (applyRun dir a xs o).1.deg = a.deg := by
  cases dir <;> cases o <;> rfl

private theorem pair_add {a : SC.Phi.Rec d} {xs : List (Side d)} {ls rs : Option D2.Span}
    (ha : a.deg = v.deg) (hy : nwPair g b v c a xs ls rs es = some y) :
    Added b v c (jLE es) (jRE es) y := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some y)
      (hl : jLE es = isExh o) (hr : jRE es = isExh o') :
      Added b v c (jLE es) (jRE es) y := by
    rw [hl,hr]
    simp only [pairNew,applyRun_j] at h
    exact cl_add (by rw [run_deg,run_deg,ha]) h
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp .none o h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    exact hp o o' h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
  · contradiction

private theorem nw_add (hy : nw g b v c es = some y) : Added b v c (jLE es) (jRE es) y := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  obtain ⟨he,hcl⟩ := brOf_spec hB
  rw [he]
  cases B with
  | fin ev wi st mk =>
    simp only [brPre] at hcl
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    simp [brEvs,jLE_of_clean hcl,jRE_of_clean hcl,Added,evR]
  | pair ev wi xs a z tail =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    exact pair_add (a := evR v ev wi) rfl ho
  | tp ev =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · intro u hu
      subst y
      cases c with
      | ob => simp [tpNew] at ho
      | wd w =>
        cases ht : w.st <;> simp [tpNew,ht] at ho <;> subst u <;> rfl
    · contradiction
  | tm ev j =>
    simp only [brPre] at hcl
    rw [brEvs,jLE_clean hcl,jRE_clean hcl]
    simp only [nwBr] at ho
    split at ho
    · intro u hu
      subst y
      cases b with
      | ob => simp [tmNew] at ho
      | wd w =>
        simp only [tmNew] at ho
        split at ho
        · obtain rfl := Item.wd.inj (Option.some.inj ho)
          rfl
        · contradiction
    · contradiction

end


def grades (ys : List (Item d)) := ((words ys).map fun w => w.deg).sum

private lemma grades_eq (ys : List (Item d)) : grades ys = (ys.map deg).sum := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    unfold grades words at *
    cases i <;> simp [deg,ih]

private lemma step_size {ys : List (Item d)} {u : Move d} {v : WWord d}
    (hm : u ∈ moves g ys) (he : u.result = .wd v) :
    grades u.work = grades ys ∧ (words u.work).length ≤ (words ys).length := by
  obtain ⟨hf,_,ho⟩ := Coordinates.move_focus (l:=⟨ys,fun _ _ => 0,[]⟩) hm
  change focus ys = _ at hf
  have hdeg := nw_add ho v he
  rw [grades_eq,grades_eq,(focus_spec hf).1,Move.work,he]
  cases hl : jLE u.events <;> cases hr : jRE u.events <;>
    simp only [hl,hr,Bool.false_eq_true,↓reduceIte] at hdeg <;>
    cases hb : u.left <;> cases hc : u.right <;>
    simp [wrap,words,hdeg,hb,hc,deg,List.filterMap_append] <;> omega

theorem clean_size (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {f : ℕ} (ha : a ∈ P23.sentinel L p x f) (hc : P23.Clean a) :
    grades (start L p x ∅ a.src).work = grades a.work ∧
    (words a.work).length ≤ (words (start L p x ∅ a.src).work).length := by
  induction f generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨rfl,le_rfl⟩
  | succ f ih =>
    have hn := (P23.sentinel_valid L p x hr hg ha).1
    have ht := P23.time_bound L p x hr hg ha
    rw [P23.sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨m,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : m ∈ D3.moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P23.sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',v,hv⟩ := P23.clean_advance hg hi hm hn ht hc
      obtain ⟨he,hl⟩ := step_size hm hv
      obtain ⟨he',hl'⟩ := ih hb hc'
      exact ⟨he'.trans he.symm,hl.trans hl'⟩
    · rw [List.mem_singleton] at h
      subst a
      exact ih hb hc

end Degree

theorem src_at (L : Plan d) (p : Par) (x : Instc d) (i : Index d x.t) :
    (replayAt L p x ∅ i).src = i.1.src := by
  have eq (a : Replay d x.t) (q : List (Choice d)) :
      (perform L.block.g ∅ a q).src = a.src := by
    induction q generalizing a with
    | nil => rfl
    | cons z q ih => exact ih (D3.advance L.block.g ∅ a z.1 z.2)
  exact eq (start L p x ∅ i.1.src) i.2

private theorem only_words {ys : List (Item d)}
    (h : ∀ l r att, Item.ob l r att ∉ ys) : ys = (words ys).map Item.wd := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob l r att => exact (h l r att List.mem_cons_self).elim
    | wd w =>
      exact congrArg (List.cons (.wd w)) (ih fun _ _ _ hp => h _ _ _ (List.mem_cons_of_mem _ hp))

private theorem sentinel_form {ys : List (Item d)} (hi : Inv g ys) (hw : words ys ≠ [])
    (ho : ∀ l r att, Item.ob l r att ∈ ys →
      (l = 0 ∧ r = 0 ∧ att = []) ∨ (l = t ∧ r = t ∧ att = [])) :
    ys = .ob 0 0 [] :: ((words ys).map Item.wd ++ [.ob t t []]) := by
  obtain ⟨a,b,c,hh⟩ := hi.head
  obtain ⟨u,hu⟩ := List.head?_eq_some_iff.mp hh
  obtain ⟨a',b',c',hl⟩ := hi.last
  have hsep := P3.separated hi.gap hi.lohi
  rw [hu] at hw hl hsep ho ⊢
  have hne : u ≠ [] := by rintro rfl; exact hw rfl
  rw [List.getLast?_cons_of_ne_nil hne] at hl
  obtain ⟨v,hv⟩ := List.getLast?_eq_some_iff.mp hl
  rw [hv] at hsep ho ⊢
  have h₁ := ho a b c List.mem_cons_self
  have h₂ := ho a' b' c' (by simp)
  obtain ⟨ha,hv'⟩ := List.pairwise_cons.mp hsep
  have hab : b + g < a' := ha (.ob a' b' c') (by simp)
  obtain ⟨rfl,rfl,rfl⟩ := h₁.resolve_right (by omega)
  obtain ⟨ea,eb,ec⟩ := h₂.resolve_left (by omega)
  subst a' b' c'
  have he := only_words (ys:=v) (by
    intro l r att hm
    have hy := ho l r att (by simp [hm])
    have hy₁ : 0 + g < l := ha (.ob l r att) (by simp [hm])
    have hy₂ : r + g < t :=
      (List.pairwise_append.mp hv').2.2 _ hm (.ob t t []) List.mem_cons_self
    omega)
  simp only [words,List.filterMap_cons,List.filterMap_append,List.filterMap_nil,List.append_nil]
  exact congrArg (fun w => Item.ob 0 0 [] :: (w ++ [.ob t t []])) he


variable {k l G : ℕ} {δ : SchedInterval (x.t+1) (H p x)} {i j : Index d x.t}

/-- The condition on the route after forgetting the decorated singleton. -/
def Hit (L : Plan d) (p : Par) (x : Instc d)
    (δ : SchedInterval (x.t+1) (H p x)) (k l G : ℕ) (z : Profile d) (i : Index d x.t) : Prop :=
  i ∈ indices L p x ∅ ∧ ∃ (I : Part d x.t) (n : Name L p x),
    [I] ∈ split L p x (replayAt L p x ∅ i) ∧ D9.fits L p x n I ∧ FitsProfile I z ∧
    iv L p x n = δ ∧ CA1V2J.shape L p x n = (k,l,G)

theorem final_at (hi : i ∈ indices L p x ∅) :
    replayAt L p x ∅ i ∈ finals L p x ∅ := by
  rw [finals_eq]
  exact List.mem_map_of_mem hi

theorem Hit.bounds (hi : Hit L p x δ k l G z i)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ht : L.block.g+1 < x.t) :
    Interior L.block.g p.R i.1 ∧ grades (start L p x ∅ i.1.src).work = k ∧
    z.1+1 ≤ (words (start L p x ∅ i.1.src).work).length ∧
    (replayAt L p x ∅ i).work = .ob 0 0 [] ::
      ((words (replayAt L p x ∅ i).work).map Item.wd ++ [.ob x.t x.t []]) := by
  obtain ⟨hi,I,n,hc,hf,hz,_,hk⟩ := hi
  have ha := final_at hi
  obtain ⟨v,htm,hstr,hw,hcl,hu,_,_,he,_⟩ := result_data hd hr hg ha hc hf hz
  have hin := (P23.sentinel_valid L p x (n:=rounds L p x ∅) hr hg ha).1
  have hb := P23.time_bound L p x (n:=rounds L p x ∅) hr hg ha
  have hv : Interior L.block.g p.R i.1 := by
    intro q hq
    rw [← src_at L p x i] at hq
    exact support_window hin hb (hu q hq)
  obtain ⟨hdeg,hnum⟩ := clean_size (f:=rounds L p x ∅) hr hg ha hcl
  rw [src_at] at hdeg hnum
  refine ⟨hv,hdeg.trans ?_,le_trans ?_ hnum,?_⟩
  · have hk' : I.recd.base.kDeg = k := by
      unfold CA1V2J.shape at hk
      rw [← hf.2.2.1] at hk
      exact (Prod.mk.inj hk).1
    unfold grades
    rw [hw,← hk',IRec.kDeg,hstr,htm]
    simp [Function.comp_def]
  · have hn := congrArg List.length he
    simp only [List.length_ofFn,List.length_cons,List.length_map] at hn
    rw [hw]
    simp [hn]
  · apply sentinel_form hin (by rw [hw]; simp)
    intro b c att hm
    have hold := obstacles_old (f:=rounds L p x ∅) hr hg ha hcl hm
    rw [src_at] at hold
    unfold start at hold
    rw [cells_work (by omega : 1 ≤ L.block.g) ht (path_of_index L p x hi).1 hv] at hold
    simpa using hold

theorem Hit.same (hi : Hit L p x δ k l G z i) (hj : Hit L p x δ k l G z j)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ht : L.block.g+1 < x.t) :
    (replayAt L p x ∅ i).work = (replayAt L p x ∅ j).work := by
  rw [(hi.bounds hd hr hg ht).2.2.2,(hj.bounds hd hr hg ht).2.2.2]
  obtain ⟨hi,I,n,hc,hf,hz,he,_⟩ := hi
  obtain ⟨hj,J,m,hc',hf',hz',he',_⟩ := hj
  rw [profile_words hd hr hg (final_at hi) hc hf hz (final_at hj) hc' hf' hz'
    (he.trans he'.symm)]

/-- At fixed interval and normalized profile, no powers of the horizon
occur in the count of possible source/route pairs. -/
theorem count_hits (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ht : L.block.g+1 < x.t)
    (A : Finset (Index d x.t)) (ha : ∀ i ∈ A, Hit L p x δ k l G z i) :
    (A.card : ℝ) ≤ recipeBase d ^ k * gapPrice L.block.g ^ (k-(z.1+1)) :=
  count_routes L p x hd hr hg ht A (fun _ h => (ha _ h).1)
    (fun _ h => ((ha _ h).bounds hd hr hg ht).1)
    (fun _ h => ((ha _ h).bounds hd hr hg ht).2.1)
    (fun _ h => ((ha _ h).bounds hd hr hg ht).2.2.1)
    (fun _ h _ h' => (ha _ h).same (ha _ h') hd hr hg ht)


section Aggregate
open Classical AH.N.RD8S
variable {m : ℕ} (p : Par) (x : Instc d) (hd : 2 ≤ d)
    (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

def splitValue (w : Word d x.t) (η : Ω L₀ p x)
    (a : SchedInterval (x.t+1) (H p x)) (k l G : ℕ) (kd : Option (Fin d))
    (z : Profile d) (c : List (Part d x.t)) : ℝ :=
  pieceValue (atName L₀ p x (batch p x hd Q ε h a k l G kd) fun n I =>
    if FitsProfile I z then historyPrice p x hd Q ε h w η n I else 0) c

theorem splitValue_ne (w : Word d x.t) (η : Ω L₀ p x)
    (a : SchedInterval (x.t+1) (H p x)) (k l G : ℕ) (kd : Option (Fin d))
    (z : Profile d) (c : List (Part d x.t))
    (hc : splitValue p x hd Q ε h w η a k l G kd z c ≠ 0) :
    ∃ (I : Part d x.t) (n : Name L₀ p x), c = [I] ∧
      D9.fits L₀ p x n I ∧ FitsProfile I z ∧ iv L₀ p x n = a ∧
      CA1V2J.shape L₀ p x n = (k,l,G) ∧
      splitValue p x hd Q ε h w η a k l G kd z c = historyPrice p x hd Q ε h w η n I := by
  rcases c with _|⟨I,_|⟨_,_⟩⟩
  · exact (hc rfl).elim
  · unfold splitValue at hc ⊢
    rw [pieceValue] at hc ⊢
    unfold atName at hc ⊢
    split at hc
    · rename_i he
      obtain ⟨hn,hf⟩ := he.choose_spec
      have hi : some (iv L₀ p x he.choose) = some a := (mem_filter.mp (mem_filter.mp hn).1).2
      have hh := (mem_filter.mp hn).2.1
      dsimp only at hc
      split at hc
      · rename_i hz
        exact ⟨I,he.choose,rfl,hf,hz,Option.some.inj hi,hh,by simp only [dif_pos he,if_pos hz]⟩
      · contradiction
    · contradiction
  · exact (hc rfl).elim

def routeMass (w : Word d x.t) (η : Ω L₀ p x)
    (a : SchedInterval (x.t+1) (H p x)) (k l G : ℕ) (kd : Option (Fin d))
    (z : Profile d) (i : Index d x.t) : ℝ :=
  ∑ c ∈ (split L₀ p x (replayAt L₀ p x ∅ i)).toFinset,
    splitValue p x hd Q ε h w η a k l G kd z c

def routeCount (k : ℕ) (z : Profile d) : ℝ :=
  recipeBase d ^ k * gapPrice (L₀).block.g ^ (k-(z.1+1))

theorem profile_nonneg (a : ℕ) (z : Profile d) : 0 ≤ profilePrice hd ε a z := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  unfold profilePrice
  dsimp only
  refine mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun _ _ => ?_)
    (prod_nonneg fun _ _ => by positivity))
  unfold jumpPrice
  have := sub_nonneg.mpr hd'
  positivity

/-- After aggregating the recipes, the remaining analytic estimate
is pointwise in the route, including its possible static decorations. -/
def RouteBound : Prop :=
  ∀ (w : Word d x.t) (η : Ω L₀ p x) (a : SchedInterval (x.t+1) (H p x))
    (k l G : ℕ) (kd : Option (Fin d)), 2 * (L₀).block.g + G + 2 ≤ x.t →
    ∀ z ∈ profiles hd ε h k l G, ∀ i, Hit L₀ p x a k l G z i →
    routeMass p x hd Q ε h w η a k l G kd z i * routeCount hd Q ε h k z ≤
      profilePrice hd ε a.len z

theorem profile_of_route (hr : 1 ≤ p.R) (hb : RouteBound p x hd Q ε h) :
    ProfileBound p x hd Q ε h := by
  intro w η a k l G kd ht z hz
  have hg : 2 ≤ (L₀).block.g := (show 2 ≤ 6 by decide).trans (le_max_left _ _)
  let B := batch p x hd Q ε h a k l G kd
  let R := routeMass p x hd Q ε h w η a k l G kd z
  let T := (indices L₀ p x ∅).toFinset
  let A := T.filter (Hit L₀ p x a k l G z)
  have hh : ∀ i ∈ A, Hit L₀ p x a k l G z i := fun _ hi => (mem_filter.mp hi).2
  have hcount : (A.card : ℝ) ≤ routeCount hd Q ε h k z :=
    count_hits hd hr hg (by omega) A hh
  have hpos : 0 < routeCount hd Q ε h k z := by
    unfold routeCount recipeBase gapPrice
    positivity
  have he : rawMass p x hd Q ε h w η z B = ∑ i ∈ T, R i := by
    rw [← subMass_raw p x hd Q ε h hr]
    exact sum_routes L₀ p x hr hg B (fun n I =>
      if FitsProfile I z then historyPrice p x hd Q ε h w η n I else 0)
  have hzero : (∑ i ∈ T, R i) = ∑ i ∈ A, R i := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro i hi hn
    apply sum_eq_zero
    intro c hc
    by_contra hne
    obtain ⟨I,n,rfl,hf,hz',he',hk,_⟩ := splitValue_ne p x hd Q ε h w η a k l G kd z c hne
    exact hn (mem_filter.mpr ⟨hi,List.mem_toFinset.mp hi,I,n,List.mem_toFinset.mp hc,
      hf,hz',he',hk⟩)
  rw [he,hzero,← mul_le_mul_iff_left₀ hpos,sum_mul]
  calc
    _ ≤ ∑ _i ∈ A, profilePrice hd ε a.len z :=
      sum_le_sum (fun i hi => hb w η a k l G kd ht z hz i (hh i hi))
    _ = profilePrice hd ε a.len z * A.card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcount (profile_nonneg hd ε _ _)

end Aggregate
end CritFPTAS.CA1V2J.P12.altCodex
end
