import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12

noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21.Path D4
variable {d t g : ℕ}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-! ## Static rows of a single free part

Track the entire row through the P23 decoding, including both the
slot and the annotation. This will recover the decorated output.
-/
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {I : Part d x.t} {h : Replay d x.t}

-- Adapt the static cases of P23_Run as in P12_alt_codex2_Static.

private theorem proj_rows (I : IRec d) (qs : List (Inc d)) : D4.rows (project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = _
  induction qs <;> simp_all

private theorem static_term {s : Fin d} {dir : Bool} {gap : ℕ} {r z : RowD}
    (hm : z ∈ terms L x w s dir gap r) (ht : z.term = .static) :
    z = {r with traj := legsEdgeCount r} := by
  unfold terms at hm
  dsimp only at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · rfl
  rcases List.mem_append.mp hm with hc|hc
  · cases he : r.ch <;> simp only [he] at hc
    case fore =>
      rcases List.mem_append.mp hc with h|h
      · split at h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
      · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
        rcases List.mem_cons.mp h with rfl|h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
    case stop =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      contradiction
    all_goals
      rcases List.mem_cons.mp hc with rfl|hc
      · contradiction
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
        contradiction
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    contradiction

private theorem out_ch {i : ℕ} {s : Fin d} {r : RowD} (hm : r ∈ outputs x w i s) :
    r.ch ≠ .fore ∧ r.ch ≠ .stop := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  obtain ⟨⟨_,_⟩,_,h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · contradiction
  · cases h; exact ⟨(by intro h; cases h),(by intro h; cases h)⟩

private theorem arrows_static {ds : List (Declaration x.V)} {rs : List (Inc d)} {q y : Inc d}
    (hm : y ∈ arrows x w ds rs q) (hs : y.1.isStatic) : y = q := by
  have ht : y.1.tgt = none := by
    simp only [RowD.isStatic,Bool.and_eq_true,Option.isNone_iff_eq_none] at hs
    exact hs.1.2
  unfold arrows at hm
  split at hm
  · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hm
    unfold matchInput at hz
    obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    cases hz
    contradiction
  split at hm
  · split at hm
    · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hm
      unfold land at hz
      obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      cases hz
      contradiction
    · contradiction
  exact List.mem_singleton.mp hm

private lemma static_data {I : IRec2 d} (hi : I.base.implicitShape = true)
    {q : Inc d} (hq : q ∈ D4.rows I) : q.1.tgt = none ∧ q.1.ch ≠ .mat := by
  simp only [IRec.implicitShape,Bool.and_eq_true] at hi
  have hh := List.all_eq_true.mp hi.1.1.2 q.1 (List.of_mem_zip hq).1
  simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hh
  refine ⟨Option.isNone_iff_eq_none.mp hh.1.2,?_⟩
  rcases hh.2 with he | he <;> simp [he]

private lemma static_matrix (F : Frame d t) (h : F.recd.base.implicitShape = true) :
    matrix [F] = [] := by
  simp only [matrix,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  apply List.filter_eq_nil_iff.mpr
  intro q hq
  simp [(static_data h hq).2]



def Present (x : Instc d) (w : Word d x.t) (q : Inc d) : Prop :=
  q.1.isStatic = true ∧ (q.1.ch = .stop → D8.successor x w q.1 = true)

private def stopRow (i : ℕ) (s : Fin d) : Inc d := annotate i none (vacant i s .stop)

private def foreRow (i j : ℕ) (n : Option (TieName d)) (s : Fin d) :=
  annotate i n (vacant j s .fore)

private theorem slot_fore {i j : ℕ} {s : Fin d} {n : Option (TieName d)} {q : Inc d}
    (hm : q ∈ atSlot L x w i j n s) (hs : q.1.isStatic) : q = foreRow i j n s := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hz
  change z.isStatic = true at hs
  simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    Option.isNone_iff_eq_none] at hs
  obtain rfl := static_term h hs.1.1.1
  obtain ⟨r,hr,hu⟩ := List.mem_flatMap.mp hu
  have heu : u = r := by
    rw [alternatives,List.mem_cons] at hu
    rcases hu with h|h
    · exact h
    split at h
    · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      rcases List.mem_cons.mp h with h|h
      · rw [h] at hs; simp at hs
      · rw [List.mem_singleton.mp h] at hs; simp at hs
    · contradiction
  subst u
  rcases List.mem_cons.mp hr with rfl|hr
  · rfl
  · exact ((hs.2).elim (out_ch hr).1 (out_ch hr).2).elim

private theorem side_fore {u : WWord d} {r : Role} {a : Side d} {q : Inc d}
    (hm : q ∈ sideMenu L x w h u r a) (hs : q.1.isStatic) :
    ∃ s, q = foreRow u.s a.piv (some ⟨u.hist,u.s,r,false⟩) s := by
  unfold sideMenu at hm
  split at hm
  · obtain ⟨_,_,hh⟩ := List.mem_flatMap.mp hm
    exact ⟨_,slot_fore hh hs⟩
  · contradiction

private def back (h : Replay d t) (s a b : Fin d) : List (Inc d) :=
  match terminal h with
  | .ob .. => []
  | .wd u =>
    let mk := fun (y : Side d) r j =>
      foreRow u.s y.piv (some ⟨u.hist,u.s,r,false⟩) j
    match u.st with
    | .CD i => [foreRow i i none s]
    | .CP y => [mk y .p a]
    | .CO y z => [mk y .oA a,mk z .oB b]
    | _ => []

private theorem back_spec {s : Fin d} {rs : List (Inc d)}
    (hm : rs ∈ terminalRows L x w h s) (hs : ∀ q ∈ rs, q.1.isStatic) :
    ∃ a b, rs = back h s a b := by
  unfold terminalRows back at *
  cases he : terminal h with
  | ob =>
    simp only [he,List.mem_singleton] at hm
    exact ⟨s,s,hm⟩
  | wd u =>
    cases hu : u.st <;> simp only [he,hu] at hm ⊢
    case CD i =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      exact ⟨s,s,congrArg (· :: []) (slot_fore hq (hs _ List.mem_cons_self))⟩
    case CP y =>
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
      obtain ⟨a,rfl⟩ := side_fore hq (hs _ List.mem_cons_self)
      exact ⟨a,s,rfl⟩
    case CO y z =>
      obtain ⟨q,hq,hq'⟩ := List.mem_flatMap.mp hm
      obtain ⟨p,hp,he⟩ := List.mem_filterMap.mp hq'
      split at he
      · cases he
        obtain ⟨a,rfl⟩ := side_fore hq (hs _ List.mem_cons_self)
        obtain ⟨b,rfl⟩ := side_fore hp (hs _ (by simp))
        exact ⟨a,b,rfl⟩
      · contradiction
    all_goals contradiction

private theorem back_fore (h : Replay d t) (s a b : Fin d) :
    ∀ q ∈ back h s a b, q.1.ch = .fore := by
  unfold back
  cases terminal h with
  | ob => simp
  | wd u =>
    dsimp only
    cases u.st <;> simp [foreRow,annotate,vacant]

private def front (w : Word d t) (s : Fin d) (ps : List ℕ) :=
  ps.map fun i => stopRow i ((slotChron w i).getD s)

private theorem stop_spec {w' : Word d x.t} {s : Fin d} {a : ℕ × ℕ} {q : Inc d}
    (hm : q ∈ stopped L x w' a) (hs : Present x w q) :
    q = stopRow a.1 ((slotChron w a.1).getD s) := by
  unfold stopped at hm
  dsimp only at hm
  split at hm
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    have ht : v.term = .static := by
      have he : v.isStatic := hs.1
      simp only [RowD.isStatic,Bool.and_eq_true,decide_eq_true_eq] at he
      exact he.1.1.1
    obtain rfl := static_term hv ht
    have hi := of_decide_eq_true (hs.2 rfl)
    change (slotChron w a.1).map Fin.val = some _ at hi
    obtain ⟨u,hu,he⟩ := Option.map_eq_some_iff.mp hi
    rw [hu,Option.getD_some,Fin.ext he]
    rfl
  · contradiction

private theorem front_spec {w' : Word d x.t} {s : Fin d}
    {ps : List (ℕ × ℕ)} {rs : List (Inc d)}
    (hm : rs ∈ D4.product (ps.map (stopped L x w'))) (hs : ∀ q ∈ rs, Present x w q) :
    rs = front w s (ps.map Prod.fst) := by
  induction ps generalizing rs with
  | nil => exact List.mem_singleton.mp hm
  | cons a ps ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact congrArg₂ List.cons (stop_spec hq (hs _ List.mem_cons_self))
      (ih hr fun q hq => hs q (List.mem_cons_of_mem _ hq))


private theorem wire_eq {ds : List (Declaration x.V)} {rs ys qs : List (Inc d)}
    (hm : qs ∈ D4.product (ys.map (arrows x w ds rs)))
    (hs : ∀ q ∈ qs, q.1.isStatic) : qs = ys := by
  induction ys generalizing qs with
  | nil => exact List.mem_singleton.mp hm
  | cons y ys ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨z,hz,h⟩ := List.mem_flatMap.mp hm
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact congrArg₂ List.cons (arrows_static hz (hs _ List.mem_cons_self))
      (ih hl (fun q hq => hs _ (List.mem_cons_of_mem _ hq)))

private theorem one_product {α : Type} {l : List α} {y : List α} (hy : y ∈ D4.product [l]) :
    ∃ a ∈ l, y = [a] := by
  rw [D4.product] at hy
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hy
  exact ⟨a,ha,List.mem_singleton.mp h⟩

private theorem emit_irrel (L : Plan d) (x : Instc d) (u v : Word d x.t)
    (F : Frame d x.t) : emit L x u [] F = emit L x v [] F := by
  suffices hh : (declarations L x u F.hist (signed [] F.recd)).map (·.spec) =
      (declarations L x v F.hist (signed [] F.recd)).map (·.spec) by
    simp only [emit,hh]
  unfold declarations
  dsimp only
  rw [List.map_append,List.map_append]
  congr 1
  · split <;> rfl
  · split
    · rw [List.map_map,List.map_map]; rfl
    · rfl

-- As in P12_alt_claude_Rows, use the list of consecutive pivot links.
private def chainLinks (is : List ℕ) (m : ℕ) := is.zip (is.tail ++ [m])

private theorem chain_cons (i : ℕ) (is : List ℕ) (m : ℕ) :
    chainLinks (i :: is) m = (i, is.head?.getD m) :: chainLinks is m := by
  cases is <;> simp [chainLinks]

private theorem chain_fst (is : List ℕ) (m : ℕ) : (chainLinks is m).map Prod.fst = is := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [chain_cons,List.map_cons,ih]

private theorem chain_gaps (is : List ℕ) (m : ℕ) (ho : (is ++ [m]).Pairwise (· < ·)) :
    is.map (fun i => (((chainLinks is m).find? fun a => a.1 == i).map fun a => a.2 - i).getD 0) =
      gaps m is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.cons_append,List.pairwise_cons] at ho
    rw [List.map_cons,gaps,chain_cons]
    congr 1
    · simp
    · rw [← ih ho.2]
      refine List.map_congr_left fun j hj => ?_
      have hij : i < j := ho.1 j (List.mem_append_left _ hj)
      rw [List.find?_cons_of_neg (by simp; omega)]

def decorated (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (h : Replay d x.t) (j : Fin d × Fin d × Fin d) : Part d x.t :=
  let J := skeleton p.R h j.1
  emit L x w [] ⟨h,project J (front w j.1 J.strPiv ++ back h j.1 j.2.1 j.2.2)⟩

private theorem decode_menu (hm : [I] ∈ menus L p x [h])
    (hi : I.recd.base.implicitShape)
    (hp : ∀ q ∈ D4.rows I.recd, Present x w q) :
    ∃ j, I = decorated L p x w h j := by
  classical
  obtain ⟨w',_,hw⟩ := mem_biUnion.mp hm
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwired,he⟩ := List.mem_filterMap.mp hw
  rw [List.map_singleton] at hfs
  obtain ⟨F,hF,rfl⟩ := one_product hfs
  rw [List.map_singleton] at hwired
  obtain ⟨G,hG,rfl⟩ := one_product hwired
  dsimp only at he
  split at he
  · cases (List.singleton_inj.mp (Option.some.inj he))
    have hm := static_matrix G hi
    rw [hm]
    obtain ⟨s,_,hff⟩ := List.mem_flatMap.mp hF
    obtain ⟨f,hf,ht⟩ := List.mem_flatMap.mp hff
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ht
    obtain ⟨qs,hqs,rfl⟩ := List.mem_map.mp hG
    let J := skeleton p.R h s
    change ∀ q ∈ D4.rows (project J qs), Present x w q at hp
    rw [proj_rows] at hp
    dsimp only at hqs
    rw [proj_rows] at hqs
    have heq := wire_eq hqs (fun q hq => (hp _ hq).1)
    subst qs
    obtain ⟨a,c,hback⟩ := back_spec hb (fun q hq => (hp q (List.mem_append_right _ hq)).1)
    unfold stopMenus at hf
    have hfront := front_spec (s:=s) hf (fun q hq => hp q (List.mem_append_left _ hq))
    change f = front w s ((chainLinks J.strPiv J.tmark).map Prod.fst) at hfront
    rw [chain_fst] at hfront
    refine ⟨(s,a,c),?_⟩
    rw [emit_irrel L x w' w,hfront,hback]
    rfl
  · contradiction


theorem decode_split {a : Replay d x.t} (hc : [I] ∈ split L p x a)
    (hi : I.recd.base.implicitShape)
    (hp : ∀ q ∈ D4.rows I.recd, Present x w q) :
    ∃ j, I = decorated L p x w I.hist j := by
  classical
  unfold split at hc
  split at hc
  · contradiction
  split at hc
  · simp at hc
  obtain ⟨bs,_,hm⟩ := List.mem_flatMap.mp hc
  have hmem := mem_toList.mp (List.mem_filter.mp hm).1
  have hh := menu_hist L p x hmem
  rw [← hh] at hmem
  exact decode_menu hmem hi hp

theorem rows_of_split {a : Replay d x.t} (hc : [I] ∈ split L p x a)
    (hi : I.recd.base.implicitShape)
    (hp : ∀ q ∈ D4.rows I.recd, Present x w q) :
    ∃ s a b, D4.rows I.recd =
      front w s I.recd.base.strPiv ++ back I.hist s a b := by
  obtain ⟨⟨s,a,b⟩,he⟩ := decode_split hc hi hp
  refine ⟨s,a,b,?_⟩
  generalize hh : I.hist = y at he
  rw [he]
  exact proj_rows (skeleton p.R y s) (front w s (skeleton p.R y s).strPiv ++ back y s a b)

theorem row_prices {a : Replay d x.t} (hc : [I] ∈ split L p x a)
    (hi : I.recd.base.implicitShape)
    (hp : ∀ q ∈ D4.rows I.recd, Present x w q)
    (ha : Inv L.block.g a.work) (hd : 2 ≤ d) (ε : ℝ)
    {z : Profile d} (hz : FitsProfile I z) :
    ((D4.rows I.recd).map (rowPrice x hd ε w I.recd)).prod =
      ∏ i : Fin z.1, jumpPrice hd ε (z.2.2.2.1 i) := by
  obtain ⟨s,b,c,hr⟩ := rows_of_split hc hi hp
  simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq] at hi
  obtain ⟨v,_,he,_,_,hs,ht⟩ := split_marks hc List.mem_cons_self hi.1.1.1
  obtain ⟨_,l,r,hseg⟩ := P21.split_segment hc List.mem_cons_self hi.1.1.1
  rw [he] at hseg
  have ho := pivot_order ha hseg
  rw [List.map_append,List.map_singleton,← hs,← ht] at ho
  rw [hr] at hp ⊢
  rw [List.map_append,List.prod_append]
  have hb : ((back I.hist s b c).map (rowPrice x hd ε w I.recd)).prod = 1 := by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    simp [rowPrice,back_fore _ _ _ _ q hq]
  have hfront : (front w s I.recd.base.strPiv).map (rowPrice x hd ε w I.recd) =
      (I.recd.base.strPiv.map (D5.stopGap I.recd.base)).map (jumpPrice hd ε) := by
    rw [front,List.map_map,List.map_map]
    refine List.map_congr_left fun i hm => ?_
    let q := stopRow i ((slotChron w i).getD s)
    have hq : D8.successor x w q.1 = true :=
      (hp _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,hm,rfl⟩))).2 rfl
    change rowPrice x hd ε w I.recd q = jumpPrice hd ε (D5.stopGap I.recd.base q.1.pos)
    unfold rowPrice jumpPrice
    rw [if_pos (show q.1.ch = .stop from rfl),if_pos hq]
    rw [div_pow,← Real.exp_nat_mul,mul_comm (↑(D5.stopGap I.recd.base q.1.pos) : ℝ) (ε/128)]
    ring_nf
  have hgap : I.recd.base.strPiv.map (D5.stopGap I.recd.base) =
      List.ofFn z.2.2.2.1 := (chain_gaps _ _ ho).trans hz.2.symm
  rw [hb,mul_one,hfront,hgap,List.map_ofFn,Fin.prod_ofFn]
  rfl

end CritFPTAS.CA1V2J.P12.altCodex
end
