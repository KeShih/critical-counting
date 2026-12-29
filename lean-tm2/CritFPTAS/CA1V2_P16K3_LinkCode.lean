import CritFPTAS.CA1V2_P16K3_LinkForm

/-! P16. Encoding the ordered front rows of one optional block by its profile. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.LinkForm
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4 P21 P12 P16 altAgy altAgy.W2
open AH.N.RD8S (slotL)
set_option maxHeartbeats 480000
set_option maxRecDepth 4096
variable {d t : ℕ}

/-- Count backwards from the terminal pivot by the profile's remaining gaps. -/
def issue (z : P12.Profile d) (j : Fin t) (i : Fin z.1) : Fin t :=
  ⟨j.val - ((List.ofFn z.2.2.2.1).drop i.val).sum, (Nat.sub_le ..).trans_lt j.isLt⟩

def extra (x : Instc d) (w : Word d x.t) (z : P12.Profile d) (j : Fin x.t) (i : Fin z.1) :
    Finset CTerm :=
  let k := issue z j i
  (range (D4.depth x w k.val (slotL (letterAt w k)))).image (CTerm.u4E (z.2.2.2.1 i))

def code (z : P12.Profile d) (xI : P21.Path.Index d t × Part d t) (i : Fin z.1) : CTerm :=
  ((tags xI.2)[i.val]?).getD .static

def stopRow (x : Instc d) (w : Word d x.t) (k : Fin x.t) (c : CTerm) : D4.Inc d :=
  D4.annotate k.val none { D4.vacant k.val (slotL (letterAt w k)) .stop with term := c }

theorem issue_bound {hd : 2 ≤ d} {ε : ℝ} {h : 0 < ε} {k l G : ℕ} {z : P12.Profile d}
    (hz : z ∈ P12.profiles hd ε h k l G) (j : Fin t) (i : Fin z.1) :
    issue z j i ≤ j ∧ j.val - (issue z j i).val ≤ G := by
  have hsum : (List.ofFn z.2.2.2.1).sum = G := by
    rw [List.sum_ofFn]
    simp only [P12.profiles, mem_sigma] at hz
    obtain ⟨_, _, _, _, hm⟩ := hz
    split at hm
    · rename_i he
      exact he.2.2
    · exact (notMem_empty _ hm).elim
  refine ⟨Nat.sub_le .., ?_⟩
  have he := congrArg List.sum (List.take_append_drop i.val (List.ofFn z.2.2.2.1))
  rw [List.sum_append, hsum] at he
  change j.val - (j.val - ((List.ofFn z.2.2.2.1).drop i.val).sum) ≤ G
  omega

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
  unfold code tags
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
    tags I = List.ofFn (code z (idx, I)) ++ [qb.1.term] := by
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
    (idx : P21.Path.Index d x.t)
    (hu : ∃ q ∈ D4.rows I.recd, ∃ g r, q.1.term = .u4E g r) :
    ∃ i, code z (idx, I) i ≠ .static := by
  obtain ⟨q, hq, g, r, ht⟩ := hu
  have hm : CTerm.u4E g r ∈ LinkForm.tags I := List.mem_map.mpr ⟨q, hq, ht⟩
  rw [h.tags hfit idx] at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    exact ⟨i, by rw [hi]; simp⟩
  · have hc := List.mem_singleton.mp hm
    rcases h.back.2 with hb | ⟨_, _, hb⟩ | ⟨_, _, hb⟩ <;> rw [hb] at hc <;> cases hc

end

/-- Hypotheses and conclusions use the same explicit placements as the marked product. -/
theorem code_spec (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (w : Word d x.t)
    (z : P12.Profile d) (j : Fin x.t) (idx : P21.Path.Index d x.t) (s : Fin d) (tb : CTerm)
    (S : Finset (P21.Path.Index d x.t × Part d x.t))
    (hS : ∀ y ∈ S, FreeIso L p x y.1 y.2 ∧ [y.2] ∈ D4.decorate L p x w [y.2.hist] ∧
      isOptPart L p x y.2 ∧ NoShort y.2 ∧ P12.FitsProfile y.2 z ∧
      y.1 = idx ∧ y.2.recd.base.tmark = j.val ∧ y.2.recd.base.tslot = s ∧
      (tags y.2).getLast? = some tb ∧
      ∃ q ∈ D4.rows y.2.recd, ∃ g r, q.1.term = .u4E g r) :
    Set.InjOn (code z) (S : Set (P21.Path.Index d x.t × Part d x.t)) ∧
      (∀ y ∈ S, ∀ i, code z y i ∈ insert CTerm.static (extra x w z j i)) ∧
      (∀ y ∈ S, ∃ i, code z y i ≠ .static) := by
  have htag (y : P21.Path.Index d x.t × Part d x.t) (hy : y ∈ S) :
      tags y.2 = List.ofFn (code z y) ++ [tb] := by
    obtain ⟨_, hd', ho, hn, hf, _, _, _, htb, _⟩ := hS y hy
    obtain ⟨front, qb, hh⟩ := rows_of_decorate hd' ho hn
    rw [hh.tags hf y.1] at htb ⊢
    simp only [List.getLast?_concat, Option.some.injEq] at htb
    rw [htb]
  refine ⟨?_, ?_, ?_⟩
  · intro y hy y' hy' he
    obtain ⟨hF, hd₁, ho, hn, _, hi, _, hs, _⟩ := hS y hy
    obtain ⟨hF', hd₂, ho', hn', _, hi', _, hs', _⟩ := hS y' hy'
    have hind := hi.trans hi'.symm
    refine Prod.ext hind (unique_of_idx_tslot_tags hd L p x hr hg w hF.1 hF.2.1
      (by rw [hind]; exact hF'.2.1) hd₁ hd₂ ho ho' hn hn' (hs.trans hs'.symm) ?_)
    rw [htag y hy, htag y' hy', he]
  · intro y hy i
    obtain ⟨hF, hd', ho, hn, hf, _, htm, _⟩ := hS y hy
    obtain ⟨_, _, _, hp, _, front, qb, hh⟩ :=
      part_structure hd L p x hr hg w hF.1 hF.2.1 hd' ho hn
    exact (hh.issue_spec hf hp htm y.1 i).2.2.2.2.2
  · intro y hy
    obtain ⟨_, hd', ho, hn, hf, _, _, _, _, hu⟩ := hS y hy
    obtain ⟨_, _, hh⟩ := rows_of_decorate hd' ho hn
    exact hh.code_marked hf y.1 hu

end CritFPTAS.CA1V2J.P16.P16K3.LinkForm
end
