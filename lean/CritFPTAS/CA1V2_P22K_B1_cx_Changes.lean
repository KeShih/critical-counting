import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22_Contour
import CritFPTAS.CA1V2_P7_Ordinary

/-!
# Counting the realized change predicates at a given price

For the Z1 test of packets.md:98 the relevant paths are the two segments
from the pivot up to the larger of the radius and the terminal span.
Only named rows need the latter segment. The extra step beyond the
terminal is for the exterior pins in the N2 comparisons.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B1.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D8 (Request)
open private P7.success_trace from CritFPTAS.CA1V2_P7_Window
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

namespace Changes
variable (x)

private def walks (u : x.V) : ℕ → Finset (List x.V)
  | 0 => {[u]}
  | h+1 => (x.P.gsBall 1 u).biUnion fun v => (walks v h).image (u :: ·)

private theorem walks_card (u : x.V) (h : ℕ) :
    (walks x u h).card ≤ (d + 2)^h := by
  induction h generalizing u with
  | zero => simp [walks]
  | succ h ih =>
    rw [walks, pow_succ']
    apply (card_biUnion_le_card_mul _ _ ((d+2)^h) fun v _ => card_image_le.trans (ih v)).trans
    exact Nat.mul_le_mul_right _ (by simpa using x.P.gsBall_card_le 1 u)

private theorem visit_mem (f : ℕ → x.V) (h : ℕ)
    (hf : ∀ i, f (i+1) ∈ x.P.gsBall 1 (f i)) :
    (List.range (h+1)).map f ∈ walks x (f 0) h := by
  induction h generalizing f with
  | zero => simp [walks]
  | succ h ih =>
    rw [walks]
    refine mem_biUnion.mpr ⟨f 1,hf 0,mem_image.mpr
      ⟨_,ih (fun j => f (j+1)) (fun j => hf (j+1)),?_⟩⟩
    rw [@List.range_succ_eq_map (h+1),List.map_cons,List.map_map]
    rfl

variable {x}

private theorem band_mem {w : Word d x.t} (hw : x.P.live w) {i : ℕ} (hi : i ≤ x.t) (h : ℕ) :
    (List.range (h+1)).map (fun k => D6.vertex x w (i-k)) ∈ walks x (D6.vertex x w i) h ∧
    (List.range (h+1)).map (fun k => D6.vertex x w (min x.t (i+k))) ∈
      walks x (D6.vertex x w i) h := by
  let f := fun k => D6.vertex x w (i-k)
  let g := fun k => D6.vertex x w (min x.t (i+k))
  have step (j : ℕ) (hj : j < x.t) :
      x.P.GS.Adj (D6.vertex x w j) (D6.vertex x w (j+1)) :=
    (SCB25.bare_path_props x.P w (x.P.sdl_bareLive_of_live w hw)).2.1 j hj
  have hf (k) : f (k+1) ∈ x.P.gsBall 1 (f k) := by
    by_cases hk : k < i
    · have hs := (step (i-(k+1)) (by omega)).symm
      rw [show i-(k+1)+1 = i-k by omega] at hs
      exact x.P.mem_gsBall_succ_of_adj (x.P.mem_gsBall_self 0 _) hs
    · simp only [f,show i-(k+1) = i-k by omega]
      exact x.P.mem_gsBall_self _ _
  have hg (k) : g (k+1) ∈ x.P.gsBall 1 (g k) := by
    by_cases hk : i+k < x.t
    · simp only [g,← Nat.add_assoc,min_eq_right (Nat.succ_le_of_lt hk),min_eq_right hk.le]
      exact x.P.mem_gsBall_succ_of_adj (x.P.mem_gsBall_self 0 _) (step _ hk)
    · simp only [g,min_eq_left (show x.t ≤ i+(k+1) by omega),min_eq_left (le_of_not_gt hk)]
      exact x.P.mem_gsBall_self _ _
  have hg' := visit_mem x g h hg
  rw [show g 0 = D6.vertex x w i by simp [g,min_eq_right hi]] at hg'
  exact ⟨visit_mem x f h hf,hg'⟩

variable {a b : Request x} {n : ℕ}

open P7

private abbrev atLeft (a : Request x) (k : ℕ) :=
  D6.vertex x a.path (pivot x a - k)
private abbrev atRight (a : Request x) (k : ℕ) :=
  D6.vertex x a.path (min x.t (pivot x a + k))

private structure Close (n : ℕ) (a b : Request x) : Prop where
  dl : min (pivot x a) n = min (pivot x b) n
  dr : min (x.t - pivot x a) n = min (x.t - pivot x b) n
  left : (List.range (n+1)).map (atLeft a) = (List.range (n+1)).map (atLeft b)
  right : (List.range (n+1)).map (atRight a) = (List.range (n+1)).map (atRight b)

private theorem Close.symm (h : Close n a b) : Close n b a :=
  ⟨h.dl.symm,h.dr.symm,h.left.symm,h.right.symm⟩

private theorem Close.before (h : Close n a b) (k : ℕ) (hk : k ≤ n)
    (ht : k ≤ pivot x a) :
    k ≤ pivot x b ∧ D6.vertex x a.path (pivot x a-k) =
      D6.vertex x b.path (pivot x b-k) :=
  ⟨by have := h.dl; omega,List.map_inj_left.mp h.left k (List.mem_range.mpr (by omega))⟩

private theorem Close.after (h : Close n a b) (hb : pivot x b ≤ x.t)
    (k : ℕ) (hk : k ≤ n) (ht : pivot x a+k ≤ x.t) :
    pivot x b+k ≤ x.t ∧ D6.vertex x a.path (pivot x a+k) =
      D6.vertex x b.path (pivot x b+k) := by
  have h' : pivot x b+k ≤ x.t := by have := h.dr; omega
  exact ⟨h',by simpa only [atRight,min_eq_right ht,min_eq_right h'] using
    List.map_inj_left.mp h.right k (List.mem_range.mpr (by omega))⟩

/-- Set both extents to zero to apply P7 at the comparison radius alone.
The tree and witness are definitionally unchanged. -/
private def shortReq (a : Request x) : Request x :=
  { a with
    recd := { a.recd with base := { a.recd.base with
      term := { a.recd.base.term with s := a.inc.1.pos, e := a.inc.1.pos } } }
    inc := ({ a.inc.1 with ch := .fore, alt := none }, a.inc.2) }

private theorem Close.near (h : Close n a b) (hb : pivot x b ≤ x.t)
    (hr : P7.reach L x a ≤ n) : Nearby L x (shortReq a) (shortReq b) := by
  constructor
  · intro k hk ht
    exact h.before k (hk.trans (by simpa [leftSteps,D5.extents,shortReq,P7.reach] using hr)) ht
  · intro k hk ht
    exact h.after hb k (hk.trans (by simpa [rightSteps,D5.extents,shortReq,P7.reach] using hr)) ht

private theorem Close.position (h : Close n a b)
    (ha : lo x a ≤ pivot x a) (ha' : pivot x a ≤ lastPos x a)
    (hat : lastPos x a ≤ x.t) (hb : lo x b ≤ pivot x b)
    (hb' : pivot x b ≤ lastPos x b) (hbt : lastPos x b ≤ x.t)
    (hl : pivot x a - lo x a = pivot x b - lo x b)
    (hr : lastPos x a - pivot x a = lastPos x b - pivot x b)
    (hspan : a.recd.base.term.span ≤ n) : Position x a b := by
  refine ⟨ha,ha',hat,hb,hb',hbt,hl,hr,?_⟩
  change lastPos x a + 1 - lo x a ≤ n at hspan
  intro k hk
  by_cases hv : lo x a+k ≤ pivot x a
  · let i := pivot x a - (lo x a+k)
    have he := (h.before i (by unfold i; omega) (Nat.sub_le ..)).2
    rwa [show pivot x a-i = lo x a+k by unfold i; omega,
      show pivot x b-i = lo x b+k by unfold i; omega] at he
  · let i := lo x a+k - pivot x a
    have he := (h.after (hb'.trans hbt) i (by unfold i; omega) (by unfold i; omega)).2
    rwa [show pivot x a+i = lo x a+k by unfold i; omega,
      show pivot x b+i = lo x b+k by unfold i; omega] at he

private theorem Close.pins (h : Close n a b) (hw : (x.P.bareRun a.path).isSome)
    (hv : (x.P.bareRun b.path).isSome)
    (hp : Position x a b) (hc : a.recd.base.term.span ≤ n) : Pins x a b := by
  obtain ⟨hl,hr,ht,hl',hr',ht',hd,hf,_⟩ := hp
  change lastPos x a + 1 - lo x a ≤ n at hc
  constructor
  · let k := pivot x a - lo x a + 1
    have hl₁ : k ≤ n := by unfold k; omega
    unfold D6.previous
    by_cases hz : lo x a = 0
    · have hz' : lo x b = 0 := by
        by_contra hh
        have hk : k ≤ pivot x b := by unfold k; omega
        have hk' : k ≤ pivot x a := (h.symm.before k hl₁ hk).1
        unfold k at hk'
        omega
      rw [if_pos hz,if_pos hz']
    have hk : k ≤ pivot x a := by unfold k; omega
    have hk' : k ≤ pivot x b := (h.before k hl₁ hk).1
    have hh : D6.vertex x a.path (pivot x a - k) = D6.vertex x b.path (pivot x b - k) :=
      (h.before k hl₁ hk).2
    unfold k at hk' hh
    rw [if_neg hz,if_neg (by omega)]
    rw [show pivot x a - (pivot x a - lo x a + 1) = lo x a - 1 by omega,
        show pivot x b - (pivot x a - lo x a + 1) = lo x b - 1 by omega] at hh
    exact congrArg some hh
  · let k := lastPos x a - pivot x a + 1
    have hr₁ : k ≤ n := by unfold k; omega
    have ha : pivot x a + k = lastPos x a + 1 := by unfold k; omega
    have hb : pivot x b + k = lastPos x b + 1 := by unfold k; omega
    rw [← ha,← hb]
    by_cases hk : pivot x a + k ≤ x.t
    · have hk' : pivot x b + k ≤ x.t := (h.after (hr'.trans ht') k hr₁ hk).1
      rw [P7.success_trace x a.path hw _ hk,P7.success_trace x b.path hv _ hk']
      exact congrArg some (h.after (hr'.trans ht') k hr₁ hk).2
    · have hk' : ¬ pivot x b + k ≤ x.t := fun hq => hk (h.symm.after (hr.trans ht) k hr₁ hq).1
      rw [trace,dif_neg hk,trace,dif_neg hk']

/-- The role and selected physical slot are enough. Named rows also
record both offsets within the terminal. -/
private def slotKey (a : Request x) : Option (Fin d) :=
  if a.inc.2.nm.isSome then P7.sideSlot x a else
    (D6.physical x a.path a.idx).map Prod.snd

private theorem Close.tree (h : Close n a b) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : Issued L p x a) (hb : Issued L p x b)
    (hw : x.P.live a.path) (hv : x.P.live b.path)
    (hi : D6.index x a.recd a.inc = some a.idx)
    (hj : D6.index x b.recd b.inc = some b.idx)
    (hr₁ : P7.reach L x a ≤ n) (hr₂ : P7.reach L x b ≤ n)
    (hu : D6.vertex x a.path (pivot x a) = D6.vertex x b.path (pivot x b))
    (hn : a.inc.2.nm.isSome = b.inc.2.nm.isSome)
    (hs : slotKey a = slotKey b) (he : a.inc.1.rho = b.inc.1.rho)
    (hspan : a.inc.2.nm.isSome → a.recd.base.term.span ≤ n ∧ b.recd.base.term.span ≤ n)
    (hl : min (pivot x a - lo x a) n = min (pivot x b - lo x b) n)
    (hu' : min (lastPos x a - pivot x a) n = min (lastPos x b - pivot x b) n) :
    SameTree x a b := by
  by_cases hna : a.inc.2.nm.isSome
  · have hnb := hn.symm.trans hna
    obtain ⟨hla,hra,hta,hta'⟩ := issuer_in_term L p x hr hg ha hna
    obtain ⟨hlb,hrb,htb,htb'⟩ := issuer_in_term L p x hr hg hb hnb
    have hle := hspan hna
    have hle' : lastPos x a + 1 - lo x a ≤ n ∧ lastPos x b + 1 - lo x b ≤ n := hle
    have pos := h.position hla hra hta' hlb hrb htb' (by omega) (by omega) hle.1
    have hwa := x.P.sdl_bareLive_of_live a.path hw
    have hvb := x.P.sdl_bareLive_of_live b.path hv
    have align : Aligned x a b :=
      ⟨pos,hwa,hvb,fits x a hi hna (hla.trans hra),fits x b hj hnb (hlb.trans hrb),
        h.pins hwa hvb pos hle.1⟩
    simp only [slotKey,if_pos hna,if_pos hnb] at hs
    exact same_ordinary x hi hj hna hnb hta htb he pos (Aligned.side x align) hs
      (fun s _ => Aligned.comparisons x align s)
  · have hnb : ¬ b.inc.2.nm.isSome := by rw [← hn]; exact hna
    obtain ⟨i,k,hi',hpi,_⟩ := directional_index x a hi (by simpa using hna)
    obtain ⟨j,l,hj',hpj,_⟩ := directional_index x b hj (by simpa using hnb)
    simp only [slotKey,if_neg hna,if_neg hnb,hi',hj',D6.physical,
      Option.map_some,Option.some.injEq] at hs
    subst l
    have hn₁ := h.near (issued_pos L p x hr hg hb) hr₁
    have hn₂ := h.symm.near (issued_pos L p x hr hg ha) hr₂
    have hs' : D4.slotRoot x a.path a.inc.1.pos k = D4.slotRoot x b.path b.inc.1.pos k :=
      same_slotRoot L x hn₁ hn₂ hu k
    unfold pivot at hu
    simp only [SameTree,D8.tree,hi',hj',D8.slot,D6.physical,Option.map_some,Option.getD_some,
      D6.cut,D6.weight,D6.tree,hpi,hpj,hs',hu,he]
    exact ⟨trivial,trivial⟩

open Classical in
def targets (L : Plan d) (a : Request x) (h : ℕ) : Finset x.V :=
  (x.P.gsBall h (D6.vertex x a.path (pivot x a))).filter fun v =>
    ∃ z ∈ SCShort.allPos (D8.T0D (D8.tree x a)), D8.witness L x a z v

private theorem Close.targets_eq (h : Close n a b) (hδ : L.block.deltaZ1 ≤ 1)
    (hta : pivot x a ≤ x.t) (htb : pivot x b ≤ x.t)
    (hr₁ : P7.reach L x a ≤ n) (hr₂ : P7.reach L x b ≤ n)
    (hu : D6.vertex x a.path (pivot x a) = D6.vertex x b.path (pivot x b))
    (ht : SameTree x a b) (r : ℕ) : targets L a r = targets L b r := by
  classical
  have he : D8.T0D (D8.tree x a) = D8.T0D (D8.tree x b) := congrArg CompT11.layT ht.2
  ext v
  simp only [targets,mem_filter,hu]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,hw⟩
    rw [he] at hz
    exact ⟨z,hz,local_witness L x hδ (h.symm.near hta hr₂) hu.symm ⟨ht.1.symm,ht.2.symm⟩ hz v hw⟩
  · rintro ⟨z,hz,hw⟩
    rw [← he] at hz
    exact ⟨z,hz,local_witness L x hδ (h.near htb hr₁) hu ht hz v hw⟩

/-- The realized predicates of price at most n. Each witness is an
actual incidence. There is no hypothesis on its jet. -/
def Small (L : Plan d) (p : Par) (u : x.V) (r n : ℕ) (S : Finset x.V) : Prop :=
  ∃ a : Request x, x.P.live a.path ∧ Issued L p x a ∧
    D6.index x a.recd a.inc = some a.idx ∧ D6.vertex x a.path (pivot x a) = u ∧
    P7.reach L x a ≤ r ∧ (a.inc.2.nm.isSome → a.recd.base.term.span ≤ n) ∧
    (D11.firstClaim x a.path (pivot x a) r (targets L a r)).test.bad = S

private def witnessCode (L : Plan d) (a : Request x) (r n : ℕ) :=
  (min (pivot x a) n, min (x.t-pivot x a) n, min (pivot x a - lo x a) n,
   min (lastPos x a - pivot x a) n, a.inc.1.rho, a.inc.2.nm.isSome, slotKey a,
   (List.range (n+1)).map (atLeft a), (List.range (n+1)).map (atRight a),
   D11.firstPresent x a.path (targets L a r))

private def positive (x : Instc d) (u : x.V) (h : ℕ) : Finset (Finset x.V) :=
  insert ∅ ((x.P.gsBall h u).image fun v => {v})

private def codes (x : Instc d) (u : x.V) (r n : ℕ) :=
  let z := range (n+1)
  z ×ˢ z ×ˢ z ×ˢ z ×ˢ z ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset (Option (Fin d))) ×ˢ
    walks x u n ×ˢ walks x u n ×ˢ positive x u r

private theorem positive_mem {w : Word d x.t} {u : x.V} {h : ℕ}
    {S : Finset x.V} (hs : S ⊆ x.P.gsBall h u) :
    D11.firstPresent x w S ∈ positive x u h := by
  unfold D11.firstPresent
  generalize he : ((S ∩ D11.path x w).toList.mergeSort _).head? = a
  cases a with
  | none => exact mem_insert_self _ _
  | some y =>
    have hy := List.mem_of_mem_head? (show y ∈ _ from he)
    rw [List.mem_mergeSort,mem_toList] at hy
    exact mem_insert_of_mem (mem_image.mpr ⟨y,hs (mem_inter.mp hy).1,rfl⟩)

private theorem codes_card (u : x.V) (r n : ℕ) (hr : r ≤ n) :
    (codes x u r n).card ≤ 2^((3*d+11)*n+d+2) := by
  let j := (d+2)*n
  have hb : (d+2)^n ≤ 2^j := by
    rw [show j = (d+2)*n from rfl,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hc : (positive x u r).card ≤ 2^(j+1) := by
    have hm := ((x.P.gsBall_card_le r u).trans
      (Nat.pow_le_pow_right (by omega : 0 < d+2) hr)).trans hb
    have hs : (positive x u r).card ≤ (x.P.gsBall r u).card + 1 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ card_image_le)
    have hpos : 0 < 2^j := by positivity
    rw [pow_succ]
    omega
  have hwalk := (walks_card x u n).trans hb
  have hz : n+1 ≤ 2^n := Nat.lt_two_pow_self
  have hslot : d+1 ≤ 2^d := Nat.lt_two_pow_self
  simp only [codes,card_product,card_range,card_univ,Fintype.card_bool,Fintype.card_option,
    Fintype.card_fin]
  have he := Nat.mul_le_mul hz (Nat.mul_le_mul hz (Nat.mul_le_mul hz
    (Nat.mul_le_mul hz (Nat.mul_le_mul hz (Nat.mul_le_mul (le_refl 2)
      (Nat.mul_le_mul hslot (Nat.mul_le_mul hwalk (Nat.mul_le_mul hwalk hc))))))))
  refine he.trans_eq ?_
  unfold j
  ring

private theorem code_mem (hw : x.P.live a.path) (ht : pivot x a ≤ x.t)
    {r : ℕ} (ha : P7.reach L x a ≤ n) :
    witnessCode L a r n ∈ codes x (D6.vertex x a.path (pivot x a)) r n := by
  classical
  obtain ⟨hl,hu⟩ := band_mem hw ht n
  have hm : a.inc.1.rho ≤ n := by unfold P7.reach at ha; omega
  have hp : targets L a r ⊆ x.P.gsBall r (D6.vertex x a.path (pivot x a)) := filter_subset _ _
  simp only [codes,witnessCode,mem_product,mem_univ,mem_range]
  exact ⟨by omega,by omega,by omega,by omega,by omega,trivial,trivial,hl,hu,positive_mem hp⟩

/-- At level n each bad set is determined by two walks, five bounded
offsets, a named bit, a physical slot and at most one chosen vertex. -/
theorem changes_card (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hδ : L.block.deltaZ1 ≤ 1)
    (u : x.V) (r n : ℕ) (hrn : r ≤ n) (F : Finset (Finset x.V))
    (hF : ∀ S ∈ F, Small L p u r n S) :
    F.card ≤ 2 ^ ((3*d+11)*n+d+2) := by
  classical
  have h (s : F) : Small L p u r n s.val := hF s s.property
  unfold Small at h
  choose A hw hi hj hu hle hs hb using h
  let f : F → codes x u r n := fun s =>
    ⟨witnessCode L (A s) r n,by
      rw [← hu s]
      exact code_mem (hw s) (issued_pos L p x hr hg (hi s)) ((hle s).trans hrn)⟩
  refine (card_le_card_of_injective (f := f) ?_).trans (codes_card u r n hrn)
  intro s t he
  have he' : witnessCode L (A s) r n = witnessCode L (A t) r n := congrArg Subtype.val he
  simp only [witnessCode,Prod.mk.injEq] at he'
  obtain ⟨hd,he,hl,hu',hrho,hn,hk,hleft,hright,hpos⟩ := he'
  have hc : Close n (A s) (A t) := ⟨hd,he,hleft,hright⟩
  have heq := (hu s).trans (hu t).symm
  have ht := hc.tree hr hg (hi s) (hi t) (hw s) (hw t) (hj s) (hj t)
    ((hle s).trans hrn) ((hle t).trans hrn) heq hn hk hrho
    (fun ha => ⟨hs s ha,hs t (hn.symm.trans ha)⟩) hl hu'
  have hz := hc.targets_eq hδ (issued_pos L p x hr hg (hi s)) (issued_pos L p x hr hg (hi t))
    ((hle s).trans hrn) ((hle t).trans hrn) heq ht r
  apply Subtype.ext
  rw [← hb s,← hb t]
  rw [hz] at hpos
  simp only [D11.firstClaim,hpos,hz]

/-- The comparison level of a change predicate bounds every clipped field.
Its witness uses the row's original tree even when the row evaluates to zero. -/
theorem small_of_change {w : Word d x.t} {r : D11.Record L p x}
    {I : Part d x.t} {q : D4.Inc d} {c : D11.Claim x.V}
    (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    (hI : I ∈ r.parts) (hq : q ∈ D4.rows I.recd)
    (hc : c ∈ D11.changeClaims L x w I.recd q)
    (hs : q.2.nm.isSome → I.recd.base.term.span ≤ n) :
    Small L p c.test.center c.test.radius n c.test.bad := by
  unfold D11.changeClaims at hc
  split at hc
  · rename_i hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hc
    have hi : D6.index x I.recd q = some j := by simpa using hj
    have hm := (List.mem_filter.mp (Contour.record_data p x L w r hr).1).1
    refine ⟨⟨w,I.recd,q,j⟩,hw,⟨_,hm,I,hI,rfl,hq,hz⟩,hi,rfl,?_,hs,rfl⟩
    change 2 * (1 + q.1.rho) + L.block.Bbuf + 2 ≤ D11.reach L I.recd q.1
    simp only [D11.reach,hz]
    omega
  · contradiction

end Changes
end CritFPTAS.CA1V2J.P22.K.B1.CX
end
