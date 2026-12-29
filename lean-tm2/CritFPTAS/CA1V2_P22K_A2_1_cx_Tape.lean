import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Base
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4

/-! # Telescoping the signed displacement tapes of corrections -/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX.SignTape
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words
open private Dictionary.signed_inj Dictionary.disp_inv from CritFPTAS.CA1V2_P22_Dictionary
open private P5.in_product P5.terminal_local from CritFPTAS.CA1V2_P5
open private P25.altAgy.RowsZ4.group_stretchOK P25.altAgy.RowsZ4.StretchOK
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d}

private theorem decode_signed (z : ℤ) : D10.displacement (D7.signed z) = z := by
  exact Dictionary.signed_inj (Dictionary.disp_inv _)

private theorem signed_le (z : ℤ) : D7.signed z ≤ 2 * z.natAbs := by
  cases z <;> simp only [D7.signed,Int.natAbs_ofNat',Int.natAbs_negSucc] <;> omega

def enc (i n : ℕ) := D7.signed ((n : ℤ) - i)

def cost (i p : ℕ) (ns : List ℕ) :=
  (D5.fields (D10.differences ((p : ℤ) - i) (ns.map (enc i)))).length

private theorem step (i p n : ℕ) (ns : List ℕ) :
    cost i p (n :: ns) = D7.signed ((n : ℤ) - p) + 1 + cost i n ns := by
  have he : (n : ℤ) - i - (p - (i : ℤ)) = n - (p : ℤ) := by omega
  simp only [cost,enc,List.map_cons,D10.differences,decode_signed,he,D5.fields,
    List.flatMap_cons,List.length_append]
  simp [D5.tally]

private theorem reset {p i : ℕ} (hp : p ≤ i) (ns : List ℕ) :
    cost i i ns ≤ cost i p ns + 2 * (i-p) + 1 := by
  cases ns with
  | nil => simp [cost,D10.differences,D5.fields]
  | cons n ns =>
    rw [step,step]
    have ha := signed_le ((n : ℤ) - i)
    have hb : 2 * ((n : ℤ) - p).natAbs ≤ D7.signed ((n : ℤ) - p) + 1 := by
      generalize (n : ℤ) - p = z
      cases z <;> simp only [D7.signed,Int.natAbs_ofNat',Int.natAbs_negSucc] <;> omega
    omega

def pivots (ws : List (WWord d)) := ws.map fun u => u.st.cdPiv.getD 0
def endpoints (ws : List (WWord d)) (s e : ℕ) :=
  (ws.flatMap fun u => [u.s,u.e]) ++ [s,e]

private theorem telescope (i s e : ℕ) (ws : List (WWord d))
    (hse : s ≤ e) (ho : ws.Pairwise fun u v => u.e < v.s)
    (ha : ∀ w ∈ ws, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e ∧ w.e < s)
    (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ (ws.head?.map (·.s)).getD s) :
    ws.length + (ws.head?.map (·.s)).getD s ≤ e ∧
    cost i a (pivots ws) + 2 * a ≤ 2 * e + ws.length ∧
    cost i b (endpoints ws s e) + 2 * b ≤ 2 * e + 2 * ws.length + 2 := by
  induction ws generalizing a b with
  | nil =>
    change b ≤ s at hb
    have hs := signed_le ((s : ℤ) - b)
    have he := signed_le ((e : ℤ) - s)
    change 0 + s ≤ e ∧ cost i a [] + 2 * a ≤ 2 * e + 0 ∧
      cost i b [s,e] + 2 * b ≤ 2 * e + 2 * 0 + 2
    rw [step,step]
    simp only [show ∀ n, cost i n [] = 0 from by intro n; rfl]
    omega
  | cons u ws ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ha u List.mem_cons_self
    obtain ⟨hf,ho⟩ := List.pairwise_cons.mp ho
    have ht : u.e + 1 ≤ (ws.head?.map (·.s)).getD s := by
      cases ws with
      | nil => exact h₃
      | cons v vs => exact hf v List.mem_cons_self
    change b ≤ u.s at hb
    obtain ⟨ht',hm,hc⟩ := ih ho (fun v hv => ha v (List.mem_cons_of_mem _ hv))
      _ _ h₂ (by omega)
    change (u::ws).length + u.s ≤ e ∧
      cost i a (u.st.cdPiv.getD 0 :: pivots ws) + 2 * a ≤ 2 * e + (u::ws).length ∧
      cost i b (u.s :: u.e :: endpoints ws s e) + 2 * b ≤ 2 * e + 2 * (u::ws).length + 2
    rw [List.length_cons,step,step,step]
    have hp := signed_le ((u.st.cdPiv.getD 0 : ℤ) - a)
    have hs := signed_le ((u.s : ℤ) - b)
    have he := signed_le ((u.e : ℤ) - u.s)
    omega

def ends (n : D7.Numerical d) := n.cores.flatMap fun z => [z.1,z.2]

structure Ordered (g : ℕ) (n : D7.Numerical d) : Prop where
  site : n.key.st ≤ n.key.site ∧ n.key.site < n.key.st + n.key.len
  bounds : ∃ (ws : List (WWord d)) (s e : ℕ), s ≤ e ∧
    ws.Pairwise (fun u v => u.e < v.s) ∧
    (∀ w ∈ ws, w.s ≤ w.st.cdPiv.getD 0 ∧ w.st.cdPiv.getD 0 ≤ w.e ∧ w.e < s) ∧
    n.key.st ≤ (ws.head?.map (·.s)).getD s ∧ e < n.key.st + n.key.len ∧
    n.key.marks = pivots ws ∧ ends n = endpoints ws s e

private theorem ordered_part (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {I : Part d x.t} (hm : I ∈ parts L p x) :
    Ordered L.block.g (D7.project (D6.Grid L p x) I) := by
  classical
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hm
  obtain ⟨c,hc,hi⟩ := List.mem_flatten.mp (List.mem_toFinset.mp hv)
  obtain ⟨a,ha,hc⟩ := List.mem_flatMap.mp hc
  let n := rounds L p x (permanents x.P v)
  have hInv := (P3.layer_valid p x L v (n := n) hr hg ha).1
  unfold split at hc
  split at hc
  · simp at hc
  split at hc
  · simp at hc; simp [hc] at hi
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp hc
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwire,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  case isFalse => contradiction
  cases he
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
  obtain ⟨F,hF,hG⟩ := P5.in_product hwire hG
  obtain ⟨a',ha',hF⟩ := P5.in_product hfs hF
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha'
  obtain ⟨qs,_,rfl⟩ := List.mem_map.mp hG
  obtain ⟨slot,_,hf⟩ := List.mem_flatMap.mp hF
  obtain ⟨front,_,hf⟩ := List.mem_flatMap.mp hf
  obtain ⟨back,_,rfl⟩ := List.mem_map.mp hf
  have hSt := P25.altAgy.RowsZ4.group_stretchOK x hInv (List.Subset.refl a.work)
    (P3.Barrier.all_gaps hInv.gap hInv.lohi) List.Pairwise.nil
    (fun _ h => by cases h) (fun _ h => by cases h) bs hbs B hB
  obtain ⟨ho,hp,_,hl,hu⟩ := hSt
  let J := D4.skeleton p.R (D4.restrictTo L.block.g p.R a B) slot
  have hstr : D4.stretch (D4.restrictTo L.block.g p.R a B) = B.stretch := by
    change SC.Phi.words (B.stretch.map Item.wd ++ [B.terminal]).dropLast = _
    rw [List.dropLast_concat]; unfold SC.Phi.words; simp [List.filterMap_map]
  have hs : J.str = B.stretch.map WWord.toRec := by simp only [J,D4.skeleton,hstr]
  have ht : J.term.s = B.terminal.lo ∧ J.term.e = B.terminal.hi := by
    simp only [J,D4.skeleton,P5.terminal_local]
    cases B.terminal <;> exact ⟨rfl,rfl⟩
  have hmark : J.tmark = D4.mark B.terminal := by simp only [J,D4.skeleton,P5.terminal_local]
  have hf : J.first = (B.stretch.head?.map (·.s)).getD B.terminal.lo := by
    rw [IRec.first,hs]
    cases B.stretch
    · exact ht.1
    · rfl
  have hbefore : J.first ≤ B.terminal.lo := by
    rw [hf]
    generalize heq : B.stretch = ws at hp ⊢
    cases ws with
    | nil => exact le_rfl
    | cons u ws =>
      obtain ⟨h₁,h₂,h₃⟩ := hp u List.mem_cons_self
      exact h₁.trans (h₂.trans h₃.le)
  have hafter : B.terminal.hi < J.padStart + J.padLen (D6.Grid L p x).toV1 := by
    change B.terminal.hi < J.padStart + (J.term.e + L.block.g - ell0 + 1 - J.padStart)
    rw [ht.2]; unfold ell0; omega
  refine ⟨?_,B.stretch,B.terminal.lo,B.terminal.hi,hl.trans hu,ho,hp,?_,?_,?_,?_⟩
  · change J.padStart ≤ J.tmark ∧ J.tmark < J.padStart + J.padLen (D6.Grid L p x).toV1
    rw [hmark]
    exact ⟨(Nat.sub_le _ _).trans (hbefore.trans hl),hu.trans_lt hafter⟩
  · change J.padStart ≤ _
    rw [← hf]
    exact Nat.sub_le _ _
  · exact hafter
  · change J.strPiv = pivots B.stretch
    simp only [J,D4.skeleton,hstr,pivots]
  · change (((J.str ++ [J.term]).map fun z => (z.s,z.e)).flatMap fun z => [z.1,z.2]) = _
    rw [hs,List.map_append,List.flatMap_append]
    simp only [List.flatMap_map,endpoints,List.map_cons,List.map_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,ht.1,ht.2]

private theorem encode_ends (n : D7.Numerical d) (i : ℕ) :
    (n.cores.flatMap fun a => [D7.signed ((a.1 : ℤ) - i), D7.signed ((a.2 : ℤ) - i)]) =
      (ends n).map (enc i) := by
  simp only [ends,List.map_flatMap,List.map_cons,List.map_nil,enc]

private theorem sign_eq (n : D7.Numerical d) (g : ℕ) :
    let k := n.key
    let i := k.st + k.off
    let dir := decide (∃ s, k.kind = NK.D s)
    (D10.signBits (D7.spelling g n)).length =
      dir.toNat + k.len + k.off + ell0 + g + D7.signed ((k.st : ℤ) - i) +
      D7.signed ((k.site : ℤ) - i) + k.marks.length + 8 +
      cost i i k.marks + cost i i (ends n) := by
  classical
  intro k i dir
  let h := [dir.toNat,k.len,k.off,ell0,g,D7.signed ((k.st : ℤ) - i),
    D7.signed ((k.site : ℤ) - i),k.marks.length]
  let a := k.marks.map (enc i)
  let b := (ends n).map (enc i)
  have he : D7.spelling g n = h ++ a ++ b := by
    let ms := k.marks.map (fun m => (m:ℤ) - i)
    change [dir.toNat,k.len,k.off,ell0,g,D7.signed ((k.st : ℤ) - i),
      D7.signed ((k.site : ℤ) - i),ms.length] ++ ms.map D7.signed ++
      (n.cores.flatMap fun z => [D7.signed ((z.1 : ℤ) - i), D7.signed ((z.2 : ℤ) - i)]) = _
    have conv (l : List ℕ) :
        (l.map (fun m => (m : ℤ) - i)).map D7.signed = l.map (enc i) := by
      induction l with
      | nil => rfl
      | cons n l ih => exact congrArg (List.cons (enc i n)) ih
    have hma : ms.map D7.signed = a := conv k.marks
    have hms : ms.length = k.marks.length := by
      rw [← List.length_map D7.signed,hma]
      exact List.length_map _
    rw [hms,hma,encode_ends]
    <;> rfl
  have hlen : h.length = 8 := rfl
  have ha : a.length = k.marks.length := List.length_map _
  have hh : (h ++ a ++ b)[7]?.getD 0 = k.marks.length := by
    simp [h]
  have htake : (h ++ a ++ b).take 8 = h := by
    rw [List.append_assoc,← hlen,List.take_left]
  have hdrop : (h ++ a ++ b).drop 8 = a ++ b := by
    rw [List.append_assoc,← hlen,List.drop_left]
  have hcost : (D5.fields h).length =
      dir.toNat + k.len + k.off + ell0 + g + D7.signed ((k.st : ℤ) - i) +
        D7.signed ((k.site : ℤ) - i) + k.marks.length + 8 := by
    rw [altKimi.fields_length]
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  rw [he,D10.signBits]
  rw [hh,htake,hdrop,← ha]
  dsimp only
  rw [List.take_left,List.drop_left,ha,← hcost]
  simp only [cost,D5.fields,List.flatMap_append,List.length_append,sub_self] <;> rfl

theorem length_le (g : ℕ) (n : D7.Numerical d)
    (h : Ordered g n) (hoff : n.key.off < n.key.len) :
    (D10.signBits (D7.spelling g n)).length ≤ 32 * n.key.len + g := by
  classical
  let i := n.key.st + n.key.off
  obtain ⟨⟨hm,hm'⟩,ws,s,e,hle,ho,ha,hb,he,hp,hs⟩ := h
  have hc := telescope i s e ws hle ho ha n.key.st n.key.st le_rfl hb
  have h₁ := reset (p := n.key.st) (i := i) (Nat.le_add_right _ _) (pivots ws)
  have h₂ := reset (p := n.key.st) (i := i) (Nat.le_add_right _ _) (endpoints ws s e)
  have h₃ := signed_le ((n.key.st : ℤ) - i)
  have h₄ := signed_le ((n.key.site : ℤ) - i)
  have h₅ : (decide (∃ s, n.key.kind = NK.D s)).toNat ≤ 1 := by
    cases decide (∃ s, n.key.kind = NK.D s) <;> decide
  have h₆ : (pivots ws).length = ws.length := List.length_map _
  rw [sign_eq]
  rw [hp,hs,h₆]
  unfold ell0
  dsimp only [i] at *
  omega

theorem name_le (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (n : Name L p x) :
    (D10.signBits (D7.spelling L.block.g n.val)).length ≤ 32 * n.val.key.len + L.block.g := by
  classical
  have hk := AH.N.rd5_mean_procTime_mem (iv L p x n)
  rw [← Dictionary.key_pad L p x,D9.proc_eq] at hk
  apply length_le _ _ _ (Nat.lt_of_add_lt_add_left (mem_Ico.mp hk).2)
  obtain ⟨I,hI,he⟩ := mem_image.mp (mem_filter.mp n.property).1
  rw [← he]
  exact ordered_part hr hg (mem_filter.mp hI).1

theorem sum_le (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (r : D11.Record L p x) :
    (r.neg.toList.map fun a => 2 * (D10.signBits a.val.2).length + 4).sum ≤
      (2 * L.block.g + 68) * D11.signCost L p x r.neg := by
  classical
  rw [D11.signCost,Finset.mul_sum]
  have heq (f : D7.SignAddr L p x → ℕ) : (∑ a ∈ r.neg, f a) = (r.neg.toList.map f).sum := by
    rw [← List.sum_toFinset f (nodup_toList r.neg),toList_toFinset]
  rw [heq]
  apply List.sum_le_sum
  intro a _
  obtain ⟨n,hn,he⟩ := mem_image.mp (mem_product.mp a.property).2
  have hp := name_le hr hg (⟨n,hn⟩ : Name L p x)
  change (D10.signBits (D7.spelling L.block.g n)).length ≤ 32 * n.key.len + L.block.g at hp
  have hk := AH.N.rd5_mean_procTime_mem (iv L p x (⟨n,hn⟩ : Name L p x))
  rw [← Dictionary.key_pad L p x,D9.proc_eq] at hk
  have ht : n.key.st + n.key.off < n.key.st + n.key.len := (mem_Ico.mp hk).2
  have hmul := Nat.le_mul_of_pos_right (2 * L.block.g + 4) (by omega : 0 < n.key.len)
  unfold D11.padLen
  rw [← he]
  change 2 * (D10.signBits (D7.spelling L.block.g n)).length + 4 ≤ (2 * L.block.g + 68) * n.key.len
  rw [Nat.add_mul]
  rw [Nat.add_mul] at hmul
  omega

end CritFPTAS.CA1V2J.P22.K.A2.CX.SignTape
end
