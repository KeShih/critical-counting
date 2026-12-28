import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Address
import CritFPTAS.CA1V2_P7_Decode
import CritFPTAS.GeomG37Defs
import CritFPTAS.SCShortN_z2_col
import CritFPTAS.SCShortN_z6_unswitched

/-!
# P7. Support of the phases on the Z12 table

For a low branch a nonzero mass supplies a witness arm and a short
final leg. For a Walsh branch the last vector already has at least
as many bits as the number of vertices of the graph.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D8 SCShort SC.Proj
open private depth_tree cut_cast from CritFPTAS.CA1V2_P7_Reduction
open private SCShort.armOf_spec from CritFPTAS.SCShortN_z2_col
open private SCShort.length_lt_mx_of_mem_nodes SCShort.length_le_mx_of_mem_leaves
  from CritFPTAS.SCShortN_z6_unswitched

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} (L : Plan d) (p : Par) (x : Instc d)
local notation "X₀" => (Hid3.HidIdx3.toV2 (D6.hidden x L p))
local notation "Addr" => (D7.ReadAddr L p x)

theorem tree_height (a : Request x) : (T0D (tree x a)).mx ≤ 1 + a.inc.1.rho := by
  unfold T0D CompT11.layT
  refine le_trans (depth_tree _ _ _) ?_
  rw [add_comm 1]
  apply Nat.add_le_add_right
  dsimp only [tree,slot,cutC]
  split
  · rename_i h
    rw [cut_cast h]
    exact Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2.le
  · simp

theorem delta_le (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) :
    (plan hd Q ε h).block.deltaZ1 ≤ 1 := by
  change ConcreteCA1.L.deltaT d (D0.early hd ε) ≤ 1
  exact le_trans (min_le_right _ _) (by norm_num [ConcreteCA1.L.gammaT,ConcreteCA1.L.CmT])

private theorem witness_distance_GS (hδ : L.block.deltaZ1 ≤ 1) (a : Request x) {z : Pos (d-1)}
    (hz : z ∈ allPos (T0D (tree x a))) {v : x.V} (hw : witness L x a z v) :
    x.P.GS.edist (D6.vertex x a.path a.inc.1.pos) v ≤ ((2 * (a.inc.1.rho + 2) : ℕ) : ℕ∞) := by
  have hlen : z.length ≤ 1 + a.inc.1.rho := by
    refine le_trans ?_ (tree_height x a)
    rcases mem_union.mp hz with hn|hl
    · exact (SCShort.length_lt_mx_of_mem_nodes hn).le
    · exact SCShort.length_le_mx_of_mem_leaves hl
  obtain ⟨A,hA,hg⟩ := hw
  have hl := (SCShort.armOf_spec hA).1
  obtain ⟨_,hc,_,hh,hp,_,⟨k,hk,hsize⟩,_⟩ := hg
  have hn : A ≠ [] := fun e => by simp [e] at hp
  have ht := List.getLast?_eq_some_getLast hn
  rw [ht,Option.getD_some] at hk
  have hd := GeomG37.edist_le_of_isChain hc hh ht
  have hk' : k ≤ A.length - 1 := by
    have h := hsize.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ)
    exact_mod_cast h
  refine (x.P.GS.edist_triangle (v := A.getLast hn)).trans ?_
  rw [hk]
  refine le_trans (add_le_add hd (le_refl _)) ?_
  exact_mod_cast (show A.length - 1 + k ≤ 2 * (a.inc.1.rho + 2) by omega)

private theorem mass_distance_GS (hδ : L.block.deltaZ1 ≤ 1) (a : Request x) (z : Pos (d-1)) (j : Label x)
    (hm : massAt L x a z j ≠ 0) :
    x.P.GS.edist (D6.vertex x a.path a.inc.1.pos) j.1 ≤ ((2 * (a.inc.1.rho + 2) : ℕ) : ℕ∞) := by
  classical
  by_contra h
  apply hm
  unfold massAt
  split
  · rfl
  unfold z1W
  apply mul_eq_zero_of_right
  refine sum_eq_zero fun u hu => ?_
  have hw : ¬witness L x a u j.1 :=
    fun hw => h (witness_distance_GS L x hδ a (mem_filter.mp hu).1 hw)
  simp [hw]

theorem witness_distance (hδ : L.block.deltaZ1 ≤ 1) (a : Request x) {z : Pos (d-1)}
    (hz : z ∈ allPos (T0D (tree x a))) {v : x.V} (hw : witness L x a z v) :
    x.P.G.edist (D6.vertex x a.path a.inc.1.pos) v ≤ ((2 * (a.inc.1.rho + 2) : ℕ) : ℕ∞) := by
  refine le_trans (SimpleGraph.edist_anti (show x.P.GS ≤ x.P.G from fun _ _ h => h.1)) ?_
  exact witness_distance_GS L x hδ a hz hw

theorem mass_distance (hδ : L.block.deltaZ1 ≤ 1) (a : Request x) (z : Pos (d-1)) (j : Label x)
    (hm : massAt L x a z j ≠ 0) :
    x.P.G.edist (D6.vertex x a.path a.inc.1.pos) j.1 ≤ ((2 * (a.inc.1.rho + 2) : ℕ) : ℕ∞) := by
  refine le_trans (SimpleGraph.edist_anti (show x.P.GS ≤ x.P.G from fun _ _ h => h.1)) ?_
  exact mass_distance_GS L x hδ a z j hm

private theorem charge_eq (a : Request x) (b : D5.Bits) :
    D6.charge (address L x a b) = max 1 (spelling L x a b).length := by
  simp [D6.charge,address,D5.rdEnc,D5.address,spelling]

theorem low_charge (a : Request x) (b : D5.Bits) :
    a.inc.1.rho + 2 ≤ D6.charge (address L x a b) := by
  rw [charge_eq]
  refine le_trans ?_ (le_max_right ..)
  simp only [spelling,D5.header,D5.fields,List.flatMap_cons,List.flatMap_nil,
    List.length_append,D5.tally,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem high_charge (a : Request x) (A : Labels x) :
    Fintype.card x.V ≤ D6.charge (address L x a (D5.walsh x A)) := by
  rw [charge_eq]
  refine le_trans ?_ (le_max_right ..)
  simp only [spelling,D5.walsh,List.length_append,List.length_cons,List.length_map,
    length_toList,card_univ,Fintype.card_prod,Fintype.card_fin]
  omega

private theorem in_radius (a : Request x) (b : D5.Bits) {n : Addr} (hn : n.val = address L x a b)
    {j : ℕ} (hj : labelCode x (decodeLabel x j) = j)
    (hd : x.P.GS.edist (D6.vertex x a.path a.inc.1.pos) (decodeLabel x j).1 ≤
      ((2 * D6.charge (address L x a b) : ℕ) : ℕ∞)) :
    j ∈ Hid2.JA X₀ n := by
  change j ∈ D6.emitters x n.val
  rw [hn]
  refine mem_image.mpr ⟨((decodeLabel x j).1,(decodeLabel x j).2.val),
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_range.mpr (decodeLabel x j).2.isLt⟩,hj⟩
  have hi : D6.issuer x (address L x a b) = D6.vertex x a.path a.inc.1.pos := by
    simp [D6.issuer,D8.address,D5.rdEnc,D5.address,ConcreteC.vDec_vEnc,D6.vertex]
  rw [hi]
  exact hd

theorem low_support (hδ : L.block.deltaZ1 ≤ 1) (η : Ω L p x) (a : Request x)
    (b : D5.Bits) (neg : Mask d) {n : Addr} (hn : n.val = address L x a b)
    {j : ℕ} (hj : labelCode x (decodeLabel x j) = j)
    (hout : j ∉ Hid2.JA X₀ n) :
    lowPhase L p x η a n.val neg j = 1 := by
  apply prod_eq_one
  intro z _
  have hm : massAt L x a z (decodeLabel x j) = 0 := by
    by_contra h
    apply hout
    refine in_radius L p x a b hn hj ((mass_distance_GS L x hδ a z _ h).trans ?_)
    exact_mod_cast Nat.mul_le_mul_left 2 (low_charge L x a b)
  simp [hm]

private theorem path_size (w : Word d x.t) (hw : x.P.live w) :
    x.t + 1 ≤ Fintype.card x.V := by
  have H := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  simpa using Fintype.card_le_of_injective (fun i : Fin (x.t+1) => D6.vertex x w i.val)
    (fun i j he => Fin.ext (H.2.2.1 _ _ (by omega) (by omega) he))

private theorem path_bound (w : Word d x.t) (hw : x.P.live w) (i : ℕ) (hi : i ≤ x.t) :
    x.P.GS.edist (D6.vertex x w 0) (D6.vertex x w i) ≤ (i : ℕ∞) := by
  have H := SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    refine (x.P.GS.edist_triangle (v := D6.vertex x w i)).trans (add_le_add (ih (by omega)) ?_)
    exact GeomG37.edist_le_one_of_adj (H.2.1 i (by omega))

theorem high_support (a : Request x) (hw : x.P.live a.path) (ha : a.inc.1.pos ≤ x.t)
    (A : Labels x) {n : Addr} (hn : n.val = address L x a (D5.walsh x A))
    {j : ℕ} (hj : labelCode x (decodeLabel x j) = j)
    (hj' : ∃ k ≤ x.t, (decodeLabel x j).1 = D6.vertex x a.path k) :
    j ∈ Hid2.JA X₀ n := by
  obtain ⟨k,hk,he⟩ := hj'
  apply in_radius L p x a _ hn hj
  rw [he]
  refine (x.P.GS.edist_triangle (v := D6.vertex x a.path 0)).trans ?_
  rw [SimpleGraph.edist_comm (u := D6.vertex x a.path a.inc.1.pos)]
  refine le_trans (add_le_add (path_bound x a.path hw _ ha) (path_bound x a.path hw _ hk)) ?_
  have hc := (path_size x a.path hw).trans (high_charge L x a A)
  exact_mod_cast (show a.inc.1.pos + k ≤ 2 * D6.charge (address L x a (D5.walsh x A)) by omega)

theorem entry_cases (η : Ω L p x) (a : Request x) {n : ℕ} {φ : ℕ → ℂ}
    (he : (n,φ) ∈ entries L p x η a) :
    (∃ b, ∃ A ∈ (roots L x a).powerset, ∃ T ∈ A.powerset,
      n = address L x a (lowBits x a b A T) ∧ φ = lowPhase L p x η a n T) ∨
    ∃ A, n = address L x a (D5.walsh x A) ∧ φ = highPhase x A := by
  rcases List.mem_append.mp he with he|he
  · obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp he
    obtain ⟨A,hA,hA'⟩ := List.mem_flatMap.mp hb
    obtain ⟨T,hT,ht⟩ := List.mem_map.mp hA'
    cases ht
    exact Or.inl ⟨b,A,mem_toList.mp hA,T,mem_toList.mp hT,rfl,rfl⟩
  · obtain ⟨A,_,ht⟩ := List.mem_map.mp he
    cases ht
    exact Or.inr ⟨A,rfl,rfl⟩

def OnPath (w : Word d x.t) (j : ℕ) : Prop :=
  labelCode x (decodeLabel x j) = j ∧ ∃ k ≤ x.t, (decodeLabel x j).1 = D6.vertex x w k

theorem emission_on_path (w : Word d x.t) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ placements L p x w)
    {I : Part d x.t} (hi : I ∈ c) {j : ℕ} (hj : j ∈ emitsAt x w I) :
    OnPath x w j := by
  obtain ⟨i,_,ht,he,_⟩ := emitter_issuer L p x w hr hg hc hi hj
  exact ⟨emit_code x w I j hj,i,ht,by simp [decodeLabel,he,ConcreteC.vDec_vEnc,D6.vertex]⟩

theorem entry_support (hδ : L.block.deltaZ1 ≤ 1) (η : Ω L p x) (a : Request x)
    (hw : x.P.live a.path) (ha : a.inc.1.pos ≤ x.t)
    {n : Addr} {φ : ℕ → ℂ} (he : (n.val,φ) ∈ entries L p x η a)
    {j : ℕ} (hj : OnPath x a.path j) (hout : j ∉ Hid2.JA X₀ n) :
    φ j = 1 := by
  obtain ⟨b,A,_,T,_,hn,rfl⟩|⟨A,hn,_⟩ := entry_cases L p x η a he
  · exact low_support L p x hδ η a _ T hn hj.1 hout
  · exact False.elim (hout (high_support L p x a hw ha A hn hj.1 hj.2))

theorem from_dictionary (η : Ω L p x) {e : ℕ × (ℕ → ℂ)}
    (he : e ∈ dictionary L p x η) :
    ∃ a : Request x, Issued L p x a ∧ (x.P.bareRun a.path).isSome ∧
      D6.index x a.recd a.inc = some a.idx ∧ e ∈ entries L p x η a := by
  classical
  obtain ⟨w,hw,he⟩ := List.mem_flatMap.mp he
  obtain ⟨I,hI,he⟩ := List.mem_flatMap.mp he
  obtain ⟨c,hc,hI⟩ := List.mem_flatten.mp hI
  obtain ⟨q,hq,he⟩ := List.mem_flatMap.mp he
  split at he
  · rename_i hq'
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp he
    exact ⟨⟨w,I.recd,q,i⟩,⟨c,hc,I,hI,rfl,hq,hq'⟩,(mem_filter.mp (mem_toList.mp hw)).2,
      by simpa using hi,he⟩
  · contradiction


/-- The only geometric comparison needed at a colliding low address
concerns the common tested roots and labels emitted along the active path. -/
def MassAgreement : Prop :=
  ∀ a : Request x, Issued L p x a → x.P.live a.path →
    D6.index x a.recd a.inc = some a.idx → possible L x a →
    ∀ a' : Request x, Issued L p x a' → (x.P.bareRun a'.path).isSome →
    D6.index x a'.recd a'.inc = some a'.idx → SameWindow L x a a' →
    ∀ z ∈ roots L x a, z ∈ roots L x a' → ∀ j, OnPath x a.path j →
      massAt L x a z (decodeLabel x j) = massAt L x a' z (decodeLabel x j)

theorem phase_agreement (hl : 1 ≤ L.block.Lblk) (hm : MassAgreement L p x)
    (η : Ω L p x) (a : Request x) (ha : Issued L p x a) (hw : x.P.live a.path)
    (hi : D6.index x a.recd a.inc = some a.idx) (hp : possible L x a)
    {n : ℕ} {φ ψ : ℕ → ℂ} (he : (n,φ) ∈ entries L p x η a)
    (he' : (n,ψ) ∈ dictionary L p x η) {j : ℕ} (hj : OnPath x a.path j) : ψ j = φ j := by
  obtain ⟨a',ha',hw',hi',he'⟩ := from_dictionary L p x η he'
  obtain ⟨b,A,hA,T,hT,hn,rfl⟩|⟨A,hn,rfl⟩ := entry_cases L p x η a he <;>
    obtain ⟨b',B,hB,U,hU,hn',rfl⟩|⟨B,hn',rfl⟩ := entry_cases L p x η a' he' <;>
    obtain ⟨hs,hb⟩ := address_parse L x p ha ha' (hn.symm.trans hn')
  · obtain rfl := same_neg L x hl hA hT hB hU (SameWindow.rho L x hs) hb
    apply prod_congr rfl
    intro z hz
    have hz₁ := mem_powerset.mp hA (mem_powerset.mp hT hz)
    have hz₂ := mem_powerset.mp hB (mem_powerset.mp hU hz)
    rw [hm a ha hw hi hp a' ha' hw' hi' hs z hz₁ hz₂ j hj]
  · simp [lowBits,D5.walsh] at hb
  · simp [lowBits,D5.walsh] at hb
  · rw [walsh_injective x hb]

theorem matches_of_mass (hl : 1 ≤ L.block.Lblk) (hδ : L.block.deltaZ1 ≤ 1)
    (hm : MassAgreement L p x) (η : Ω L p x) (a : Request x)
    (ha : Issued L p x a) (hw : x.P.live a.path)
    (hi : D6.index x a.recd a.inc = some a.idx) (hp : possible L x a)
    (ht : a.inc.1.pos ≤ x.t) (E : Finset ℕ) (hE : ∀ j ∈ E, OnPath x a.path j) :
    Matches L p x η E a E := by
  apply matches_of_entries L p x η a ha ((SC.KID.bare_path_simple x.P a.path).1 hw) hi E E
  intro n φ ψ he he'
  trans ∏ j ∈ E ∩ Hid2.JA X₀ n, φ j
  · apply prod_congr rfl
    intro j hj
    exact phase_agreement L p x hl hm η a ha hw hi hp he he' (hE j (mem_inter.mp hj).1)
  · apply prod_subset inter_subset_left
    intro j hj h
    exact entry_support L p x hδ η a hw ht he (hE j hj)
      (fun hj' => h (mem_inter.mpr ⟨hj,hj'⟩))

end CritFPTAS.CA1V2J.P7
