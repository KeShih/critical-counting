import CritFPTAS.CA1V2_P22K_Rows_cx_Windows
import CritFPTAS.CA1V2_P22K_Rows_cx_Price

/-! The unary header duplicates the payload of each descriptor in both the
record and the auxiliary piece. Keep the overhead separate from this payload. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.B2.RowsCX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D11 (Write Early Cell Des Mode Probe atSite)
open D10 (Trial Code)
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
variable {Q : Quadrature d m} {ρ : Fin x.t → Fin m} {u : Trace.Base L p x}
  {R : List (Run.Event L p x)} {T : D11.Signs L p x} {j : Des L p x}
  {n : ℕ} {b : Trial} {z : Atom L p x} {zs : List (Atom L p x)}

open B1.CX
open private B1.CX.sum_support from CritFPTAS.CA1V2_P22K_B1_cx

def four (j : Des L p x) := 4 * j.2.1.val
def eight (z : Atom L p x) := 8 * z.j.2.1.val
def margin (z : Atom L p x) := 104 * (z.a.radius + 2)
def tariff (z : Atom L p x) := eight z + margin z

theorem record_four (hg : 1 ≤ L.block.g)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd)) :
    (((R.flatMap Run.Event.writes).map Write.addr).map four).sum ≤ (R.map Run.Event.length).sum := by
  rw [List.map_flatMap,List.map_flatMap,List.flatMap_def,List.sum_flatten,List.map_map]
  apply List.sum_le_sum
  intro a ha
  obtain ⟨r,hr,ha'⟩ := mem_product_mem hR a ha
  obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
  have hb := rcd_kind Q L p x w ρ u hr hk ha'
  obtain ⟨l,_,hb',hl,hc⟩ := bill_sources Q w ρ u hg a ⟨r,hr,ha'⟩
  have he : (l.map receiptCost).sum ≤ 85 * (l.map altKimi.Source.codeLength).sum := by
    rw [← List.sum_map_mul_left]
    exact List.sum_le_sum fun s hs => bill_le_code s (hc s hs)
  rw [← hl,← hb',rcdLength,eventBill,if_pos hb,if_pos hb] at he
  simp only [writeCost,B1.CX.price,List.sum_map_mul_left] at he
  simp only [Function.comp_apply,List.map_map,Function.comp_def,four,List.sum_map_mul_left]
  omega

theorem batch_four (hg : 1 ≤ L.block.g)
    (hR : R ∈ D4.product ((rows Q L p x w ρ u).filter isRcd))
    (hz : Fits w n b (wD R) zs) :
    (zs.map eight).sum ≤ 2 * (R.map Run.Event.length).sum := by
  have hsub : (zs.map Atom.j).toFinset ⊆ wD R := by
    intro j hj
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact (hz.2 _ hz').1
  have hh := sum_le_sum_of_subset (f := four) hsub
  rw [List.sum_toFinset _ hz.1] at hh
  have he := hh.trans ((B1.CX.sum_support four _).trans (record_four hg hR))
  apply le_trans _ (Nat.mul_le_mul_left 2 he)
  unfold eight
  simp only [List.map_map,Function.comp_def,four,List.sum_map_mul_left]
  omega

theorem aux_four (hz : z.allowed w n b)
    {s} (hs : z.code w n = some s) : four z.j ≤ s.length := by
  have h := payload_le_frame (l := [(z.a.center,D10.Kind.descriptor,D11.spelling L p x z.a)])
    (p := p) (D6.vertex x w n) hs
  simp only [List.map_singleton,List.sum_singleton,D10.entryBits,D5.tally,List.length_cons,
    List.length_append,List.length_replicate,List.length_nil] at h
  have := (width_le hz).2
  unfold four
  omega

private theorem prefix_of_sum {α : Type} (f : α → ℕ) (C : ℕ) {l : List α}
    (h : ∀ z ∈ l, 100 * f z ≤ C) (hs : 4*C ≤ 5*(l.map f).sum) :
    ∃ r : List α, r.Sublist l ∧ 4*C ≤ 5*(r.map f).sum ∧ 10*(r.map f).sum ≤ 9*C := by
  induction l with
  | nil => exact ⟨[],.refl _,hs,Nat.zero_le _⟩
  | cons a l ih =>
    by_cases hm : 4*C ≤ 5*(l.map f).sum
    · obtain ⟨r,hr,h₁,h₂⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz)) hm
      exact ⟨r,hr.cons _,h₁,h₂⟩
    have := h a List.mem_cons_self
    exact ⟨a::l,.refl _,hs,by rw [List.map_cons,List.sum_cons]; omega⟩

theorem tariff_length (hw : x.P.live w) (hn : n ≤ x.t) (hall : ∀ z ∈ zs, z.allowed w n b)
    (hcap : ∀ z ∈ zs, 112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s) :
    (List.intercalate [Fin.last (d+1)] (zs.map (Atom.word w n))).length ≤
      (zs.map tariff).sum := by
  rw [length_interleave,List.map_map,List.length_map]
  suffices (zs.map (List.length ∘ Atom.word w n)).sum + zs.length ≤ (zs.map tariff).sum by omega
  have he : zs.length = (zs.map fun _ => 1).sum := by simp
  rw [he,← List.sum_map_add]
  apply List.sum_le_sum
  intro z hm
  obtain ⟨s,hs,hl⟩ := code_bound_split hw hn (hall z hm) (hcap z hm)
  simpa only [tariff,eight,margin,Atom.word,Function.comp_apply,hs,Option.getD_some] using hl

section
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
local notation "L₀" => (plan hd Q ε h)

theorem depth_room (hx : OK (L₀).K ε p x) :
    6 * depth L₀ p x ≤ 5 * cutL p.CQ x.n x.s := by
  obtain ⟨_,_,_,_,adm,hc,_,hs,hs',_⟩ := hx
  obtain ⟨_,_,_,_,_,_,hr,_⟩ := adm
  have hl : 5/4 ≤ scaleL x.n x.s := by
    have h4 : (4 : ℝ) ≤ (2 * (x.n : ℝ) + 2) / x.s := by
      rw [le_div_iff₀ hs]; linarith [Nat.cast_nonneg (α := ℝ) x.n]
    have hex : Real.exp (5/4) ≤ 4 := by
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
      rw [← Real.exp_nat_mul,show (↑(4:ℕ) : ℝ) * (5/4) = ↑(5:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le 5).trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (hex.trans h4)
  have hcl : 5/4 ≤ p.CH * scaleL x.n x.s := by nlinarith
  have he : 6 * (↑(H p x) : ℝ) ≤ 10 * (p.CH * scaleL x.n x.s) := by
    have hceil : (↑(H p x) : ℝ) < p.CH * scaleL x.n x.s + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    by_cases hH : H p x ≤ 2
    · have : (↑(H p x) : ℝ) ≤ 2 := by exact_mod_cast hH
      linarith
    · have : (3 : ℝ) ≤ H p x := by exact_mod_cast (show 3 ≤ H p x by omega)
      linarith
  have hreq : (2:ℝ)*(L₀).charge ≤ (L₀).K.Creq := by
    exact_mod_cast (le_rfl : 2*(L₀).charge ≤ (L₀).K.Creq)
  have hle := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hreq (by linarith : 0 ≤ p.CH)).trans hr)
    (by linarith : 0 ≤ scaleL x.n x.s)
  have hq : p.CQ * scaleL x.n x.s ≤ (cutL p.CQ x.n x.s : ℝ) := Nat.le_ceil _
  have : 6 * ((L₀).charge : ℝ) * H p x ≤ 5 * (cutL p.CQ x.n x.s : ℝ) := by
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (L₀).charge)]
  rw [mul_assoc] at this
  unfold depth
  exact_mod_cast this


theorem small_item (hx : OK (L₀).K ε p x) {z : Atom L₀ p x} (hz : z.allowed w n b) :
    100 * eight z ≤ cutL p.CQ x.n x.s ∧ 112 * z.j.2.1.val ≤ cutL p.CQ x.n x.s := by
  have h₁ := global_width hd Q ε h hx _ hz.2.1
  rw [(width_le hz).2] at h₁
  unfold eight
  omega

theorem select_full (hx : OK (L₀).K ε p x) (ρ : Fin x.t → Fin m)
    {u : Trace.Base L₀ p x} {T : D11.Signs L₀ p x} {R : List (Run.Event L₀ p x)}
    (hT : D11.signCost L₀ p x T ≤ H p x)
    (hR : R ∈ D4.product ((rows Q L₀ p x w ρ u).filter isRcd)) (hi : Ind T R = 1)
    (hp : AH.setE1 (R.map fun a => a.term.pol).prod ∉
      rd5i_I (H p x - D11.signCost L₀ p x T))
    {zs : List (Atom L₀ p x)} (hz : Fits w n b (wD R) zs)
    (hov : cutL p.CQ x.n x.s < (zs.map tariff).sum) :
    ∃ ys : List (Atom L₀ p x), ys.Sublist zs ∧ (∀ z ∈ ys, z.a.full = true) ∧
      (ys.map tariff).sum ≤ cutL p.CQ x.n x.s ∧
      2 * depth L₀ p x < 2 * (R.map Run.Event.length).sum + (ys.map eight).sum := by
  let C := cutL p.CQ x.n x.s
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ht : 4096 * (zs.map fun z => baseBits d z.a.radius).sum ≤ C := by
    rw [← List.sum_map_mul_left]
    refine trial_price (fun a => 4096 * baseBits d a.radius) (by omega) hT hR hi hp
      ?_ (fits_depth hd Q ε h p x hx) hz
    intro s _ _
    rw [List.sum_map_mul_left]
    exact (Nat.mul_le_mul_left _ ((windows_le _ _).trans (Nat.le_add_right _ _))).trans
      (windows_paid hd Q ε h hx.1 s)
  have hm : (zs.map margin).sum ≤ 104 * (zs.map fun z => baseBits d z.a.radius).sum := by
    rw [← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro z _
    apply Nat.mul_le_mul_left
    unfold baseBits
    split <;> omega
  let ts := zs.filter fun z => z.a.full
  have he : (zs.map eight).sum ≤ (ts.map eight).sum +
      8 * (zs.map fun z => baseBits d z.a.radius).sum := by
    unfold ts
    have haux : ∀ z ∈ zs, z.a.full = false → eight z ≤ 8 * baseBits d z.a.radius := by
      intro z hm he
      unfold eight
      rw [← (width_le (hz.2 z hm).2).2]
      exact Nat.mul_le_mul_left 8 (early_bound L₀ p x hx.1 hg _ he)
    clear hz hov hm ht ts
    induction zs with
    | nil => simp
    | cons z zs ih =>
      have h₁ := ih (fun _ h' => haux _ (List.mem_cons_of_mem _ h'))
      rw [List.filter_cons]
      split
      · simp only [List.map_cons,List.sum_cons]; omega
      · rename_i h'
        have := haux z List.mem_cons_self (by simpa using h')
        simp only [List.map_cons,List.sum_cons]; omega
  have ee (l : List (Atom L₀ p x)) : (l.map tariff).sum = (l.map eight).sum + (l.map margin).sum :=
    by rw [← List.sum_map_add]; rfl
  rw [ee] at hov
  have htz : ts.Sublist zs := List.filter_sublist
  obtain ⟨ys,hys,h₁,h₂⟩ := prefix_of_sum eight C (l := ts)
    (fun z hz' => (small_item hd Q ε h hx (hz.2 _ (htz.subset hz')).2).1)
    (by unfold C at *; omega)
  have hy := hys.trans htz
  have hy' := (hy.map margin).sum_le_sum (fun _ _ => Nat.zero_le _)
  have hr := batch_four (by omega) hR hz
  have hd' := depth_room hd Q ε h hx
  refine ⟨ys,hy,fun _ hz' => (List.mem_filter.mp (hys.subset hz')).2,?_,?_⟩
  · rw [ee]; unfold C at *; omega
  · unfold C at *; omega

end
end CritFPTAS.CA1V2J.P22.K.B2.RowsCX
end
