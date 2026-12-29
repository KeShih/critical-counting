import CritFPTAS.CA1V2_P22K_A1_2
import CritFPTAS.CA1V2_P7_Address

/-!
# CA-1 v2, P22K-A1_2. The time window of a part transports rigidly

Status report: `scratch/p7k-status/P22-A1_2.md`.

Let `q` and `r` be records of two live words `a` and `b` matched by one context `g` and code
`s`, and `I ∈ q.parts`. The required vertices of `q` (`D11.required`) are the seen vertices of
the report, so `b` repeats the raw data of `a` at each of them (`agrees_pair`). The margin of
the record covers the window `[first-(g+3), min t (last+2g+1)]` of `I` (`required_window`).
Walking forward and backward along the two paths from an anchor (`raw_fwd`, `raw_bwd`) gives:

* `window_raw`: if `I` is anchored in `b` at offset `k` (`Anchored x a b I k`), then every time
  `τ` of the window satisfies `τ + k ≤ t` and `raw a τ = raw b (τ + k)`.

Everything here is proved with the three standard axioms.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2
open Finset AH AH.N ReadoutAsm CA2 SC.Phi
open D10 (Trial Code)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

section Records
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

theorem records_of_matching {w : Word d x.t} {g : D11.Context x} {s : Code d}
    {q : D11.Record L p x} (hq : q ∈ D11.matching L p x w g s) : q ∈ D11.records L p x w :=
  (List.mem_filter.mp hq).1

theorem placement_of_records {w : Word d x.t} {q : D11.Record L p x}
    (hq : q ∈ D11.records L p x w) : q.parts ∈ D8.placements L p x w :=
  (List.mem_filter.mp (Contour.record_data p x L w q hq).1).1

/-- Well-formedness of a part of a record. -/
theorem wf4_of_records (hg : 1 ≤ L.block.g) {w : Word d x.t} {q : D11.Record L p x}
    (hq : q ∈ D11.records L p x w) {I : CA2.Part d x.t} (hI : I ∈ q.parts) :
    WF4 L.block x.t I.recd :=
  ((P7.valid_of_placement L p x w (placement_of_records L p x hq)
    (List.ne_nil_of_mem hI)).1 I hI).1

/-- Two words matched by one context and code repeat each other's raw data on the required
vertices. No clock agreement is needed. -/
theorem agrees_pair {a b : Word d x.t} (ha : x.P.live a)
    {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s) :
    Dictionary.Agrees x b a (D11.required L p x a q.parts q.neg) := by
  classical
  obtain ⟨hi1,_,he,hs,_⟩ := of_decide_eq_true (List.mem_filter.mp hq).2
  obtain ⟨_,_,_,hs',_⟩ := of_decide_eq_true (List.mem_filter.mp hr).2
  intro i hi hu
  have hn : (D11.required L p x a q.parts q.neg).Nonempty := ⟨_,hu⟩
  have hc : g.clock ≤ x.t := by
    rw [← hi1]
    exact (Contour.issuer_mem x a ha _ (Contour.required_sub p x L a q.parts q.neg) hn).1
  rw [← he] at hu
  obtain ⟨z,hz,hz1⟩ := mem_image.mp hu
  obtain ⟨j,hj,hj'⟩ := mem_image.mp (hs' hz)
  obtain ⟨i',hi',hi''⟩ := mem_image.mp (hs hz)
  have e : i' = i := Reports.simple x a ha i' i
    ((Nat.le_of_lt_succ (mem_range.mp hi')).trans hc) hi ((congrArg Prod.fst hi'').trans hz1)
  subst e
  exact ⟨j,(Nat.le_of_lt_succ (mem_range.mp hj)).trans hc,hi''.trans hj'.symm⟩

/-- The margin of a record covers the window of each of its parts. -/
theorem required_window (hg : 1 ≤ L.block.g) {a : Word d x.t} {q : D11.Record L p x}
    (hq : q ∈ D11.records L p x a) {I : CA2.Part d x.t} (hI : I ∈ q.parts) {τ : ℕ}
    (h1 : I.recd.base.first - (L.block.g + 3) ≤ τ)
    (h2 : τ ≤ min x.t (I.recd.base.last + 2 * L.block.g + 1)) :
    D6.vertex x a τ ∈ D11.required L p x a q.parts q.neg := by
  classical
  have hwf := wf4_of_records L p x hg hq hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  have hlt : I.recd.base.last ≤ x.t := hwf.last_le hg
  let i := max (I.recd.base.first - 1) (min τ (min x.t (I.recd.base.last + L.block.g - 1)))
  have hi1 : I.recd.base.first - 1 ≤ i := le_max_left _ _
  have hi2 : i ≤ min x.t (I.recd.base.last + L.block.g - 1) := by
    apply max_le _ (min_le_right _ _)
    apply le_min <;> omega
  have hcore : i ∈ D11.core L p x a q.parts q.neg := by
    refine mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨I,hI,mem_toList.mpr (mem_union_right _ (mem_inter.mpr
        ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ ?_)),
          mem_range.mpr (Nat.lt_succ_of_le (hi2.trans (min_le_left _ _)))⟩))⟩))
    simp only [IRec.pad,padIv,mem_Icc,ell0]
    change _ ∧ i ≤ I.recd.base.last + L.block.g - 1
    exact ⟨hi1,hi2.trans (min_le_right _ _)⟩
  have hband : τ ∈ D11.band x.t i (L.block.g + 2) := by
    simp only [D11.band,mem_Icc]
    constructor <;> omega
  refine mem_union_left _ (mem_image.mpr ⟨τ,mem_union_left _ (mem_union_left _
    (mem_biUnion.mpr ⟨i,hcore,hband⟩)),rfl⟩)

end Records

section Transport
variable {d : ℕ} (x : Instc d) {a b : Word d x.t} (ha : x.P.live a) (hb : x.P.live b)
  {U : Finset x.V} (hU : Dictionary.Agrees x b a U)
include ha hb hU

/-- Forward along both paths from two times with equal raw data. -/
theorem raw_fwd {i j : ℕ} (hj : j ≤ x.t) (he : Reports.raw x a i = Reports.raw x b j) (n : ℕ)
    (hc : ∀ m ≤ n, i + m ≤ x.t → D6.vertex x a (i + m) ∈ U) :
    ∀ m ≤ n, i + m ≤ x.t → j + m ≤ x.t ∧ Reports.raw x a (i + m) = Reports.raw x b (j + m) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨by simpa using hj,by simpa using he⟩
  | succ m ih =>
    intro hm hi
    obtain ⟨hjm,e⟩ := ih (by omega) (by omega)
    have h1 : i + m < x.t := by omega
    have h2 : j + m < x.t := (Dictionary.right_edge x b a e).mp h1
    have e' := e
    simp only [Reports.raw,dif_pos h1,dif_pos h2,Prod.mk.injEq,Option.some.injEq] at e'
    have hstep := Remote.target x a ha _ h1
    rw [e'.1,e'.2.1,e'.2.2,Remote.target x b hb _ h2] at hstep
    have hv : D6.vertex x a (i + (m+1)) = D6.vertex x b (j + (m+1)) :=
      (Option.some.inj hstep).symm
    obtain ⟨j',hj',hr⟩ := hU _ hi (hc _ hm hi)
    have hj'' : j' = j + (m+1) := Reports.simple x b hb j' _ hj' (by omega)
      ((congrArg Prod.fst hr).symm.trans hv)
    subst hj''
    exact ⟨hj',hr⟩

/-- Backward along both paths from two times with equal raw data. -/
theorem raw_bwd {i j : ℕ} (hi : i ≤ x.t) (hj : j ≤ x.t)
    (he : Reports.raw x a i = Reports.raw x b j) (n : ℕ)
    (hc : ∀ m ≤ n, m ≤ i → D6.vertex x a (i - m) ∈ U) :
    ∀ m ≤ n, m ≤ i → m ≤ j ∧ Reports.raw x a (i - m) = Reports.raw x b (j - m) := by
  intro m
  induction m with
  | zero => intro _ _; exact ⟨Nat.zero_le _,by simpa using he⟩
  | succ m ih =>
    intro hm hmi
    obtain ⟨hmj,e⟩ := ih (by omega) (by omega)
    have ep : D6.previous x a (i - m) = D6.previous x b (j - m) := congrArg (fun r => r.2.1) e
    have hi0 : i - m ≠ 0 := by omega
    have hj0 : j - m ≠ 0 := by
      intro h0
      simp [D6.previous,hi0,h0] at ep
    simp only [D6.previous,if_neg hi0,if_neg hj0,Option.some.injEq] at ep
    obtain ⟨j',hj',hr⟩ := hU _ (by omega) (hc _ hm hmi)
    have hv : D6.vertex x a (i - (m+1)) = D6.vertex x b (j - (m+1)) := by
      rw [show i - (m+1) = i - m - 1 by omega, show j - (m+1) = j - m - 1 by omega]
      exact ep
    have hj'' : j' = j - (m+1) := Reports.simple x b hb j' _ hj' (by omega)
      ((congrArg Prod.fst hr).symm.trans hv)
    subst hj''
    exact ⟨by omega,hr⟩

end Transport

section Main
variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

/-- The window of a part. -/
def lo (L : Plan d) (I : CA2.Part d t) : ℕ := I.recd.base.first - (L.block.g + 3)
def hi (L : Plan d) (t : ℕ) (I : CA2.Part d t) : ℕ := min t (I.recd.base.last + 2 * L.block.g + 1)

/-- An anchored offset is the offset of the first time. -/
theorem anchored_first {a b : Word d x.t} {I : CA2.Part d x.t} {k : ℕ}
    (h : Anchored x a b I k) :
    I.recd.base.first + k ≤ x.t ∧ D6.vertex x b (I.recd.base.first + k) =
      D6.vertex x a I.recd.base.first := by
  obtain ⟨j,hj,hj1,hj2⟩ := h
  have e : j = I.recd.base.first + k := by exact_mod_cast hj1
  subst e
  exact ⟨hj,hj2⟩

/-- **Window transport.** An anchored part sees the same raw data in both words on its whole
window, at offset `k`. -/
theorem window_raw (hg : 1 ≤ L.block.g) {a b : Word d x.t} (ha : x.P.live a) (hb : x.P.live b)
    {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {k : ℕ} (hk : Anchored x a b I k)
    {τ : ℕ} (h1 : lo L I ≤ τ) (h2 : τ ≤ hi L x.t I) :
    τ + k ≤ x.t ∧ Reports.raw x a τ = Reports.raw x b (τ + k) := by
  have hrec := records_of_matching L p x hq
  have hU := agrees_pair L p x ha hq hr
  have hcov := fun {τ : ℕ} (h1 : lo L I ≤ τ) (h2 : τ ≤ hi L x.t I) =>
    required_window L p x hg hrec hI h1 h2
  have hwf := wf4_of_records L p x hg hrec hI
  have hfl : I.recd.base.first ≤ I.recd.base.last := hwf.2.2.1
  obtain ⟨hft,hfv⟩ := anchored_first x hk
  set f := I.recd.base.first with hf
  have hf_hi : f ≤ hi L x.t I := le_min (by omega) (by omega)
  have hlo : lo L I ≤ f := Nat.sub_le _ _
  have hhi : hi L x.t I ≤ x.t := min_le_left _ _
  -- the anchor
  have e0 : Reports.raw x a f = Reports.raw x b (f + k) := by
    obtain ⟨j,hj,he⟩ := hU f (by omega) (hcov hlo hf_hi)
    have : j = f + k := Reports.simple x b hb j _ hj hft
      ((congrArg Prod.fst he).symm.trans hfv.symm)
    rwa [this] at he
  -- backward to the lower end
  have hb0 := raw_bwd x ha hb hU (by omega) hft e0 (f - lo L I)
    (fun m hm hmi => hcov (by omega) (by omega)) (f - lo L I) le_rfl (by omega)
  have e1 : Reports.raw x a (lo L I) = Reports.raw x b (lo L I + k) := by
    have := hb0.2
    rwa [show f - (f - lo L I) = lo L I by omega,
      show f + k - (f - lo L I) = lo L I + k by omega] at this
  -- forward over the window
  have hfw := raw_fwd x ha hb hU (by omega) e1 (hi L x.t I - lo L I)
    (fun m hm hmt => hcov (by omega) (by omega)) (τ - lo L I) (by omega) (by omega)
  rw [show lo L I + (τ - lo L I) = τ by omega,
    show lo L I + k + (τ - lo L I) = τ + k by omega] at hfw
  exact hfw

/-- The vertices of the window agree at offset `k`. -/
theorem window_vertex (hg : 1 ≤ L.block.g) {a b : Word d x.t} (ha : x.P.live a)
    (hb : x.P.live b) {g : D11.Context x} {s : Code d} {q r : D11.Record L p x}
    (hq : q ∈ D11.matching L p x a g s) (hr : r ∈ D11.matching L p x b g s)
    {I : CA2.Part d x.t} (hI : I ∈ q.parts) {k : ℕ} (hk : Anchored x a b I k)
    {τ : ℕ} (h1 : lo L I ≤ τ) (h2 : τ ≤ hi L x.t I) :
    D6.vertex x b (τ + k) = D6.vertex x a τ :=
  (congrArg Prod.fst (window_raw L p x hg ha hb hq hr hI hk h1 h2).2).symm

end Main

#print axioms agrees_pair
#print axioms required_window
#print axioms window_raw

end CritFPTAS.CA1V2J.P22.K.A1.P2
end
