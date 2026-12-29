import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13

/-!
# CA-1 v2, P25. Counting simultaneous incidence choices

The exponential-series term of order m bounds n^m by exp(n) m!.
Order equal-site demands by charge to absorb the factorial. This is
the multiplicative form of packets.md:37–42. Demand indices are list
positions, so coincident demands are counted with their multiplicity.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
open AH ReadoutAsm CA2 Finset
set_option maxHeartbeats 1000000

section Numeric
variable {ι : Type} [DecidableEq ι] (A : ℝ) (hA : 1 ≤ A) (b : ι → ℕ)

include hA in
private theorem ranks (s : Finset ι)
    (h : ∀ i ∈ s, ((s.filter fun j => b j ≤ b i).card : ℝ) ≤ A ^ b i) :
    (s.card.factorial : ℝ) ≤ A ^ (∑ i ∈ s, b i) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨i,hi,hmax⟩ := s.exists_max_image b hne
    have hcard := h i hi
    rw [filter_true_of_mem hmax] at hcard
    have hrest := ih (s.erase i) (erase_ssubset hi) (fun j hj => by
      refine le_trans ?_ (h j (mem_of_mem_erase hj))
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (erase_subset _ _))))
    rw [← add_sum_erase _ b hi,pow_add]
    conv_lhs => rw [← card_erase_add_one hi,Nat.factorial_succ,Nat.cast_mul,card_erase_add_one hi]
    exact mul_le_mul hcard hrest (by positivity) (by positivity)

include hA in
theorem incidence_count (s : Finset ι) (z : ι → ℕ) (n : ℕ → ℕ) (f : ι → ℕ)
    (hn : ∀ i ∈ s, f i ≤ n (z i))
    (hb : ∀ i ∈ s, ((s.filter fun j => z j = z i ∧ b j ≤ b i).card : ℝ) ≤ A ^ b i) :
    (∏ i ∈ s, (f i : ℝ)) ≤
      Real.exp (∑ v ∈ s.image z, (n v : ℝ)) * A ^ (∑ i ∈ s, b i) := by
  let S := s.image z
  have hi (i : ι) (h : i ∈ s) : z i ∈ S := mem_image_of_mem z h
  rw [← prod_fiberwise_of_maps_to hi (fun i => (f i : ℝ)),
    ← sum_fiberwise_of_maps_to hi b,Real.exp_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_le_prod₀ (by intros; exact prod_nonneg fun _ _ => by positivity)
  intro v hv
  let t := s.filter fun j => z j = v
  have h₁ : (∏ i ∈ t, (f i : ℝ)) ≤ (n v : ℝ)^t.card := by
    rw [← prod_const]
    apply prod_le_prod₀ (by intros; positivity)
    intro i h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    rw [← he]
    exact Nat.cast_le.mpr (hn i hs)
  have h₂ := (div_le_iff₀ (by positivity : (0 : ℝ) < t.card.factorial)).mp
    (Real.pow_div_factorial_le_exp (n v : ℝ) (by positivity) t.card)
  refine h₁.trans (h₂.trans (mul_le_mul_of_nonneg_left (ranks A hA b t ?_)
    (Real.exp_pos _).le))
  intro i h
  obtain ⟨hs,he⟩ := mem_filter.mp h
  simpa only [t,filter_filter,he] using hb i hs
end Numeric

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
open D4 (Frame Inc)

private theorem assignments {α : Type} (ls : List (List α)) :
    (D4.product ls).length = (ls.map List.length).prod := by
  induction ls with
  | nil => simp [D4.product]
  | cons a ls ih =>
    rw [D4.product,List.length_flatMap]
    simp [ih]

def allRows (fs : List (Frame d x.t)) := fs.flatMap fun F => D4.rows F.recd

def declarations (fs : List (Frame d x.t)) :=
  fs.flatMap fun F => D4.declarations L x w F.hist F.recd

def choices (fs : List (Frame d x.t)) (i : Fin (allRows x fs).length) :=
  (D4.arrows x w (declarations L x w fs) (allRows x fs) ((allRows x fs).get i)).length

def wirings (fs : List (Frame d x.t)) :=
  D4.product (fs.map (D4.wire x w (declarations L x w fs) (allRows x fs)))

private theorem raw_options (ds : List (D4.Declaration x.V)) (rs : List (Inc d))
    (fs : List (Frame d x.t)) :
    (D4.product (fs.map (D4.wire x w ds rs))).length =
      ((allRows x fs).map fun a => (D4.arrows x w ds rs a).length).prod := by
  rw [assignments]
  induction fs with
  | nil => simp [allRows]
  | cons a fs ih =>
    simp only [List.map_cons,List.prod_cons,ih]
    simp [allRows,D4.wire,assignments,Function.comp_def]

theorem wire_count (fs : List (Frame d x.t)) (A : ℝ) (hA : 1 ≤ A)
    (z b : Fin (allRows x fs).length → ℕ) (n : ℕ → ℕ)
    (hn : ∀ i, choices L x w fs i ≤ n (z i))
    (hb : ∀ i, ((univ.filter fun j => z j = z i ∧ b j ≤ b i).card : ℝ) ≤ A ^ b i) :
    ((wirings L x w fs).length : ℝ) ≤
      Real.exp (∑ v ∈ univ.image z, (n v : ℝ)) * A ^ (∑ i, b i) := by
  have h := incidence_count A hA b univ z n (choices L x w fs) (fun i _ => hn i)
    (fun i _ => hb i)
  rw [wirings,raw_options]
  rw [← Nat.cast_prod,← List.prod_ofFn] at h
  rw [← List.ofFn_getElem_eq_map]
  exact h


/-- Per frame list the two prices are the total supply and the
sum of the charges of the demands. The rank condition counts all
demands of at most that charge at the same address. -/
def IncidencePrice (fs : List (Frame d x.t)) (C : ℝ) : Prop :=
  ∃ (A : ℝ) (z b : Fin (allRows x fs).length → ℕ) (n : ℕ → ℕ),
    1 ≤ A ∧ (∀ i, choices L x w fs i ≤ n (z i)) ∧
    (∀ i, ((univ.filter fun j => z j = z i ∧ b j ≤ b i).card : ℝ) ≤ A ^ b i) ∧
    Real.exp (∑ v ∈ univ.image z, (n v : ℝ)) * A ^ (∑ i, b i) ≤ C

open Classical in
def wiredLists (fs : List (Frame d x.t)) : List (D11.Parts x) :=
  (wirings L x w fs).filterMap fun wired =>
    let ms := D4.matrix wired
    if D4.cyclesOK ms then some (wired.map (D4.emit L x w ms)) else none

private theorem wired_le (fs : List (Frame d x.t)) (C : ℝ)
    (hc : IncidencePrice L x w fs C) : ((wiredLists L x w fs).length : ℝ) ≤ C := by
  obtain ⟨A,z,b,n,hA,hn,hb,h⟩ := hc
  exact (Nat.cast_le.mpr (List.length_filterMap_le _ _)).trans
    ((wire_count L x w fs A hA z b n hn hb).trans h)

private theorem product_map {α β : Type} (xs : List α) (f : α → List β) (g : β → α)
    (h : ∀ a ∈ xs, ∀ b ∈ f a, g b = a)
    (ys : List β) (hm : ys ∈ D4.product (xs.map f)) : ys.map g = xs := by
  induction xs generalizing ys with
  | nil => simp [D4.product] at hm; simp [hm]
  | cons a l ih =>
    rw [List.map_cons,D4.product] at hm
    obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hm
    obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hs
    rw [List.map_cons,h a List.mem_cons_self b hb,ih (fun a ha => h _ (List.mem_cons_of_mem _ ha))
      _ hbs]

private theorem frames_hist (a : Replay d x.t) (F : Frame d x.t) (h : F ∈ D4.frames L p x w a) :
    F.hist = a := by
  obtain ⟨_,_,hc⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,hc'⟩ := List.mem_flatMap.mp hc
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc'
  rfl

private theorem wired_hist (fs : List (Frame d x.t)) (c : D11.Parts x)
    (hc : c ∈ wiredLists L x w fs) : c.map Part.hist = fs.map D4.Frame.hist := by
  obtain ⟨ys,hy,he⟩ := List.mem_filterMap.mp hc
  dsimp only at he
  split at he
  · rename_i hok
    clear hok
    cases he
    let ds := declarations L x w fs
    let rs := allRows x fs
    have hh : ys.map D4.Frame.hist = fs.map D4.Frame.hist := by
      clear hc
      change ys ∈ D4.product (fs.map (D4.wire x w ds rs)) at hy
      generalize ds = d' at hy
      generalize rs = r' at hy
      induction fs generalizing ys with
      | nil => simp [D4.product] at hy; simp [hy]
      | cons a l ih =>
        rw [List.map_cons,D4.product] at hy
        obtain ⟨b,hb,hs⟩ := List.mem_flatMap.mp hy
        obtain ⟨bs,hbs,rfl⟩ := List.mem_map.mp hs
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
        rw [List.map_cons,List.map_cons,ih bs hbs]
    rw [List.map_map]
    exact hh
  · contradiction

private theorem history (hs : List (Replay d x.t)) (c : D11.Parts x)
    (hc : c ∈ D4.decorate L p x w hs) : c.map Part.hist = hs := by
  obtain ⟨fs,hfs,h⟩ := List.mem_flatMap.mp hc
  exact (wired_hist L x w fs c h).trans (product_map hs _ D4.Frame.hist
    (fun a _ => frames_hist L p x w a) fs hfs)

variable (P : D11.Parts x → Bool)

def active (hs : List (Replay d x.t)) :=
  (D4.product (hs.map (D4.frames L p x w))).filter fun fs =>
    (wiredLists L x w fs).any P

def accepted (hs : List (Replay d x.t)) :=
  ((D4.menus L p x hs).toList.filter fun c => !c.isEmpty).filter P

private theorem accepted_le (hp : ∀ c, P c = true → compatible L p x w c)
    (hs : List (Replay d x.t)) :
    (accepted L p x P hs).length ≤
      ((active L p x w P hs).flatMap (wiredLists L x w)).length := by
  classical
  have hn : (accepted L p x P hs).Nodup := ((nodup_toList _).filter _).filter _
  rw [← List.toFinset_card_of_nodup hn]
  refine le_trans (card_le_card ?_) (List.toFinset_card_le _)
  intro c h
  obtain ⟨hc,hp'⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
  obtain ⟨hm,hn⟩ := List.mem_filter.mp hc
  have hne : c ≠ [] := by simpa using hn
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp (Finset.mem_toList.mp hm)
  have he := history L p x u hs c (List.mem_toFinset.mp hu)
  have hw := ((hp c hp').resolve_left hne).1
  rw [he] at hw
  obtain ⟨fs,hfs,hc'⟩ := List.mem_flatMap.mp hw
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨fs,
    List.mem_filter.mpr ⟨hfs,List.any_eq_true.mpr ⟨c,hc',hp'⟩⟩,hc'⟩)


private theorem compare_flat {α β γ : Type} (l : List α) (f : α → List β) (g : α → List γ)
    (h : ∀ a, (f a).length ≤ (g a).length) : (l.flatMap f).length ≤ (l.flatMap g).length := by
  rw [List.length_flatMap,List.length_flatMap]
  exact List.sum_le_sum fun a _ => h a

def activeReplay (a : Replay d x.t) :=
  (D4.group L.block.g a a.work []).flatMap fun bs =>
    active L p x w P (bs.map (D4.restrictTo L.block.g p.R a))

private theorem split_le (hp : ∀ c, P c = true → compatible L p x w c)
    (h₀ : P [] = false) (a : Replay d x.t) :
    ((split L p x a).filter P).length ≤
      ((activeReplay L p x w P a).flatMap (wiredLists L x w)).length := by
  unfold split
  split
  · simp
  split
  · simp [h₀]
  rw [List.filter_flatMap,activeReplay,List.flatMap_assoc]
  exact compare_flat _ _ _ fun bs =>
    accepted_le L p x w P hp (bs.map (D4.restrictTo L.block.g p.R a))

open Classical in
def localLists (U : Finset x.V) (q : ℕ) : List (D11.Parts x) :=
  (recorded L p x w).filter fun c =>
    decide (D8.zGrade c ≤ q ∧ D11.required L p x w c ∅ ⊆ U)

open Classical in
def test (U : Finset x.V) (q : ℕ) (c : D11.Parts x) : Bool :=
  !c.isEmpty && decide (D8.zGrade c ≤ q ∧ D11.required L p x w c ∅ ⊆ U) &&
    decide (D8.zGrade c ≤ H p x ∧ D9.allRecorded c) && decide (compatible L p x w c)

def activeFrames (U : Finset x.V) (q : ℕ) :=
  (finals L p x (permanents x.P w)).flatMap
    (activeReplay L p x w (test L p x w U q))

theorem before_wiring (U : Finset x.V) (q : ℕ) :
    ((localLists L p x w U q).filter fun c => !c.isEmpty).length ≤
      ((activeFrames L p x w U q).flatMap (wiredLists L x w)).length := by
  classical
  have hp (c) (hc : test L p x w U q c = true) : compatible L p x w c :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  have he : ((localLists L p x w U q).filter fun c => !c.isEmpty) =
      (((finals L p x (permanents x.P w)).flatMap (split L p x)).filter (test L p x w U q)) := by
    simp only [localLists,recorded,D8.placements,List.filter_filter]
    congr 1
    funext c
    simp only [test,Bool.and_assoc]
  rw [he,List.filter_flatMap,activeFrames,List.flatMap_assoc]
  exact compare_flat _ _ _ (split_le L p x w _ hp (by simp [test]))

private theorem total_wired (fs : List (List (Frame d x.t))) (C : ℝ)
    (hc : ∀ F ∈ fs, IncidencePrice L x w F C) :
    ((fs.flatMap (wiredLists L x w)).length : ℝ) ≤ fs.length * C := by
  induction fs with
  | nil => simp
  | cons F fs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.cast_add,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm _ C]
    exact add_le_add (wired_le L x w F C (hc _ List.mem_cons_self))
      (ih fun a ha => hc a (List.mem_cons_of_mem _ ha))

/-- Bound the number of placements with a fixed site allowance by
counting active frame occurrences before assigning arrows, then
charging all compatible wires by demand ranks. -/
theorem count_of_frames (U : Finset x.V) (q : ℕ) (B C : ℝ) (hC : 0 ≤ C)
    (hB : ((activeFrames L p x w U q).length : ℝ) ≤ B ^ q)
    (hc : ∀ F ∈ activeFrames L p x w U q, IncidencePrice L x w F (C ^ q)) :
    (((localLists L p x w U q).filter fun c => !c.isEmpty).length : ℝ) ≤ (B*C)^q := by
  rw [mul_pow]
  exact (Nat.cast_le.mpr (before_wiring L p x w U q)).trans
    ((total_wired L x w _ _ hc).trans (mul_le_mul_of_nonneg_right hB (by positivity)))



/-! ## Receiving incidences at each physical address

One row can supply one matrix output. A declaration can supply one
choice at a specified key, regardless of how many faces contain that
key. A neutral row has one choice. The following estimates hold also
for frames failing the subsequent cycle or validity test.
-/

private def tagNo (k : Key x.V) : ℕ :=
  Nat.pair 2 (Nat.pair (ConcreteC.vEnc k.1) (Encodable.encode k.2))

def demandNo (a : Inc d) (i : ℕ) : ℕ :=
  if a.1.ch = .mat then Nat.pair 1 ((a.1.matIO.map Prod.snd).getD 0)
  else if D4.demand a.1 then ((D4.tagOf x a.1).map (tagNo x)).getD (Nat.pair 0 i)
  else Nat.pair 0 i

private def output (a : Inc d) : Finset ℕ :=
  (a.1.matIO.map fun u => Nat.pair 1 u.1).toFinset

private def offered (D : D4.Declaration x.V) : Finset ℕ := D.whole.image (tagNo x)

private def supply {α : Type} (f : α → Finset ℕ) (l : List α) (j : ℕ) :=
  l.countP fun a => decide (j ∈ f a)

private theorem supply_le {α : Type} (f : α → Finset ℕ) (l : List α) (S : Finset ℕ) :
    (∑ j ∈ S, supply f l j) ≤ (l.map fun a => (f a).card).sum := by
  induction l with
  | nil => simp [supply]
  | cons a l ih =>
    have hs : ∑ j ∈ S, (if j ∈ f a then 1 else 0 : ℕ) ≤ (f a).card := by
      rw [← sum_filter]
      simpa using card_le_card (show (S.filter fun j => j ∈ f a) ⊆ f a from
        fun j h => (mem_filter.mp h).2)
    simp only [supply,List.countP_cons,decide_eq_true_eq,sum_add_distrib,List.map_cons,
      List.sum_cons] at ih ⊢
    exact (Nat.add_le_add ih hs).trans (le_of_eq (add_comm _ _))

private theorem filter_le {α β : Type} (f : α → Finset ℕ) (g : α → Option β) (j : ℕ)
    (hg : ∀ a b, g a = some b → j ∈ f a) (l : List α) :
    (l.filterMap g).length ≤ supply f l j := by
  induction l with
  | nil => simp [supply]
  | cons a l ih =>
    simp only [List.filterMap_cons,supply,List.countP_cons,decide_eq_true_eq] at ih ⊢
    cases he : g a with
    | none => exact ih.trans (Nat.le_add_right _ _)
    | some b => simpa [hg a b he] using ih

private theorem output_mem (q a u : Inc d) (h : D4.matchInput q a = some u) :
    Nat.pair 1 ((q.1.matIO.map Prod.snd).getD 0) ∈ output a := by
  simp only [D4.matchInput,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨⟨_,e⟩,he,⟨v,_⟩,hv,_,hguard,_⟩ := h
  have heq : e = v := by
    simp only [guard] at hguard
    split at hguard
    · exact (by assumption : q.2.wd ≠ a.2.wd ∧ e = v).2
    · contradiction
  simp [output,he,hv,heq]

private theorem offered_mem (q : Inc d) (k : Key x.V) (D : D4.Declaration x.V)
    (u : Inc d) (h : D4.land x w q k D = some u) : tagNo x k ∈ offered x D := by
  simp only [D4.land,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,⟨f,n⟩,hf,_⟩ := h
  have hf' : f ∈ D.faces := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp
    (List.mem_of_find?_eq_some hf))
  have hh := List.find?_some hf
  have hk : k ∈ f.tags := of_decide_eq_true hh
  unfold offered D4.Declaration.whole
  exact mem_image_of_mem _ (mem_biUnion.mpr
    ⟨f.tags,List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf',rfl⟩),hk⟩)

private def capacity (ds : List (D4.Declaration x.V)) (rs : List (Inc d)) (j : ℕ) :=
  supply output rs j + supply (offered x) ds j + 1

private theorem options_le (ds : List (D4.Declaration x.V)) (rs : List (Inc d))
    (q : Inc d) (i : ℕ) :
    (D4.arrows x w ds rs q).length ≤ capacity x ds rs (demandNo x q i) := by
  simp only [D4.arrows,demandNo,capacity]
  split
  · exact (filter_le _ _ _ (output_mem q) rs).trans (by omega)
  split
  · cases he : D4.tagOf x q.1 with
    | none => simp
    | some k =>
      simp only [Option.map_some,Option.getD_some]
      exact (filter_le _ _ _ (offered_mem x w q k) ds).trans (by omega)
  · simp

private theorem capacity_le (ds : List (D4.Declaration x.V)) (rs : List (Inc d))
    (S : Finset ℕ) :
    (∑ j ∈ S, capacity x ds rs j) ≤ rs.length + (ds.map fun D => D.whole.card).sum + S.card := by
  simp only [capacity,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.add_le_add_right
  apply Nat.add_le_add
  · apply (supply_le output rs S).trans
    clear ds
    induction rs with
    | nil => simp
    | cons q rs ih =>
      have h : (output q).card ≤ 1 := by unfold output; cases q.1.matIO <;> simp
      rw [List.map_cons,List.sum_cons,List.length_cons]; omega
  · exact (supply_le (offered x) ds S).trans (List.sum_le_sum fun _ _ => card_image_le)

def address (fs : List (Frame d x.t)) (i : Fin (allRows x fs).length) :=
  demandNo x ((allRows x fs).get i) i.val

def supplyBudget (fs : List (Frame d x.t)) :=
  (allRows x fs).length + ((declarations L x w fs).map fun D => D.whole.card).sum +
    (allRows x fs).length

/-- Charge the actual address classes of the rows. Only the number
of rows and the sizes of the declaration footprints enter the supply. -/
theorem incidence_of_starts (fs : List (Frame d x.t)) (C A : ℝ) (hA : 1 ≤ A)
    (b : Fin (allRows x fs).length → ℕ)
    (hb : ∀ i, ((univ.filter fun j => address x fs j = address x fs i ∧ b j ≤ b i).card : ℝ)
        ≤ A ^ b i)
    (hc : Real.exp (supplyBudget L x w fs : ℝ) * A ^ (∑ i, b i) ≤ C) :
    IncidencePrice L x w fs C := by
  let z := address x fs
  let n := capacity x (declarations L x w fs) (allRows x fs)
  refine ⟨A,z,b,n,hA,fun i => options_le x w _ _ _ _,hb,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (by positivity)) hc
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  refine (capacity_le x _ _ _).trans (Nat.add_le_add_left ?_ _)
  exact card_image_le.trans (by simp)

end CritFPTAS.CA1V2J.P25
end
