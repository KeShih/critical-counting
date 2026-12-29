import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Cuts
import CritFPTAS.CA1V2_P3_Outputs

/-! # P3. Translation of the W4–W8 factors -/
noncomputable section
namespace CritFPTAS.CA1V2J.P3.Cut
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 Coordinates
variable {d m t g n k : ℕ} {C : Cut} {v : WWord d} {f h : D3.Factor d}

def shF (k : ℕ) (i : ℕ × FM) : ℕ × FM := (i.1 + k,i.2)

def transport (k : ℕ) (f : D3.Factor d) : D3.Factor d :=
  ⟨fun σ => f.mul (pull k σ), f.sides.map (shS k), f.forward.map (shF k)⟩

@[simp] theorem transport_zero (f : D3.Factor d) : transport 0 f = f := by
  have hs : shS (d := d) 0 = id := rfl
  have hf : shF 0 = id := rfl
  simp only [transport,hs,hf,List.map_id]
  rfl

theorem trans_times (k : ℕ) (f h : D3.Factor d) :
    (transport k f).times (transport k h) = transport k (f.times h) := by
  simp only [transport,D3.Factor.times,List.map_append]

theorem keptS (k : ℕ) (st : WSt d) :
    keptSides (shSt k st) = (keptSides st).map (shS k) := by cases st <;> rfl

theorem keptF (k : ℕ) (st : WSt d) :
    keptForward (shSt k st) = (keptForward st).map (shF k) := by cases st <;> rfl

theorem trans_expose (k : ℕ) (st : WSt d) (u : Table d) :
    expose (shSt k st) (fun σ => u (pull k σ)) = transport k (expose st u) := by
  simp only [transport,expose,keptS,keptF]

theorem sh_eval (k : ℕ) (f : D3.Factor d) (σ : Spins d) :
    (transport k f).eval σ = f.eval (pull k σ) := by
  have hf : σ.forward ∘ shF k = (pull k σ).forward := by
    funext i
    rcases i with ⟨i,_|_⟩ <;> simp [Spins.forward,shF,pull,
      show i+k+1 = i+1+k by omega,Spins.side]
  simp only [D3.Factor.eval,transport,List.map_map,hf]
  rfl

private theorem erase_map {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f) (xs ys : List α) :
    (xs.map f).foldl List.erase (ys.map f) = (xs.foldl List.erase ys).map f := by
  rw [List.map_foldl_erase hf,List.foldl_map]

theorem sh_multiplier (k : ℕ) (f : D3.Factor d) (st : WSt d) (σ : Spins d) :
    (transport k f).multiplier (shSt k st) σ = f.multiplier st (pull k σ) := by
  have hs : Function.Injective (shS (d := d) k) := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    simp [shS]
  have hf : Function.Injective (shF k) := by
    rintro ⟨i,j⟩ ⟨u,v⟩
    simp [shF]
  simp only [D3.Factor.multiplier,keptS,keptF,transport,erase_map _ hs,erase_map _ hf]
  exact sh_eval k ⟨f.mul,(keptSides st).foldl List.erase f.sides,
    (keptForward st).foldl List.erase f.forward⟩ σ

theorem read_shift (k : ℕ) {s : ℕ} (hs : 1 ≤ s) (σ : Spins d) (y : Site) :
    σ.read (s+k) y = (pull k σ).read s y := by
  simp only [Spins.read,pull,show s+k+y.1 = s+y.1+k by omega,
    show s+k-1 = s-1+k by omega,show s+y.1+k+1 = s+y.1+1+k by omega]

theorem projected_shift (k : ℕ) (hs : 1 ≤ v.s) (u : Table d) (y : Site) (σ : Spins d) :
    projected (shW k v) (fun τ => u (pull k τ)) y σ = projected v u y (pull k σ) := by
  have hm := mean_shift k v u (fun τ => u (pull k τ)) (by intro; rw [pull_formal])
  let H (n : ℕ) (p : Finset Site) (f : Finset Site → ℝ) :=
    SCAn.Poisson.gExt (Cat.catGraph d n) (CA1B.solve4 d n p (fun I => f I.val) y)
  have he : SCAn.Poisson.gExt (Cat.catGraph d (width (shW k v)))
      (solve (shW k v) (fun τ => u (pull k τ)) y) =
      SCAn.Poisson.gExt (Cat.catGraph d (width v)) (solve v u y) := by
    change H (width (shW k v)) (pins (shW k v)) (fun I =>
      u (pull k (formal d (v.s+k) (width (shW k v)) I)) -
        mean (shW k v) (fun τ => u (pull k τ))) =
      H (width v) (pins v) (fun I => u (formal d v.s (width v) I) - mean v u)
    simp only [hm,width_shift,pins_shift,pull_formal]
  have hb : σ.embed (shW k v) = (pull k σ).embed v := by
    simp only [Spins.embed,shW_s,width_shift,pins_shift,read_shift k hs]
  simp only [projected,he,hb]

theorem pair_shift (k : ℕ) (hs : 1 ≤ v.s) (u : Table d) (ev : Ev d) (c : ℝ)
    (xs : List (Side d)) :
    pairFactor (shW k v) (fun τ => u (pull k τ)) ev c (xs.map (shS k)) =
      transport k (pairFactor v u ev c xs) := by
  have hl : leaf (shW k v) ev = leaf v ev := by cases ev <;> simp [leaf,width_shift]
  simp only [pairFactor,transport,hl,projected_shift k hs,List.map_nil]

theorem path_shift (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (σ : Spins d) (dir : Dir) :
    σ.path (i+k) dir = (pull k σ).path i dir := by
  cases dir <;> simp [Spins.path,pull,show i+k-1 = i-1+k by omega,show i+k+1 = i+1+k by omega]

theorem chain_shift (k : ℕ) {i : ℕ} (hi : 1 ≤ i) (e f : ℝ) (es : List (Ev d)) :
    chain (d := d) (i+k) e f es = transport k (chain i e f es) := by
  rcases es with _|⟨ev,es⟩
  · rfl
  cases ev <;> first | rfl | simp only [chain,transport,singletonFactor,path_shift k hi,
    List.map_map,shF,List.map_cons,List.map_nil,show i+k-1 = i-1+k by omega]
  all_goals rfl


set_option maxHeartbeats 900000 in
theorem primary_shift (k : ℕ) (hs : 1 ≤ v.s) (hp : v.StPos) (u : Table d) (es : List (Ev d)) :
    primary (shW k v) (fun σ => u (pull k σ)) es = transport k (primary v u es) := by
  have hm := mean_shift k v u (fun τ => u (pull k τ)) (by intro; rw [pull_formal])
  have he (j : ℕ) : v.s+k+j = v.s+j+k := by omega
  rcases es with _|⟨ev,es⟩
  · rfl
  cases ht : v.st <;> simp only [WWord.StPos,ht] at hp
  all_goals try casesm FM
  all_goals cases ev
  all_goals first
    | rfl
    | (simp only [primary,shW_st,ht,shSt,shS_piv,shW_s,he,hm,← pair_shift k hs,
        List.map_cons,List.map_nil] <;> rfl)
    | (simp only [primary,shW_st,ht,shSt,shS_piv,hm]; apply pair_shift k hs)
    | (simp only [primary,shW_st,ht,shSt,shS_piv,hm]; apply chain_shift; omega)

def shRun (k : ℕ) (r : D3.Run d) : D3.Run d := { r with start := r.start+k }

def Safe (r : D3.Run d) := r.dir = .L → r.len+2 ≤ r.start

theorem run_pos (k : ℕ) {r : D3.Run d} (hs : Safe r) {j : ℕ} (hj : j ≤ r.len+2) :
    (shRun k r).pos j = r.pos j+k := by
  unfold Safe at hs
  cases h : r.dir <;> simp [shRun,D3.Run.pos,h] at hs ⊢ <;> omega

theorem run_ret (k : ℕ) {r : D3.Run d} (hs : Safe r) :
    (shRun k r).retained = r.retained.map (shS k) := by
  have h := run_pos k hs (j := r.len+1) (by omega)
  simp only [D3.Run.retained,show (shRun k r).label = r.label from rfl,
    show (shRun k r).len = r.len from rfl,h,List.map_map]
  rfl

theorem run_pattern (k : ℕ) {r : D3.Run d} (hs : Safe r) (σ : Spins d) :
    (shRun k r).pattern σ = r.pattern (pull k σ) := by
  simp only [D3.Run.pattern,show (shRun k r).integrated = r.integrated from rfl]
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  unfold D3.Run.integrated at h
  rw [run_pos k hs (by split at h <;> omega)]
  rfl

theorem run_path (k : ℕ) {r : D3.Run d} (hs : Safe r) (σ : Spins d) {j : ℕ} (hj : j ≤ r.len) :
    σ.path ((shRun k r).pos j) r.dir = (pull k σ).path (r.pos j) r.dir := by
  rw [run_pos k hs (by omega)]
  unfold Safe at hs
  cases h : r.dir with
  | L => exact path_shift k (by simp [D3.Run.pos,h]; specialize hs h; omega) _ _
  | R => simp [Spins.path,pull,Nat.add_right_comm _ k 1]

theorem run_mul (k : ℕ) {r : D3.Run d} (hs : Safe r) (σ : Spins d) :
    (shRun k r).multiplier σ = r.multiplier (pull k σ) := by
  have h₀ : σ.path (r.start+k) r.dir = (pull k σ).path r.start r.dir := by
    have h := run_path k hs σ (Nat.zero_le _)
    cases hd : r.dir <;> simpa [D3.Run.pos,shRun,hd] using h
  have h₁ := run_path k hs σ le_rfl
  rw [run_pos k hs (by omega)] at h₁
  simp only [D3.Run.multiplier,show (shRun k r).label = r.label from rfl,
    show (shRun k r).len = r.len from rfl,show (shRun k r).dir = r.dir from rfl,
    show (shRun k r).start = r.start+k from rfl,run_pattern k hs,h₀,h₁,
    run_pos k hs (j := r.len+1) (by omega),run_pos k hs le_rfl,run_pos k hs (j := r.len) (by omega)]
  cases r.label <;> rfl

theorem trans_runProduct (k : ℕ) {rs : List (D3.Run d)} (hs : ∀ r ∈ rs, Safe r) :
    runProduct (rs.map (shRun k)) = transport k (runProduct rs) := by
  simp only [runProduct,transport,List.map_map,List.map_nil]
  congr 1
  · funext σ
    congr 1
    exact List.map_congr_left fun r hr => run_mul k (hs r hr) σ
  · induction rs with
    | nil => rfl
    | cons r rs ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,List.map_append,run_ret k (hs r List.mem_cons_self)]
      exact congrArg _ (ih fun z hz => hs z (List.mem_cons_of_mem _ hz))


theorem runs_shift (k : ℕ) (v : WWord d) (es : List (Ev d)) :
    eventRuns (shW k v) es = (eventRuns v es).map (shRun k) := by
  unfold eventRuns
  rw [brOf_sh]
  cases brOf v es with
  | none => rfl
  | some B =>
    cases B with
    | pair ev wi xs ls rs tail =>
      simp only [shBr,Option.map_some]
      induction tail with
      | nil => rfl
      | cons e es ih =>
        have he : runEvent (ls.map (shP k)) (rs.map (shP k)) e =
            (runEvent ls rs e).map (shRun k) := by
          cases e <;> first | rfl | (simp only [runEvent]; split <;> cases ls <;> cases rs <;> rfl)
        rw [List.filterMap_cons,List.filterMap_cons,he,ih]
        cases runEvent ls rs e <;> rfl
    | _ => rfl

private theorem safeL {p i : ℕ} {e : Ev d} {o : ROut d} (rs : Option D3.Span)
    (hg : 2 ≤ g) {b : Item d} (hl : i+v.s ≤ p)
    (h : decRun g p i (gapB b (.wd v)) .L e = some o) :
    ∀ r ∈ [e].filterMap (runEvent (some (p,i)) rs), Safe r := by
  have hn := gapB_le b v
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with ht
  all_goals obtain ⟨rfl,h₁⟩ := ht
  all_goals simp [runEvent,Safe] <;> omega

private theorem safeR {p i : ℕ} {e : Ev d} {o : ROut d} (ls : Option D3.Span)
    {c : Item d} (h : decRun g p i (gapB (.wd v) c) .R e = some o) :
    ∀ r ∈ [e].filterMap (runEvent ls (some (p,i))), Safe r := by
  cases e <;> simp only [decRun] at h <;> try contradiction
  all_goals split_ifs at h with ht
  all_goals obtain ⟨rfl,h₁⟩ := ht
  all_goals simp [runEvent,Safe]

theorem runs_safe {b c y : Item d} {es : List (Ev d)} (hg : 2 ≤ g)
    (hs : 1 ≤ v.s) (hp : v.StPos) (hy : nw g b v c es = some y) :
    ∀ r ∈ eventRuns v es, Safe r := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp hy
  have hh := brOf_ok hB hs hp
  rw [eventRuns,hB]
  cases B with
  | pair ev wi xs ls rs tail =>
    simp only [nwBr,nwPair] at ho
    split at ho
    · simp
    · obtain ⟨o,h,_⟩ := Option.bind_eq_some_iff.mp ho
      exact safeL none hg (hh _ _ rfl) h
    · obtain ⟨o,h,_⟩ := Option.bind_eq_some_iff.mp ho
      exact safeR none h
    · rename_i i z j s e e'
      obtain ⟨o,h,ho₁⟩ := Option.bind_eq_some_iff.mp ho
      obtain ⟨o',h',_⟩ := Option.bind_eq_some_iff.mp ho₁
      have h₁ := safeL (some (j,s)) hg (hh _ _ rfl) h
      have h₂ := safeR (some (i,z)) h'
      intro r hr
      change r ∈ [e,e'].filterMap (runEvent (some (i,z)) (some (j,s))) at hr
      rw [show [e,e'] = [e] ++ [e'] from rfl,List.filterMap_append] at hr
      exact (List.mem_append.mp hr).elim (h₁ r) (h₂ r)
    · contradiction
  | _ => simp


end CritFPTAS.CA1V2J.P3.Cut
end
