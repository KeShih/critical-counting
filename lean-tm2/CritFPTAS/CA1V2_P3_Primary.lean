import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P2
import CritFPTAS.CA1V2_P3_Box

/-! # P3. Support of the primary row before its runs -/

noncomputable section
namespace CritFPTAS.CA1V2J.P3.Coordinates
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3
variable {d g : ℕ} {b c : Item d} {v : WWord d} {F : Table d} {es : List (Ev d)}
    {B : Br d}

def Primary (v : WWord d) (f : D3.Factor d) : Br d → Prop
  | .fin .. => Box v.s v.e f f.forward
  | .tp .. => Box v.s v.e f []
  | .tm .. => Box (v.s-1) v.e f f.forward
  | .pair _ _ _ ls rs _ => ∃ i j, v.s ≤ i ∧ i ≤ j ∧ j ≤ v.e ∧
      (ls = none ∨ ls = some (i,i-v.s)) ∧ (rs = none ∨ rs = some (j,v.e-j)) ∧ Box i j f []

theorem Box.single (i : ℕ) (m : FM) (c : ℝ) :
    Box i i (⟨fun _ => c,[],[(i,m)]⟩ : D3.Factor d) [(i,m)] :=
  ⟨fun _ _ _ _ => rfl,by simp,by simp,by simp,by simp,by simp,by simp⟩

theorem Box.singleton (z : ℝ) (i : ℕ) {js : List (Fin (d-1))} (bk fw : Bool) (hj : js.Nodup) :
    Box i i (singletonFactor z i js bk fw) [] := by
  apply Box.plain
  · intro σ τ hA _
    simp [Spins.path, hA i (by omega) (by omega) (by simp),
      hA (i-1) (by omega) (by omega) (by simp), hA (i+1) (by omega) (by omega) (by simp)]
  · simp
  · exact hj.map (fun _ _ he => congrArg Side.lab he)

theorem chain_box {p : ℕ} (he : v.s ≤ p) (hp : p ≤ v.e) (e f : ℝ) (ev : Ev d)
    (hc : es ∈ chainEvs g b v c p) (hb : chBr v [ev] p es = some B) :
    Primary v (chain p e f es) B := by
  simp only [chainEvs,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map] at hc
  rcases hc with (rfl|⟨⟨js,bk,fw⟩,hj,tail,ht,rfl⟩)|h|h
  · cases hb; exact (Box.single _ _ _).widen he hp
  · have hn : js.Nodup := lemmaI_sd_nodup hj
    have ht' := Box.singleton ((f+((d:ℝ)-1)*e)/(2*d)) p bk fw hn
    rcases js with _|⟨j,_|⟨k,js⟩⟩
    · cases hb
      exact ⟨p,p,he,le_rfl,hp,by simp [sdRuns],by simp [sdRuns],ht'⟩
    · cases hb
      cases bk
      · exact ⟨p,p,he,le_rfl,hp,by simp [sdRuns],by simp [sdRuns],ht'⟩
      · exact ⟨p,p,he,le_rfl,hp,by simp [sdRuns],by simp [sdRuns],ht'⟩
    · simp only [sdEvs,List.mem_singleton] at ht
      subst tail
      cases hb
      exact ht'.widen he hp
  · split at h <;> simp at h
    subst es
    cases hb
    exact (Box.single _ _ _).forget.widen he hp
  · split at h <;> simp at h
    subst es
    cases hb
    exact (Box.single (p-1) _ _).widen (by omega) (by omega)


private theorem openRow {i : ℕ} {m : FM} (k : ℝ) {xs : List (Side d)}
    (_hl : v.s ≤ i) (_hr : i ≤ v.e)
    (_hs : ∀ j ∈ xs, v.s ≤ j.piv ∧ j.piv < i)
    (_hn : xs.Nodup) (hu : Uses v.s v.e xs [(i,m)] F) :
    Uses v.s i xs [] (fun σ => k * F σ) := by
  intro σ τ hA hZ
  apply congrArg (k * ·)
  apply hu
  · intro j hj _ h
    have := h (i,m) (by simp)
    exact hA j hj (by simp only at this; omega) (by simp)
  · intro j l hj _ h hz
    have := h (i,m) (by simp)
    exact hZ j l hj (by simp only at this; omega) (by simp) hz

set_option maxHeartbeats 1200000 in
theorem primary_box (hd : 2 ≤ d) (hp : v.StPos) (hu : OnWord v F)
    (hc : es ∈ coreEvs g b v c) (hb : brOf v es = some B) :
    Primary v (primary v F es) B := by
  have he := Box.expose hu hp
  unfold OnWord at hu
  cases ht : v.st <;> cases hm : v.mrk <;>
    simp only [coreEvs,hm,ht,List.mem_append,List.mem_map,List.mem_flatMap,
      List.mem_singleton] at hc <;>
    simp only [WWord.StPos,ht,keptSides,keptForward] at hp hu
  case U1.false x =>
    have hw : width v = v.e+1-v.s := by simp [width,ht,SC.Phi.Rec.span]
    rcases hc with ((⟨tail,h,rfl⟩|⟨j,h,rfl⟩)|⟨tail,h,rfl⟩)|⟨tail,h,rfl⟩
    · simp only [brOf,hm,ht] at hb
      simp only [primary,ht]
      exact chain_box hp.1 hp.2 _ _ _ h hb
    · obtain ⟨hj,hn⟩ := List.mem_filter.mp h
      have hj' := side_mem_iff.mp hj
      have hjx := of_decide_eq_true hn
      have hs : v.s + (j.piv-v.s) = j.piv := by omega
      simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary,hs]
      apply Box.proj hd
      · simp [leaf]
      · exact le_rfl
      · omega
      · simp; omega
      · simp [Ne.symm hjx]
      · simp [leaf,leafSite,pins,ht]
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      refine ⟨v.s,v.e,le_rfl,by omega,le_rfl,by simp,by simp,?_⟩
      exact Box.proj hd _ _ _ _ (by simp [leaf]; omega) le_rfl (by omega)
        (by simpa) (by simp) (by simp [leafSite,pins,ht])
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      refine ⟨v.s,v.e,le_rfl,by omega,le_rfl,by simp,by simp,?_⟩
      exact Box.proj hd _ _ _ _ (by simp [leaf]) le_rfl (by omega)
        (by simpa) (by simp) (by simp [leafSite,pins,ht])
  case U2.false i flag =>
    have hw : width v = i+1-v.s := by simp [width,ht]
    have hi : i-v.s = width v-1 := by omega
    have hl (j : Fin (d-1)) : leafSite v.s ⟨i,j⟩ ∈ pins v := by
      simp only [pins,ht,leafSite,hi]
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_image.mpr ⟨j.val+1,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩))
    rcases hc with ((h|h)|⟨j,h,tail,_,rfl⟩)|⟨tail,_,rfl⟩
    · cases flag with
      | F =>
        change es ∈ (chainEvs g b v c i).map (.rowC0 :: ·) at h
        obtain ⟨tail,hc,rfl⟩ := List.mem_map.mp h
        simp only [brOf,hm,ht] at hb
        simp only [primary,ht]
        exact chain_box hp.1 hp.2 _ _ _ hc hb
      | M =>
        obtain rfl := List.mem_singleton.mp h
        simp only [brOf,hm,ht,Option.some.injEq] at hb
        subst B
        simp only [primary,ht,Primary]
        exact (Box.single _ _ _).widen hp.1 hp.2
    · cases flag with
      | F => contradiction
      | M =>
        simp only [List.mem_append,List.mem_map,List.mem_flatMap] at h
        rcases h with ⟨l,_,j,hj,rfl⟩|⟨l,_,tail,_,rfl⟩
        · have hj' := side_mem_iff.mp hj
          have hs : v.s + (j.piv-v.s) = j.piv := by omega
          simp only [brOf,hm,ht,Option.some.injEq] at hb
          subst B
          simp only [primary,ht,Primary,hs]
          apply Box.proj hd
          · simp [leaf]
          · exact le_rfl
          · omega
          · simp; omega
          · have hx : (⟨i,l⟩ : Side d) ≠ j := by intro h; have := congrArg Side.piv h; simp only at this; omega
            simp [hx]
          · simp [leaf,leafSite]
            exact Or.inl (hl l)
        · simp only [brOf,hm,ht,Option.some.injEq] at hb
          subst B
          simp only [primary,ht,Primary]
          refine ⟨v.s,i,le_rfl,hp.1,hp.2,by simp,by simp,?_⟩
          exact Box.proj hd _ _ _ _ (by simp [leaf]; omega) le_rfl (by omega)
            (by simp; omega) (by simp) (by simp [hl])
    · have hj := side_mem_iff.mp h
      have hs : v.s + (j.piv-v.s) = j.piv := by omega
      simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary,hs]
      refine ⟨v.s,i,le_rfl,hp.1,hp.2,by simp,by simp,?_⟩
      exact Box.proj hd _ _ _ _ (by simp [leaf]) le_rfl (by omega)
        (by simp; omega) (by simp) (by simp [leafSite,leaf])
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      refine ⟨v.s,i,le_rfl,hp.1,hp.2,by simp,by simp,?_⟩
      exact Box.proj hd _ _ _ _ (by simp [leaf]; omega) le_rfl (by omega)
        (by simp) (by simp) (by simp)
  case U2.true i flag =>
    have hh := openRow (outgoing d flag) hp.1 hp.2 (by simp) (by simp) hu
    rcases hc with h|⟨tail,_,rfl⟩
    · cases flag with
      | F => contradiction
      | M =>
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp h
        simp only [brOf,hm,ht,Option.some.injEq] at hb
        subst B
        simp only [primary,ht,Primary]
        refine Box.plain ?_ (by simp; omega) (by simp)
        intro σ τ ha hz
        apply hu
        · exact fun j h h' _ => ha _ h h' (by simp)
        · intro j k h h' h'' _
          have := h'' (i,.M) (by simp)
          exact hz _ _ h h' (by simp) (by simp only at this; simp; omega)
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      exact ⟨v.s,i,le_rfl,hp.1,hp.2,by simp,by simp,Box.plain hh (by simp) (by simp)⟩
  case U3.false x i =>
    rcases hc with ⟨l,_,rfl⟩|⟨tail,_,rfl⟩
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      have hx : x ≠ ⟨i,l⟩ := by intro h; have := congrArg Side.piv h; simp only at this; omega
      refine Box.plain ?_ (by simp; omega) (by simp [hx])
      intro σ τ ha hz
      apply hu
      · exact fun j h h' _ => ha _ h h' (by simp)
      · intro j k h h' h'' hn
        have := h'' (i,.M) (by simp)
        exact hz _ _ h h' (by simp) (by simp only at this; simp at hn ⊢; grind)
    · simp only [brOf,hm,ht,Option.some.injEq] at hb
      subst B
      simp only [primary,ht,Primary]
      have hh := openRow (outgoing d .M) (by omega) hp.2.2 (by simp; omega) (by simp) hu
      exact ⟨v.s,i,le_rfl,by omega,hp.2.2,by simp,by simp,Box.plain hh (by simp; omega) (by simp)⟩
  all_goals subst es; simp only [brOf,hm,ht,Option.some.injEq] at hb; try contradiction
  all_goals subst B; exact he

end CritFPTAS.CA1V2J.P3.Coordinates
end
