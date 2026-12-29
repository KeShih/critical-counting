import CriticalCounting.Walks.Ising.Lists

/-! Linear operations on finite rational distributions of signed lists. -/
namespace CriticalCounting.Threshold.Spin.Mixture
open Finset CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Lists

variable {V D : Type}

def blank : Mix D := [(1,[])]

def put (a : D) (b : Bool) (m : Mix D) : Mix D :=
  m.map fun p => (p.1, (a,b) :: p.2)

def times (w : ℚ) (m : Mix D) : Mix D := m.map fun p => (w*p.1,p.2)

def bind (m : Mix D) (f : SList D → Mix D) : Mix D :=
  m.flatMap fun p => times p.1 (f p.2)

def combine (w : ℚ) (l r : Mix D) : Mix D := times w l ++ times (1-w) r

theorem blank_prob : IsProb (blank (D := D)) := ⟨by simp [blank],by simp [blank,mass]⟩

theorem map_prob {m : Mix D} (hm : IsProb m) (f : SList D → SList D) :
    IsProb (m.map (fun p => (p.1,f p.2))) := by
  classical
  refine ⟨?_,(mass_map_snd _ _).trans hm.2⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact hm.1 q hq

theorem put_prob (a : D) (b : Bool) {m : Mix D} (hm : IsProb m) : IsProb (put a b m) :=
  map_prob hm _

theorem times_nonneg {w : ℚ} (hw : 0 ≤ w) {m : Mix D} (hm : IsProb m) :
    ∀ p ∈ times w m, 0 ≤ p.1 := by
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact mul_nonneg hw (hm.1 _ hq)

theorem bind_mass (m : Mix D) {f : SList D → Mix D} (hf : ∀ l, IsProb (f l)) :
    mass (bind m f) = mass m := by
  classical
  induction m with
  | nil => rfl
  | cons p m ih =>
    change mass (times p.1 (f p.2) ++ bind m f) = mass (p::m)
    rw [mass_append, times,mass_smul,(hf _).2,mul_one,ih,mass_cons]

theorem bind_prob {m : Mix D} (hm : IsProb m) {f : SList D → Mix D}
    (hf : ∀ l, IsProb (f l)) : IsProb (bind m f) := by
  refine ⟨?_,(bind_mass m hf).trans hm.2⟩
  intro p hp
  obtain ⟨q,hq,hp⟩ := List.mem_flatMap.mp hp
  exact times_nonneg (hm.1 _ hq) (hf _) p hp

theorem combine_prob {l r : Mix D} (hl : IsProb l) (hr : IsProb r) {w : ℚ}
    (hw : 0 ≤ w) (hw' : w ≤ 1) : IsProb (combine w l r) := by
  classical
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact times_nonneg hw hl _ h
    · exact times_nonneg (sub_nonneg.mpr hw') hr _ h
  · rw [combine,mass_append,times,times,mass_smul,mass_smul,hl.2,hr.2]
    ring

variable [DecidableEq V] [DecidableEq D] (N : TurnNet V D ℚ)

def trim (m : Mix D) : Mix D := m.map fun p => (p.1,retain N p.2)

omit [DecidableEq D] in
theorem trim_prob {m : Mix D} (hm : IsProb m) : IsProb (trim N m) := map_prob hm _

theorem trim_ans (m : Mix D) (S : Finset V) : mans N (trim N m) S = mans N m S :=
  mans_map_snd N _ m S (fun _ => ans_retain _ _ _)

theorem blank_ans (S : Finset V) : mans N blank S = 0 := by simp [blank,mans_cons]

theorem put_hit {a : D} {S : Finset V} (ha : N.head a ∈ S) (b : Bool)
    {m : Mix D} (hm : IsProb m) : mans N (put a b m) S = sgn b • Pi.single a 1 := by
  have hx (l : Mix D) : mans N (put a b l) S = (mass l : ℝ) • sgn b • Pi.single a 1 := by
    induction l with
    | nil => simp [put,mass]
    | cons p m ih =>
      change mans N ((p.1,(a,b)::p.2) :: put a b m) S = _
      rw [mans_cons,mass_cons,ih]
      simp [ans_cons,ha,add_smul]
  rw [hx,hm.2,Rat.cast_one,one_smul]

theorem put_miss {a : D} {S : Finset V} (ha : N.head a ∉ S) (b : Bool) (m : Mix D) :
    mans N (put a b m) S = mans N m S :=
  mans_map_snd N _ m S (fun l => by simp [ans_cons,ha])

theorem bind_linear {S T : Finset V} {f : SList D → Mix D} (m : Mix D)
    (F : (D → ℝ) →ₗ[ℝ] (D → ℝ)) (hf : ∀ l, mans N (f l) S = F (ans N l T)) :
    mans N (bind m f) S = F (mans N m T) := by
  induction m with
  | nil => simp [bind]
  | cons p m ih =>
    change mans N (times p.1 (f p.2) ++ bind m f) S = _
    rw [mans_append,times,mans_smul,ih,hf,mans_cons,map_add,map_smul]

theorem combine_ans (w : ℚ) (l r : Mix D) (S : Finset V) :
    mans N (combine w l r) S = (w:ℝ) • mans N l S + (1-(w:ℝ)) • mans N r S := by
  rw [combine,mans_append,times,times,mans_smul,mans_smul,Rat.cast_sub,Rat.cast_one]

end CriticalCounting.Threshold.Spin.Mixture
