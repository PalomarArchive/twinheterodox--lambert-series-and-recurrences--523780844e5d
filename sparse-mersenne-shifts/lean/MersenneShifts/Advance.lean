module
public import MersenneShifts.Assembly
@[expose] public section
open Filter Topology
noncomputable section
namespace MersenneShifts.Stages

def Plain (u v : Word) (m n : ℕ) : Prop :=
  (∀ i ≤ m, v i = u i) ∧ (∀ i, m < i → i ≤ n → v i = 0 ∨ v i = 1)

def FitsTail (x : ℝ) (u : Word) (m : ℕ) : Prop :=
  totalAt u m < x ∧ x - totalAt u m ≤ tail m

/-- An ordinary attempt ending at the upper endpoint of a gap. -/
structure Failed (x : ℝ) (u v : Word) (m t : ℕ) : Prop where
  later : m < t
  plain : Plain u v m t
  last : v t = 1
  lower : x ≤ totalAt v t
  upper : totalAt v t - x < ordinary t - tail t

variable {x : ℝ} {u v w : Word} {m n t : ℕ}

theorem agree_total (e : ∀ i ≤ n, v i = u i) : totalAt v n = totalAt u n := by
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [e i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]

theorem plain_append (hv : Plain u v m n) (hm : m ≤ n)
    (e : ∀ i ≤ n, w i = v i) (h : w (n+1) = 0 ∨ w (n+1) = 1) :
    Plain u w m (n+1) := by
  refine ⟨fun i hi => (e i (hi.trans hm)).trans (hv.1 i hi),?_⟩
  intro i hi hi'
  rcases eq_or_lt_of_le hi' with eq|lt
  · rwa [eq]
  · rw [e _ (by omega)]
    exact hv.2 i hi (by omega)

theorem attempt (hx : FitsTail x u m) (hm : m ≤ n) :
    (∃ v, Plain u v m n ∧ FitsTail x v n) ∨
    (∃ t ≤ n, ∃ v, Failed x u v m t) := by
  induction n,hm using Nat.le_induction with
  | base => exact Or.inl ⟨u,⟨fun _ _ => rfl,fun _ hi hi' => (hi.not_ge hi').elim⟩,hx⟩
  | succ n hn ih =>
    rcases ih with ⟨v,hv,h1,h2⟩|⟨t,ht,hf⟩
    · rw [tailStep] at h2
      let w : ℝ → Word := fun b i => if i ≤ n then v i else b
      have e b (i : ℕ) (hi : i ≤ n) : w b i = v i := by simp [w,hi]
      have last b : w b (n+1) = b := by simp [w]
      have eq b : totalAt (w b) (n+1) = totalAt v n + value (n+1) b := by
        rw [step_total,agree_total (e b),last]
      by_cases hskip : x - totalAt v n ≤ tail (n+1)
      · refine Or.inl ⟨w 0,plain_append hv hn (e 0) (.inl (last 0)),?_⟩
        simpa [FitsTail,eq,value] using And.intro h1 hskip
      have he : totalAt (w 1) (n+1) = totalAt v n + ordinary (n+1) := by
        rw [eq]; simp [value,ordinary]
      have hw := plain_append hv hn (e 1) (.inr (last 1))
      rcases lt_or_ge (totalAt (w 1) (n+1)) x with hl|hl
      · exact Or.inl ⟨w 1,hw,hl,by linarith⟩
      · exact Or.inr ⟨n+1,le_rfl,w 1,by omega,hw,last 1,hl,by linarith⟩
    · exact Or.inr ⟨t,by omega,hf⟩

theorem plain_ready (hu : Ready x u m) (hp : Plain u v m n)
    (hm : m ≤ n) (hx : FitsTail x v n) : Ready x v n ∧ count v n = count u m := by
  have hle i (hi : i ≤ n) (h : 1 < v i) : i ≤ m := by
    by_contra! bad
    rcases hp.2 i bad hi with e|e <;> linarith
  refine ⟨⟨?_,?_,?_,?_,hx.1,hx.2⟩,?_⟩
  · intro i hi
    by_cases hl : i ≤ m
    · rw [hp.1 i hl]; exact hu.valid _ hl
    rcases hp.2 i (by omega) hi with e|e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; exact ⟨le_rfl,one_lt_pow₀ (by norm_num) (by omega)⟩)
  · intro i hi
    by_cases hl : i ≤ m
    · rw [hp.1 i hl]; exact hu.alphabet _ hl
    exact (hp.2 i (by omega) hi).imp_right Or.inl
  · intro i j hij hj hi' hj'
    have hjm := hle j hj hj'
    rw [hp.1 _ hjm] at hj'
    rw [hp.1 _ (hij.le.trans hjm)] at hi'
    exact hu.spaced i j hij hjm hi' hj'
  · intro i hi hi'
    have him := hle i hi hi'
    rw [hp.1 _ him] at hi'
    exact (hu.legal _ him hi').trans (by omega)
  · unfold count
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range,Nat.lt_succ_iff]
    constructor
    · rintro ⟨h1,h2⟩
      have h3 := hle _ h1 h2
      exact ⟨h3,by rwa [← hp.1 i h3]⟩
    · rintro ⟨h1,h2⟩
      exact ⟨h1.trans hm,by rwa [hp.1 i h1]⟩

/-- It suffices to find a bounded-cost escape at failures, with the growth
measured from the failed position. Ordinary decisions cost nothing. -/
def Escape (C N : ℕ) := ∀ (x : ℝ) (u : Word) (m : ℕ), N ≤ m → Ready x u m →
  tail (m+1) < x - totalAt u m → x - totalAt u m ≤ ordinary (m+1) →
    ∃ v n, Ready x v n ∧ Next C u v m n

theorem of_escape {C N : ℕ} (he : Escape C N) : Advance C (N+4) := by
  intro x u m hm hu
  obtain ⟨n,hl,hn⟩ := ((eventually_gt_atTop m).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (Real.log m + 1 + Real.log (Real.log m)/4)))).exists
  rcases attempt ⟨hu.positive,hu.room⟩ hl.le with ⟨v,hp,hr⟩|⟨t,_,v,hf⟩
  · obtain ⟨hv,hh⟩ := plain_ready hu hp hl.le hr
    exact ⟨v,n,hv,hl,hn,hp.1,by omega⟩
  obtain _|j := t
  · have := hf.later; omega
  have hj : m ≤ j := Nat.le_of_lt_succ hf.later
  have h1 := hf.lower
  have h2 := hf.upper
  have ht : totalAt v (j+1) = totalAt v j + ordinary (j+1) := by
    rw [step_total,hf.last]; simp [value,ordinary]
  have hp : Plain u v m j := ⟨hf.plain.1,fun i h hi => hf.plain.2 i h (by omega)⟩
  have hv : FitsTail x v j := by
    have hh := (tail_bounds (j+1)).1
    have hpos := zp (j+1)
    constructor
    · nlinarith
    · rw [tailStep]
      nlinarith
  obtain ⟨hv',hc⟩ := plain_ready hu hp hj hv
  obtain ⟨w,l,hw,hg⟩ := he x v j (by omega) hv' (by linarith) (by linarith)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have he' := Real.log_le_log hm' (show (m:ℝ) ≤ j by exact_mod_cast hj)
  have hz := Real.log_pos (show 1 < (m:ℝ) by exact_mod_cast (show 1 < m by omega))
  refine ⟨w,l,hw,lt_of_le_of_lt hj hg.larger,?_,
    fun i h => (hg.same _ (h.trans hj)).trans (hp.1 _ h),by rw [← hc]; exact hg.cost⟩
  exact le_trans (by linarith [Real.log_le_log hz he']) hg.growth

end MersenneShifts.Stages
