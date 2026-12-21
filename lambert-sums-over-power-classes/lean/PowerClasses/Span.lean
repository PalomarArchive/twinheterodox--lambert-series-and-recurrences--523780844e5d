module

public import PowerClasses.Classification

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset Polynomial
open scoped Classical

def Generated (b : ℕ) (A : ℕ → Bool) (y : ℝ) :=
  ∃ (s : Finset ℕ) (c : ℕ → ℤ) (N : ℤ) (q : ℚ),
    (∀ i ∈ s, 0 < i) ∧ N ≠ 0 ∧ dot s c (plus b A) = (N:ℝ)*y + q

variable {b r : ℕ} {A : ℕ → Bool} {y z : ℝ}

private theorem pad (s : Finset ℕ) (c : ℕ → ℤ) (v : ℕ → ℝ) (u : Finset ℕ) (hu : s ⊆ u) :
    dot u (fun i => if i ∈ s then c i else 0) v = dot s c v := by
  unfold dot
  symm
  refine sum_congr rfl (g:=fun i => ((if i ∈ s then c i else 0:ℤ):ℝ)*v i)
    (fun i hi => by simp [hi]) |>.trans ?_
  exact sum_subset hu fun i _ hi => by simp [hi]

theorem Generated.add (h : Generated b A y) (h' : Generated b A z) :
    Generated b A (y+z) := by
  obtain ⟨s,c,M,q,hs,hm,hc⟩ := h
  obtain ⟨t,d,N,w,ht,hn,hd⟩ := h'
  refine ⟨s ∪ t,fun i => N*(if i ∈ s then c i else 0)+M*(if i ∈ t then d i else 0),
    M*N,N*q+M*w,fun i hi => (mem_union.mp hi).elim (hs i) (ht i),mul_ne_zero hm hn,?_⟩
  have h1 := (pad s c (plus b A) (s∪t) subset_union_left).trans hc
  have h2 := (pad t d (plus b A) (s∪t) subset_union_right).trans hd
  simp only [dot,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at *
  rw [h1,h2]
  push_cast
  ring

theorem Generated.scale (h : Generated b A y) (u : ℚ) : Generated b A ((u:ℝ)*y) := by
  obtain ⟨s,c,M,q,hs,hm,hc⟩ := h
  refine ⟨s,fun i => u.num*c i,M*(u.den:ℤ),u.num*q,hs,
    mul_ne_zero hm (by exact_mod_cast u.den_ne_zero),?_⟩
  simp only [dot,Int.cast_mul,mul_assoc,← mul_sum] at *
  rw [hc,Rat.cast_def u]
  push_cast
  have hu : (u.den:ℝ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  field_simp

theorem Generated.sub (h : Generated b A y) (h' : Generated b A z) : Generated b A (y-z) := by
  simpa [sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Generated.base {i : ℕ} (hi : 0 < i) : Generated b A (L ((b:ℝ)^i) A) :=
  ⟨{i},fun _ => 1,1,0,by simpa,one_ne_zero,by simp [dot,plus]⟩

theorem Generated.rat (q : ℚ) : Generated b A q :=
  ⟨∅,0,1,-q,by simp,one_ne_zero,by simp [dot]⟩

theorem Generated.sum {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, Generated b A (f i)) :
    Generated b A (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Generated.rat (b:=b) (A:=A) 0)
  | @insert i s hn ih =>
    rw [sum_insert hn]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Generated.dependent (h : Generated b A (L (-(b:ℝ)) A)) : ¬ Joint b A := by
  obtain ⟨s,c,N,q,hs,hn,h⟩ := h
  intro hj
  apply hn
  have hv : Relates b A s {1} c (fun _ => -N) := by
    refine ⟨q,?_⟩
    rw [h]
    simp [dot,minus]
  exact neg_eq_zero.mp ((hj _ _ _ _ hs (by simp) hv).2 1 (mem_singleton_self _))

theorem sufficient (hb : 2 ≤ b) (hr : 0 < r) (h : Exceptional A r) : ¬ Joint b A := by
  have h0 : Generated b A (L b A) := by
    simpa using Generated.base (b:=b) (A:=A) (i:=1) (by decide)
  apply Generated.dependent
  rcases h with h|⟨S,hS,Q,hq⟩
  · rwa [odd_free _ _ h]
  have hv := relation b (by exact_mod_cast hb) A r hr S hS Q hq.symm
  let f (i : ℕ) := (Q.coeff i:ℝ) * (L ((b:ℝ)^(2^i:ℕ)) A - L (((b:ℝ)^2)^(2^i:ℕ)) A)
  have he : Generated b A (∑ i ∈ Q.support, f i) := by
    apply Generated.sum
    intro i _
    unfold f
    rw [← pow_mul]
    exact ((Generated.base (by positivity)).sub (Generated.base (by positivity))).scale _
  have hm := h0.sub (he.scale 2)
  refine (show L (-(b:ℝ)) A = L b A - ((2:ℚ):ℝ)*(∑ i ∈ Q.support, f i) from ?_).symm ▸ hm
  unfold f
  push_cast
  linarith

theorem criterion (hb : 2 ≤ b) (hr : 0 < r) (hq : searchFor b r) (ha : Classes A r) :
    ¬Joint b A ↔ Exceptional A r := by
  refine ⟨?_,sufficient hb hr⟩
  intro hn
  by_contra h
  apply hn
  intro s t c d hs ht hv
  have he : Sparse fun n => A n ≠ A n := Sparse.none (by simp)
  have h0 := (group_rigid hb hr hq ha he hs ht hv).2
  exact positive_of_neg_zero hv (positive_powers hb hr hq ha he) hs
    (by by_contra hd;exact h (Layers.necessary ha hr hs ht hd h0))

end PowerClasses
