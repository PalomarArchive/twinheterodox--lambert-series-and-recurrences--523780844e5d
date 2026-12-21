module

public import FormPrimes.Selections

@[expose] public section
noncomputable section
namespace FormPrimes
open Finset
open scoped Classical

open Filter PowerClasses

variable {α : Type}

/-- Finite relations across every valid index and every positive power.
    B may edit each selected set separately, including differently at each power. -/
def Independent (b : ℕ) (P : α → Prop) (D : α → ℕ → Bool) :=
  ∀ (s : Finset (α × ℕ)) (c : α × ℕ → ℚ) (B : α × ℕ → ℕ → Bool),
    (∀ i ∈ s, P i.1) → (∀ i ∈ s, 0 < i.2) →
    (∀ i ∈ s, Sparse fun n => B i n ≠ D i.1 n) →
    RatVal (combination b s Prod.snd c B) → ∀ i ∈ s, c i = 0

def Isolate (P : α → Prop) (D : α → ℕ → Bool) :=
  ∀ (t : Finset α), (∀ a ∈ t, P a) → ∀ a ∈ t, ∀ M : ℕ, 0 < M →
    ∃ w : ℕ, 0 < w ∧ M.Coprime w ∧ D a w = true ∧
      ∀ x ∈ t, x ≠ a → D x w = false

variable {P : α → Prop} {D : α → ℕ → Bool} {s : Finset (α × ℕ)} {c : α × ℕ → ℚ}

theorem isolate_zero (hd : Isolate P D) (ht : ∀ i ∈ s, P i.1) (hj : ∀ i ∈ s, 0 < i.2)
    (he : ∀ n, 0 < n → weight s Prod.snd c (fun i => D i.1) n = 0) :
    ∀ i ∈ s, c i = 0 := by
  by_contra! hh
  let u := s.filter (fun i => c i ≠ 0)
  have hu : u.Nonempty := by
    obtain ⟨i,hi,hc⟩ := hh
    exact ⟨i,mem_filter.mpr ⟨hi,hc⟩⟩
  obtain ⟨i,hi,hmin⟩ := u.exists_min_image Prod.snd hu
  obtain ⟨hi',hci⟩ := mem_filter.mp hi
  let M := ∏ x ∈ s, x.2
  obtain ⟨w,hw,hco,ha,hno⟩ := hd (s.image Prod.fst)
    (by intro x hx;obtain ⟨y,hy,rfl⟩ := mem_image.mp hx; exact ht y hy)
    i.1 (mem_image_of_mem _ hi') M (prod_pos hj)
  have h1 := he (i.2*w) (Nat.mul_pos (hj i hi') hw)
  unfold weight at h1
  rw [sum_eq_single_of_mem i hi'] at h1
  · simp [ha,hj i hi',hci] at h1
  intro k hk hki
  split
  next h =>
    by_contra hc
    have hc' : k.2.Coprime w := hco.of_dvd_left (dvd_prod_of_mem Prod.snd hk)
    have he' := le_antisymm (Nat.le_of_dvd (hj i hi') (hc'.dvd_of_dvd_mul_right h.1))
      (hmin k (mem_filter.mpr ⟨hk,hc⟩))
    have hn : k.1 ≠ i.1 := fun he => hki (Prod.ext he he')
    have hy : D k.1 (i.2*w/k.2) = true := h.2
    rw [he',Nat.mul_div_cancel_left _ (hj i hi'),hno _ (mem_image_of_mem _ hk) hn] at hy
    contradiction
  rfl

theorem independent {F : Filter ℕ} {b : ℕ} {C : ℝ} (H : LargeSieve C) (hC : 1 ≤ C)
    (h : ChebSplit F) (hc : Cyclotomic F) (hr : NarrowRay F) (hb : 2 ≤ b)
    (ha : ∀ x, P x → Selected (D x)) (hd : Isolate P D) : Independent b P D := by
  intro s c B ht hj he hy
  exact isolate_zero (c:=c) (s:=s) hd ht hj (rational_effect (A:=fun i : α × ℕ => D i.1) (B:=B) (s:=s) (j:=Prod.snd) (c:=c) hb
    (polynomial_search H hC hb (by decide : 0 < 2))
    (common (s:=s) (A:=fun i : α × ℕ => D i.1) h hc hr (fun i hi => ha _ (ht i hi))) hj he hy).2

def normForm (k : ℕ) : Form := ⟨1,0,k⟩

def represented (k n : ℕ) : Bool :=
  decide (∃ x y : ℤ, x^2 + (k:ℤ)*y^2 = n)

def plain (k : ℕ) : Test := (normForm k,false,0,0,0)

theorem plain_iff (k n : ℕ) : answers (plain k) n ↔ represented k n = true := by
  simp [answers,plain,represents,normForm,value,represented,Int.ModEq]

theorem selected_norm (k : ℕ) : Selected (represented k) := by
  refine ⟨1,{plain k},one_pos,?_⟩
  intro n m _ _ _ ht
  have hi := ht (plain k) (mem_singleton_self _)
  rw [plain_iff,plain_iff] at hi
  exact Bool.eq_iff_iff.mpr hi
end FormPrimes
