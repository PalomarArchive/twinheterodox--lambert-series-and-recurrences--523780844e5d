module

public import PrimePowersLambert.Comparison

@[expose] public section
noncomputable section
namespace PrimePowersLambert
open Finset

def localSum {ι : Type} (S : Finset ι) (r : ι → ℕ) (a : ι → ℝ) (x W p i : ℕ) : ℝ :=
  ∑ h ∈ S, if p ∣ x+W*i+r h then a h else 0

theorem weight_mean (x W p : ℕ) (a : ℝ) (hp : 0 < p) (hc : p.Coprime W) :
    mean p (fun i => if p ∣ x+W*i then a else 0) = a / p := by
  let f := fun j => if p ∣ j then a else 0
  have hf : periodic p f := by
    intro i j h
    simp only [f,h.dvd_iff (dvd_refl p)]
  rw [resample p W x f hp hc hf]
  unfold mean
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [f]
  intro i hi hn
  have hl : ¬p ∣ i := fun h => (mem_range.mp hi).not_ge (Nat.le_of_dvd (by omega) h)
  exact ite_eq_right hl

theorem local_mean {ι : Type} (S : Finset ι) (r : ι → ℕ) (a : ι → ℝ) (x W p : ℕ)
    (hp : 0 < p) (hc : p.Coprime W) :
    mean p (localSum S r a x W p) = (∑ h ∈ S, a h) / p := by
  unfold mean localSum
  rw [sum_comm,div_eq_mul_inv,sum_mul,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro h _
  simp_rw [add_right_comm x (W*_) (r h)]
  simpa only [mean,div_eq_mul_inv] using weight_mean (x+r h) W p (a h) hp hc

theorem one_hit {ι : Type} (S : Finset ι) (r : ι → ℕ) (a : ι → ℝ) (x W p i : ℕ)
    (hr : Set.InjOn (fun h => r h % p) (S : Set ι)) (ha : ∀ h ∈ S, |a h| ≤ 1/16) :
    |localSum S r a x W p i| ≤ 1/16 ∧
    localSum S r a x W p i ^ 2 = localSum S r (fun h => a h ^ 2) x W p i := by
  classical
  by_cases he : ∃ h ∈ S, p ∣ x+W*i+r h
  · obtain ⟨h,hh,hd⟩ := he
    have hx : ∀ f : ι → ℝ, localSum S r f x W p i = f h := by
      intro f;rw [localSum,sum_eq_single_of_mem h hh,ite_eq_left hd]
      intro j hj hne
      refine ite_eq_right (fun hu => hne (hr hj hh ?_))
      exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl (x+W*i))
        ((Nat.modEq_zero_iff_dvd.mpr hu).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm)
    rw [hx,hx];exact ⟨ha h hh,rfl⟩
  push Not at he
  have hx : ∀ f : ι → ℝ, localSum S r f x W p i = 0 :=
    fun _ => sum_eq_zero (fun j hj => ite_eq_right (he j hj))
  rw [hx,hx];norm_num

theorem local_statistics {ι : Type} (S : Finset ι) (r : ι → ℕ) (a : ι → ℝ) (x W p : ℕ)
    (hp : 0 < p) (hc : p.Coprime W) (hr : Set.InjOn (fun h => r h % p) (S : Set ι))
    (ha : ∀ h ∈ S, |a h| ≤ 1/16) (hz : ∑ h ∈ S, a h = 0) :
    Good p (localSum S r a x W p) ∧
    moment p (localSum S r a x W p) 2 = (∑ h ∈ S, a h^2) / p := by
  refine ⟨⟨?_,by rw [local_mean S r a x W p hp hc,hz,zero_div],
    fun i => (one_hit S r a x W p i hr ha).1⟩,?_⟩
  · intro i j h
    apply sum_congr rfl
    intro u _
    simp only [(((h.mul_left W).add_left x).add_right (r u)).dvd_iff (dvd_refl _)]
  rw [moment,show (fun i => localSum S r a x W p i ^ 2) =
    localSum S r (fun h => a h^2) x W p from funext fun i => (one_hit S r a x W p i hr ha).2]
  exact local_mean _ _ _ _ _ p hp hc

end PrimePowersLambert
