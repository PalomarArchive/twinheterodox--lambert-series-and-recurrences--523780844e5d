module

public import FormPrimes.Power.Spectrum

@[expose] public section
noncomputable section
namespace PowerClasses.Tone
open Finset DirichletCharacter
open scoped Classical

variable {m n Q : ℕ}

def tensor (χ : DC m) (ψ : DC n) : DC (m*n) :=
  changeLevel (dvd_mul_right m n) χ * changeLevel (dvd_mul_left n m) ψ

theorem tensor_cond [NeZero m] [NeZero n] (χ : DC m) (ψ : DC n)
    (h : Nat.Coprime m n) :
    (tensor χ ψ).conductor = χ.conductor * ψ.conductor := by
  have ht := h.of_dvd (conductor_dvd_level χ) (conductor_dvd_level ψ)
  unfold tensor
  rw [cond_mul,conductor_changeLevel,conductor_changeLevel]
  rwa [conductor_changeLevel,conductor_changeLevel]

def join (x y : Tone) (h : Nat.Coprime x.level y.level) : Tone :=
  ⟨x.level*y.level,Nat.mul_pos x.pos y.pos,tensor x.χ y.χ,by
    have : NeZero x.level := ⟨x.pos.ne'⟩
    have : NeZero y.level := ⟨y.pos.ne'⟩
    exact (tensor_cond x.χ y.χ h).trans (congrArg₂ (· * ·) x.prim y.prim)⟩

theorem tensor_reduce [NeZero m] [NeZero n] (χ : DC m) (ψ : DC n)
    (h : Nat.Coprime m n) :
    reduce (tensor χ ψ) = join (reduce χ) (reduce ψ)
      (h.of_dvd (conductor_dvd_level χ) (conductor_dvd_level ψ)) := by
  set x := reduce χ
  set y := reduce ψ
  have h1 : x.level ∣ m := conductor_dvd_level χ
  have h2 : y.level ∣ n := conductor_dvd_level ψ
  have ht := Nat.mul_dvd_mul h1 h2
  refine Eq.trans ?_ (reduce_lift _ ht)
  congr 1
  change tensor χ ψ = changeLevel ht (tensor x.χ y.χ)
  unfold tensor
  rw [map_mul,← changeLevel_trans,← changeLevel_trans,
    changeLevel_trans _ h1 (dvd_mul_right m n),changeLevel_trans _ h2 (dvd_mul_left n m)]
  rw [show changeLevel h1 x.χ = χ from recover χ,show changeLevel h2 y.χ = ψ from recover ψ]

theorem tensor_inj [NeZero m] [NeZero n] {χ₁ χ₂ : DC m} {ψ₁ ψ₂ : DC n}
    (h : Nat.Coprime m n) (he : tensor χ₁ ψ₁ = tensor χ₂ ψ₂) : χ₁ = χ₂ ∧ ψ₁ = ψ₂ := by
  have hl := dvd_mul_right m n
  have hr := dvd_mul_left n m
  have hh : changeLevel hl (χ₁ * χ₂⁻¹) = changeLevel hr (ψ₂ * ψ₁⁻¹) := by
    rw [map_mul,map_inv,map_mul,map_inv]
    unfold tensor at he
    exact (mul_inv_eq_iff_eq_mul).mpr (by
      rw [mul_right_comm]
      exact (eq_mul_inv_iff_mul_eq).mpr (by simpa only [mul_comm _ (changeLevel hl χ₂)] using he))
  have hc := congrArg conductor hh
  rw [conductor_changeLevel,conductor_changeLevel] at hc
  have hs : (χ₁ * χ₂⁻¹).conductor ∣ Nat.gcd m n :=
    Nat.dvd_gcd (conductor_dvd_level _) (hc ▸ conductor_dvd_level _)
  rw [h.gcd_eq_one,Nat.dvd_one] at hs
  exact ⟨mul_inv_eq_one.mp (eq_one_iff_conductor_eq_one.mpr hs),
    (mul_inv_eq_one.mp (eq_one_iff_conductor_eq_one.mpr (hc.symm.trans hs))).symm⟩

theorem join_inj {x y a b : Tone} (hx : Nat.Coprime x.level Q) (hy : Nat.Coprime y.level Q)
    (ha : a.level ∣ Q) (hb : b.level ∣ Q)
    (he : join x a (hx.of_dvd_right ha) = join y b (hy.of_dvd_right hb)) :
    x = y ∧ a = b := by
  have hh : x.level*a.level = y.level*b.level := congrArg level he
  have he₁ : x.level = y.level :=
    Nat.dvd_antisymm ((hx.of_dvd_right hb).dvd_of_dvd_mul_right
      (hh ▸ dvd_mul_right x.level a.level))
      ((hy.of_dvd_right ha).dvd_of_dvd_mul_right
        (hh.symm ▸ dvd_mul_right y.level b.level))
  have he₂ : a.level = b.level := Nat.eq_of_mul_eq_mul_left x.pos (by rwa [← he₁] at hh)
  rcases x with ⟨i,hi,χ,hχ⟩
  rcases y with ⟨j,hj,ψ,hψ⟩
  rcases a with ⟨k,hk,α,hα⟩
  rcases b with ⟨l,hl,β,hβ⟩
  change i = j at he₁
  change k = l at he₂
  subst j l
  have : NeZero i := ⟨hi.ne'⟩
  have : NeZero k := ⟨hk.ne'⟩
  have hh' : tensor χ α = tensor ψ β := by
    exact eq_of_heq (Tone.mk.inj he).2
  obtain ⟨rfl,rfl⟩ := tensor_inj (hx.of_dvd_right ha) hh'
  exact ⟨rfl,rfl⟩

end PowerClasses.Tone
