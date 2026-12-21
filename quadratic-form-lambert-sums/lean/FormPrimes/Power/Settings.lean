module

public import FormPrimes.Power.SampleData

@[expose] public section
noncomputable section
namespace PowerClasses
open Finset
open scoped Classical


namespace Modular
open Real

/-- Discrete lengths and real bounds used for one search. -/
structure Settings where
  Z : ℝ
  m : ℕ
  n : ℕ
  D : ℕ
  J : ℕ
  H : ℕ
  L : ℕ
  A : ℕ
  d : ℕ
  k : ℕ
  w : ℕ
  N : ℕ
  time : ℝ
  W : ℕ
  power : ℕ
  a : ℕ
  errors : ℕ
  σ : ℝ
  B : ℝ
  ell : ℕ
  level : ℕ
  aux : ℕ
  floor : ℝ
  K : ℕ

namespace Settings
variable (s : Settings)

def marks := (board s.m s.J).card
def height := 2*s.n*s.marks
def nodes := (indices s.J s.n).card
def depth := (s.N*(4*s.J))^2
def budget := s.marks + 2*s.d + (s.J+1)*(s.n*s.J+1)*s.H*s.K

structure Space (s : Settings) : Prop where
  z : 2 ≤ s.Z
  m : 0 < s.m
  many : 4*s.m ≤ s.J
  window : 4*s.J ≤ s.H
  low : s.H < s.Z
  exponent : 2 ≤ s.n
  degree : 0 < s.D
  d : 0 < s.d
  k : 0 < s.k
  w : 0 < s.w
  enough : (Lines.expense s.D s.J (s.n*s.J) s.H:ℝ) < s.Z
  degree_lt : s.D < s.Z
  starts : s.Z^s.A ≤ s.L
  patch : (s.L:ℝ) ≤ s.Z^s.K
  scale : ((2*s.Z)^s.w)^(s.n*s.J) *
    (s.Z^s.A * ((2*s.Z)^s.d)^s.D * ((2*s.Z)^s.k)^s.D + s.J) + s.H ≤ s.L
  far : (s.L:ℝ)+s.H+4 ≤ (5/4:ℝ)^s.H
  places : (s.L:ℕ) ≤ s.W^s.power
  limit : 1 ≤ s.N
  slots : 4*(s.nodes*(2*s.D)) ≤ s.N
  start_time : 1 ≤ s.time
  end_time : exp s.time < s.Z
  cost : (8*s.B)^2 ≤ s.N
  width : 2 ≤ s.W
  test : (s.W:ℝ)^2*exp (4096*s.time) ≤ s.Z^s.level
  test_log : log ((s.W:ℝ)^2) ≤ (s.N:ℝ)^2*s.time
  slack : exp 18 ≤ room s.J
  fits : (s.N:ℝ) ≤ room s.J
  small : s.B ≤ room s.J
  tol : Tolerates s.D s.power s.J

structure Loss (s : Settings) (C : ℝ) : Prop where
  base : 0 < s.floor
  positive : 0 < s.B
  digits : s.ell ≤ s.k
  height : (2*s.Z)^s.ell ≤ s.Z^s.level
  threshold : 2 ≤ s.a
  cap : (s.a:ℝ)^2 ≤ s.Z^s.level
  small : 0 ≤ s.σ
  medium : C*s.B ≤ s.σ*√s.a
  big : 2*(s.D:ℝ)*↑(s.ell^s.ell:ℕ)*(2*s.Z^s.height) ≤ s.σ*s.floor^s.ell
  loss : s.nodes * (4*(s.J:ℝ) * (s.errors*s.σ)) ≤ exp (-512*√s.time)/4
  cover : s.a ≤ s.depth ∨ log s.a ≤ s.time/(s.depth:ℝ)^2
  vary : 2*s.Z ≤ s.Z^s.aux
  spare : (2*s.d:ℝ) * Lines.cost s.J (s.n*s.J) s.H * s.B * 2 < √s.Z

def Matchable :=
  ∀ E : Finset ℕ, E.card ≤ s.errors → (∀ e ∈ E, 0 < e) →
  ∀ t : ℕ, 0 < t → (t:ℝ) ≤ s.Z^s.A →
  ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ s.Z^s.height → ∀ l : ℕ, s.floor ≤ l →
    ∃ M, 0 < M ∧ Q ∣ M ∧ M < l.choose s.d ∧ ResidualCover E t M s.a s.depth

def Works (P : Finset ℕ) (Q j f : ℕ) :=
  ∀ h : ℕ, h.Coprime Q →
    (P.card:ℝ)^j ≤ 2*Q.totient*(Draws.slice P j Q h).card ∧
    Nonempty (Law (Draws.slice P j Q h) Draws.result Q (s.Z^f) s.B)

def Supply (P : Finset ℕ) (S : Finset ℕ) :=
  S ⊆ P ∧ S.card = s.marks ∧
  ∀ T ⊆ P \ S, (P \ T).card ≤ s.budget → s.floor ≤ (T.card:ℝ) ∧
    s.Works T (grid S s.n) s.w s.aux ∧ s.Works T (grid S s.n) s.k s.level

end Settings
end Modular

end PowerClasses
