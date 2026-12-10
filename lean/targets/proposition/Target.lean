import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse

open PowerSeries
open scoped PowerSeries

/-- A forest is empty or consists of a first root with its children, followed by its siblings. -/
inductive A358588Forest where
  | nil : A358588Forest
  | cons : A358588Forest → A358588Forest → A358588Forest

/-- A rooted tree has one root and an ordered forest of children. -/
inductive A358588Tree where
  | node : A358588Forest → A358588Tree

def A358588Forest.vertices : A358588Forest → ℕ
  | .nil => 0
  | .cons children siblings => (children.vertices + 1) + siblings.vertices

def A358588Forest.height : A358588Forest → ℕ
  | .nil => 0
  | .cons children siblings => max (children.height + 1) siblings.height

/-- A vertex contributes one to the internal count when its child forest is nonempty. -/
def A358588Forest.rootInternal : A358588Forest → ℕ
  | .nil => 0
  | .cons _ _ => 1

def A358588Forest.internal : A358588Forest → ℕ
  | .nil => 0
  | .cons children siblings =>
      (children.internal + children.rootInternal) + siblings.internal

def A358588Tree.vertices : A358588Tree → ℕ
  | .node children => children.vertices + 1

def A358588Tree.height : A358588Tree → ℕ
  | .node children => children.height + 1

def A358588Tree.internal : A358588Tree → ℕ
  | .node children => children.internal + children.rootInternal

def a358588Trees (n : ℕ) : Set A358588Tree :=
  {t | t.vertices = n ∧ t.height = t.internal}

noncomputable def a358588Count (n : ℕ) : ℕ :=
  (a358588Trees n).ncard

def wishpool_target_prop : Prop :=
  (∀ n : ℕ, (a358588Trees n).Finite) ∧
  a358588Count 0 = 0 ∧
  mk (fun n ↦ (a358588Count n : ℤ)) =
    X^5 * (1 - X + X^2) * invOfUnit ((1 - X)^3 * (1 - 3 * X + X^2)^2) 1 ∧
  (a358588Count 1 = 0 ∧ a358588Count 2 = 0 ∧
    a358588Count 3 = 0 ∧ a358588Count 4 = 0 ∧
    a358588Count 5 = 1 ∧ a358588Count 6 = 8 ∧ a358588Count 7 = 41) ∧
  (∀ n : ℕ, 7 < n →
    (a358588Count n : ℤ) =
      9 * a358588Count (n - 1) - 32 * a358588Count (n - 2) +
      58 * a358588Count (n - 3) - 58 * a358588Count (n - 4) +
      32 * a358588Count (n - 5) - 9 * a358588Count (n - 6) + a358588Count (n - 7))
