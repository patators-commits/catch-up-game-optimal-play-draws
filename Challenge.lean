module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CatchUp

inductive Outcome
  | win | loss | draw
deriving DecidableEq, Repr

def Outcome.neg : Outcome → Outcome
  | win => loss | loss => win | draw => draw

def Outcome.best (os : List Outcome) : Outcome :=
  os.foldl (fun
    | .win,  _     => .win
    | _,     .win  => .win
    | .draw, _     => .draw
    | _,     .draw => .draw
    | _,     _     => .loss) .loss

noncomputable def valueAux (remaining : Finset ℕ)
    (s_me s_opp : ℕ) (isFirstMove : Bool) : Outcome :=
  if remaining = ∅ then
    if s_me > s_opp then .win else if s_opp > s_me then .loss else .draw
  else if s_me + remaining.sum (fun x => x) < s_opp then
    .loss
  else
    let moves := remaining.attach.toList
    let outcomes := moves.map (fun ⟨x, _⟩ =>
      let s_me' := s_me + x
      let remaining' := remaining.erase x
      if isFirstMove then
        (valueAux remaining' s_opp s_me' false).neg
      else if s_me' ≥ s_opp then
        (valueAux remaining' s_opp s_me' false).neg
      else
        valueAux remaining' s_me' s_opp false)
    .best outcomes
termination_by remaining.card
decreasing_by
  all_goals
    simpa [remaining'] using Finset.card_erase_lt_of_mem ‹_›

noncomputable def value (S : Finset ℕ) : Outcome :=
  valueAux S 0 0 true

end CatchUp

namespace Stage3Shunt

open CatchUp

def mass (S : Finset ℕ) : ℕ :=
  S.sum (fun x => x)

def good (w : Bool) (o : Outcome) : Prop :=
  if w then o ≠ .loss else o = .win

def A (F : Finset ℕ → ℕ → Bool → Prop)
    (U : Finset ℕ) (b : ℕ) (w : Bool) : Prop :=
  ∃ x ∈ U, mass (U.erase x) ≤ 2 * b ∧
    (mass (U.erase x) < b ∨
      ¬ F (U.erase x) (mass (U.erase x) - b) (!w))

def J : ℕ → Finset ℕ → ℕ → Bool → Prop
  | 0, _, _, w => w = true
  | n + 1, S, b, w =>
    if S = ∅ then w = true
    else
      ∃ U ⊆ S, (U = S ∨ 2 * b < mass U) ∧
        A (fun T r v => J n T r v) U b w

def Contact (S : Finset ℕ) (q x : ℕ) : Prop :=
  J S.card (S.erase x) (q - x) true ∧
  ¬ J S.card (S.erase x) (q - x) false

noncomputable def moveVal (S : Finset ℕ) (a c : ℕ)
    (f : Bool) (x : ℕ) : Outcome :=
  if f then
    (valueAux (S.erase x) c (a + x) false).neg
  else if a + x ≥ c then
    (valueAux (S.erase x) c (a + x) false).neg
  else
    valueAux (S.erase x) (a + x) c false

end Stage3Shunt

namespace CatchUp

open Stage3Shunt

end CatchUp

namespace Stage3Shunt

open CatchUp

def test : ℕ → List ℕ → ℕ → Bool → Bool
  | 0, _, d, w => w && (d == 0)
  | n + 1, xs, d, w =>
    if xs.isEmpty then w && (d == 0)
    else xs.any fun x =>
      let r := xs.filter (fun y => y != x)
      if d ≤ x then !(test n r (x - d) (!w))
      else test n r (d - x) w

def deck (N : ℕ) : List ℕ := (List.range N).map Nat.succ

def accepts (N : ℕ) : Bool :=
  (deck N).any fun x =>
    let r := (deck N).filter (fun y => y != x)
    test N r x true && !(test N r x false)

end Stage3Shunt

namespace CatchUp

theorem value_of_even_mul_succ_self_div_two
    (N : ℕ) (h_even : Even (N * (N + 1) / 2)) (hb : N ≤ 10) :
    value (.Icc 1 N) = .draw := by
  sorry

end CatchUp
