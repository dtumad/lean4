import Std.WP
import Std.Tactic.Do

/- The postcondition selects the reduced result type, while the inferred WP instance
keeps the type family. Constructing the rule for `ask.eq_1` must accept both. -/
open Std.WP
set_option experimental.vcgen true

def Ans : Bool → Type
  | true => Bool
  | false => Nat

def value : (b : Bool) → Ans b
  | true => true
  | false => (1 : Nat)

@[spec] def ask (b : Bool) : Option (Ans b) := pure (value b)

example : ⦃ True ⦄ ask true ⦃ fun x : Bool => x = true ⦄ := by
  vcgen
  rfl

example : ⦃ True ⦄ ask false ⦃ fun x : Nat => x = 1 ⦄ := by
  vcgen
  rfl
