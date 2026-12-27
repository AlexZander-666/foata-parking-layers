import P53
open Parking53

namespace Checked

/-- Bind the contract to all seven clauses, spelling out both parking runs. -/
def Full : Prop := ∀ n : ℕ,
  (∀ a : W n, (∃ s, park ∅ (List.ofFn a) = some s ∧
    park ∅ (F (List.ofFn a)) = some (F s)) ↔ ∃! w : P n × P n, a ∈ layer w.1 w.2) ∧
  (∀ (p π : P n) (a : W n),
    (park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π ∧
      park ∅ (F (List.ofFn a)) = some (F (List.ofFn p))) ↔
    (∀ r, a (π.symm r) ∈ interval p (π.symm r) ∩ interval (fp p) ((fp π).symm r)) ∧
      StrictMono (fun r ↦ toLex (a (π.symm r), π.symm r))) ∧
  (∀ (p π : P n) (b : W n), Static p π b ↔ Original p π (b ∘ π)) ∧
  (∀ (p π : P n) (a : W n), a ∈ layer p π ↔ Original p π a) ∧
  (∀ (p π : P n) (a : W n), a ∈ layer p π ↔ ∃! b, Static p π b ∧ b ∘ π = a) ∧
  (∀ p π : P n, number p π = (layer p π).card) ∧
  (∀ p π : P n, feasible p π = true ↔ (layer p π).Nonempty)

def Count : Prop := ∀ {n : ℕ} (p π : P n),
    dp n π.symm (rows p π) = (layer p π).card

def Total : Prop := ∀ n : ℕ,
    (allWords n).card = ∑ w : P n × P n, dp n w.2.symm (rows w.1 w.2)

example : Full := Parking53.classification
example : Count := Parking53.forward_count
example : Total := Parking53.total_count
#print Checked.Full
#print Checked.Count
#print Checked.Total
#print axioms Checked.Full
#print axioms Checked.Count
#print axioms Checked.Total
#print axioms Parking53.classification
#print axioms Parking53.forward_count
#print axioms Parking53.total_count
end Checked
