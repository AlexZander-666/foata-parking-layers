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

def Coordinates : Prop := ∀ n : ℕ,
  (∀ (a : W n) (p π : P n), park ∅ (List.ofFn a) = some (List.ofFn p) →
    rank a = π → (Commutes a ↔ ∀ i, a i ∈ interval (fp p) ((fp π).symm (π i)))) ∧
  (∀ b : W n, ((∃ p π, Static p π b) ↔ Static (Equiv.refl _) (Equiv.refl _) b) ∧
    (Static (Equiv.refl _) (Equiv.refl _) b ↔ Monotone b ∧ ∀ r, b r ≤ r) ∧
    ((∃ p π, Static p π b) → Commutes b)) ∧
  (∀ p q : P n, p ≠ q → Static p p id ∧ Static q q id ∧ decode p id ≠ decode q id)

def Paths : Prop := ∀ n : ℕ,
  (∀ (p : P n) (cs : List (Fin n)),
    (∃ w, prefixGreedy p cs = some w) ↔
      ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ cs <+: List.ofFn (rank a).symm) ∧
  (∀ (p : P n) (cs : List (Fin n)) (w : W n), prefixGreedy p cs = some w →
    park ∅ (List.ofFn w) = some (List.ofFn p) ∧ cs <+: List.ofFn (rank w).symm ∧
      ∀ j ∉ cs, w j = p j) ∧
  (∀ (p : P n) (cs : List (Fin n)) (a : W n),
    park ∅ (List.ofFn a) = some (List.ofFn p) → cs <+: List.ofFn (rank a).symm →
    ∃ w, prefixGreedy p cs = some w ∧ ∀ j ∈ cs, w j ≤ a j) ∧
  (∀ p π : P n, (∃! leaf, prefixLeaf p π leaf) ↔
    ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π)

def Reachable : Prop := ∀ n : ℕ,
  (attainablePairs n).card ≤ (PF n).card ∧ (PF n).card = (n+1)^(n-1) ∧
  (2 ≤ n → (PF n).card < n.factorial ^ 2) ∧
  (allWords n).card = ∑ z ∈ attainablePairs n, dp n z.2.symm (rows z.1 z.2)

example : Full := Parking53.classification
example : Count := Parking53.forward_count
example : Total := Parking53.total_count
example : Coordinates := Parking53.coordinate_description
example : Paths := Parking53.attainable_paths
example : Reachable := Parking53.attainable_counts
#print Checked.Full
#print Checked.Count
#print Checked.Total
#print Checked.Coordinates
#print Checked.Paths
#print Checked.Reachable
#print axioms Checked.Full
#print axioms Checked.Count
#print axioms Checked.Total
#print axioms Checked.Coordinates
#print axioms Checked.Paths
#print axioms Checked.Reachable
#print axioms Parking53.classification
#print axioms Parking53.forward_count
#print axioms Parking53.total_count
#print axioms Parking53.coordinate_description
#print axioms Parking53.attainable_paths
#print axioms Parking53.attainable_counts
end Checked
