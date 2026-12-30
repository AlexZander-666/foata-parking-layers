import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.List.OfFn
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Parking functions commuting with Foata's second fundamental transformation

All positions, letters, spaces and ranks use `Fin n`. Subtract 1 from the usual labels.
The statements apply also to the empty word. No sortedness, displacement or block
condition is imposed on the input.
-/

namespace Parking53

variable {n : ℕ}

abbrev W (n : ℕ) := Fin n → Fin n
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
abbrev Key (n : ℕ) := Fin n ×ₗ Fin n

/-! ## The original algorithms -/

/-- Accumulate the part before a separator. At a separator output its letter first,
then the accumulated letters, and clear the buffer. -/
def rotateBlocks {α : Type} (cut : α → Bool) (buf : List α) : List α → List α
  | [] => buf
  | y :: ys =>
    if cut y then y :: (buf ++ rotateBlocks cut [] ys)
    else rotateBlocks cut (buf ++ [y]) ys

/-- The last transformed letter selects the side on which each block ends. -/
def side {α : Type} [LinearOrder α] (w : List α) (x : α) : Bool :=
  (w.getLast?.map (fun y ↦ decide (y ≤ x))).getD true

def step {α : Type} [LinearOrder α] (w : List α) (x : α) : List α :=
  rotateBlocks (fun y ↦ decide (y ≤ x) == side w x) [] w ++ [x]

def F {α : Type} [LinearOrder α] (a : List α) : List α := a.foldl step []

/-- Cars move right from x. An empty set of options causes a failed run. -/
def choices (O : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun h ↦ x ≤ h ∧ h ∉ O

def park (O : Finset (Fin n)) : List (Fin n) → Option (List (Fin n))
  | [] => some []
  | x :: xs =>
    if h : (choices O x).Nonempty then
      let z := (choices O x).min' h
      (park (insert z O) xs).map (List.cons z)
    else none

/-- Original question. Both runs must succeed with exactly the stated outputs. -/
def Commutes (a : W n) : Prop :=
  ∃ s, park ∅ (List.ofFn a) = some s ∧ park ∅ (F (List.ofFn a)) = some (F s)

/-- Stable rank. The sorting permutation maps ranks to cars. -/
def rank (a : W n) : P n := (Tuple.sort a).symm

def Original (p π : P n) (a : W n) : Prop :=
  park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π ∧
    park ∅ (F (List.ofFn a)) = some (F (List.ofFn p))

/-! ## Static data -/

/-- Least permissible preference, in zero-based coordinates. -/
def lower (s : P n) (i : Fin n) : ℕ :=
  ((Finset.Iio (s i)).filter fun h ↦ i < s.symm h).sup (fun h ↦ h.val + 1)

def interval (s : P n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x ↦ lower s i ≤ x.val ∧ x ≤ s i

def key (x i : Fin n) : Key n := toLex (x, i)

def chain {k : ℕ} (c b : Fin k → Fin n) : Prop :=
  StrictMono fun i ↦ key (b i) (c i)

def pass (prev : Option (Key n)) (z : Key n) : Bool :=
  prev.all fun y ↦ decide (y < z)

def heads (i : Fin n) (A : Finset (Fin n)) (prev : Option (Key n)) : Finset (Fin n) :=
  A.filter fun x ↦ pass prev (key x i)

def prepend {k : ℕ} (x : Fin n) (b : Fin k → Fin n) : Fin (k + 1) → Fin n :=
  Fin.cons x b

/-- Build the tuples of preferences in order of increasing rank. -/
def gen : (k : ℕ) → (Fin k → Fin n) → (Fin k → Finset (Fin n)) →
    Option (Key n) → Finset (Fin k → Fin n)
  | 0, _, _, _ => {Fin.elim0}
  | k + 1, c, A, prev =>
    (heads (c 0) (A 0) prev).biUnion fun x ↦
      (gen k (fun i ↦ c i.succ) (fun i ↦ A i.succ) (some (key x (c 0)))).image (prepend x)

/-- Suffix recurrence using only the last key. -/
def ways : (k : ℕ) → (Fin k → Fin n) → (Fin k → Finset (Fin n)) →
    Option (Key n) → ℕ
  | 0, _, _, _ => 1
  | k + 1, c, A, prev =>
    ∑ x ∈ heads (c 0) (A 0) prev,
      ways k (fun i ↦ c i.succ) (fun i ↦ A i.succ) (some (key x (c 0)))

/-- Discard the bounds in the past and retain just the smallest permitted next key. -/
def possible : (k : ℕ) → (Fin k → Fin n) → (Fin k → Finset (Fin n)) →
    Option (Key n) → Bool
  | 0, _, _, _ => true
  | k + 1, c, A, prev =>
    if h : (heads (c 0) (A 0) prev).Nonempty then
      let x := (heads (c 0) (A 0) prev).min' h
      possible k (fun i ↦ c i.succ) (fun i ↦ A i.succ) (some (key x (c 0)))
    else false

/-! ## Length and multiplicities -/

theorem rotate_perm {α : Type} (cut : α → Bool) (buf ys : List α) :
    (rotateBlocks cut buf ys).Perm (buf ++ ys) := by
  induction ys generalizing buf with
  | nil => simp [rotateBlocks]
  | cons y ys ih =>
    rw [rotateBlocks]
    split
    · have e : (rotateBlocks cut [] ys).Perm ys := by simpa using ih []
      exact ((e.append_left buf).cons y).trans List.perm_middle.symm
    · simpa using ih (buf ++ [y])

theorem F_snoc {α : Type} [LinearOrder α] (w : List α) (x : α) :
    F (w ++ [x]) = step (F w) x := by simp [F]

theorem F_perm {α : Type} [LinearOrder α] (w : List α) : (F w).Perm w := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w x ih =>
    rw [F_snoc, step]
    apply List.Perm.append_right
    exact (rotate_perm _ [] (F w)).trans ih

def asWord (l : List (Fin n)) (h : l.length = n) : W n :=
  fun i ↦ l.get (Fin.cast h.symm i)

theorem ofFn_asWord (l : List (Fin n)) (h : l.length = n) :
    List.ofFn (asWord l h) = l :=
  (List.ofFn_congr h l.get).symm.trans (List.ofFn_get l)

def transformed (a : W n) : W n :=
  asWord (F (List.ofFn a)) ((F_perm _).length_eq.trans List.length_ofFn)

theorem ofFn_transformed (a : W n) : List.ofFn (transformed a) = F (List.ofFn a) :=
  ofFn_asWord _ _

/-- The rank of a permutation is the permutation itself. The lemma
`fp_apply` below removes this type conversion in every use of `fp`. -/
def fp (p : P n) : P n := rank (transformed p)

/-- Intersect in rank coordinates. The two times of arrival refer to one car. -/
def rows (p π : P n) (r : Fin n) : Finset (Fin n) :=
  interval p (π.symm r) ∩ interval (fp p) ((fp π).symm r)

/-- Exactly the interval and stable-order conditions for a tuple in rank order. -/
def Static (p π : P n) (b : W n) : Prop :=
  (∀ r, b r ∈ rows p π r) ∧ chain π.symm b

/-- From increasing ranks back to the original order of arrival. -/
def decode (π : P n) (b : W n) : W n := b ∘ π

/-- Read the preference word in increasing order of its assigned ranks. -/
def encode (π : P n) (a : W n) : W n := a ∘ π.symm

/-- Candidate words for a fixed pair, without any execution of parking on those words. -/
def layer (p π : P n) : Finset (W n) :=
  (gen n π.symm (rows p π) none).image (decode π)

def number (p π : P n) : ℕ := ways n π.symm (rows p π) none
def feasible (p π : P n) : Bool := possible n π.symm (rows p π) none

/-- One contract, including existence and uniqueness of the parameters for every solution,
the fixed-layer equivalence, enumeration, exact size and greedy feasibility. -/
def Contract (n : ℕ) : Prop :=
  (∀ a : W n, Commutes a ↔ ∃! w : P n × P n, a ∈ layer w.1 w.2) ∧
  (∀ (p π : P n) (a : W n), Original p π a ↔ Static p π (encode π a)) ∧
  (∀ (p π : P n) (b : W n), Static p π b ↔ Original p π (decode π b)) ∧
  (∀ (p π : P n) (a : W n), a ∈ layer p π ↔ Original p π a) ∧
  (∀ (p π : P n) (a : W n), a ∈ layer p π ↔ ∃! b, Static p π b ∧ decode π b = a) ∧
  (∀ p π : P n, number p π = (layer p π).card) ∧
  (∀ p π : P n, feasible p π = true ↔ (layer p π).Nonempty)

/-! ## Stable order and lifting the labelled word through F -/

theorem rank_perm (p : P n) : rank p = p := by
  unfold rank
  rw [Tuple.sort_perm]
  rfl

theorem transformed_bijective (p : P n) : Function.Bijective (transformed p) := by
  apply Function.Surjective.bijective_of_finite
  intro y
  rw [← List.mem_ofFn, ofFn_transformed, (F_perm _).mem_iff, List.mem_ofFn]
  exact p.surjective y

theorem fp_eq (p : P n) : (fp p : W n) = transformed p := by
  let q := Equiv.ofBijective _ (transformed_bijective p)
  exact congrArg DFunLike.coe (rank_perm q)

theorem fp_apply (p : P n) (i : Fin n) : fp p i = transformed p i :=
  congrFun (fp_eq p) i

theorem ofFn_fp (p : P n) : List.ofFn (fp p) = F (List.ofFn p) := by
  rw [fp_eq, ofFn_transformed]

@[simp] theorem decode_encode (π : P n) (a : W n) : decode π (encode π a) = a := by
  funext i
  simp [decode, encode]

@[simp] theorem encode_decode (π : P n) (b : W n) : encode π (decode π b) = b := by
  funext i
  simp [decode, encode]

theorem rank_iff_chain (a : W n) (π : P n) :
    rank a = π ↔ chain π.symm (encode π a) := by
  rw [← Equiv.symm_bijective.injective.eq_iff, rank, Equiv.symm_symm, eq_comm,
    Tuple.eq_sort_iff']
  rfl

theorem rank_lt (a : W n) (i j : Fin n) :
    rank a i < rank a j ↔ a i < a j ∨ (a i = a j ∧ i < j) := by
  have h := (rank_iff_chain a (rank a)).mp rfl
  unfold chain at h
  rw [← h.lt_iff_lt]
  simp [encode, key, Prod.Lex.toLex_lt_toLex]

theorem rank_test (a : W n) {i j : Fin n} (h : i < j) :
    rank a i ≤ rank a j ↔ a i ≤ a j := by
  rw [le_iff_lt_or_eq, (rank a).injective.eq_iff, rank_lt, le_iff_lt_or_eq]
  simp [h, h.ne]

theorem rotate_map {α β : Type} (f : α → β) (c : α → Bool) (d : β → Bool)
    (buf xs : List α) (h : ∀ i ∈ xs, d (f i) = c i) :
    rotateBlocks d (buf.map f) (xs.map f) = (rotateBlocks c buf xs).map f := by
  induction xs generalizing buf with
  | nil => simp [rotateBlocks]
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht : ∀ i ∈ ys, d (f i) = c i := fun i hi ↦ h i (by simp [hi])
    simp only [List.map_cons, rotateBlocks, hy]
    split
    · have ih0 := ih [] ht
      simp only [List.map_nil] at ih0
      simp [ih0]
    · simpa using ih (buf ++ [y]) ht

theorem side_map {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β)
    (w : List α) (x : α) (h : ∀ y ∈ w, f y ≤ f x ↔ y ≤ x) :
    side (w.map f) (f x) = side w x := by
  unfold side
  rw [List.getLast?_map]
  cases e : w.getLast? with
  | none => rfl
  | some y =>
    have hy : y ∈ w := by
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp e
      simp
    simp [h y hy]

theorem step_map {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β)
    (w : List α) (x : α) (h : ∀ y ∈ w, f y ≤ f x ↔ y ≤ x) :
    step (w.map f) (f x) = (step w x).map f := by
  simp only [step, side_map f w x h, List.map_append, List.map_cons, List.map_nil]
  congr 1
  apply rotate_map f _ _ [] w
  intro y hy
  simp [h y hy]

theorem F_map {α β : Type} [LinearOrder α] [LinearOrder β] (f : α → β) (w : List α)
    (h : w.Pairwise fun y x ↦ f y ≤ f x ↔ y ≤ x) :
    F (w.map f) = (F w).map f := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    obtain ⟨h₁, _, h₂⟩ := List.pairwise_append.mp h
    rw [List.map_append, List.map_singleton, F_snoc, F_snoc, ih h₁]
    exact step_map f (F w) x fun y hy ↦ h₂ y ((F_perm _).mem_iff.mp hy) x (by simp)

/-- The full rank word selects the transported labels, even if letters coincide. -/
theorem transported (a : W n) (π : P n) (hr : rank a = π) :
    F (List.ofFn a) = List.ofFn (decode (fp π) (encode π a)) := by
  have h : (List.ofFn π).Pairwise fun y x ↦
      encode π a y ≤ encode π a x ↔ y ≤ x := by
    rw [List.ofFn_eq_map, List.pairwise_map]
    refine (List.pairwise_lt_finRange n).imp ?_
    intro i j hij
    simpa [encode, hr] using (rank_test a hij).symm
  have e := F_map (encode π a) (List.ofFn π) h
  rw [List.map_ofFn, ← ofFn_fp, List.map_ofFn] at e
  change F (List.ofFn (decode π (encode π a))) = _ at e
  rwa [decode_encode] at e

/-! ## Exact inversion of the sequential parking algorithm -/

def firstFree (O : Finset (Fin n)) (x y : Fin n) : Prop :=
  y ∈ choices O x ∧ ∀ z ∈ choices O x, y ≤ z

theorem park_cons_iff (O : Finset (Fin n)) (x y : Fin n) (xs ys : List (Fin n)) :
    park O (x :: xs) = some (y :: ys) ↔
      firstFree O x y ∧ park (insert y O) xs = some ys := by
  rw [park]
  by_cases h : (choices O x).Nonempty
  · rw [dif_pos h]
    change (park (insert ((choices O x).min' h) O) xs).map (List.cons _) = _ ↔ _
    rw [Option.map_eq_some_iff]
    have he : firstFree O x y ↔ (choices O x).min' h = y :=
      (Finset.min'_eq_iff _ _ _).symm
    rw [he]
    constructor
    · rintro ⟨l, hl, hc⟩
      obtain ⟨h₁, h₂⟩ := List.cons.inj hc
      exact ⟨h₁, by rw [← h₁, ← h₂]; exact hl⟩
    · rintro ⟨rfl, hl⟩
      exact ⟨ys, hl, rfl⟩
  · rw [dif_neg h]
    have hn : ¬firstFree O x y := fun hy ↦ h ⟨y, hy.1⟩
    simp [hn]

theorem park_length (O : Finset (Fin n)) (a s : List (Fin n)) (h : park O a = some s) :
    s.length = a.length := by
  induction a generalizing O s with
  | nil =>
    simp [park] at h
    simp [← h]
  | cons x xs ih =>
    rw [park] at h
    split at h
    · obtain ⟨ys, ht, rfl⟩ := Option.map_eq_some_iff.mp h
      simp [ih _ _ ht]
    · contradiction

/-- For a proposed output tuple, previously occupied places at time i. -/
def past {k : ℕ} (O : Finset (Fin n)) (s : Fin k → Fin n) (i : Fin k) : Finset (Fin n) :=
  O ∪ (Finset.Iio i).image s

theorem past_zero {k : ℕ} (O : Finset (Fin n)) (s : Fin (k + 1) → Fin n) :
    past O s 0 = O := by
  ext z
  simp [past, Finset.mem_image]

theorem past_succ {k : ℕ} (O : Finset (Fin n)) (s : Fin (k + 1) → Fin n) (i : Fin k) :
    past O s i.succ = past (insert (s 0) O) (fun j ↦ s j.succ) i := by
  ext z
  simp [past, Finset.mem_image, Fin.exists_fin_succ, eq_comm, or_left_comm]

theorem park_iff {k : ℕ} (O : Finset (Fin n)) (a s : Fin k → Fin n) :
    park O (List.ofFn a) = some (List.ofFn s) ↔ ∀ i, firstFree (past O s i) (a i) (s i) := by
  induction k generalizing O with
  | zero => simp [park]
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, park_cons_iff, ih, Fin.forall_fin_succ, past_zero]
    simp only [past_succ]

theorem outcome_injective (a s : W n)
    (h : park ∅ (List.ofFn a) = some (List.ofFn s)) : Function.Injective s := by
  have hlt : ∀ i j, i < j → s i ≠ s j := by
    intro i j hij he
    have free := (Finset.mem_filter.mp (((park_iff ∅ a s).mp h j).1)).2.2
    apply free
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_Iio.mpr hij, he⟩)
  intro i j he
  rcases lt_trichotomy i j with h₁ | h₁ | h₁
  · exact (hlt _ _ h₁ he).elim
  · exact h₁
  · exact (hlt _ _ h₁ he.symm).elim

theorem past_perm (s : P n) (i z : Fin n) : z ∈ past ∅ s i ↔ s.symm z < i := by
  simp only [past, Finset.empty_union, Finset.mem_image, Finset.mem_Iio]
  constructor
  · rintro ⟨j, hj, rfl⟩
    simpa
  · exact fun h ↦ ⟨s.symm z, h, s.apply_symm_apply _⟩

theorem lower_iff (s : P n) (i x : Fin n) :
    lower s i ≤ x.val ↔ ∀ z < s i, i < s.symm z → z < x := by
  simp only [lower, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_Iio, and_imp,
    Nat.succ_le_iff, Fin.lt_def]

theorem firstFree_interval (s : P n) (i x : Fin n) :
    firstFree (past ∅ s i) x (s i) ↔ x ∈ interval s i := by
  simp only [firstFree, choices, Finset.mem_filter, Finset.mem_univ, true_and, past_perm,
    Equiv.symm_apply_apply, lt_self_iff_false, not_false_eq_true, and_true, interval, lower_iff]
  constructor
  · rintro ⟨hx, hm⟩
    refine ⟨?_, hx⟩
    intro z hz hlate
    exact lt_of_not_ge fun hle ↦ (not_le_of_gt hz) (hm z ⟨hle, not_lt.mpr hlate.le⟩)
  · rintro ⟨hl, hx⟩
    refine ⟨hx, ?_⟩
    rintro z ⟨hxz, hfree⟩
    by_contra! hz
    have hne : i ≠ s.symm z := by
      intro e
      have hsi : s i = z := by rw [e, s.apply_symm_apply]
      exact hz.ne hsi.symm
    exact (not_lt_of_ge hxz) (hl z hz (lt_of_le_of_ne (le_of_not_gt hfree) hne))

theorem park_intervals (a : W n) (p : P n) :
    park ∅ (List.ofFn a) = some (List.ofFn p) ↔ ∀ i, a i ∈ interval p i := by
  rw [park_iff]
  exact forall_congr' fun i ↦ firstFree_interval p i (a i)

/-! ## The two preimages on the very same car -/

/-- On each fixed pair the two runs are equivalent to a single static chain. -/
theorem original_iff_static (p π : P n) (a : W n) :
    Original p π a ↔ Static p π (encode π a) := by
  constructor
  · rintro ⟨h₁, hr, h₂⟩
    rw [park_intervals] at h₁
    rw [transported a π hr, ← ofFn_fp p, park_intervals] at h₂
    refine ⟨fun r ↦ Finset.mem_inter.mpr ⟨h₁ (π.symm r), ?_⟩, (rank_iff_chain a π).mp hr⟩
    simpa only [decode, Function.comp_apply, Equiv.apply_symm_apply] using h₂ ((fp π).symm r)
  · rintro ⟨h, hc⟩
    have hr := (rank_iff_chain a π).mpr hc
    refine ⟨?_, hr, ?_⟩
    · rw [park_intervals]
      intro i
      simpa [encode] using (Finset.mem_inter.mp (h (π i))).1
    · rw [transported a π hr, ← ofFn_fp p, park_intervals]
      intro j
      simpa [decode] using (Finset.mem_inter.mp (h (fp π j))).2

theorem static_iff_original (p π : P n) (b : W n) :
    Static p π b ↔ Original p π (decode π b) := by
  rw [original_iff_static, encode_decode]

theorem original_unique {a : W n} {p π p' π' : P n}
    (h : Original p π a) (h' : Original p' π' a) : p = p' ∧ π = π' := by
  have e : (p : W n) = p' := List.ofFn_injective (Option.some.inj (h.1.symm.trans h'.1))
  exact ⟨Equiv.ext (congrFun e), h.2.1.symm.trans h'.2.1⟩

theorem commutes_iff_original (a : W n) :
    Commutes a ↔ ∃ p π, Original p π a := by
  constructor
  · rintro ⟨s, hs, hf⟩
    have hl := (park_length _ _ _ hs).trans List.length_ofFn
    have ho : park ∅ (List.ofFn a) = some (List.ofFn (asWord s hl)) := by
      rwa [ofFn_asWord]
    let p := Equiv.ofBijective _ (outcome_injective a _ ho).bijective_of_finite
    refine ⟨p, rank a, ho, rfl, ?_⟩
    change park ∅ (F (List.ofFn a)) = some (F (List.ofFn (asWord s hl)))
    rwa [ofFn_asWord]
  · rintro ⟨p, π, hp, _, hf⟩
    exact ⟨List.ofFn p, hp, hf⟩

/-- A chain is a sequence of local edges. A drop of the car labels forces a strict step. -/
theorem chain_adjacent {k : ℕ} (c b : Fin (k + 1) → Fin n) :
    chain c b ↔ ∀ i : Fin k, b i.castSucc < b i.succ ∨
      (b i.castSucc = b i.succ ∧ c i.castSucc < c i.succ) := by
  simp only [chain, Fin.strictMono_iff_lt_succ, key, Prod.Lex.toLex_lt_toLex]

theorem chain_weak_strict {k : ℕ} (c : Fin (k + 1) → Fin n)
    (hc : Function.Injective c) (b : Fin (k + 1) → Fin n) :
    chain c b ↔ ∀ i : Fin k, b i.castSucc ≤ b i.succ ∧
      (c i.succ < c i.castSucc → b i.castSucc < b i.succ) := by
  rw [chain_adjacent]
  apply forall_congr'
  intro i
  have hne := hc.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
  constructor
  · rintro (h | ⟨h, ht⟩)
    · exact ⟨h.le, fun _ ↦ h⟩
    · exact ⟨h.le, fun hd ↦ (hd.not_ge ht.le).elim⟩
  · rintro ⟨h, hd⟩
    rcases h.eq_or_lt with he | hl
    · exact Or.inr ⟨he, lt_of_le_of_ne (le_of_not_gt fun h' ↦ he.not_lt (hd h')) hne⟩
    · exact Or.inl hl

/-! ## No-duplicate generation, numbers and greedy emptiness -/

variable {k : ℕ}

theorem pass_mono {z z' : Key n} {prev : Option (Key n)}
    (h : pass prev z = true) (le : z ≤ z') : pass prev z' = true := by
  cases prev with
  | none => rfl
  | some y =>
    simp [pass] at h ⊢
    exact lt_of_lt_of_le h le

def fits (c : Fin k → Fin n) (A : Fin k → Finset (Fin n))
    (prev : Option (Key n)) (b : Fin k → Fin n) : Prop :=
  (∀ r, b r ∈ A r) ∧ chain c b ∧ ∀ r, pass prev (key (b r) (c r)) = true

theorem chain_cons (c b : Fin (k + 1) → Fin n) :
    chain c b ↔ (∀ j : Fin k, key (b 0) (c 0) < key (b j.succ) (c j.succ)) ∧
      chain (fun j : Fin k ↦ c j.succ) (fun j ↦ b j.succ) := by
  unfold chain
  rw [← Fin.cons_self_tail (fun i ↦ key (b i) (c i)), Fin.strictMono_cons]
  rfl

theorem fits_cons (c : Fin (k + 1) → Fin n) (A : Fin (k + 1) → Finset (Fin n))
    (prev : Option (Key n)) (b : Fin (k + 1) → Fin n) :
    fits c A prev b ↔ b 0 ∈ heads (c 0) (A 0) prev ∧
      fits (fun j : Fin k ↦ c j.succ) (fun j ↦ A j.succ)
        (some (key (b 0) (c 0))) (fun j ↦ b j.succ) := by
  simp only [fits, chain_cons, Fin.forall_fin_succ, heads, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hm, ht⟩, ⟨hl, hc⟩, hv, _⟩
    exact ⟨⟨hm, hv⟩, ht, hc, by simpa [pass] using hl⟩
  · rintro ⟨⟨hm, hv⟩, ht, hc, hl⟩
    simp [pass] at hl
    exact ⟨⟨hm, ht⟩, ⟨hl, hc⟩, hv, fun j ↦ pass_mono hv (hl j).le⟩

theorem mem_image_prepend (b : Fin (k + 1) → Fin n)
    (S : Finset (Fin k → Fin n)) (x : Fin n) :
    b ∈ S.image (prepend x) ↔ x = b 0 ∧ (fun j : Fin k ↦ b j.succ) ∈ S := by
  constructor
  · intro hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    simp [prepend, ht]
  · rintro ⟨rfl, ht⟩
    exact Finset.mem_image.mpr ⟨_, ht, Fin.cons_self_tail b⟩

theorem mem_gen (c : Fin k → Fin n) (A : Fin k → Finset (Fin n)) (prev : Option (Key n))
    (b : Fin k → Fin n) : b ∈ gen k c A prev ↔ fits c A prev b := by
  induction k generalizing prev with
  | zero =>
    have h : b = Fin.elim0 := Subsingleton.elim _ _
    simp [gen, fits, chain, StrictMono, h]
  | succ k ih =>
    simp only [gen, Finset.mem_biUnion, mem_image_prepend, fits_cons]
    constructor
    · rintro ⟨x, hx, rfl, ht⟩
      exact ⟨hx, (ih _ _ _ _).mp ht⟩
    · rintro ⟨hx, ht⟩
      exact ⟨b 0, hx, rfl, (ih _ _ _ _).mpr ht⟩

theorem prepend_injective (x : Fin n) :
    Function.Injective (prepend (k := k) x) := by
  intro a b h
  exact (Fin.cons_inj.mp h).2

/-- Different first entries index disjoint sets. No multiplicity is hidden by set union. -/
theorem card_join (S : Finset (Fin n)) (T : Fin n → Finset (Fin k → Fin n)) :
    (S.biUnion fun x ↦ (T x).image (prepend x)).card = ∑ x ∈ S, (T x).card := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x _ ↦
      Finset.card_image_of_injective _ (prepend_injective x)
  · intro x _ y _ hxy
    refine Finset.disjoint_left.mpr ?_
    intro b hx hy
    exact hxy (((mem_image_prepend b _ _).mp hx).1.trans
      ((mem_image_prepend b _ _).mp hy).1.symm)

theorem card_gen (c : Fin k → Fin n) (A : Fin k → Finset (Fin n)) (prev : Option (Key n)) :
    (gen k c A prev).card = ways k c A prev := by
  induction k generalizing prev with
  | zero => simp [gen, ways]
  | succ k ih =>
    rw [gen, ways, card_join]
    exact Finset.sum_congr rfl fun x _ ↦ ih _ _ _

theorem gen_mono (c : Fin k → Fin n) (A : Fin k → Finset (Fin n)) {z z' : Key n}
    (hle : z ≤ z') : gen k c A (some z') ⊆ gen k c A (some z) := by
  intro b hb
  obtain ⟨hm, hc, hv⟩ := (mem_gen _ _ _ _).mp hb
  refine (mem_gen _ _ _ _).mpr ⟨hm, hc, ?_⟩
  simp [pass] at hv ⊢
  exact fun i ↦ lt_of_le_of_lt hle (hv i)

theorem nonempty_gen_cons (c : Fin (k + 1) → Fin n) (A : Fin (k + 1) → Finset (Fin n))
    (prev : Option (Key n)) :
    (gen (k + 1) c A prev).Nonempty ↔
      ∃ x ∈ heads (c 0) (A 0) prev,
        (gen k (fun j ↦ c j.succ) (fun j ↦ A j.succ) (some (key x (c 0)))).Nonempty := by
  rw [gen]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx, hy⟩ := Finset.mem_biUnion.mp hb
    exact ⟨x, hx, Finset.image_nonempty.mp ⟨b, hy⟩⟩
  · rintro ⟨x, hx, b, hb⟩
    exact ⟨prepend x b, Finset.mem_biUnion.mpr
      ⟨x, hx, Finset.mem_image_of_mem (prepend x) hb⟩⟩

theorem key_mono (i : Fin n) {x y : Fin n} (h : x ≤ y) : key x i ≤ key y i := by
  rcases h.eq_or_lt with rfl | hl
  · exact le_rfl
  · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (Or.inl hl))

theorem possible_iff (c : Fin k → Fin n) (A : Fin k → Finset (Fin n))
    (prev : Option (Key n)) : possible k c A prev = true ↔ (gen k c A prev).Nonempty := by
  induction k generalizing prev with
  | zero => simp [possible, gen]
  | succ k ih =>
    rw [possible, nonempty_gen_cons]
    split
    next h =>
      rw [ih]
      constructor
      · exact fun ht ↦ ⟨_, Finset.min'_mem _ h, ht⟩
      · rintro ⟨x, hx, b, hb⟩
        exact ⟨b, gen_mono _ _ (key_mono _ (Finset.min'_le _ x hx)) hb⟩
    next h =>
      refine ⟨by simp, ?_⟩
      rintro ⟨x, hx, _⟩
      exact (h ⟨x, hx⟩).elim

/-! ## Final classification -/

theorem gen_iff_static (p π : P n) (b : W n) :
    b ∈ gen n π.symm (rows p π) none ↔ Static p π b := by
  rw [mem_gen]
  simp [fits, Static, pass]

theorem decode_injective (π : P n) : Function.Injective (decode π) :=
  Function.LeftInverse.injective (g := encode π) (encode_decode π)

theorem mem_layer (p π : P n) (a : W n) : a ∈ layer p π ↔ Original p π a := by
  rw [layer, Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (static_iff_original p π b).mp ((gen_iff_static p π b).mp hb)
  · intro ho
    exact ⟨encode π a, (gen_iff_static _ _ _).mpr ((original_iff_static _ _ _).mp ho),
      decode_encode π a⟩

theorem unique_recovery (p π : P n) (a : W n) :
    a ∈ layer p π ↔ ∃! b, Static p π b ∧ decode π b = a := by
  rw [mem_layer]
  constructor
  · intro h
    refine ⟨encode π a, ⟨(original_iff_static _ _ _).mp h, decode_encode _ _⟩, ?_⟩
    exact fun b hb ↦ decode_injective π (hb.2.trans (decode_encode π a).symm)
  · rintro ⟨b, ⟨hs, rfl⟩, _⟩
    exact (static_iff_original _ _ _).mp hs

theorem number_eq_card (p π : P n) : number p π = (layer p π).card := by
  rw [layer, Finset.card_image_of_injective _ (decode_injective π), card_gen]
  rfl

theorem feasible_iff (p π : P n) : feasible p π = true ↔ (layer p π).Nonempty := by
  rw [feasible, layer, Finset.image_nonempty, possible_iff]

theorem unique_layer (a : W n) :
    Commutes a ↔ ∃! w : P n × P n, a ∈ layer w.1 w.2 := by
  rw [commutes_iff_original]
  constructor
  · rintro ⟨p, π, ho⟩
    refine ⟨(p, π), (mem_layer p π a).mpr ho, ?_⟩
    rintro ⟨p', π'⟩ h'
    obtain ⟨e₁, e₂⟩ := original_unique ((mem_layer p' π' a).mp h') ho
    exact Prod.ext e₁ e₂
  · rintro ⟨⟨p, π⟩, h, _⟩
    exact ⟨p, π, (mem_layer p π a).mp h⟩

/-- Full fixed-layer classification for all word lengths. -/
theorem classification (n : ℕ) : Contract n :=
  ⟨unique_layer, original_iff_static, static_iff_original, mem_layer, unique_recovery,
    number_eq_card, feasible_iff⟩

/-! ## Equal letters keep their original order -/

theorem side_cuts_last {α : Type} [LinearOrder α] (w : List α) (x y : α)
    (h : w.getLast? = some y) : decide (y ≤ x) = side w x := by
  simp [side, h]

theorem rotate_pairwise {α : Type} (R : α → α → Prop) (cut : α → Bool)
    (buf ys : List α) (hb : ∀ z ∈ buf, cut z = false)
    (h : (buf ++ ys).Pairwise R)
    (hm : ∀ y ∈ buf ++ ys, ∀ z ∈ buf ++ ys, cut y = true → cut z = false → R y z) :
    (rotateBlocks cut buf ys).Pairwise R := by
  induction ys generalizing buf with
  | nil => simpa [rotateBlocks] using h
  | cons y ys ih =>
    rw [rotateBlocks]
    split
    next hy =>
      obtain ⟨hu, hv, hw⟩ := List.pairwise_append.mp h
      obtain ⟨hyv, hys⟩ := List.pairwise_cons.mp hv
      have hsub : ∀ z ∈ ys, z ∈ buf ++ y :: ys :=
        fun z hz ↦ List.mem_append_right _ (List.mem_cons_of_mem _ hz)
      have hip : (rotateBlocks cut [] ys).Pairwise R := by
        apply ih [] (by simp) (by simpa using hys)
        simp only [List.nil_append]
        exact fun a ha b hb' ↦ hm a (hsub _ ha) b (hsub _ hb')
      have he : (rotateBlocks cut [] ys).Perm ys := by simpa using rotate_perm cut [] ys
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_append.mpr ⟨hu, hip, ?_⟩⟩
      · intro z hz
        rcases List.mem_append.mp hz with hu' | hv'
        · exact hm y (by simp) z (List.mem_append_left _ hu') hy (hb z hu')
        · exact hyv z (he.mem_iff.mp hv')
      · exact fun a ha b hb' ↦ hw a ha b (List.mem_cons_of_mem _ (he.mem_iff.mp hb'))
    next hy =>
      apply ih (buf ++ [y])
      · rw [List.forall_mem_append]
        exact ⟨hb, by simp [Bool.eq_false_iff.mpr hy]⟩
      · simpa using h
      · simpa using hm

/-- Only letters on different sides of the new letter can cross. -/
theorem F_ties {α β : Type} [LinearOrder α] [LinearOrder β] (v : α → β) (w : List α)
    (ht : w.Pairwise fun i j ↦ v i ≤ v j ↔ i ≤ j)
    (hr : w.Pairwise fun i j ↦ v i = v j → i < j) :
    (F w).Pairwise fun i j ↦ v i = v j → i < j := by
  induction w using List.reverseRecOn with
  | nil => exact .nil
  | append_singleton w x ih =>
    obtain ⟨hw, _, hc⟩ := List.pairwise_append.mp ht
    obtain ⟨hp, _, he⟩ := List.pairwise_append.mp hr
    let cut := fun y ↦ decide (y ≤ x) == side (F w) x
    have hc' : ∀ i ∈ F w, v i ≤ v x ↔ i ≤ x :=
      fun i hi ↦ hc i ((F_perm _).mem_iff.mp hi) x (by simp)
    rw [F_snoc, step, List.pairwise_append]
    refine ⟨rotate_pairwise _ cut [] (F w) (by simp) (ih hw hp) ?_, by simp, ?_⟩
    · intro i hi j hj hi' hj' ev
      have eqv : i ≤ x ↔ j ≤ x := by rw [← hc' i hi, ← hc' j hj, ev]
      have same : cut i = cut j := by simp only [cut, eqv]
      exact Bool.noConfusion (hi'.symm.trans (same.trans hj'))
    · intro i hi j hj
      have hm : i ∈ F w := (rotate_perm cut [] (F w)).mem_iff.mp hi
      exact he i ((F_perm _).mem_iff.mp hm) j hj

theorem transformed_eq (a : W n) (π : P n) (hr : rank a = π) :
    transformed a = decode (fp π) (encode π a) :=
  List.ofFn_injective ((ofFn_transformed a).trans (transported a π hr))

theorem equal_letters_ordered (a : W n) (π : P n) (hr : rank a = π) {i j : Fin n}
    (hij : i < j) (he : transformed a i = transformed a j) : fp π i < fp π j := by
  have ht : (List.ofFn π).Pairwise fun y x ↦
      encode π a y ≤ encode π a x ↔ y ≤ x := by
    refine List.pairwise_ofFn.mpr ?_
    intro k l hkl
    simpa [encode, hr] using (rank_test a hkl).symm
  have hr' : (List.ofFn π).Pairwise fun y x ↦ encode π a y = encode π a x → y < x := by
    refine List.pairwise_ofFn.mpr ?_
    intro k l hkl h
    simp [encode] at h
    rw [← hr, rank_lt]
    exact Or.inr ⟨h, hkl⟩
  have h := F_ties (encode π a) (List.ofFn π) ht hr'
  rw [← ofFn_fp, List.pairwise_ofFn] at h
  rw [transformed_eq a π hr] at he
  exact h hij he

/-- The new arrival j carries original label π⁻¹(F(π)(j)). -/
def labels (π : P n) : P n := (fp π).trans π.symm

theorem same_car (a : W n) (π : P n) (hr : rank a = π) (j : Fin n) :
    transformed a j = a (labels π j) := congrFun (transformed_eq _ _ hr) j

theorem same_letter_same_order (a : W n) (π : P n) (hr : rank a = π) {i j : Fin n}
    (hij : i < j) (he : transformed a i = transformed a j) : labels π i < labels π j := by
  have h := equal_letters_ordered a π hr hij he
  have h' : rank a (labels π i) < rank a (labels π j) := by simpa [hr, labels] using h
  rw [same_car a π hr, same_car a π hr] at he
  exact ((rank_lt a _ _).mp h' |>.resolve_left he.not_lt).2

theorem rank_transformed (a : W n) : rank (transformed a) = fp (rank a) := by
  have hh := (rank_iff_chain a (rank a)).mp rfl
  rw [transformed_eq a _ rfl, rank_iff_chain, encode_decode]
  intro r s h
  have h' := Prod.Lex.toLex_lt_toLex.mp (hh h)
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases h' with hl | ⟨he, _⟩
  · exact Or.inl hl
  refine Or.inr ⟨he, ?_⟩
  let ρ := fp (rank a)
  change ρ.symm r < ρ.symm s
  have e : transformed a (ρ.symm s) = transformed a (ρ.symm r) := by
    rw [transformed_eq a _ rfl]
    change encode (rank a) a (ρ (ρ.symm s)) = encode (rank a) a (ρ (ρ.symm r))
    rw [ρ.apply_symm_apply, ρ.apply_symm_apply]
    exact he.symm
  refine lt_of_le_of_ne (le_of_not_gt fun hs ↦ ?_) (ρ.symm.injective.ne h.ne)
  have hsr : ρ (ρ.symm s) < ρ (ρ.symm r) := equal_letters_ordered a _ rfl hs e
  rw [ρ.apply_symm_apply, ρ.apply_symm_apply] at hsr
  exact h.not_ge hsr.le

/-! ## Closed boundaries and failures -/

theorem no_row_no_solution (p π : P n) (r : Fin n) (hr : rows p π r = ∅) :
    layer p π = ∅ := by
  refine Finset.eq_empty_of_forall_notMem ?_
  intro a ha
  have h := ((original_iff_static _ _ _).mp ((mem_layer _ _ _).mp ha)).1 r
  rw [hr] at h
  exact Finset.notMem_empty _ h

theorem empty_iff_count_zero (p π : P n) : layer p π = ∅ ↔ number p π = 0 := by
  rw [number_eq_card, Finset.card_eq_zero]

theorem fail_not_solution (a : W n) (h : park ∅ (List.ofFn a) = none) :
    ¬Commutes a := by
  rintro ⟨s, hs, _⟩
  rw [h] at hs
  contradiction

theorem singleton_run (x : Fin 1) : Commutes (fun _ ↦ x) := by
  have h : x = 0 := Subsingleton.elim _ _
  subst x
  exact ⟨[0], by decide, by decide⟩

theorem singleton_number (p π : P 1) : number p π = 1 := by
  let a : W 1 := fun _ ↦ 0
  obtain ⟨w, hw, _⟩ := (unique_layer a).mp (singleton_run 0)
  have he : w = (p, π) := Subsingleton.elim _ _
  subst w
  rw [number_eq_card, Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext x
  rw [Subsingleton.elim x a]
  exact iff_of_true hw (Finset.mem_singleton_self a)

theorem empty_word_number (p π : P 0) : number p π = 1 := rfl

/-! ## Forward table. Prefix sums evaluate every update in one pass over a row. -/

/-- Table transition in the direction of increasing ranks. -/
def advance (i j : Fin n) (A : Finset (Fin n)) (D : Fin n → ℕ) (x : Fin n) : ℕ :=
  if x ∈ A then ∑ y : Fin n, if key y i < key x j then D y else 0 else 0

theorem advance_prefix (i j : Fin n) (A : Finset (Fin n)) (D : Fin n → ℕ) (x : Fin n) :
    advance i j A D x = if x ∈ A then
      (if i < j then ∑ y ∈ Finset.Iic x, D y else ∑ y ∈ Finset.Iio x, D y) else 0 := by
  have h : ∀ y, key y i < key x j ↔ y < x ∨ y = x ∧ i < j :=
    fun _ ↦ Prod.Lex.toLex_lt_toLex
  unfold advance
  rw [← Finset.sum_filter]
  by_cases hij : i < j
  · have e : Finset.univ.filter (fun y ↦ key y i < key x j) = Finset.Iic x := by
      ext y
      simp [h, hij, le_iff_lt_or_eq]
    rw [e, if_pos hij]
  · have e : Finset.univ.filter (fun y ↦ key y i < key x j) = Finset.Iio x := by
      ext y
      simp [h, hij]
    rw [e, if_neg hij]

/-- Count across one boundary, summing over the left or the right value first. -/
theorem advance_sum (i j : Fin n) (A : Finset (Fin n)) (D T : Fin n → ℕ) :
    ∑ x, advance i j A D x * T x =
      ∑ y, D y * ∑ x ∈ heads j A (some (key y i)), T x := by
  simp only [advance, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [heads, pass, Finset.sum_filter, Finset.mul_sum, mul_ite]

/-- Consume the rows still to come, given the previous label i and table D. -/
def forward : (k : ℕ) → (Fin k → Fin n) → (Fin k → Finset (Fin n)) →
    Fin n → (Fin n → ℕ) → ℕ
  | 0, _, _, _, D => ∑ x, D x
  | k + 1, c, A, i, D =>
    forward k (fun t ↦ c t.succ) (fun t ↦ A t.succ) (c 0) (advance i (c 0) (A 0) D)

theorem forward_eq (c : Fin k → Fin n) (A : Fin k → Finset (Fin n)) (i : Fin n)
    (D : Fin n → ℕ) :
    forward k c A i D = ∑ y, D y * ways k c A (some (key y i)) := by
  induction k generalizing i D with
  | zero => simp [forward, ways]
  | succ k ih =>
    rw [forward, ih, advance_sum]
    simp only [ways]

def dp : (k : ℕ) → (Fin k → Fin n) → (Fin k → Finset (Fin n)) → ℕ
  | 0, _, _ => 1
  | k + 1, c, A =>
    forward k (fun t ↦ c t.succ) (fun t ↦ A t.succ) (c 0)
      (fun x ↦ if x ∈ A 0 then 1 else 0)

theorem dp_eq (c : Fin k → Fin n) (A : Fin k → Finset (Fin n)) :
    dp k c A = ways k c A none := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [dp, forward_eq, ways]
    simp [ite_mul, Finset.sum_ite_mem, heads, pass]

theorem forward_count (p π : P n) : dp n π.symm (rows p π) = (layer p π).card := by
  rw [dp_eq, ← number_eq_card]
  rfl

theorem disjoint_layers {u v : P n × P n} (huv : u ≠ v) :
    Disjoint (layer u.1 u.2) (layer v.1 v.2) := by
  refine Finset.disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨h₁, h₂⟩ := original_unique ((mem_layer _ _ _).mp ha) ((mem_layer _ _ _).mp hb)
  exact huv (Prod.ext h₁ h₂)

/-- Outer union over all ordered permutation pairs. -/
def allWords (n : ℕ) : Finset (W n) :=
  Finset.univ.biUnion (fun w : P n × P n ↦ layer w.1 w.2)

theorem allWords_iff (a : W n) : a ∈ allWords n ↔ Commutes a := by
  rw [allWords, Finset.mem_biUnion, commutes_iff_original]
  constructor
  · rintro ⟨u, _, h⟩
    exact ⟨_, _, (mem_layer _ _ _).mp h⟩
  · rintro ⟨p, π, h⟩
    exact ⟨(p, π), Finset.mem_univ _, (mem_layer _ _ _).mpr h⟩

/-- All layers contribute once. The outer sum need not be efficient. -/
theorem total_count (n : ℕ) :
    (allWords n).card = ∑ w : P n × P n, dp n w.2.symm (rows w.1 w.2) := by
  rw [allWords, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun w _ ↦ (forward_count w.1 w.2).symm
  · exact fun _ _ _ _ h ↦ disjoint_layers h

/-! ## Endpoint checks for arbitrary length -/

theorem rotate_every {α : Type} (cut : α → Bool) (w : List α) (h : ∀ y ∈ w, cut y = true) :
    rotateBlocks cut [] w = w := by
  induction w with
  | nil => rfl
  | cons y ys ih =>
    have hy := h y (by simp)
    have ht := ih (fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
    simp [rotateBlocks, hy, ht]

theorem F_weakly_increasing {α : Type} [LinearOrder α] (w : List α)
    (h : w.Pairwise (· ≤ ·)) : F w = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    obtain ⟨hp, _, hc⟩ := List.pairwise_append.mp h
    have hl : ∀ y ∈ w, y ≤ x := fun y hy ↦ hc y hy x (by simp)
    have hs : side w x = true := by
      cases e : w.getLast? with
      | none => simp [side, e]
      | some y =>
        rw [← side_cuts_last w x y e]
        obtain ⟨u, rfl⟩ := List.getLast?_eq_some_iff.mp e
        exact decide_eq_true (hl y (by simp))
    rw [F_snoc, ih hp, step, rotate_every]
    exact fun y hy ↦ by simp [hs, hl y hy]

theorem fp_id (n : ℕ) : fp (Equiv.refl (Fin n)) = Equiv.refl _ := by
  apply Equiv.ext
  apply congrFun
  apply List.ofFn_injective
  rw [ofFn_fp]
  exact F_weakly_increasing _ (List.pairwise_ofFn.mpr fun _ _ hij ↦ hij.le)

theorem all_first (n : ℕ) : Commutes (fun _ : Fin (n + 1) ↦ (0 : Fin (n + 1))) := by
  let p := Equiv.refl (Fin (n + 1))
  let a : W (n + 1) := fun _ ↦ 0
  have h : park ∅ (List.ofFn a) = some (List.ofFn p) := by
    rw [park_intervals]
    intro i
    simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, lower_iff]
    exact ⟨fun z hz hi ↦ (hz.not_ge hi.le).elim, Fin.zero_le _⟩
  have h₁ : F (List.ofFn a) = List.ofFn a :=
    F_weakly_increasing _ (List.pairwise_ofFn.mpr fun _ _ _ ↦ le_rfl)
  have h₂ : F (List.ofFn p) = List.ofFn p :=
    F_weakly_increasing _ (List.pairwise_ofFn.mpr fun _ _ hij ↦ hij.le)
  change Commutes a
  exact ⟨_, h, by rw [h₁, h₂]; exact h⟩

theorem permutation_run (p : P n) : park ∅ (List.ofFn p) = some (List.ofFn p) := by
  rw [park_intervals]
  intro i
  simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, lower_iff]
  exact ⟨fun _ hz _ ↦ hz, le_rfl⟩

theorem permutation_commutes (p : P n) : Commutes p := by
  refine ⟨_, permutation_run p, ?_⟩
  rw [← ofFn_fp]
  exact permutation_run _

/-! ## The two published examples. Every literal here is zero-based. -/

def w121 : W 3 := ![0,1,0]
def w1211 : W 4 := ![0,1,0,0]

theorem bad121 : ¬Commutes w121 := by
  have hp : park ∅ (List.ofFn w121) = some [0,1,2] := by decide
  have hq : park ∅ (F (List.ofFn w121)) = some [1,0,2] := by decide
  rintro ⟨s, h, h'⟩
  obtain rfl := Option.some.inj (h.symm.trans hp)
  have hf := Option.some.inj (hq.symm.trans h')
  exact (by decide : ([1,0,2] : List (Fin 3)) ≠ F [0,1,2]) hf

theorem good1211 : Commutes w1211 :=
  ⟨[0,1,2,3], by decide, by decide⟩

theorem outside1211 : rank w1211 ≠ Equiv.refl _ := by
  have h : rank w1211 2 < rank w1211 1 := by
    rw [rank_lt]
    exact Or.inl (by decide)
  intro he
  rw [he] at h
  exact (by decide : ¬(2 : Fin 4) < 1) h

def pi3 : P 3 := Equiv.swap 1 2
def rho3 : P 3 := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
def pi4 : P 4 := (Equiv.swap 1 3).trans (Equiv.swap 1 2)

theorem rank_121 : rank w121 = pi3 := by
  rw [rank_iff_chain, chain_adjacent]
  decide
theorem rank_1211 : rank w1211 = pi4 := by
  rw [rank_iff_chain, chain_adjacent]
  decide

theorem fp_pi3 : fp pi3 = rho3 := by
  apply Equiv.ext
  apply congrFun
  apply List.ofFn_injective
  rw [ofFn_fp]
  decide

theorem fp_pi4 : fp pi4 = pi4 := by
  apply Equiv.ext
  apply congrFun
  apply List.ofFn_injective
  rw [ofFn_fp]
  decide

theorem count_121 : number (Equiv.refl _) pi3 = 0 := by
  unfold number rows
  rw [fp_id, fp_pi3]
  decide

theorem count_1211 : number (Equiv.refl _) pi4 = 1 := by
  unfold number rows
  rw [fp_id, fp_pi4]
  decide

theorem empty_121 : layer (Equiv.refl _) pi3 = ∅ :=
  (empty_iff_count_zero _ _).mpr count_121

theorem singleton_1211 : layer (Equiv.refl _) pi4 = {w1211} := by
  have h : w1211 ∈ layer (Equiv.refl _) pi4 :=
    (mem_layer _ _ _).mpr ⟨by decide, rank_1211, by decide⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((number_eq_card _ _).symm.trans count_1211)
  rw [ha] at h ⊢
  rw [Finset.mem_singleton.mp h]

/-! ## Single-fault controls -/

theorem fp_rho3_symm : fp rho3.symm = rho3.symm := by
  apply Equiv.ext
  apply congrFun
  apply List.ofFn_injective
  rw [ofFn_fp]
  decide

/-- The ranks 231 reverse the two equal letters of 121. The resulting label transport
would falsely return the original word, unlike the true F. -/
theorem wrong_tie_order :
    rho3.symm 2 < rho3.symm 0 ∧ rank w121 ≠ rho3.symm ∧
    decode (fp rho3.symm) (encode rho3.symm w121) = w121 ∧ transformed w121 ≠ w121 := by
  rw [fp_rho3_symm, decode_encode, rank_121]
  refine ⟨by decide, ?_, rfl, ?_⟩
  · intro h
    exact (by decide : pi3 0 ≠ rho3.symm 0) (DFunLike.congr_fun h 0)
  · intro h
    exact (by decide : F (List.ofFn w121) ≠ List.ofFn w121)
      ((ofFn_transformed w121).symm.trans (congrArg List.ofFn h))

def w221 : W 3 := ![1,1,0]
def w131 : W 3 := ![0,2,0]

/-- Flipping only the first outcome excludes car 1 of a true solution. -/
theorem wrong_first_orientation :
    Original rho3.symm rho3.symm w221 ∧ w221 0 ∉ interval rho3 0 := by
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  rw [rank_iff_chain, chain_adjacent]
  decide

/-- Flipping only the second outcome excludes the second arrival of a true solution. -/
theorem wrong_second_orientation :
    Original pi3 pi3 w131 ∧ transformed w131 1 ∉ interval (fp pi3).symm 1 := by
  rw [fp_pi3]
  refine ⟨⟨by decide, ?_, by decide⟩, by decide⟩
  rw [rank_iff_chain, chain_adjacent]
  decide

/-- Omitting strict edges admits b=111 in the empty 121 layer. -/
theorem wrong_weak_edges :
    (∀ r, (0 : Fin 3) ∈ rows (Equiv.refl _) pi3 r) ∧
      ¬chain pi3.symm (fun _ ↦ 0) := by
  unfold rows
  rw [fp_id, fp_pi3, chain_adjacent]
  decide

end Parking53

namespace Parking53

variable {n : ℕ}

/-- Nondecreasing parking preferences, in zero-based coordinates. -/
def SortedPF (b : W n) : Prop := Monotone b ∧ ∀ r, b r ≤ r

/-- Map each of the first r+1 spaces injectively to the stable rank of its occupant. -/
theorem sorted_of_success (a : W n) (p : P n)
    (hp : park ∅ (List.ofFn a) = some (List.ofFn p)) :
    SortedPF (encode (rank a) a) :=
  let b := encode (rank a) a
  have hm : Monotone b := Tuple.monotone_sort a
  have bound : ∀ i, a i ≤ p i :=
    fun i ↦ (Finset.mem_filter.mp ((park_intervals a p).mp hp i)).2.2
  ⟨hm, fun r ↦
    have toRank : ∀ z ∈ Finset.Iic r, (rank a) (p.symm z) ∈
        Finset.univ.filter (fun i ↦ b i ≤ r) :=
      fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        calc
          b (rank a (p.symm z)) = a (p.symm z) := congrArg a ((rank a).symm_apply_apply _)
          _ ≤ p (p.symm z) := bound _
          _ = z := p.apply_symm_apply _
          _ ≤ r := Finset.mem_Iic.mp hz⟩
    (Tuple.lt_card_le_iff_apply_le_of_monotone hm).mp
      (Nat.lt_of_succ_le ((Fin.card_Iic r).ge.trans
        (Finset.card_le_card_of_injOn (p.symm.trans (rank a)) toRank
          (p.symm.trans (rank a)).injective.injOn)))⟩

theorem static_sorted (p π : P n) (b : W n) (hb : Static p π b) : SortedPF b :=
  have h := (static_iff_original p π b).mp hb
  have heq : encode (rank (decode π b)) (decode π b) = b :=
    (congrArg (fun σ ↦ encode σ (decode π b)) h.2.1).trans (encode_decode π b)
  heq ▸ sorted_of_success (decode π b) p h.1

theorem sorted_run (b : W n) (h : ∀ r, b r ≤ r) :
    park ∅ (List.ofFn b) = some (List.ofFn (Equiv.refl (Fin n))) :=
  (park_intervals b (Equiv.refl _)).mpr fun r ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lower_iff (Equiv.refl _) r (b r)).mpr
        (fun _ hz hi ↦ (hz.not_ge hi.le).elim), h r⟩

theorem sorted_rank (b : W n) (h : Monotone b) : rank b = Equiv.refl _ :=
  congrArg Equiv.symm (Tuple.sort_eq_refl_iff_monotone.mpr h)

theorem sorted_fixed (b : W n) (h : Monotone b) : F (List.ofFn b) = List.ofFn b :=
  F_weakly_increasing _ (List.pairwise_ofFn.mpr fun _ _ hij ↦ h hij.le)

theorem sorted_original (b : W n) (hb : SortedPF b) :
    Original (Equiv.refl _) (Equiv.refl _) b :=
  have hp := sorted_run b hb.2
  ⟨hp, sorted_rank b hb.1,
    (congrArg (park ∅) (sorted_fixed b hb.1)).trans
      (hp.trans (congrArg some (sorted_fixed (Equiv.refl (Fin n)) monotone_id).symm))⟩

theorem sorted_commutes (b : W n) (hb : SortedPF b) : Commutes b :=
  (commutes_iff_original b).mpr ⟨_, _, sorted_original b hb⟩

theorem sorted_iff_success (b : W n) :
    SortedPF b ↔ Monotone b ∧ ∃ s, park ∅ (List.ofFn b) = some s :=
  ⟨fun hb ↦ ⟨hb.1, _, sorted_run b hb.2⟩,
   fun ⟨hm, s, hs⟩ ↦
     let hlen := (park_length _ _ _ hs).trans List.length_ofFn
     have ho : park ∅ (List.ofFn b) = some (List.ofFn (asWord s hlen)) :=
       hs.trans (congrArg some (ofFn_asWord s hlen).symm)
     let p : P n := Equiv.ofBijective _ (outcome_injective b _ ho).bijective_of_finite
     have heq : encode (rank b) b = b :=
       congrArg (fun σ ↦ encode σ b) (sorted_rank b hm)
     heq ▸ sorted_of_success b p ho⟩

theorem static_id_iff_sorted (b : W n) :
    Static (Equiv.refl _) (Equiv.refl _) b ↔ SortedPF b :=
  ⟨static_sorted _ _ b, fun hb ↦
    (static_iff_original (Equiv.refl _) (Equiv.refl _) b).mpr (sorted_original b hb)⟩

theorem static_union_iff_id (b : W n) :
    (∃ p π, Static p π b) ↔ Static (Equiv.refl _) (Equiv.refl _) b :=
  ⟨fun ⟨p, π, h⟩ ↦ (static_id_iff_sorted b).mpr (static_sorted p π b h),
   fun h ↦ ⟨_, _, h⟩⟩

theorem sorted_union (n : ℕ) :
    (⋃ (p : P n) (π : P n), {b | Static p π b}) =
      {b : W n | Static (Equiv.refl _) (Equiv.refl _) b} ∧
    {b : W n | Static (Equiv.refl _) (Equiv.refl _) b} =
      {b | Monotone b ∧ ∀ r, b r ≤ r} :=
  ⟨Set.ext fun b ↦ by simpa only [Set.mem_iUnion, Set.mem_ofPred_eq] using static_union_iff_id b,
   Set.ext static_id_iff_sorted⟩

/-- In the second run, test the preference of each *original* car at its new time. -/
theorem second_run_iff (a : W n) (p π : P n) (hr : rank a = π) :
    park ∅ (F (List.ofFn a)) = some (F (List.ofFn p)) ↔
      ∀ i, a i ∈ interval (fp p) ((fp π).symm (π i)) :=
  calc
    _ ↔ park ∅ (List.ofFn (transformed a)) = some (List.ofFn (fp p)) := by
      rw [ofFn_transformed, ofFn_fp]
    _ ↔ ∀ j, transformed a j ∈ interval (fp p) j := park_intervals _ _
    _ ↔ ∀ i, transformed a ((labels π).symm i) ∈ interval (fp p) ((labels π).symm i) :=
      ((labels π).symm.forall_congr_right
        (q := fun j ↦ transformed a j ∈ interval (fp p) j)).symm
    _ ↔ _ := forall_congr' fun i ↦
      have heq : transformed a ((labels π).symm i) = a i :=
        (same_car a π hr _).trans (congrArg a ((labels π).apply_symm_apply i))
      iff_of_eq (congrArg (fun x ↦ x ∈ interval (fp p) ((labels π).symm i)) heq)

theorem original_word_test (a : W n) (p π : P n)
    (hp : park ∅ (List.ofFn a) = some (List.ofFn p)) (hr : rank a = π) :
    Commutes a ↔ ∀ i, a i ∈ interval (fp p) ((fp π).symm (π i)) :=
  Iff.trans
    ⟨fun ⟨_, hs, hF⟩ ↦ (Option.some.inj (hs.symm.trans hp)) ▸ hF,
     fun hF ↦ ⟨_, hp, hF⟩⟩
    (second_run_iff a p π hr)

/-- Sorting any permutation yields the same word. -/
theorem static_permutation (p : P n) : Static p p id :=
  (static_iff_original p p id).mpr
    ⟨permutation_run p, rank_perm p,
      (congrArg (park ∅) (ofFn_fp p).symm).trans
        ((permutation_run (fp p)).trans (congrArg some (ofFn_fp p)))⟩

theorem permutation_overlap (p q : P n) (h : p ≠ q) :
    Static p p id ∧ Static q q id ∧ decode p id ≠ decode q id :=
  ⟨static_permutation p, static_permutation q, fun he ↦ h (Equiv.ext (congrFun he))⟩

def sorted1112 : W 4 := ![0,0,0,1]

theorem encode_1211_eq_sorted1112 : encode pi4 w1211 = sorted1112 :=
  funext fun i ↦ (show ∀ i, encode pi4 w1211 i = sorted1112 i from by decide) i

theorem static_1112_pi4 : Static (Equiv.refl _) pi4 sorted1112 :=
  have h : Original (Equiv.refl _) pi4 w1211 :=
    (mem_layer _ _ _).mp (singleton_1211.symm ▸ Finset.mem_singleton_self _)
  encode_1211_eq_sorted1112 ▸ (original_iff_static _ _ _).mp h

theorem overlap_1112 :
    Static (Equiv.refl _) (Equiv.refl _) sorted1112 ∧
      Static (Equiv.refl _) pi4 sorted1112 ∧
      decode (Equiv.refl _) sorted1112 = sorted1112 ∧
      decode pi4 sorted1112 = w1211 ∧ sorted1112 ≠ w1211 :=
  ⟨(static_union_iff_id _).mp ⟨_, _, static_1112_pi4⟩, static_1112_pi4, rfl,
    (congrArg (decode pi4) encode_1211_eq_sorted1112.symm).trans (decode_encode _ _),
    fun he ↦ (show sorted1112 1 ≠ w1211 1 by decide) (congrFun he 1)⟩

end Parking53

namespace Parking53

variable {n : ℕ}

/-- The successful inputs to the original line algorithm. -/
def PF (n : ℕ) : Finset (W n) :=
  Finset.univ.filter fun a ↦ (park ∅ (List.ofFn a)).isSome

theorem mem_PF (a : W n) : a ∈ PF n ↔ ∃ s, park ∅ (List.ofFn a) = some s := by
  simp [PF, Option.isSome_iff_exists]

/-- Clockwise distance is the residue of the displacement in Fin (n+1).
At the end e is required to be vacant. -/
def circleRun (O : Finset (Fin (n+1))) (e : Fin (n+1)) : List (Fin (n+1)) → Prop
  | [] => e ∉ O
  | x :: xs => ∃ y, y ∉ O ∧ (∀ z, z ∉ O → y - x ≤ z - x) ∧ circleRun (insert y O) e xs

theorem circle_vacant {O : Finset (Fin (n+1))} {e : Fin (n+1)} {xs : List (Fin (n+1))}
    (hr : circleRun O e xs) : e ∉ O := by
  induction xs generalizing O with
  | nil => exact hr
  | cons x xs ih =>
    obtain ⟨y, _, _, ht⟩ := hr
    exact fun he ↦ ih ht (Finset.mem_insert_of_mem he)

theorem circle_unique (O : Finset (Fin (n+1))) (xs : List (Fin (n+1)))
    (h : O.card + xs.length = n) : ∃! e, circleRun O e xs := by
  induction xs generalizing O with
  | nil =>
    have hc : Oᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin]
      simp only [List.length_nil] at h
      omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hc
    have hm (z : Fin (n+1)) : circleRun O z [] ↔ z = e := by
      rw [circleRun, ← Finset.mem_compl, he, Finset.mem_singleton]
    exact ⟨e, (hm e).mpr rfl, fun z hz ↦ (hm z).mp hz⟩
  | cons x xs ih =>
    rw [List.length_cons] at h
    have hc : Oᶜ.Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      omega
    obtain ⟨y, hy, hm⟩ := Oᶜ.exists_min_image (fun z ↦ z - x) hc
    have hy' := Finset.mem_compl.mp hy
    obtain ⟨e, he, hu⟩ := ih (insert y O) (by rw [Finset.card_insert_of_notMem hy']; omega)
    refine ⟨e, ⟨y, hy', fun z hz ↦ hm z (Finset.mem_compl.mpr hz), he⟩, ?_⟩
    rintro d ⟨z, hz, hmin, ht⟩
    have heq : z = y :=
      sub_left_injective (le_antisymm (hmin y hy') (hm z (Finset.mem_compl.mpr hz)))
    subst z
    exact hu d ht

theorem circle_shift (t : Fin (n+1)) {O : Finset (Fin (n+1))} {e : Fin (n+1)}
    {xs : List (Fin (n+1))} (hr : circleRun O e xs) :
    circleRun (O.image (· + t)) (e + t) (xs.map (· + t)) := by
  have hfree (S : Finset (Fin (n+1))) (x : Fin (n+1)) :
      x + t ∉ S.image (· + t) ↔ x ∉ S := by simp [Finset.mem_image]
  induction xs generalizing O with
  | nil => exact (hfree O e).mpr hr
  | cons x xs ih =>
    obtain ⟨y, hy, hm, ht⟩ := hr
    refine ⟨y+t, (hfree O y).mpr hy, ?_, ?_⟩
    · intro z hz
      have hh : z - t ∉ O := (hfree O (z-t)).mp (by rwa [sub_add_cancel])
      calc
        y+t - (x+t) = y - x := add_sub_add_right_eq_sub _ _ _
        _ ≤ (z-t) - x := hm _ hh
        _ = z - (x+t) := by rw [← add_sub_add_right_eq_sub (z-t) x t, sub_add_cancel]
    · simpa only [Finset.image_insert] using ih ht

/-- Before reaching the last place there is no modular wraparound. -/
theorem circle_before_last (x y : Fin (n+1)) :
    y - x ≤ Fin.last n - x ↔ x ≤ y := by
  have hx : x ≤ Fin.last n := Fin.le_last x
  rw [Fin.le_def, Fin.sub_val_of_le hx, Fin.val_last]
  by_cases h : x ≤ y
  · rw [Fin.sub_val_of_le h]
    omega
  · rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega : n + 1 - x.val + y.val < n+1)]
    omega

theorem circle_straight {x y z : Fin (n+1)} (hy : x ≤ y) (hz : x ≤ z) :
    y - x ≤ z - x ↔ y ≤ z := by
  rw [Fin.le_def, Fin.sub_val_of_le hy, Fin.sub_val_of_le hz]
  omega

theorem line_to_circle {O : Finset (Fin n)} {xs ys : List (Fin n)}
    (hp : park O xs = some ys) :
    circleRun (O.image Fin.castSucc) (Fin.last n) (xs.map Fin.castSucc) := by
  induction xs generalizing O ys with
  | nil => simp [circleRun, Finset.mem_image]
  | cons x xs ih =>
    cases ys with
    | nil => have := park_length O _ _ hp; simp at this
    | cons y ys =>
      obtain ⟨⟨h, hm⟩, ht⟩ := (park_cons_iff _ _ _ _ _).mp hp
      obtain ⟨hxy, hy⟩ := (Finset.mem_filter.mp h).2
      have hxy' : x.castSucc ≤ y.castSucc := hxy
      refine ⟨y.castSucc, by simpa [Finset.mem_image] using hy, ?_, ?_⟩
      · intro z hz
        by_cases hxz : x.castSucc ≤ z
        · rw [circle_straight hxy' hxz]
          by_cases hlast : z = Fin.last n
          · rw [hlast]; exact Fin.le_last _
          obtain ⟨w, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
          exact hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz,
            fun hw ↦ hz (Finset.mem_image_of_mem _ hw)⟩)
        · exact ((circle_before_last _ _).mpr hxy').trans
            (le_of_not_ge (mt (circle_before_last _ _).mp hxz))
      · simpa only [Finset.image_insert] using ih ht

theorem circle_to_line {O : Finset (Fin n)} {xs : List (Fin (n+1))}
    (hr : circleRun (O.image Fin.castSucc) (Fin.last n) xs) :
    ∃ a s : List (Fin n), a.map Fin.castSucc = xs ∧ park O a = some s := by
  induction xs generalizing O with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨y, hy, hm, ht⟩ := hr
    have he := circle_vacant ht
    have hy' : y ≠ Fin.last n := fun h ↦ he (by rw [← h]; exact Finset.mem_insert_self _ _)
    have hxy := (circle_before_last x y).mp (hm _ (fun hz ↦ he (Finset.mem_insert_of_mem hz)))
    have hx' : x ≠ Fin.last n :=
      fun h ↦ hy' (le_antisymm (Fin.le_last _) (h ▸ hxy))
    obtain ⟨v, rfl⟩ := Fin.eq_castSucc_of_ne_last hy'
    obtain ⟨u, rfl⟩ := Fin.eq_castSucc_of_ne_last hx'
    rw [← Finset.image_insert] at ht
    obtain ⟨a, s, rfl, hp⟩ := ih ht
    refine ⟨u :: a, v :: s, rfl, (park_cons_iff _ _ _ _ _).mpr ⟨⟨?_, ?_⟩, hp⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy,
        fun h ↦ hy (Finset.mem_image_of_mem _ h)⟩
    · intro z hz
      obtain ⟨huz, hz'⟩ := (Finset.mem_filter.mp hz).2
      have hfree : z.castSucc ∉ O.image Fin.castSucc := by
        simpa [Finset.mem_image] using hz'
      exact (circle_straight hxy (show u.castSucc ≤ z.castSucc from huz)).mp (hm _ hfree)

/-- Rotate the circular embedding of a line input by t places. -/
def circleWord (a : W n) (t : Fin (n+1)) : Fin n → Fin (n+1) :=
  fun i ↦ (a i).castSucc + t

theorem circleWord_vacancy {a : W n} (ha : a ∈ PF n) (t : Fin (n+1)) :
    circleRun ∅ (Fin.last n + t) (List.ofFn (circleWord a t)) := by
  obtain ⟨s, hs⟩ := (mem_PF a).mp ha
  unfold circleWord
  simpa only [Finset.image_empty, List.map_ofFn, Function.comp_def]
    using circle_shift t (line_to_circle hs)

theorem circleWord_inj {a b : W n} {t u : Fin (n+1)}
    (ha : a ∈ PF n) (hb : b ∈ PF n) (h : circleWord a t = circleWord b u) :
    (a, t) = (b, u) := by
  have he := circle_unique ∅ (List.ofFn (circleWord b u)) (by simp)
  have ht := circleWord_vacancy ha t
  rw [h] at ht
  have htu : t = u := add_left_cancel (he.unique ht (circleWord_vacancy hb u))
  subst u
  have hab : a = b := by
    funext i
    exact Fin.castSucc_injective n (add_right_cancel (congrFun h i))
  rw [hab]

theorem circleWord_surj (w : Fin n → Fin (n+1)) :
    ∃ a ∈ PF n, ∃ t, circleWord a t = w := by
  obtain ⟨e, he, _⟩ := circle_unique ∅ (List.ofFn w) (by simp)
  let t := Fin.last n - e
  have ht : e + t = Fin.last n := add_sub_cancel _ _
  have hr := circle_shift t he
  rw [ht, Finset.image_empty] at hr
  obtain ⟨a, s, ha, hs⟩ := circle_to_line (O := (∅ : Finset (Fin n)))
    (by simpa only [Finset.image_empty] using hr :
      circleRun (Finset.image Fin.castSucc (∅ : Finset (Fin n))) (Fin.last n)
        ((List.ofFn w).map (· + t)))
  have len : a.length = n := by simpa using congrArg List.length ha
  refine ⟨asWord a len, (mem_PF _).mpr ⟨s, by rwa [ofFn_asWord]⟩, -t, ?_⟩
  rw [← ofFn_asWord a len, List.map_ofFn, List.map_ofFn] at ha
  have hw := List.ofFn_injective ha
  funext i
  have hi : (asWord a len i).castSucc = w i + t := congrFun hw i
  rw [circleWord, hi, add_neg_cancel_right]

theorem card_PF_mul (n : ℕ) : (PF n).card * (n+1) = (n+1)^n := by
  have h : ((PF n) ×ˢ (Finset.univ : Finset (Fin (n+1)))).card =
      (Finset.univ : Finset (Fin n → Fin (n+1))).card := by
    refine Finset.card_bij (fun p _ ↦ circleWord p.1 p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · rintro ⟨a, t⟩ ha ⟨b, u⟩ hb h
      exact circleWord_inj (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 h
    · intro w _
      obtain ⟨a, ha, t, ht⟩ := circleWord_surj w
      exact ⟨(a, t), Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩, ht⟩
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h

/-- The classical parking function count, including the empty input. -/
theorem card_PF (n : ℕ) : (PF n).card = (n+1)^(n-1) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n)
  rw [card_PF_mul]
  cases n with
  | zero => rfl
  | succ n => rw [Nat.succ_sub_one, ← pow_succ]

end Parking53

namespace Parking53

/-- The numerical cost of considering every permutation pair before filtering. -/
theorem factorial_square_lower (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by
  have step : ∀ i ∈ Finset.range n, n ≤ (i+1)*(n-i) := by
    intro i hi
    have h : 1 ≤ n-i := by have := Finset.mem_range.mp hi; omega
    have hm := Nat.mul_le_mul_left i h
    rw [Nat.add_mul, one_mul]
    omega
  have h := Finset.prod_le_prod (f := fun _ : ℕ => n)
    (fun _ _ => Nat.zero_le _) step
  rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib,
      Finset.prod_range_add_one_eq_factorial, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self, ← pow_two] at h
  exact h

/-- Bernoulli's bound after clearing the denominator. -/
theorem power_gap (n k : ℕ) (hk : k ≤ n) :
    (n+1)^k * (n+1-k) ≤ n^k * (n+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (n+1)*(n+1-(k+1)) ≤ (n+1-k)*n := by
      rw [show n+1-(k+1)=n-k by omega, show n+1-k=(n-k)+1 by omega,
        Nat.add_mul, Nat.add_mul, one_mul, one_mul, Nat.mul_comm n]
      omega
    rw [pow_succ, pow_succ, Nat.mul_assoc]
    calc
      _ ≤ (n+1)^k * ((n+1-k)*n) := Nat.mul_le_mul_left _ e
      _ = (n+1)^k * (n+1-k) * n := (Nat.mul_assoc _ _ _).symm
      _ ≤ n^k * (n+1) * n := Nat.mul_le_mul_right _ (ih (by omega))
      _ = n^k * n * (n+1) := Nat.mul_right_comm _ _ _

theorem all_pairs_exceed (n : ℕ) (hn : 2 ≤ n) :
    (n+1)^(n-1) < n.factorial ^ 2 := by
  have h := power_gap n (n-1) (by omega)
  rw [show n+1-(n-1)=2 by omega] at h
  apply lt_of_lt_of_le _ (factorial_square_lower n)
  apply (Nat.mul_lt_mul_right (show 0 < 2 by decide)).mp
  refine lt_of_le_of_lt h ?_
  have he : n^n = n^(n-1) * n := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [he, Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by omega))

open scoped Classical in
def attainablePairs (n : ℕ) : Finset (P n × P n) :=
  Finset.univ.filter fun z ↦ ∃ a : W n,
    park ∅ (List.ofFn a) = some (List.ofFn z.1) ∧ rank a = z.2

theorem attainable_bound (n : ℕ) :
    (attainablePairs n).card ≤
    (Finset.univ.filter fun a : W n ↦ (park ∅ (List.ofFn a)).isSome).card := by
  classical
  let f (a : W n) : P n × P n :=
    (if h : ∃ p : P n, park ∅ (List.ofFn a) = some (List.ofFn p) then
       Classical.choose h else Equiv.refl _, rank a)
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := f))
  rintro ⟨p, π⟩ hz
  obtain ⟨a,ha,rfl⟩ := (Finset.mem_filter.mp hz).2
  have h : ∃ p : P n, park ∅ (List.ofFn a) = some (List.ofFn p) := ⟨p,ha⟩
  refine Finset.mem_image.mpr ⟨a, by simp [ha], ?_⟩
  unfold f
  rw [dif_pos h]
  have he : ((Classical.choose h : P n) : W n) = p :=
    List.ofFn_injective (Option.some.inj ((Classical.choose_spec h).symm.trans ha))
  exact Prod.ext (Equiv.ext (congrFun he)) rfl
end Parking53

namespace Parking53

/-- The first run alone, with prescribed stable ranks. -/
def firstRows {n : ℕ} (p π : P n) (r : Fin n) := interval p (π.symm r)

theorem first_choices {n : ℕ} (p π : P n) (b : W n) :
    b ∈ gen n π.symm (firstRows p π) none ↔
      park ∅ (List.ofFn (decode π b)) = some (List.ofFn p) ∧ rank (decode π b) = π := by
  rw [mem_gen, park_intervals, rank_iff_chain]
  simp [fits, pass, firstRows]
  intro _
  constructor
  · intro h i
    simpa [decode] using h (π i)
  · intro h r
    simpa [decode] using h (π.symm r)

def pi12534 : P 5 := (Equiv.swap 2 4).trans (Equiv.swap 2 3)
def rho15234 : P 5 := (Equiv.swap 1 4).trans ((Equiv.swap 1 3).trans (Equiv.swap 1 2))

theorem ranks_five :
    List.ofFn pi12534 = [0,1,4,2,3] ∧ List.ofFn rho15234 = [0,4,1,2,3] ∧
      fp pi12534 = rho15234 := by
  refine ⟨by decide, by decide, ?_⟩
  apply Equiv.ext
  apply congrFun
  apply List.ofFn_injective
  rw [ofFn_fp]
  decide

def fiveChoices : Finset (W 5) :=
  {![0,0,0,0,1], ![0,0,0,0,2], ![0,0,0,1,2], ![0,0,1,1,2], ![0,1,1,1,2]}

theorem before_five :
    gen 5 pi12534.symm (firstRows (Equiv.refl _) pi12534) none = fiveChoices := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro b hb
    rw [mem_gen]
    simp only [fiveChoices, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      simp only [fits, chain_adjacent] <;> decide
  · rw [card_gen]
    decide

theorem after_five :
    layer (Equiv.refl _) pi12534 = {![0,0,1,0,0]} := by
  have h : (![0,0,1,0,0] : W 5) ∈ layer (Equiv.refl _) pi12534 := by
    rw [mem_layer]
    refine ⟨by decide, ?_, by decide⟩
    rw [rank_iff_chain, chain_adjacent]
    decide
  have hn : number (Equiv.refl _) pi12534 = 1 := by
    unfold number rows
    rw [fp_id, ranks_five.2.2]
    decide
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((number_eq_card _ _).symm.trans hn)
  rw [ha] at h ⊢
  rw [Finset.mem_singleton.mp h]

end Parking53

/-! # Greedy generation of attainable pairs

A path is a list of proposed car labels in increasing order of stable rank.
The accumulator starts at the outcome permutation, so untouched cars retain
their maximal preferences. No test from the transformed run is made here.
-/

namespace Parking53

variable {n : ℕ}

/-- The next car must have the smallest key among the cars not already used. -/
def follows (a : W n) : Finset (Fin n) → List (Fin n) → Prop
  | _, [] => True
  | S, i :: cs => i ∉ S ∧
      (∀ j ∉ insert i S, key (a i) i < key (a j) j) ∧ follows a (insert i S) cs

theorem follows_sorted (a : W n) (cs : List (Fin n))
    (S : Finset (Fin n)) (rest : List (Fin n))
    (covers : ∀ j, j ∈ rest ↔ j ∉ S)
    (sorted : rest.Pairwise (fun i j ↦ key (a i) i < key (a j) j)) :
    follows a S cs ↔ cs <+: rest := by
  induction cs generalizing S rest with
  | nil => exact iff_of_true trivial List.nil_prefix
  | cons i cs ih =>
    cases rest with
    | nil => simp [follows, ← covers]
    | cons x xs =>
      have hs := List.pairwise_cons.mp sorted
      have hx := (covers x).mp List.mem_cons_self
      have tail : ∀ j, j ∈ xs ↔ j ∉ insert x S := fun j ↦
        ⟨fun hj h ↦ (Finset.mem_insert.mp h).elim
          (fun e ↦ (show x ∉ xs from fun hh ↦ lt_irrefl _ (hs.1 _ hh)) (e ▸ hj))
          ((covers j).mp (List.mem_cons_of_mem _ hj)),
         fun h ↦ (List.mem_cons.mp ((covers j).mpr
          (fun hj ↦ h (Finset.mem_insert_of_mem hj)))).resolve_left
            (fun he ↦ h (Finset.mem_insert.mpr (.inl he)))⟩
      have hfirst : ∀ j ∉ insert x S, key (a x) x < key (a j) j :=
        fun j hj ↦ hs.1 j ((tail j).mpr hj)
      have he : follows a S (i :: cs) → i = x :=
        fun h ↦ Classical.byContradiction fun hne ↦
          have hd := (follows.eq_2 .. ▸ h :
            i ∉ S ∧ (∀ j ∉ insert i S, key (a i) i < key (a j) j) ∧ follows a (insert i S) cs)
          lt_asymm (hd.2.1 x (fun hh ↦ (Finset.mem_insert.mp hh).elim (Ne.symm hne) hx))
            (hfirst i (fun hh ↦ (Finset.mem_insert.mp hh).elim hne hd.1))
      by_cases h : i = x
      · rw [h, follows, List.prefix_cons_inj, ih _ _ tail hs.2, and_iff_right hx,
          and_iff_right hfirst]
      · simp [h, mt he h]

theorem follows_rank (a : W n) (cs : List (Fin n)) :
    follows a ∅ cs ↔ cs <+: List.ofFn (rank a).symm :=
  follows_sorted a cs ∅ _
    (fun j ↦ ⟨fun _ ↦ Finset.notMem_empty _, fun _ ↦ List.mem_ofFn.mpr
      ⟨rank a j, (rank a).symm_apply_apply _⟩⟩)
    (List.pairwise_ofFn.mpr fun {i j} h ↦
      Prod.Lex.toLex_lt_toLex.mpr ((rank_lt a _ _).mp (by simpa using h)))

/-- Natural-valued lower bound, so an overflow beyond the last space fails the test. -/
def prefixNext (p : P n) (i : Fin n) : Option (Key n) → ℕ
  | none => lower p i
  | some z => max (lower p i) ((ofLex z).1.val + if (ofLex z).2 > i then 1 else 0)

theorem prefixNext_key (p : P n) (i h y : Fin n) :
    prefixNext p i (some (key y h)) = max (lower p i) (y.val + if h > i then 1 else 0) :=
  rfl

theorem prefixNext_iff (p : P n) (i x : Fin n) (prev : Option (Key n))
    (fresh : ∀ z ∈ prev, (ofLex z).2 ≠ i) :
    prefixNext p i prev ≤ x.val ∧ x ≤ p i ↔
      x ∈ interval p i ∧ pass prev (key x i) = true := by
  cases prev with
  | none => simp [prefixNext, interval, pass]
  | some z =>
    have hne := fresh z rfl
    have hz : z < key x i ↔ (ofLex z).1 < x ∨ (ofLex z).1 = x ∧ (ofLex z).2 < i :=
      Prod.Lex.toLex_lt_toLex
    simp [prefixNext, interval, pass, hz]
    split <;> omega

/-- Test the proposed extension against each unused car's largest possible key. -/
def prefixChoice (p : P n) (S : Finset (Fin n)) (prev : Option (Key n))
    (i : Fin n) : Option (Fin n) :=
  if h : prefixNext p i prev ≤ (p i).val then
    let x : Fin n := ⟨prefixNext p i prev, lt_of_le_of_lt h (p i).isLt⟩
    if i ∉ S ∧ ∀ j ∉ insert i S, key x i < key (p j) j then some x else none
  else none

theorem prefixChoice_iff (p : P n) (S : Finset (Fin n)) (prev : Option (Key n))
    (i x : Fin n) :
    prefixChoice p S prev i = some x ↔
      i ∉ S ∧ x.val = prefixNext p i prev ∧ x ≤ p i ∧
        ∀ j ∉ insert i S, key x i < key (p j) j := by
  unfold prefixChoice
  split
  next h =>
    let y : Fin n := ⟨prefixNext p i prev, lt_of_le_of_lt h (p i).isLt⟩
    by_cases e : x = y
    · simp only [e, y, Fin.le_def, h, true_and, ite_eq_left_iff, reduceCtorEq]
      exact not_not
    · have he : x.val ≠ prefixNext p i prev := fun he ↦ e (Fin.ext he)
      simp [he, apply_ite (· = some x), Fin.ext_iff, Ne.symm he]
  next h =>
    exact iff_of_false (by simp)
      (fun ht ↦ h (ht.2.1 ▸ Fin.le_def.mp ht.2.2.1))

/-- Scan a proposed path, changing only the preferences of chosen cars. -/
def prefixScan (p : P n) : Finset (Fin n) → Option (Key n) → W n →
    List (Fin n) → Option (W n)
  | _, _, b, [] => some b
  | S, prev, b, i :: cs => (prefixChoice p S prev i).bind fun x ↦
      prefixScan p (insert i S) (some (key x i)) (Function.update b i x) cs

def prefixGreedy (p : P n) (cs : List (Fin n)) : Option (W n) :=
  prefixScan p ∅ none p cs

def prefixPrev (S : Finset (Fin n)) (prev : Option (Key n)) : Prop :=
  ∀ z ∈ prev, (ofLex z).2 ∈ S

theorem prefixPrev_insert (S : Finset (Fin n)) (i x : Fin n) :
    prefixPrev (insert i S) (some (key x i)) := by
  simp [prefixPrev, key]

theorem prefixPrev_fresh {S : Finset (Fin n)} {prev : Option (Key n)}
    (hv : prefixPrev S prev) {i : Fin n} (hi : i ∉ S) :
    ∀ z ∈ prev, (ofLex z).2 ≠ i :=
  fun z hz e ↦ hi (e ▸ hv z hz)

theorem prefixScan_fixed (p : P n) (cs : List (Fin n)) (S : Finset (Fin n))
    (prev : Option (Key n)) (b a : W n) (h : prefixScan p S prev b cs = some a)
    (j : Fin n) (hj : j ∈ S ∨ j ∉ cs) : a j = b j := by
  induction cs generalizing S prev b with
  | nil => exact congrFun (Option.some.inj h).symm j
  | cons i cs ih =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp h
    have hne : j ≠ i := fun e ↦ hj.elim
      (fun hjS ↦ ((prefixChoice_iff ..).mp hx).1 (e ▸ hjS))
      (fun hn ↦ hn (List.mem_cons.mpr (.inl e)))
    exact (ih _ _ _ ht (hj.imp (fun k ↦ Finset.mem_insert_of_mem k)
      (fun hn hmem ↦ hn (List.mem_cons_of_mem i hmem)))).trans
      (Function.update_of_ne hne x b)

theorem prefixScan_head (p : P n) (cs : List (Fin n)) (S : Finset (Fin n))
    (x i : Fin n) (b a : W n)
    (h : prefixScan p (insert i S) (some (key x i)) (Function.update b i x) cs = some a) :
    a i = x :=
  (prefixScan_fixed _ _ _ _ _ _ h i (.inl (Finset.mem_insert_self _ _))).trans
    (Function.update_self ..)

/-- Each retained extension can itself be completed by leaving all other
preferences at the outcome spaces. -/
theorem prefixScan_sound (p : P n) (cs : List (Fin n)) (S : Finset (Fin n))
    (prev : Option (Key n)) (b a : W n) (hv : prefixPrev S prev)
    (hb : ∀ j ∉ S, b j = p j ∧ pass prev (key (p j) j) = true)
    (h : prefixScan p S prev b cs = some a) :
    (∀ j ∉ S, a j ∈ interval p j ∧ pass prev (key (a j) j) = true) ∧ follows a S cs := by
  induction cs generalizing S prev b with
  | nil =>
    have he : a = b := (Option.some.inj h).symm
    exact ⟨fun j hj ↦ he ▸ by
      simpa only [(hb j hj).1] using
        And.intro ((park_intervals p p).mp (permutation_run p) j) (hb j hj).2, trivial⟩
  | cons i cs ih =>
    obtain ⟨x, hx, ht⟩ := Option.bind_eq_some_iff.mp h
    have hc := (prefixChoice_iff ..).mp hx
    have he := prefixScan_head _ _ _ _ _ _ _ ht
    have hxv := (prefixNext_iff p i x prev (prefixPrev_fresh hv hc.1)).mp
      ⟨hc.2.1.ge, hc.2.2.1⟩
    have hr := ih _ _ _ (prefixPrev_insert S i x) (fun j hj ↦
      ⟨(Function.update_of_ne (show j ≠ i from fun e ↦ hj (Finset.mem_insert.mpr (.inl e)))
        x b).trans (hb j (fun hjs ↦ hj (Finset.mem_insert_of_mem hjs))).1,
        decide_eq_true (hc.2.2.2 j hj)⟩) ht
    have hn : ∀ j ∉ insert i S, key x i < key (a j) j := fun j hj ↦
      of_decide_eq_true (hr.1 j hj).2
    exact ⟨fun j hj ↦ if e : j = i then e.symm ▸ (he.symm ▸ hxv :
          a i ∈ interval p i ∧ pass prev (key (a i) i) = true)
      else
        have hj' : j ∉ insert i S := fun hmem ↦ (Finset.mem_insert.mp hmem).elim e hj
        ⟨(hr.1 j hj').1, pass_mono hxv.2 (hn j hj').le⟩,
      hc.1, he.symm ▸ hn, hr.2⟩

/-- Against any realization, each selected preference is pointwise minimal.
In particular none of the successive tests can reject a realizable path. -/
theorem prefixScan_complete (p : P n) (cs : List (Fin n)) (S : Finset (Fin n))
    (prev : Option (Key n)) (b a : W n) (hv : prefixPrev S prev)
    (ha : ∀ j, a j ∈ interval p j)
    (hp : ∀ j ∉ S, pass prev (key (a j) j) = true) (hf : follows a S cs) :
    ∃ w, prefixScan p S prev b cs = some w ∧ ∀ j ∈ cs, w j ≤ a j := by
  induction cs generalizing S prev b with
  | nil => exact ⟨b, rfl, fun j hj ↦ (List.not_mem_nil hj).elim⟩
  | cons i cs ih =>
    obtain ⟨hi, hlt, ht⟩ := (follows.eq_2 ..).mp hf
    have hbound := (prefixNext_iff p i (a i) prev (prefixPrev_fresh hv hi)).mpr
      ⟨ha i, hp i hi⟩
    let x : Fin n := ⟨prefixNext p i prev, lt_of_le_of_lt hbound.1 (a i).isLt⟩
    have hx : x ≤ a i := hbound.1
    have hkey : ∀ j ∉ insert i S, key x i < key (a j) j :=
      fun j hj ↦ lt_of_le_of_lt (key_mono i hx) (hlt j hj)
    have hc := (prefixChoice_iff p S prev i x).mpr
      ⟨hi, rfl, hx.trans hbound.2, fun j hj ↦ lt_of_lt_of_le (hkey j hj)
        (key_mono j (Finset.mem_filter.mp (ha j)).2.2)⟩
    obtain ⟨w, hw, hmin⟩ := ih _ _ (Function.update b i x) (prefixPrev_insert S i x)
      (fun j hj ↦ decide_eq_true (hkey j hj)) ht
    have hwi : w i ≤ a i := (prefixScan_head _ _ _ _ _ _ _ hw).le.trans hx
    exact ⟨w, Option.bind_eq_some_iff.mpr ⟨x, hc, hw⟩,
      fun j hj ↦ (List.mem_cons.mp hj).elim (fun e ↦ e.symm ▸ hwi) (hmin j)⟩

/-- The untouched suffix uses the prescribed outcome spaces, in the order
given by sorting the complete witness by stable keys. -/
theorem prefixGreedy_sound (p : P n) (cs : List (Fin n)) (a : W n)
    (h : prefixGreedy p cs = some a) :
    park ∅ (List.ofFn a) = some (List.ofFn p) ∧ cs <+: List.ofFn (rank a).symm ∧
    ∀ j ∉ cs, a j = p j :=
  have hr := prefixScan_sound p cs ∅ none p a (by simp [prefixPrev])
    (fun _ _ ↦ ⟨rfl, rfl⟩) h
  ⟨(park_intervals a p).mpr (fun j ↦ (hr.1 j (Finset.notMem_empty _)).1),
    (follows_rank a cs).mp hr.2, fun j hj ↦ prefixScan_fixed p cs ∅ none p a h j (.inr hj)⟩

theorem prefixGreedy_complete (p : P n) (cs : List (Fin n)) (a : W n)
    (ha : park ∅ (List.ofFn a) = some (List.ofFn p)) (hc : cs <+: List.ofFn (rank a).symm) :
    ∃ w, prefixGreedy p cs = some w ∧ ∀ j ∈ cs, w j ≤ a j :=
  prefixScan_complete p cs ∅ none p a (by simp [prefixPrev]) ((park_intervals a p).mp ha)
    (fun _ _ ↦ rfl) ((follows_rank a cs).mpr hc)

/-- An arbitrary path passes exactly when it is an initial segment of the
inverse stable ranks of a word with the required original parking outcome. -/
theorem prefixGreedy_iff (p : P n) (cs : List (Fin n)) :
    (∃ w, prefixGreedy p cs = some w) ↔
    ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ cs <+: List.ofFn (rank a).symm :=
  ⟨fun ⟨w, hw⟩ ↦
    have hs := prefixGreedy_sound _ _ _ hw
    ⟨w, hs.1, hs.2.1⟩,
   fun ⟨a, ha, hc⟩ ↦
    have ⟨w, hw, _⟩ := prefixGreedy_complete p cs a ha hc
    ⟨w, hw⟩⟩

theorem prefixLeaf_path {p : P n} {cs : List (Fin n)} {w : W n}
    (hlen : cs.length = n) (hw : prefixGreedy p cs = some w) :
    cs = List.ofFn (rank w).symm :=
  (prefixGreedy_sound p cs w hw).2.1.eq_of_length (hlen.trans List.length_ofFn.symm)

theorem prefixLeaf_rank {p π : P n} {w : W n}
    (hw : prefixGreedy p (List.ofFn π.symm) = some w) : rank w = π :=
  Equiv.symm_bijective.injective (Equiv.ext fun i ↦
    congrFun (List.ofFn_injective (prefixLeaf_path List.length_ofFn hw).symm) i)

theorem prefixLeaf_iff (p π : P n) :
    (∃ w, prefixGreedy p (List.ofFn π.symm) = some w) ↔
    ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨w, (prefixGreedy_sound _ _ _ hw).1, prefixLeaf_rank hw⟩,
   fun ⟨a, ha, hr⟩ ↦
    (prefixGreedy_iff p _).mpr ⟨a, ha, hr ▸ List.prefix_refl _⟩⟩

/-- A leaf records the full sequence of proposed labels and the resulting
greedy word. This word need not exhaust the corresponding layer. -/
def prefixLeaf (p π : P n) (leaf : List (Fin n) × W n) : Prop :=
  leaf.1.length = n ∧ prefixGreedy p leaf.1 = some leaf.2 ∧ rank leaf.2 = π

theorem prefixLeaf_unique (p π : P n) :
    (∃! leaf, prefixLeaf p π leaf) ↔
    ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π := by
  constructor
  · exact fun ⟨leaf, ⟨_, hw, hr⟩, _⟩ ↦
      ⟨leaf.2, (prefixGreedy_sound _ _ _ hw).1, hr⟩
  · intro h
    obtain ⟨w, hw⟩ := (prefixLeaf_iff p π).mpr h
    refine ⟨⟨List.ofFn π.symm, w⟩, ⟨List.length_ofFn, hw, prefixLeaf_rank hw⟩, ?_⟩
    rintro ⟨cs, b⟩ ⟨hlen, hb, hr⟩
    have he : cs = List.ofFn π.symm := hr ▸ prefixLeaf_path hlen hb
    exact Prod.ext he (Option.some.inj (hb.symm.trans (he.symm ▸ hw)))

/-- With outcome 12, starting with car 2 meets its upper bound, but fails
the strict key comparison against the unused car 1. -/
theorem prefix_reject_two :
    let p : P 2 := Equiv.refl _
    prefixNext p 1 none = 0 ∧
    key (0 : Fin 2) 1 > key (p 0) 0 ∧ prefixGreedy p [1] = none := by
  decide

end Parking53

namespace Parking53

theorem reachable_sum (n : ℕ) :
    (allWords n).card = ∑ z ∈ attainablePairs n, dp n z.2.symm (rows z.1 z.2) := by
  rw [total_count]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z hz h
  rw [forward_count]
  by_contra hh
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hh)
  have ho := (mem_layer _ _ _).mp ha
  exact h (Finset.mem_filter.mpr ⟨hz, a, ho.1, ho.2.1⟩)

theorem size_comparison (n : ℕ) :
    (attainablePairs n).card ≤ (PF n).card ∧
    (PF n).card = (n+1)^(n-1) ∧ (2 ≤ n → (PF n).card < n.factorial ^ 2) :=
  ⟨attainable_bound n, card_PF n, fun h ↦ by rw [card_PF]; exact all_pairs_exceed n h⟩

theorem coordinate_description (n : ℕ) :
    (∀ (a : W n) (p π : P n), park ∅ (List.ofFn a) = some (List.ofFn p) →
      rank a = π → (Commutes a ↔ ∀ i, a i ∈ interval (fp p) ((fp π).symm (π i)))) ∧
    (∀ b : W n, ((∃ p π, Static p π b) ↔ Static (Equiv.refl _) (Equiv.refl _) b) ∧
      (Static (Equiv.refl _) (Equiv.refl _) b ↔ Monotone b ∧ ∀ r, b r ≤ r) ∧
      ((∃ p π, Static p π b) → Commutes b)) ∧
    (∀ p q : P n, p ≠ q → Static p p id ∧ Static q q id ∧ decode p id ≠ decode q id) := by
  refine ⟨original_word_test, fun b ↦ ⟨static_union_iff_id b, static_id_iff_sorted b, ?_⟩, permutation_overlap⟩
  rintro ⟨p, π, h⟩
  exact sorted_commutes _ (static_sorted _ _ _ h)
end Parking53

namespace Parking53

/-- The input list is an arbitrary proposed initial segment of inverse stable ranks. -/
theorem attainable_paths (n : ℕ) :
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
      ∃ a, park ∅ (List.ofFn a) = some (List.ofFn p) ∧ rank a = π) :=
  ⟨prefixGreedy_iff, prefixGreedy_sound, prefixGreedy_complete, prefixLeaf_unique⟩

theorem attainable_counts (n : ℕ) :
    (attainablePairs n).card ≤ (PF n).card ∧
    (PF n).card = (n+1)^(n-1) ∧
    (2 ≤ n → (PF n).card < n.factorial ^ 2) ∧
    (allWords n).card = ∑ z ∈ attainablePairs n, dp n z.2.symm (rows z.1 z.2) :=
  ⟨(size_comparison n).1, card_PF n, (size_comparison n).2.2, reachable_sum n⟩

end Parking53
