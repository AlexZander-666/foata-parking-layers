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
