import Mathlib

/-!
Three classes of agents that are indifferent inside each class: no order of the path is stable.
-/

namespace Rows

/-! ### Common definitions (the same text in every file) -/

/-- A profile of strict rankings: `rank x` is injective, the smaller rank is preferred.
The value `rank x x` has no meaning; no neighbourhood of `x` contains `x`. -/
structure Profile (A : Type*) where
  rank : A → A → ℕ
  inj : ∀ x, Function.Injective (rank x)

/-- `x` prefers `p` to `q`. -/
def Prefers {A : Type*} (P : Profile A) (x p q : A) : Prop := P.rank x p < P.rank x q

/-- The RS comparison: for the agent `x` the set `N` beats the set `O`. The sets differ, and an
injection from `O` into `N` sends every element to an equal or better one. -/
def Beats {A : Type*} (P : Profile A) (x : A) (N O : Set A) : Prop :=
  N ≠ O ∧ ∃ g : A → A, Set.InjOn g O ∧ ∀ o ∈ O, g o ∈ N ∧ P.rank x (g o) ≤ P.rank x o

/-- The neighbours of the agent `x` in the arrangement `σ` on the graph `G`. -/
def nbhd {V A : Type*} (G : SimpleGraph V) (σ : V ≃ A) (x : A) : Set A :=
  {z | G.Adj (σ.symm x) (σ.symm z)}

/-- The arrangement after `x` and `y` trade places. -/
def trade {V A : Type*} [DecidableEq A] (σ : V ≃ A) (x y : A) : V ≃ A :=
  σ.trans (Equiv.swap x y)

/-! ### The comparison with ties -/

/-- The RS comparison for rankings with ties (`r x p = r x q`: `x` is indifferent between `p` and
`q`): an injection from `O` into `N` sends every element to an equally good or better one, and it
sends some element to a strictly better one or misses an element of `N`. -/
def BeatsTies {A : Type*} (r : A → A → ℕ) (x : A) (N O : Set A) : Prop :=
  ∃ g : A → A, Set.InjOn g O ∧ (∀ o ∈ O, g o ∈ N ∧ r x (g o) ≤ r x o) ∧
    ((∃ o ∈ O, r x (g o) < r x o) ∨ ∃ z ∈ N, z ∉ g '' O)

/-- `x` and `y` block in the sense of `BeatsTies`. -/
def BlocksTies {V A : Type*} [DecidableEq A] (r : A → A → ℕ) (G : SimpleGraph V) (σ : V ≃ A)
    (x y : A) : Prop :=
  x ≠ y ∧ BeatsTies r x (nbhd G (trade σ x y) x) (nbhd G σ x) ∧
    BeatsTies r y (nbhd G (trade σ x y) y) (nbhd G σ y)

open Classical in
/-- The sum of a utility over a set of agents. -/
noncomputable def total {A : Type*} [Fintype A] (u : A → ℝ) (N : Set A) : ℝ := ∑ z with z ∈ N, u z

/-- `u` is a positive additive utility of the agent `x` that is constant on ties and respects the
strict preferences; the value at `x` itself has no meaning. -/
def Agrees {A : Type*} (r : A → A → ℕ) (x : A) (u : A → ℝ) : Prop :=
  (∀ z, z ≠ x → 0 < u z) ∧
    ∀ p q, p ≠ x → q ≠ x → (r x p < r x q → u q < u p) ∧ (r x p = r x q → u p = u q)

section ties
variable {A : Type*} [Fintype A]

open Classical in
/-- For strict rankings the comparison with ties is the comparison `Beats`. -/
theorem beatsTies_iff_beats (P : Profile A) (x : A) (N O : Set A) :
    BeatsTies P.rank x N O ↔ Beats P x N O := by
  constructor
  · rintro ⟨g, hg, hm, h⟩
    refine ⟨?_, g, hg, hm⟩
    rintro rfl
    set F : Finset A := Finset.univ.filter (· ∈ N) with hF
    have memF : ∀ z, z ∈ F ↔ z ∈ N := fun z => by simp [hF]
    have hinj : Set.InjOn g F := fun a ha b hb e => hg ((memF a).1 ha) ((memF b).1 hb) e
    have him : F.image g = F := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
        exact (memF _).2 (hm o ((memF o).1 ho)).1
      · rw [Finset.card_image_of_injOn hinj]
    rcases h with ⟨o, ho, hlt⟩ | ⟨z, hz, hz'⟩
    · have h1 : ∑ o ∈ F, P.rank x (g o) < ∑ o ∈ F, P.rank x o :=
        Finset.sum_lt_sum (fun o ho => (hm o ((memF o).1 ho)).2) ⟨o, (memF o).2 ho, hlt⟩
      have h2 : ∑ z ∈ F.image g, P.rank x z = ∑ o ∈ F, P.rank x (g o) :=
        Finset.sum_image hinj
      rw [him] at h2
      omega
    · have : z ∈ F.image g := by rw [him]; exact (memF z).2 hz
      obtain ⟨o, ho, e⟩ := Finset.mem_image.1 this
      exact hz' ⟨o, (memF o).1 ho, e⟩
  · rintro ⟨hne, g, hg, hm⟩
    refine ⟨g, hg, hm, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have fix : ∀ o ∈ O, g o = o := fun o ho => P.inj x (le_antisymm (hm o ho).2 (h1 o ho))
    apply hne
    ext z
    constructor
    · intro hz
      obtain ⟨o, ho, rfl⟩ := h2 z hz
      rw [fix o ho]; exact ho
    · intro hz
      rw [← fix z hz]; exact (hm z hz).1

open Classical in
/-- If `N` beats `O` then every positive additive utility that agrees with the ranking gives `N`
more than `O`. -/
theorem BeatsTies.total_lt {r : A → A → ℕ} {x : A} {N O : Set A} (h : BeatsTies r x N O)
    (hN : x ∉ N) (hO : x ∉ O) {u : A → ℝ} (hu : Agrees r x u) : total u O < total u N := by
  obtain ⟨g, hg, hm, h⟩ := h
  obtain ⟨hpos, hag⟩ := hu
  set F : Finset A := Finset.univ.filter (· ∈ O) with hF
  set E : Finset A := Finset.univ.filter (· ∈ N) with hE
  have memF : ∀ z, z ∈ F ↔ z ∈ O := fun z => by simp [hF]
  have memE : ∀ z, z ∈ E ↔ z ∈ N := fun z => by simp [hE]
  have hinj : Set.InjOn g F := fun a ha b hb e => hg ((memF a).1 ha) ((memF b).1 hb) e
  have ne1 : ∀ o ∈ O, o ≠ x := fun o ho e => hO (e ▸ ho)
  have ne2 : ∀ o ∈ O, g o ≠ x := fun o ho e => hN (e ▸ (hm o ho).1)
  have hle : ∀ o ∈ F, u o ≤ u (g o) := by
    intro o ho
    have ho' := (memF o).1 ho
    rcases (hm o ho').2.lt_or_eq with h1 | h1
    · exact ((hag _ _ (ne2 o ho') (ne1 o ho')).1 h1).le
    · exact ((hag _ _ (ne2 o ho') (ne1 o ho')).2 h1).ge
  have sub : F.image g ⊆ E := by
    intro z hz
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 hz
    exact (memE _).2 (hm o ((memF o).1 ho)).1
  have im : ∑ z ∈ F.image g, u z = ∑ o ∈ F, u (g o) := Finset.sum_image hinj
  have posE : ∀ z ∈ E, 0 < u z := fun z hz => hpos z fun e => hN (e ▸ (memE z).1 hz)
  change ∑ z ∈ F, u z < ∑ z ∈ E, u z
  have s1 : ∑ o ∈ F, u o ≤ ∑ o ∈ F, u (g o) := Finset.sum_le_sum hle
  have s2 : ∑ z ∈ F.image g, u z ≤ ∑ z ∈ E, u z :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun z hz _ => (posE z hz).le
  rcases h with ⟨o, ho, hlt⟩ | ⟨z, hz, hz'⟩
  · have s3 : ∑ o ∈ F, u o < ∑ o ∈ F, u (g o) :=
      Finset.sum_lt_sum hle
        ⟨o, (memF o).2 ho, (hag _ _ (ne2 o ho) (ne1 o ho)).1 hlt⟩
    linarith
  · have s3 : ∑ z ∈ F.image g, u z < ∑ z ∈ E, u z := by
      refine Finset.sum_lt_sum_of_subset sub ((memE z).2 hz) ?_ (posE z ((memE z).2 hz))
        fun w hw _ => (posE w hw).le
      intro h1
      obtain ⟨o, ho, e⟩ := Finset.mem_image.1 h1
      exact hz' ⟨o, (memF o).1 ho, e⟩
    linarith

end ties

section small
variable {A : Type*} {r : A → A → ℕ}

/-- One exchanged neighbour. -/
theorem beatsTies_insert {x p q : A} {T : Set A} (hq : q ∉ T) (h : r x q < r x p) :
    BeatsTies r x (insert q T) (insert p T) := by
  classical
  refine ⟨fun z => if z = p then q else z, ?_, ?_, Or.inl ⟨p, Set.mem_insert _ _, by simpa using h⟩⟩
  · rintro u hu v hv e
    by_cases h1 : u = p <;> by_cases h2 : v = p
    · rw [h1, h2]
    · simp only [h1, h2, ite_true, ite_false] at e
      rcases hv with hv | hv
      · exact absurd hv h2
      · exact absurd (e ▸ hv) hq
    · simp only [h1, h2, ite_true, ite_false] at e
      rcases hu with hu | hu
      · exact absurd hu h1
      · exact absurd (e ▸ hu) hq
    · simpa [h1, h2] using e
  · rintro o ho
    by_cases h1 : o = p
    · subst h1; simpa using h.le
    · rcases ho with ho | ho
      · exact absurd ho h1
      · simp [h1, ho]

theorem beatsTies_pair_aux {x a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) (h1 : r x c ≤ r x a)
    (h2 : r x d ≤ r x b) (h3 : r x c < r x a ∨ r x d < r x b) :
    BeatsTies r x {c, d} {a, b} := by
  classical
  refine ⟨fun z => if z = a then c else d, ?_, ?_, Or.inl ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl) e
    · rfl
    · simp [hab.symm, hcd] at e
    · simp [hab.symm, hcd.symm] at e
    · rfl
  · rintro o (rfl | rfl)
    · simpa using h1
    · simpa [hab.symm] using h2
  · rcases h3 with h3 | h3
    · exact ⟨a, by simp, by simpa using h3⟩
    · exact ⟨b, by simp, by simpa [hab.symm] using h3⟩

/-- Two exchanged neighbours. -/
theorem beatsTies_pair {x a b c d : A} (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : (r x c ≤ r x a ∧ r x d ≤ r x b) ∨ (r x c ≤ r x b ∧ r x d ≤ r x a))
    (h2 : r x c + r x d < r x a + r x b) : BeatsTies r x {c, d} {a, b} := by
  rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact beatsTies_pair_aux hab hcd h3 h4 (by omega)
  · rw [Set.pair_comm a b]
    exact beatsTies_pair_aux hab.symm hcd h3 h4 (by omega)

end small

/-! ### Neighbourhoods after a trade on the path -/

section path
variable {A : Type*} [DecidableEq A] {n : ℕ}

theorem nbhd_trade_left {V : Type*} {G : SimpleGraph V} {σ : V ≃ A} (x y : A) (h : x ≠ y) :
    nbhd G (trade σ x y) x =
      {z | (z = y ∧ y ∈ nbhd G σ x) ∨ (z ≠ x ∧ z ≠ y ∧ z ∈ nbhd G σ y)} := by
  ext z
  simp only [nbhd, trade, Set.mem_ofPred_eq, Equiv.symm_trans_apply, Equiv.symm_swap,
    Equiv.swap_apply_left]
  by_cases hx : z = x
  · subst hx; simp [h]
  by_cases hy : z = y
  · subst hy; simp [G.adj_comm]
  · simp [Equiv.swap_apply_of_ne_of_ne hx hy, hx, hy]

theorem trade_comm {V : Type*} {σ : V ≃ A} (x y : A) : trade σ x y = trade σ y x := by
  simp [trade, Equiv.swap_comm]

omit [DecidableEq A] in
theorem mem_old (σ : Fin n ≃ A) (i k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) σ (σ i) ↔ i.val + 1 = k.val ∨ k.val + 1 = i.val := by
  simp [nbhd, SimpleGraph.pathGraph_adj]

theorem mem_new_left (σ : Fin n ≃ A) {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) (trade σ (σ i) (σ j)) (σ i) ↔
      (k.val = j.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (k.val ≠ i.val ∧ k.val ≠ j.val ∧ (j.val + 1 = k.val ∨ k.val + 1 = j.val)) := by
  rw [nbhd_trade_left _ _ (fun e => h (σ.injective e))]
  simp only [Set.mem_ofPred_eq, mem_old, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff, ne_eq]

theorem mem_new_right (σ : Fin n ≃ A) {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    σ k ∈ nbhd (SimpleGraph.pathGraph n) (trade σ (σ i) (σ j)) (σ j) ↔
      (k.val = i.val ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∨
        (k.val ≠ i.val ∧ k.val ≠ j.val ∧ (i.val + 1 = k.val ∨ k.val + 1 = i.val)) := by
  rw [trade_comm, mem_new_left σ h.symm]
  constructor <;> rintro (h | h) <;> omega

end path

/-! ### The search over words in the letters 0, 1, 2 -/

/-- The place of the class `b` in the ranking of the class `a`: 0 is best. -/
def pos (a b : ℕ) : ℕ := (a + 4 - b) % 3

/-- Letters `x`, `y` at distance 1 or 2 with outer neighbours `p` (of `x`) and `q` (of `y`)
block. -/
def near (x y p q : ℕ) : Bool := decide (pos x q < pos x p) && decide (pos y p < pos y q)

/-- For the letter `a` the pair `n₁, n₂` is better than the pair `o₁, o₂`. -/
def better (a n₁ n₂ o₁ o₂ : ℕ) : Bool :=
  ((decide (pos a n₁ ≤ pos a o₁) && decide (pos a n₂ ≤ pos a o₂)) ||
    (decide (pos a n₁ ≤ pos a o₂) && decide (pos a n₂ ≤ pos a o₁))) &&
  decide (pos a n₁ + pos a n₂ < pos a o₁ + pos a o₂)

/-- A letter `t.1` with neighbours `t.2.1`, `t.2.2` and a far letter `b` with neighbours `c`, `z`
block. -/
def farPair (t : ℕ × ℕ × ℕ) (b c z : ℕ) : Bool :=
  better t.1 c z t.2.1 t.2.2 && better b t.2.1 t.2.2 c z

/-- What the search remembers of a word: its last five letters (the last one first), the letters
with their neighbours that are farther back, and the numbers of letters 0, 1 and 2, the last one
cut off at 6. -/
structure State where
  last : List ℕ
  far : List (ℕ × ℕ × ℕ)
  u : ℕ
  v : ℕ
  w : ℕ
  deriving DecidableEq

def newFar : List ℕ → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | _ :: _ :: d :: e :: f :: _, fr => if (e, f, d) ∈ fr then fr else (e, f, d) :: fr
  | _, fr => fr

/-- The new letter `z` completes a blocking pair. -/
def hit : List ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | b :: c :: d :: rest, fr, z => near c b d z ||
      (match rest with
        | e :: _ => near d b e z
        | [] => false) || fr.any fun t => farPair t b c z
  | _, _, _ => false

/-- The state after one more letter, `none` if there is a blocking pair or a letter too much. -/
def step (s : State) (z : ℕ) : Option State :=
  if (if z = 0 then s.u + 1 else s.u) ≤ 3 ∧ (if z = 1 then s.v + 1 else s.v) ≤ 3 ∧
      hit s.last (newFar s.last s.far) z = false then
    some ⟨(z :: s.last).take 5, newFar s.last s.far, if z = 0 then s.u + 1 else s.u,
      if z = 1 then s.v + 1 else s.v, if z = 2 then min 6 (s.w + 1) else s.w⟩
  else none

/-- No word without a blocking pair that continues the state `s` has three letters 0, three
letters 1 and at least six letters 2. A step that does not change the state is not followed. -/
def search : ℕ → State → Bool
  | 0, _ => false
  | k + 1, s => !(decide (s.u = 3) && decide (s.v = 3) && decide (s.w = 6)) &&
      [0, 1, 2].all fun z => match step s z with
        | none => true
        | some t => decide (t = s) || search k t

theorem search_start : search 30 ⟨[], [], 0, 0, 0⟩ = true := by decide +kernel

/-- The state after a list of letters. -/
def run : State → List ℕ → Option State
  | s, [] => some s
  | s, z :: t => match step s z with
    | none => none
    | some s' => run s' t

theorem search_run : ∀ (t : List ℕ), (∀ z ∈ t, z < 3) → ∀ (k : ℕ) (s : State),
    search k s = true → ∀ s', run s t = some s' → ¬ (s'.u = 3 ∧ s'.v = 3 ∧ s'.w = 6) := by
  intro t
  induction t with
  | nil =>
    intro _ k s h s' hs' hbad
    simp only [run, Option.some.injEq] at hs'
    subst hs'
    cases k with
    | zero => simp [search] at h
    | succ k => simp [search, hbad.1, hbad.2.1, hbad.2.2] at h
  | cons z t ih =>
    intro hz k s h s' hs'
    cases k with
    | zero => simp [search] at h
    | succ k =>
      have h1 := h
      simp only [search, Bool.and_eq_true, List.all_eq_true] at h1
      have h2 := h1.2 z (by have := hz z (by simp); interval_cases z <;> simp)
      simp only [run] at hs'
      cases e : step s z with
      | none => rw [e] at hs'; simp at hs'
      | some s₁ =>
        rw [e] at h2 hs'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h2 hs'
        have hz' : ∀ z ∈ t, z < 3 := fun a ha => hz a (List.mem_cons_of_mem _ ha)
        rcases h2 with h2 | h2
        · rw [h2] at hs'
          exact ih hz' (k + 1) s h s' hs'
        · exact ih hz' k s₁ h2 s' hs'

/-! ### Words as functions on the places -/

/-- Number of places before `L` with the letter `a`. -/
def cnt (g : ℕ → ℕ) (a L : ℕ) : ℕ := ((Finset.range L).filter fun i => g i = a).card

theorem cnt_succ (g : ℕ → ℕ) (a L : ℕ) :
    cnt g a (L + 1) = if g L = a then cnt g a L + 1 else cnt g a L := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_mono (g : ℕ → ℕ) (a : ℕ) {L M : ℕ} (h : L ≤ M) : cnt g a L ≤ cnt g a M := by
  unfold cnt
  apply Finset.card_le_card
  apply Finset.filter_subset_filter
  intro i hi
  simp only [Finset.mem_range] at hi ⊢
  omega

/-- The inner places `i < j` of the word `g` block. -/
def BlockedAt (g : ℕ → ℕ) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧
    ((j ≤ i + 2 ∧ near (g i) (g j) (g (i - 1)) (g (j + 1)) = true) ∨
      (i + 3 ≤ j ∧ farPair (g i, g (i - 1), g (i + 1)) (g j) (g (j - 1)) (g (j + 1)) = true))

/-- The state `s` describes the first `L` letters of `g`. -/
structure Inv (g : ℕ → ℕ) (L : ℕ) (s : State) : Prop where
  last : ∀ i, s.last[i]? = if i < 5 ∧ i < L then some (g (L - 1 - i)) else none
  far : ∀ t ∈ s.far, ∃ i, 1 ≤ i ∧ i + 5 ≤ L ∧ t = (g i, g (i - 1), g (i + 1))
  u : s.u = cnt g 0 L
  v : s.v = cnt g 1 L
  w : s.w = min 6 (cnt g 2 L)

theorem inv_start (g : ℕ → ℕ) : Inv g 0 ⟨[], [], 0, 0, 0⟩ :=
  ⟨by simp, by simp, by simp [cnt], by simp [cnt], by simp [cnt]⟩

theorem inv_newFar {g : ℕ → ℕ} {L : ℕ} {s : State} (h : Inv g L s) :
    ∀ t ∈ newFar s.last s.far, ∃ i, 1 ≤ i ∧ i + 4 ≤ L ∧ t = (g i, g (i - 1), g (i + 1)) := by
  intro t ht
  have old : t ∈ s.far → ∃ i, 1 ≤ i ∧ i + 4 ≤ L ∧ t = (g i, g (i - 1), g (i + 1)) := by
    intro h1
    obtain ⟨i, h2, h3, h4⟩ := h.far t h1
    exact ⟨i, h2, by omega, h4⟩
  have hl := h.last
  revert ht hl
  generalize s.last = l
  match l with
  | [] => intro ht _; exact old ht
  | [_] => intro ht _; exact old ht
  | [_, _] => intro ht _; exact old ht
  | [_, _, _] => intro ht _; exact old ht
  | [_, _, _, _] => intro ht _; exact old ht
  | b :: c :: d :: e :: f :: rest =>
    intro ht hl
    simp only [newFar] at ht
    split_ifs at ht with h1
    · exact old ht
    · rcases List.mem_cons.1 ht with h2 | h2
      · have h3 := hl 3
        have h4 := hl 4
        have h5 := hl 2
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h3 h4 h5
        by_cases hL : 4 < L
        · rw [ite_eq_left (by omega)] at h3 h4 h5
          simp only [Option.some.injEq] at h3 h4 h5
          refine ⟨L - 4, by omega, by omega, ?_⟩
          rw [h2, h3, h4, h5, show L - 1 - 3 = L - 4 by omega, show L - 1 - 4 = L - 4 - 1 by omega,
            show L - 1 - 2 = L - 4 + 1 by omega]
        · rw [ite_eq_right (by omega)] at h4
          simp at h4
      · exact old h2

theorem step_none {g : ℕ → ℕ} {L : ℕ} {s : State} (h : Inv g L s) (hs : step s (g L) = none) :
    3 < cnt g 0 (L + 1) ∨ 3 < cnt g 1 (L + 1) ∨ ∃ i j, j + 1 = L ∧ BlockedAt g i j := by
  have h0 : ¬ ((if g L = 0 then s.u + 1 else s.u) ≤ 3 ∧ (if g L = 1 then s.v + 1 else s.v) ≤ 3 ∧
      hit s.last (newFar s.last s.far) (g L) = false) := by
    intro h1
    unfold step at hs
    rw [ite_eq_left h1] at hs
    simp at hs
  rw [cnt_succ, cnt_succ, ← h.u, ← h.v]
  by_cases h1 : (if g L = 0 then s.u + 1 else s.u) ≤ 3
  swap
  · left; omega
  by_cases h2 : (if g L = 1 then s.v + 1 else s.v) ≤ 3
  swap
  · right; left; omega
  right; right
  have h3 : hit s.last (newFar s.last s.far) (g L) = true := by
    by_contra h4
    exact h0 ⟨h1, h2, by simpa using h4⟩
  have hf := inv_newFar h
  have hl := h.last
  revert h3 hl hf
  generalize newFar s.last s.far = fr
  generalize s.last = l
  match l with
  | [] => intro h3; simp [hit] at h3
  | [_] => intro h3; simp [hit] at h3
  | [_, _] => intro h3; simp [hit] at h3
  | b :: c :: d :: rest =>
    intro h3 hf hl
    have l0 := hl 0
    have l1 := hl 1
    have l2 := hl 2
    have l3 := hl 3
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at l0 l1 l2 l3
    have hL : 2 < L := by
      by_contra h4
      rw [ite_eq_right (by omega)] at l2
      simp at l2
    rw [ite_eq_left (by omega)] at l0 l1 l2
    simp only [Option.some.injEq] at l0 l1 l2
    simp only [hit, Bool.or_eq_true, List.any_eq_true] at h3
    rcases h3 with (h3 | h3) | ⟨t, ht, h3⟩
    · refine ⟨L - 2, L - 1, by omega, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
      rw [l0, l1, l2] at h3
      rw [show L - 2 - 1 = L - 1 - 2 by omega, show L - 1 + 1 = L by omega,
        show L - 2 = L - 1 - 1 by omega]
      exact h3
    · match rest with
      | [] => simp at h3
      | e :: rest' =>
        simp only [List.getElem?_cons_zero] at l3 h3
        have hL' : 3 < L := by
          by_contra h4
          rw [ite_eq_right (by omega)] at l3
          simp at l3
        rw [ite_eq_left (by omega)] at l3
        simp only [Option.some.injEq] at l3
        refine ⟨L - 3, L - 1, by omega, by omega, by omega, Or.inl ⟨by omega, ?_⟩⟩
        rw [l0, l2, l3] at h3
        rw [show L - 3 - 1 = L - 1 - 3 by omega, show L - 1 + 1 = L by omega,
          show L - 3 = L - 1 - 2 by omega]
        exact h3
    · obtain ⟨i, i1, i2, rfl⟩ := hf t ht
      refine ⟨i, L - 1, by omega, i1, by omega, Or.inr ⟨by omega, ?_⟩⟩
      rw [l0, l1] at h3
      rw [show L - 1 + 1 = L by omega]
      exact h3

theorem step_some {g : ℕ → ℕ} {L : ℕ} {s s' : State} (h : Inv g L s)
    (hs : step s (g L) = some s') : Inv g (L + 1) s' := by
  have h0 : (if g L = 0 then s.u + 1 else s.u) ≤ 3 ∧ (if g L = 1 then s.v + 1 else s.v) ≤ 3 ∧
      hit s.last (newFar s.last s.far) (g L) = false := by
    by_contra h1
    unfold step at hs
    rw [ite_eq_right h1] at hs
    simp at hs
  unfold step at hs
  rw [ite_eq_left h0] at hs
  simp only [Option.some.injEq] at hs
  subst hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [List.getElem?_take]
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem?_cons_succ, h.last]
      by_cases h1 : i + 1 < 5
      · by_cases h2 : i < L
        · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega)]
          congr 2; omega
        · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro t ht
    obtain ⟨i, h1, h2, h3⟩ := inv_newFar h t ht
    exact ⟨i, h1, by omega, h3⟩
  · simp only [cnt_succ, h.u]
  · simp only [cnt_succ, h.v]
  · simp only [cnt_succ, h.w]
    split_ifs <;> omega

theorem run_word (g : ℕ → ℕ) : ∀ (M L : ℕ) (s : State), Inv g L s →
    (run s ((List.range' L M).map g) = none →
      3 < cnt g 0 (L + M) ∨ 3 < cnt g 1 (L + M) ∨ ∃ i j, j + 1 < L + M ∧ BlockedAt g i j) ∧
    ∀ s', run s ((List.range' L M).map g) = some s' → Inv g (L + M) s' := by
  intro M
  induction M with
  | zero =>
    intro L s h
    refine ⟨by simp [run], ?_⟩
    intro s' hs'
    simp only [List.range'_zero, List.map_nil, run, Option.some.injEq] at hs'
    subst hs'
    exact h
  | succ M ih =>
    intro L s h
    simp only [List.range'_succ, List.map_cons, run]
    cases e : step s (g L) with
    | none =>
      refine ⟨fun _ => ?_, by simp⟩
      rcases step_none h e with h1 | h1 | ⟨i, j, h1, h2⟩
      · left; exact h1.trans_le (cnt_mono g 0 (by omega))
      · right; left; exact h1.trans_le (cnt_mono g 1 (by omega))
      · right; right; exact ⟨i, j, by omega, h2⟩
    | some s₁ =>
      have := ih (L + 1) s₁ (step_some h e)
      rw [show L + 1 + M = L + (M + 1) by omega] at this
      exact this

/-- Every word with three letters 0, three letters 1 and at least six letters 2 has two inner
places that block. -/
theorem word_blocked (g : ℕ → ℕ) (n : ℕ) (hg : ∀ i, g i < 3) (h0 : cnt g 0 n = 3)
    (h1 : cnt g 1 n = 3) (h2 : 6 ≤ cnt g 2 n) : ∃ i j, j + 1 < n ∧ BlockedAt g i j := by
  obtain ⟨r1, r2⟩ := run_word g n 0 _ (inv_start g)
  rw [Nat.zero_add] at r1 r2
  cases e : run ⟨[], [], 0, 0, 0⟩ ((List.range' 0 n).map g) with
  | none =>
    rcases r1 e with h | h | h
    · omega
    · omega
    · exact h
  | some s =>
    have h3 := r2 s e
    exfalso
    refine search_run _ ?_ 30 _ search_start s e ⟨?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hz
      exact hg i
    · rw [h3.u, h0]
    · rw [h3.v, h1]
    · rw [h3.w]; omega

/-! ### From words to agents -/

/-- The rankings of the classes, `0` for U, `1` for V, `2` for W: U ranks V > U > W, V ranks
W > V > U, W ranks U > W > V. The entry in row `a`, column `b` is the place of `b` for `a`. -/
def classRank : Fin 3 → Fin 3 → ℕ := ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]

theorem classRank_eq_pos : ∀ a b : Fin 3, classRank a b = pos a.val b.val := by decide +kernel

theorem better_spec {a n₁ n₂ o₁ o₂ : ℕ} (h : better a n₁ n₂ o₁ o₂ = true) :
    ((pos a n₁ ≤ pos a o₁ ∧ pos a n₂ ≤ pos a o₂) ∨ (pos a n₁ ≤ pos a o₂ ∧ pos a n₂ ≤ pos a o₁)) ∧
      pos a n₁ + pos a n₂ < pos a o₁ + pos a o₂ := by
  simpa [better] using h

/-- Three classes U, V, W with |U| = |V| = 3 and |W| at least 6: in every order of the path two
agents block. -/
theorem three_class_no_stable_order {A : Type*} [Fintype A] [DecidableEq A] (cl : A → Fin 3)
    (hU : (Finset.univ.filter fun x => cl x = 0).card = 3)
    (hV : (Finset.univ.filter fun x => cl x = 1).card = 3)
    (hW : 6 ≤ (Finset.univ.filter fun x => cl x = 2).card) {n : ℕ} (σ : Fin n ≃ A) :
    ∃ x y, BlocksTies (fun x z => classRank (cl x) (cl z)) (SimpleGraph.pathGraph n) σ x y := by
  let g : ℕ → ℕ := fun i => if h : i < n then (cl (σ ⟨i, h⟩)).val else 0
  have hg : ∀ i, g i < 3 := by
    intro i; simp only [g]; split_ifs <;> omega
  have gval : ∀ i (h : i < n), g i = (cl (σ ⟨i, h⟩)).val := by
    intro i h; simp only [g, dite_eq_left h]
  have hcnt : ∀ a : Fin 3, cnt g a.val n = (Finset.univ.filter fun x => cl x = a).card := by
    intro a
    symm
    unfold cnt
    refine Finset.card_bij (fun x _ => (σ.symm x).val) ?_ ?_ ?_
    · intro x hx
      have := (Finset.mem_filter.1 hx).2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (σ.symm x).isLt, ?_⟩
      rw [gval _ (σ.symm x).isLt]; simp [this]
    · intro x _ y _ e
      exact σ.symm.injective (Fin.ext e)
    · intro i hi
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hi
      have h3 := Finset.mem_range.1 h1
      rw [gval i h3] at h2
      exact ⟨σ ⟨i, h3⟩, by simp [Fin.ext h2], by simp⟩
  obtain ⟨i, j, hj, hi, hij, hb⟩ := word_blocked g n hg ((hcnt 0).trans hU) ((hcnt 1).trans hV)
    (hW.trans_eq (hcnt 2).symm)
  have rk : ∀ a b (ha : a < n) (hb : b < n),
      classRank (cl (σ ⟨a, ha⟩)) (cl (σ ⟨b, hb⟩)) = pos (g a) (g b) := by
    intro a b ha hb; rw [classRank_eq_pos, gval a ha, gval b hb]
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨j, by omega⟩ := by
    simp only [ne_eq, Fin.ext_iff]; omega
  refine ⟨σ ⟨i, by omega⟩, σ ⟨j, by omega⟩, fun e => hne (σ.injective e), ?_⟩
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- distance 1 or 2
    simp only [near, Bool.and_eq_true, decide_eq_true_eq] at h2
    obtain ⟨T, S, e1, e2, e3, e4, qT, pS⟩ : ∃ T S : Set A,
        nbhd (SimpleGraph.pathGraph n) σ (σ ⟨i, by omega⟩) =
          insert (σ ⟨i - 1, by omega⟩) T ∧
        nbhd (SimpleGraph.pathGraph n) (trade σ (σ ⟨i, by omega⟩) (σ ⟨j, by omega⟩))
          (σ ⟨i, by omega⟩) = insert (σ ⟨j + 1, hj⟩) T ∧
        nbhd (SimpleGraph.pathGraph n) σ (σ ⟨j, by omega⟩) = insert (σ ⟨j + 1, hj⟩) S ∧
        nbhd (SimpleGraph.pathGraph n) (trade σ (σ ⟨i, by omega⟩) (σ ⟨j, by omega⟩))
          (σ ⟨j, by omega⟩) = insert (σ ⟨i - 1, by omega⟩) S ∧
        σ ⟨j + 1, hj⟩ ∉ T ∧ σ ⟨i - 1, by omega⟩ ∉ S := by
      refine ⟨{σ ⟨i + 1, by omega⟩}, {σ ⟨j - 1, by omega⟩}, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        simp only [mem_new_left σ hne, Set.mem_insert_iff, Set.mem_singleton_iff,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      · ext z; obtain ⟨k, rfl⟩ := σ.surjective z
        simp only [mem_new_right σ hne, Set.mem_insert_iff, Set.mem_singleton_iff,
          EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
      all_goals
        simp only [Set.mem_singleton_iff, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    constructor
    · rw [e1, e2]
      apply beatsTies_insert qT
      simp only [rk]; exact h2.1
    · rw [e3, e4]
      apply beatsTies_insert pS
      simp only [rk]; exact h2.2
  · -- distance at least 3
    simp only [farPair, Bool.and_eq_true] at h2
    obtain ⟨b1, b2⟩ := h2
    have ox : nbhd (SimpleGraph.pathGraph n) σ (σ ⟨i, by omega⟩) =
        {σ ⟨i - 1, by omega⟩, σ ⟨i + 1, by omega⟩} := by
      ext z; obtain ⟨k, rfl⟩ := σ.surjective z
      simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    have oy : nbhd (SimpleGraph.pathGraph n) σ (σ ⟨j, by omega⟩) =
        {σ ⟨j - 1, by omega⟩, σ ⟨j + 1, hj⟩} := by
      ext z; obtain ⟨k, rfl⟩ := σ.surjective z
      simp only [mem_old, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    have nx : nbhd (SimpleGraph.pathGraph n) (trade σ (σ ⟨i, by omega⟩) (σ ⟨j, by omega⟩))
        (σ ⟨i, by omega⟩) = {σ ⟨j - 1, by omega⟩, σ ⟨j + 1, hj⟩} := by
      ext z; obtain ⟨k, rfl⟩ := σ.surjective z
      simp only [mem_new_left σ hne, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    have ny : nbhd (SimpleGraph.pathGraph n) (trade σ (σ ⟨i, by omega⟩) (σ ⟨j, by omega⟩))
        (σ ⟨j, by omega⟩) = {σ ⟨i - 1, by omega⟩, σ ⟨i + 1, by omega⟩} := by
      ext z; obtain ⟨k, rfl⟩ := σ.surjective z
      simp only [mem_new_right σ hne, Set.mem_insert_iff, Set.mem_singleton_iff,
        EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    have ni : σ ⟨i - 1, by omega⟩ ≠ σ ⟨i + 1, by omega⟩ := by
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    have nj : σ ⟨j - 1, by omega⟩ ≠ σ ⟨j + 1, hj⟩ := by
      simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq, Fin.ext_iff]; omega
    obtain ⟨c1, c2⟩ := better_spec b1
    obtain ⟨d1, d2⟩ := better_spec b2
    constructor
    · rw [ox, nx]
      apply beatsTies_pair ni nj
      · simp only [rk]; exact c1
      · simp only [rk]; exact c2
    · rw [oy, ny]
      apply beatsTies_pair nj ni
      · simp only [rk]; exact d1
      · simp only [rk]; exact d2

/-- The case |U| = |V| = 3, |W| = 6, twelve agents. -/
theorem three_class_no_stable_order_12 {A : Type*} [Fintype A] [DecidableEq A] (cl : A → Fin 3)
    (hU : (Finset.univ.filter fun x => cl x = 0).card = 3)
    (hV : (Finset.univ.filter fun x => cl x = 1).card = 3)
    (hW : (Finset.univ.filter fun x => cl x = 2).card = 6) (σ : Fin 12 ≃ A) :
    ∃ x y, BlocksTies (fun x z => classRank (cl x) (cl z)) (SimpleGraph.pathGraph 12) σ x y :=
  three_class_no_stable_order cl hU hV hW.ge σ

/-- The same in terms of utilities: in every order there are two agents `x`, `y` such that, for
every positive additive utility of `x` and every one of `y` that is constant on the classes and
respects the ranking of the classes, both have a larger sum of utilities after they trade
places. -/
theorem three_class_no_stable_utility {A : Type*} [Fintype A] [DecidableEq A] (cl : A → Fin 3)
    (hU : (Finset.univ.filter fun x => cl x = 0).card = 3)
    (hV : (Finset.univ.filter fun x => cl x = 1).card = 3)
    (hW : 6 ≤ (Finset.univ.filter fun x => cl x = 2).card) {n : ℕ} (σ : Fin n ≃ A) :
    ∃ x y, x ≠ y ∧
      (∀ u, Agrees (fun x z => classRank (cl x) (cl z)) x u →
        total u (nbhd (SimpleGraph.pathGraph n) σ x) <
          total u (nbhd (SimpleGraph.pathGraph n) (trade σ x y) x)) ∧
      ∀ u, Agrees (fun x z => classRank (cl x) (cl z)) y u →
        total u (nbhd (SimpleGraph.pathGraph n) σ y) <
          total u (nbhd (SimpleGraph.pathGraph n) (trade σ x y) y) := by
  obtain ⟨x, y, hne, h1, h2⟩ := three_class_no_stable_order cl hU hV hW σ
  exact ⟨x, y, hne, fun u hu => h1.total_lt (by simp [nbhd]) (by simp [nbhd]) hu,
    fun u hu => h2.total_lt (by simp [nbhd]) (by simp [nbhd]) hu⟩

end Rows

#print axioms Rows.beatsTies_iff_beats
#print axioms Rows.BeatsTies.total_lt
#print axioms Rows.word_blocked
#print axioms Rows.three_class_no_stable_order
#print axioms Rows.three_class_no_stable_order_12
#print axioms Rows.three_class_no_stable_utility
