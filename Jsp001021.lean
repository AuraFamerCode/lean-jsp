/-!
# JSP-001021 — transitive subtournaments

*Problem (catalog row JSP-001021):* how large a transitive subtournament must
every tournament of prescribed order contain?

Write `T(n)` for the least `k` such that every tournament on `n` vertices has a
transitive subtournament on `k` vertices. This file proves:

* `erdos_moser_lower` — `T(n) ≥ ⌊log₂ n⌋ + 1` for every `n ≥ 1`
  (the Erdős–Moser lower bound);
* `bound_attained_small` — for every `n` with `1 ≤ n ≤ 11` there is a tournament
  on `n` vertices whose transitive subtournaments all have at most
  `⌊log₂ n⌋ + 1` vertices;
* `T_exact_small` — hence `T(n) = ⌊log₂ n⌋ + 1` for every `n ≤ 11`.

Everything is checked by Lean's kernel and depends on no axioms beyond the two
standard ones (`propext`, `Quot.sound`). The exact value of `T(n)` for large `n`
is open: Erdős and Moser conjectured equality everywhere, and Reid–Parker
disproved that conjecture in 1970. Nothing here settles that question; see
`README.md`.
-/

namespace JSP001021

/-- A tournament on the vertex set `Fin n`: `beat i j = true` means that `i`
beats `j`. Only the two properties used below are recorded. -/
structure Tour (n : Nat) where
  /-- The edge orientation. -/
  beat : Fin n → Fin n → Bool
  /-- No vertex beats itself. -/
  irrefl : ∀ i, beat i i = false
  /-- Every pair of distinct vertices is decided. -/
  total : ∀ i j, i ≠ j → beat i j = true ∨ beat j i = true

variable {n : Nat}

/-- A transitive subtournament of `t`, written as a list in which every vertex
beats every vertex that comes after it. -/
def Chain (t : Tour n) (c : List (Fin n)) : Prop :=
  c.Pairwise (fun a b => t.beat a b = true)

theorem chain_cons {t : Tour n} {v : Fin n} {c : List (Fin n)}
    (hv : ∀ b ∈ c, t.beat v b = true) (hc : Chain t c) : Chain t (v :: c) :=
  List.pairwise_cons.mpr ⟨hv, hc⟩

theorem chain_append_sing {t : Tour n} {v : Fin n} {c : List (Fin n)}
    (hc : Chain t c) (hv : ∀ b ∈ c, t.beat b v = true) : Chain t (c ++ [v]) := by
  rw [Chain, List.pairwise_append]
  refine ⟨hc, List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩, ?_⟩
  intro a ha b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact hv a ha

/-- The vertices of a chain are pairwise distinct. -/
theorem chain_nodup {t : Tour n} {c : List (Fin n)} (h : Chain t c) : c.Nodup :=
  List.Pairwise.imp_of_mem
    (R := fun a b => t.beat a b = true) (S := fun a b => a ≠ b)
    (by
      intro a b _ _ hbeat heq
      subst heq
      rw [t.irrefl] at hbeat
      exact Bool.false_eq_true.mp hbeat)
    h

/-- Splitting a list by a Boolean predicate into the accepted and the rejected
part preserves the total number of elements. -/
theorem length_filter_add {α : Type} (f : α → Bool) :
    ∀ l : List α, (l.filter f).length + (l.filter (fun a => !f a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_add f l
    rw [List.filter_cons, List.filter_cons]
    cases h : f a <;> simp <;> omega

/-- Extract a pointwise statement from a `List.all` over `Fin n`. -/
theorem all_fin {n : Nat} {p : Fin n → Bool} (h : (List.finRange n).all p = true) :
    ∀ i : Fin n, p i = true :=
  fun i => (List.all_eq_true.mp h) i (List.mem_finRange i)

/-! ## The Erdős–Moser lower bound -/

/-- **The chain extension step.** Any list of at least `2 ^ k` distinct vertices
of a tournament contains a chain of `k + 1` vertices. -/
theorem exists_chain (k : Nat) :
    ∀ (n : Nat) (t : Tour n) (l : List (Fin n)), l.Nodup → 2 ^ k ≤ l.length →
      ∃ c : List (Fin n), c.length = k + 1 ∧ Chain t c ∧ ∀ a ∈ c, a ∈ l := by
  induction k with
  | zero =>
    intro n t l hnd hl
    have hne : l ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hl
      have hpos : 0 < 2 ^ 0 := Nat.pow_pos (n := 0) (by decide)
      omega
    obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨[v], rfl, ?_, ?_⟩
    · exact List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact List.mem_cons_self
  | succ k ih =>
    intro n t l hnd hl
    have hne : l ≠ [] := by
      intro hnil
      rw [hnil, List.length_nil] at hl
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (n := k + 1) (by decide)
      omega
    obtain ⟨v, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hvnotmem : v ∉ rest := (List.nodup_cons.mp hnd).1
    have hsum : (rest.filter (fun b => t.beat v b)).length +
        (rest.filter (fun b => !t.beat v b)).length = rest.length :=
      length_filter_add (fun b : Fin n => t.beat v b) rest
    have hl' : 2 * 2 ^ k ≤ rest.length + 1 := by
      have h1 : 2 ^ (k + 1) ≤ rest.length + 1 := by simpa using hl
      rwa [Nat.pow_succ, Nat.mul_comm] at h1
    have hcase : 2 ^ k ≤ (rest.filter (fun b => t.beat v b)).length ∨
        2 ^ k ≤ (rest.filter (fun b => !t.beat v b)).length := by omega
    rcases hcase with hcase | hcase
    · obtain ⟨c, hlen, hchain, hmem⟩ :=
        ih n t (rest.filter (fun b => t.beat v b))
          ((List.filter_sublist).nodup hnd') hcase
      refine ⟨v :: c, by simp [hlen], chain_cons ?_ hchain, ?_⟩
      · intro b hb
        exact (List.mem_filter.mp (hmem b hb)).2
      · intro b hb
        rcases List.mem_cons.mp hb with hbv | hb'
        · subst hbv
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem v (List.mem_filter.mp (hmem b hb')).1
    · obtain ⟨c, hlen, hchain, hmem⟩ :=
        ih n t (rest.filter (fun b => !t.beat v b))
          ((List.filter_sublist).nodup hnd') hcase
      refine ⟨c ++ [v], by simp [hlen], chain_append_sing hchain ?_, ?_⟩
      · intro b hb
        have hbq : b ∈ rest.filter (fun b => !t.beat v b) := hmem b hb
        have hnot : t.beat v b = false := by
          have := (List.mem_filter.mp hbq).2
          simpa using this
        have hbne : b ≠ v := fun heq => hvnotmem (heq ▸ (List.mem_filter.mp hbq).1)
        rcases t.total v b (fun heq => hbne heq.symm) with h1 | h1
        · rw [hnot] at h1
          exact absurd h1 (by simp)
        · exact h1
      · intro b hb
        rcases List.mem_append.mp hb with hb' | hb'
        · exact List.mem_cons_of_mem v (List.mem_filter.mp (hmem b hb')).1
        · rw [List.mem_singleton] at hb'
          subst hb'
          exact List.mem_cons_self

/-- **The Erdős–Moser lower bound.** Every tournament on `n ≥ 1` vertices has a
transitive subtournament with `⌊log₂ n⌋ + 1` vertices. -/
theorem erdos_moser_lower {n : Nat} (t : Tour n) (hn : n ≠ 0) :
    ∃ c : List (Fin n), c.Nodup ∧ c.length = Nat.log2 n + 1 ∧ Chain t c := by
  have hpow : 2 ^ Nat.log2 n ≤ n := (Nat.le_log2 hn).mp (Nat.le_refl _)
  obtain ⟨c, hlen, hchain, _⟩ :=
    exists_chain (Nat.log2 n) n t (List.finRange n) (List.nodup_finRange n)
      (by simpa using hpow)
  exact ⟨c, chain_nodup hchain, hlen, hchain⟩

/-! ## Bit-mask tables

A tournament is described by a list of bit masks: entry `i` of the list is the set
of vertices that `i` beats. `ofRows` turns such a table into a `Tour n`, and the
two side conditions are checked by `decide`.
-/

/-- The orientation a bit-mask table prescribes for the pair `(i, j)`. -/
def tblGet (rows : List Nat) (i j : Nat) : Bool :=
  (rows.getD i 0).testBit j

/-- Build a tournament from a bit-mask table, given loop-freeness and totality. -/
def ofRows (n : Nat) (rows : List Nat)
    (hirr : (List.finRange n).all (fun i => !(tblGet rows i.val i.val)) = true)
    (htot : (List.finRange n).all (fun i => (List.finRange n).all (fun j =>
      if i = j then true else (tblGet rows i.val j.val || tblGet rows j.val i.val))) = true) :
    Tour n where
  beat i j := tblGet rows i.val j.val
  irrefl i := Eq.mp (Bool.not_eq_true' (tblGet rows i.val i.val)) (all_fin hirr i)
  total i j hij := by
    have h1 := all_fin htot i
    have h2 := (List.all_eq_true.mp h1) j (List.mem_finRange j)
    rw [if_neg hij] at h2
    exact Eq.mp (Bool.or_eq_true (tblGet rows i.val j.val) (tblGet rows j.val i.val)) h2

/-! ## A pruned chain check

`noChainAux t cands k` tests whether the vertices in `cands` hold no chain of
`k + 1` vertices. It prunes: after choosing the first vertex `a` of a putative
chain, only vertices that `a` beats can follow, so the candidate list shrinks fast.
-/

/-- Does the candidate list `cands` contain no chain of `k + 1` vertices? -/
def noChainAux (t : Tour n) (cands : List (Fin n)) (k : Nat) : Bool :=
  match k with
  | 0 => cands.isEmpty
  | k + 1 => cands.all (fun a => noChainAux t (cands.filter (t.beat a)) k)

/-- `noChainAux` is correct: it rules out exactly chains longer than `k`. -/
theorem noChainAux_spec (t : Tour n) (k : Nat) :
    ∀ (cands : List (Fin n)), noChainAux t cands k = true →
      ∀ c : List (Fin n), Chain t c → (∀ a ∈ c, a ∈ cands) → c.length ≤ k := by
  induction k with
  | zero =>
    intro cands h c hc hmem
    have hnil : cands = [] := List.isEmpty_iff.mp h
    match c with
    | [] => simp
    | a :: rest => exact absurd (hmem a List.mem_cons_self) (by simp [hnil])
  | succ k ih =>
    intro cands h c hc hmem
    match c with
    | [] => simp
    | a :: rest =>
      have h' : (cands.all (fun a => noChainAux t (cands.filter (t.beat a)) k)) = true := h
      have hsub : noChainAux t (cands.filter (t.beat a)) k = true :=
        (List.all_eq_true.mp h') a (hmem a List.mem_cons_self)
      have hcons := List.pairwise_cons.mp hc
      have hmem' : ∀ b ∈ rest, b ∈ cands.filter (t.beat a) := fun b hb =>
        List.mem_filter.mpr ⟨hmem b (List.mem_cons_of_mem a hb), hcons.1 b hb⟩
      have := ih (cands.filter (t.beat a)) hsub rest hcons.2 hmem'
      simp only [List.length_cons]
      omega

/-! ## Two explicit tournaments -/

/-- Seven vertices, no chain of four. -/
def t7 : Tour 7 := ofRows 7 [42, 112, 67, 22, 37, 76, 25] (by decide) (by decide)

/-- Eleven vertices, no chain of five. -/
def t11 : Tour 11 :=
  ofRows 11 [666, 220, 1193, 1872, 420, 331, 533, 1640, 1223, 1334, 115]
    (by decide) (by decide)

/-- The three-cycle: `0` beats `1` beats `2` beats `0`. -/
def t3 : Tour 3 := ofRows 3 [2, 4, 1] (by decide) (by decide)

/-- The single-vertex and two-vertex tournaments. -/
def t1 : Tour 1 := ofRows 1 [0] (by decide) (by decide)

def t2 : Tour 2 := ofRows 2 [2, 0] (by decide) (by decide)

theorem t1_bound : noChainAux t1 (List.finRange 1) 1 = true := by decide

theorem t2_bound : noChainAux t2 (List.finRange 2) 2 = true := by decide

theorem t3_bound : noChainAux t3 (List.finRange 3) 2 = true := by decide

theorem t7_bound : noChainAux t7 (List.finRange 7) 3 = true := by decide

theorem t11_bound : noChainAux t11 (List.finRange 11) 4 = true := by decide

theorem t1_chain_le (c : List (Fin 1)) (h : Chain t1 c) : c.length ≤ 1 :=
  noChainAux_spec t1 1 (List.finRange 1) t1_bound c h (fun i _ => List.mem_finRange i)

theorem t2_chain_le (c : List (Fin 2)) (h : Chain t2 c) : c.length ≤ 2 :=
  noChainAux_spec t2 2 (List.finRange 2) t2_bound c h (fun i _ => List.mem_finRange i)

theorem t3_chain_le (c : List (Fin 3)) (h : Chain t3 c) : c.length ≤ 2 :=
  noChainAux_spec t3 2 (List.finRange 3) t3_bound c h (fun i _ => List.mem_finRange i)

theorem t7_chain_le (c : List (Fin 7)) (h : Chain t7 c) : c.length ≤ 3 :=
  noChainAux_spec t7 3 (List.finRange 7) t7_bound c h (fun i _ => List.mem_finRange i)

theorem t11_chain_le (c : List (Fin 11)) (h : Chain t11 c) : c.length ≤ 4 :=
  noChainAux_spec t11 4 (List.finRange 11) t11_bound c h (fun i _ => List.mem_finRange i)

/-! ## Restricting a tournament to its first vertices -/

/-- The embedding of `Fin m` into `Fin n` for `m ≤ n`. -/
def incl (m n : Nat) (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt hm⟩

theorem incl_inj {m n : Nat} (hm : m ≤ n) {i j : Fin m}
    (h : incl m n hm i = incl m n hm j) : i = j :=
  Fin.ext (by simpa [incl] using congrArg Fin.val h)

/-- The sub-tournament on the first `m` vertices. -/
def restrict (t : Tour n) (m : Nat) (hm : m ≤ n) : Tour m where
  beat i j := t.beat (incl m n hm i) (incl m n hm j)
  irrefl i := t.irrefl _
  total _ _ hij := t.total _ _ (fun heq => hij (incl_inj hm heq))

/-- A chain of a sub-tournament is a chain of the ambient tournament. -/
theorem restrict_chain (t : Tour n) (m : Nat) (hm : m ≤ n) (c : List (Fin m))
    (h : Chain (restrict t m hm) c) : Chain t (c.map (incl m n hm)) :=
  List.Pairwise.map (incl m n hm) (fun _ _ hab => hab) h

/-- Chain bounds pass to sub-tournaments. -/
theorem restrict_chain_le (t : Tour n) (m : Nat) (hm : m ≤ n) (k : Nat)
    (h : ∀ c : List (Fin n), Chain t c → c.length ≤ k) :
    ∀ c : List (Fin m), Chain (restrict t m hm) c → c.length ≤ k := by
  intro c hc
  have h1 := h _ (restrict_chain t m hm c hc)
  simpa using h1

/-! ## The exact values for `n ≤ 11` -/

/-- **`T(n)` is attained for `n ≤ 11`.** For every `n` with `1 ≤ n ≤ 11` there is a
tournament on `n` vertices whose transitive subtournaments all have at most
`⌊log₂ n⌋ + 1` vertices. Together with `erdos_moser_lower` this pins `T(n)`. -/
theorem bound_attained_small {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 11) :
    ∃ T : Tour n, ∀ c : List (Fin n), Chain T c → c.length ≤ Nat.log2 n + 1 := by
  match n with
  | 0 => exact absurd h1 (by decide)
  | 1 => exact ⟨t1, fun c hc => by
      simpa [show Nat.log2 1 = 0 from by decide] using t1_chain_le c hc⟩
  | 2 => exact ⟨t2, fun c hc => by
      simpa [show Nat.log2 2 = 1 from by decide] using t2_chain_le c hc⟩
  | 3 => exact ⟨t3, fun c hc => by
      simpa [show Nat.log2 3 = 1 from by decide] using t3_chain_le c hc⟩
  | 4 => exact ⟨restrict t7 4 (by decide), fun c hc => by
      simpa [show Nat.log2 4 = 2 from by decide] using
        restrict_chain_le t7 4 (by decide) 3 t7_chain_le c hc⟩
  | 5 => exact ⟨restrict t7 5 (by decide), fun c hc => by
      simpa [show Nat.log2 5 = 2 from by decide] using
        restrict_chain_le t7 5 (by decide) 3 t7_chain_le c hc⟩
  | 6 => exact ⟨restrict t7 6 (by decide), fun c hc => by
      simpa [show Nat.log2 6 = 2 from by decide] using
        restrict_chain_le t7 6 (by decide) 3 t7_chain_le c hc⟩
  | 7 => exact ⟨t7, fun c hc => by
      simpa [show Nat.log2 7 = 2 from by decide] using t7_chain_le c hc⟩
  | 8 => exact ⟨restrict t11 8 (by decide), fun c hc => by
      simpa [show Nat.log2 8 = 3 from by decide] using
        restrict_chain_le t11 8 (by decide) 4 t11_chain_le c hc⟩
  | 9 => exact ⟨restrict t11 9 (by decide), fun c hc => by
      simpa [show Nat.log2 9 = 3 from by decide] using
        restrict_chain_le t11 9 (by decide) 4 t11_chain_le c hc⟩
  | 10 => exact ⟨restrict t11 10 (by decide), fun c hc => by
      simpa [show Nat.log2 10 = 3 from by decide] using
        restrict_chain_le t11 10 (by decide) 4 t11_chain_le c hc⟩
  | 11 => exact ⟨t11, fun c hc => by
      simpa [show Nat.log2 11 = 3 from by decide] using t11_chain_le c hc⟩
  | k + 12 => exact absurd h2 (by omega)

/-- **`T(n) = ⌊log₂ n⌋ + 1` for every `n ≤ 11`.** The witnesses of
`bound_attained_small` also contain a chain of the full guaranteed size, so the
largest transitive subtournament of those tournaments has exactly that size. -/
theorem T_exact_small {n : Nat} (h1 : 1 ≤ n) (h2 : n ≤ 11) :
    ∃ T : Tour n, (∃ c : List (Fin n), Chain T c ∧ c.length = Nat.log2 n + 1) ∧
      ∀ c : List (Fin n), Chain T c → c.length ≤ Nat.log2 n + 1 := by
  obtain ⟨T, hT⟩ := bound_attained_small h1 h2
  obtain ⟨c, _, hlen, hchain⟩ := erdos_moser_lower T (by omega)
  exact ⟨T, ⟨c, hchain, hlen⟩, hT⟩

/-! ## The counting half of Erdős–Moser

`erdos_moser_lower` shows that `2 ^ k` vertices force a chain of `k + 1`. The
theorem below is the converse direction: a tournament whose chains are all short
cannot have many vertices. Together they pin the guarantee. -/

/-- **Order bound, list form.** If every chain drawn from `l` has at most `k`
vertices, then `l` has at most `2 ^ k - 1` vertices. -/
theorem length_le_of_chain_bound (k : Nat) :
    ∀ (n : Nat) (t : Tour n) (l : List (Fin n)), l.Nodup →
      (∀ c : List (Fin n), Chain t c → (∀ a ∈ c, a ∈ l) → c.length ≤ k) →
      l.length + 1 ≤ 2 ^ k := by
  induction k with
  | zero =>
    intro n t l hnd h
    match l with
    | [] => simp
    | a :: rest =>
      have hc : Chain t [a] := List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩
      have hmem : ∀ b ∈ [a], b ∈ a :: rest := by
        intro b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact List.mem_cons_self
      have := h [a] hc hmem
      simp at this
  | succ k ih =>
    intro n t l hnd h
    cases l with
    | nil =>
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (n := k + 1) (by decide)
      exact Nat.succ_le_of_lt hpos
    | cons v rest =>
      have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hP : (rest.filter (fun b => t.beat v b)).length + 1 ≤ 2 ^ k := by
        refine ih n t (rest.filter (fun b => t.beat v b))
          ((List.filter_sublist).nodup hnd') ?_
        intro c hc hmem
        have hc' : Chain t (v :: c) :=
          chain_cons (fun b hb => (List.mem_filter.mp (hmem b hb)).2) hc
        have hmem' : ∀ a ∈ v :: c, a ∈ v :: rest := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem v (List.mem_filter.mp (hmem a ha)).1
        have := h (v :: c) hc' hmem'
        simp only [List.length_cons] at this
        omega
      have hQ : (rest.filter (fun b => !t.beat v b)).length + 1 ≤ 2 ^ k := by
        refine ih n t (rest.filter (fun b => !t.beat v b))
          ((List.filter_sublist).nodup hnd') ?_
        intro c hc hmem
        have hc' : Chain t (c ++ [v]) :=
          chain_append_sing hc (fun b hb => by
            have hbq : b ∈ rest.filter (fun b => !t.beat v b) := hmem b hb
            have hnot : t.beat v b = false := by
              have := (List.mem_filter.mp hbq).2
              simpa using this
            have hbne : b ≠ v := fun heq => (List.nodup_cons.mp hnd).1 (heq ▸ (List.mem_filter.mp hbq).1)
            rcases t.total v b (fun heq => hbne heq.symm) with h1 | h1
            · rw [hnot] at h1
              exact absurd h1 (by simp)
            · exact h1)
        have hmem' : ∀ a ∈ c ++ [v], a ∈ v :: rest := by
          intro a ha
          rcases List.mem_append.mp ha with ha' | ha'
          · exact List.mem_cons_of_mem v (List.mem_filter.mp (hmem a ha')).1
          · rw [List.mem_singleton] at ha'
            subst ha'
            exact List.mem_cons_self
        have := h (c ++ [v]) hc' hmem'
        rw [List.length_append, List.length_singleton] at this
        omega
      have hsum : (rest.filter (fun b => t.beat v b)).length +
          (rest.filter (fun b => !t.beat v b)).length = rest.length :=
        length_filter_add (fun b : Fin n => t.beat v b) rest
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_comm]
        omega
      simp only [List.length_cons]
      omega

/-- **Order bound for tournaments.** A tournament with no chain longer than `k`
vertices has at most `2 ^ k - 1` vertices: the counting half of Erdős–Moser. -/
theorem order_bound {n : Nat} (t : Tour n) (k : Nat)
    (h : ∀ c : List (Fin n), Chain t c → c.length ≤ k) : n + 1 ≤ 2 ^ k := by
  have := length_le_of_chain_bound k n t (List.finRange n) (List.nodup_finRange n)
    (fun c hc _ => h c hc)
  simpa using this

end JSP001021

#print axioms JSP001021.order_bound
#print axioms JSP001021.length_le_of_chain_bound


#print axioms JSP001021.exists_chain
#print axioms JSP001021.erdos_moser_lower
#print axioms JSP001021.noChainAux_spec
#print axioms JSP001021.t11_chain_le
#print axioms JSP001021.bound_attained_small
#print axioms JSP001021.T_exact_small

#print axioms JSP001021.t1_chain_le
#print axioms JSP001021.t7_chain_le
#print axioms JSP001021.restrict_chain
#print axioms JSP001021.restrict_chain_le
#print axioms JSP001021.ofRows
