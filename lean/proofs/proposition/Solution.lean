import Mathlib
import Target

theorem gdz (l : List ℕ) (i : ℕ) (h : i < l.length) : l.getD i 0 = l[i] := List.getD_eq_getElem _ _ h

theorem sub1 (a : ℕ) (l : List ℕ) : [a].Sublist l ↔ ∃ i, i < l.length ∧ l.getD i 0 = a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨t, ht, -⟩)
      · obtain ⟨i, hi, hv⟩ := ih.mp h
        exact ⟨i + 1, by simpa using hi, by simpa using hv⟩
      · simp only [List.cons.injEq] at ht
        exact ⟨0, by simp, by simp [ht.1]⟩
    · rintro ⟨i, hi, hv⟩
      cases i with
      | zero =>
        right
        simp at hv
        exact ⟨[a].tail, by simp [hv], by simp⟩
      | succ i =>
        left
        apply ih.mpr
        exact ⟨i, by simpa using hi, by simpa using hv⟩

theorem sub2 (a b : ℕ) (l : List ℕ) : [a, b].Sublist l ↔
    ∃ i j, i < j ∧ j < l.length ∧ l.getD i 0 = a ∧ l.getD j 0 = b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨t, ht, hts⟩)
      · obtain ⟨i, j, hij, hj, hv, hw⟩ := ih.mp h
        exact ⟨i + 1, j + 1, by omega, by simpa using hj, by simpa using hv, by simpa using hw⟩
      · simp only [List.cons.injEq] at ht
        obtain ⟨hxa, ht⟩ := ht
        subst ht
        obtain ⟨j, hj, hv⟩ := (sub1 b xs).mp hts
        exact ⟨0, j + 1, by omega, by simpa using hj, by simp [hxa], by simpa using hv⟩
    · rintro ⟨i, j, hij, hj, hv, hw⟩
      cases i with
      | succ i =>
        left
        cases j with
        | zero => omega
        | succ j =>
          exact ih.mpr ⟨i, j, by omega, by simpa using hj, by simpa using hv, by simpa using hw⟩
      | zero =>
        right
        simp at hv
        refine ⟨[b], by simp [hv], ?_⟩
        apply (sub1 b xs).mpr
        cases j with
        | zero => omega
        | succ j => exact ⟨j, by simpa using hj, by simpa using hw⟩

theorem sub3 (a b c : ℕ) (l : List ℕ) : [a, b, c].Sublist l ↔
    ∃ i j k, i < j ∧ j < k ∧ k < l.length ∧ l.getD i 0 = a ∧ l.getD j 0 = b ∧ l.getD k 0 = c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨t, ht, hts⟩)
      · obtain ⟨i, j, k, h1, h2, h3, ha, hb, hc⟩ := ih.mp h
        exact ⟨i+1, j+1, k+1, by omega, by omega, by simpa using h3, by simpa using ha,
          by simpa using hb, by simpa using hc⟩
      · simp only [List.cons.injEq] at ht
        obtain ⟨hxa, ht⟩ := ht
        subst ht
        obtain ⟨j, k, hjk, hk, hb, hc⟩ := (sub2 b c xs).mp hts
        exact ⟨0, j+1, k+1, by omega, by omega, by simpa using hk, by simp [hxa],
          by simpa using hb, by simpa using hc⟩
    · rintro ⟨i, j, k, h1, h2, h3, ha, hb, hc⟩
      cases i with
      | succ i =>
        left
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ih.mpr ⟨i, j, k, by omega, by omega, by simpa using h3, by simpa using ha,
          by simpa using hb, by simpa using hc⟩
      | zero =>
        right
        simp at ha
        refine ⟨[b, c], by simp [ha], ?_⟩
        apply (sub2 b c xs).mpr
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact ⟨j, k, by omega, by simpa using h3, by simpa using hb, by simpa using hc⟩

theorem sub4 (a b c d : ℕ) (l : List ℕ) : [a, b, c, d].Sublist l ↔
    ∃ i j k m, i < j ∧ j < k ∧ k < m ∧ m < l.length ∧
      l.getD i 0 = a ∧ l.getD j 0 = b ∧ l.getD k 0 = c ∧ l.getD m 0 = d := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨t, ht, hts⟩)
      · obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc, hd⟩ := ih.mp h
        exact ⟨i+1, j+1, k+1, m+1, by omega, by omega, by omega, by simpa using h4,
          by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hd⟩
      · simp only [List.cons.injEq] at ht
        obtain ⟨hxa, ht⟩ := ht
        subst ht
        obtain ⟨j, k, m, h1, h2, h3, hb, hc, hd⟩ := (sub3 b c d xs).mp hts
        exact ⟨0, j+1, k+1, m+1, by omega, by omega, by omega, by simpa using h3, by simp [hxa],
          by simpa using hb, by simpa using hc, by simpa using hd⟩
    · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc, hd⟩
      cases i with
      | succ i =>
        left
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact ih.mpr ⟨i, j, k, m, by omega, by omega, by omega, by simpa using h4,
          by simpa using ha, by simpa using hb, by simpa using hc, by simpa using hd⟩
      | zero =>
        right
        simp at ha
        refine ⟨[b, c, d], by simp [ha], ?_⟩
        apply (sub3 b c d xs).mpr
        obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact ⟨j, k, m, by omega, by omega, by simpa using h4, by simpa using hb,
          by simpa using hc, by simpa using hd⟩

open EggeFishburn3214123

theorem vals4 (f : ℕ → ℕ)
    (hf : ∀ r, 1 ≤ r → r < 4 → f r < f (r + 1)) : f 1 < f 2 ∧ f 2 < f 3 ∧ f 3 < f 4 := by
  refine ⟨hf 1 (by omega) (by omega), hf 2 (by omega) (by omega), hf 3 (by omega) (by omega)⟩

theorem mkval {a b c d : ℕ} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ∃ f : ℕ → ℕ, (∀ r, 1 ≤ r → r < 4 → f r < f (r + 1)) ∧
      f 1 = a ∧ f 2 = b ∧ f 3 = c ∧ f 4 = d := by
  refine ⟨fun r => if r ≤ 1 then a else if r = 2 then b else if r = 3 then c else d, ?_, by simp,
    by simp, by simp, by simp⟩
  intro r hr1 hr2
  interval_cases r <;> simp <;> omega

theorem mem_getD (p : List ℕ) {i : ℕ} (h : i < p.length) : p.getD i 0 ∈ p := by
  rw [gdz p i h]; exact List.getElem_mem h

theorem occ321 (p : List ℕ) : occurs [3, 2, 1] p ↔
    ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
      p.getD k 0 < p.getD j 0 ∧ p.getD j 0 < p.getD i 0 := by
  have hr : [3, 2, 1].foldr max 0 = 3 := rfl
  unfold occurs
  rw [hr]
  constructor
  · rintro ⟨f, hf, -, hs⟩
    have e : ([3, 2, 1].map f) = [f 3, f 2, f 1] := rfl
    rw [e, sub3] at hs
    obtain ⟨i, j, k, h1, h2, h3, ha, hb, hc⟩ := hs
    have v1 := hf 1 (by omega) (by omega)
    have v2 := hf 2 (by omega) (by omega)
    simp only [Nat.reduceAdd] at v1 v2
    refine ⟨i, j, k, h1, h2, h3, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    refine ⟨fun r => if r ≤ 1 then p.getD k 0 else if r = 2 then p.getD j 0 else p.getD i 0,
      ?_, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> simp only [Nat.reduceLeDiff, reduceIte, Nat.reduceEqDiff] <;> omega
    · intro r hr1 hr2
      have hi : i < p.length := by omega
      have hj : j < p.length := by omega
      have hk : k < p.length := by omega
      interval_cases r
      · simpa using mem_getD p hk
      · simpa using mem_getD p hj
      · simpa using mem_getD p hi
    · have e : (([3, 2, 1].map (fun r => if r ≤ 1 then p.getD k 0 else if r = 2 then p.getD j 0 else p.getD i 0)))
          = [p.getD i 0, p.getD j 0, p.getD k 0] := rfl
      rw [e, sub3]
      exact ⟨i, j, k, h1, h2, h3, rfl, rfl, rfl⟩

theorem occ1423 (p : List ℕ) : occurs [1, 4, 2, 3] p ↔
    ∃ i j k m, i < j ∧ j < k ∧ k < m ∧ m < p.length ∧
      p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD m 0 ∧ p.getD m 0 < p.getD j 0 := by
  have hr : [1, 4, 2, 3].foldr max 0 = 4 := rfl
  unfold occurs
  rw [hr]
  constructor
  · rintro ⟨f, hf, -, hs⟩
    have e : ([1, 4, 2, 3].map f) = [f 1, f 4, f 2, f 3] := rfl
    rw [e, sub4] at hs
    obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc, hd⟩ := hs
    have v1 := hf 1 (by omega) (by omega)
    have v2 := hf 2 (by omega) (by omega)
    have v3 := hf 3 (by omega) (by omega)
    simp only [Nat.reduceAdd] at v1 v2 v3
    refine ⟨i, j, k, m, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    refine ⟨fun r => if r ≤ 1 then p.getD i 0 else if r = 2 then p.getD k 0
      else if r = 3 then p.getD m 0 else p.getD j 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> simp only [Nat.reduceLeDiff, reduceIte, Nat.reduceEqDiff] <;> omega
    · intro r hr1 hr2
      have hi : i < p.length := by omega
      have hj : j < p.length := by omega
      have hk : k < p.length := by omega
      have hm : m < p.length := by omega
      interval_cases r
      · simpa using mem_getD p hi
      · simpa using mem_getD p hk
      · simpa using mem_getD p hm
      · simpa using mem_getD p hj
    · have e : (([1, 4, 2, 3].map (fun r => if r ≤ 1 then p.getD i 0 else if r = 2 then p.getD k 0
        else if r = 3 then p.getD m 0 else p.getD j 0)))
          = [p.getD i 0, p.getD j 0, p.getD k 0, p.getD m 0] := rfl
      rw [e, sub4]
      exact ⟨i, j, k, m, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩

theorem occ4123 (p : List ℕ) : occurs [4, 1, 2, 3] p ↔
    ∃ i j k m, i < j ∧ j < k ∧ k < m ∧ m < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD m 0 ∧ p.getD m 0 < p.getD i 0 := by
  have hr : [4, 1, 2, 3].foldr max 0 = 4 := rfl
  unfold occurs
  rw [hr]
  constructor
  · rintro ⟨f, hf, -, hs⟩
    have e : ([4, 1, 2, 3].map f) = [f 4, f 1, f 2, f 3] := rfl
    rw [e, sub4] at hs
    obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc, hd⟩ := hs
    have v1 := hf 1 (by omega) (by omega)
    have v2 := hf 2 (by omega) (by omega)
    have v3 := hf 3 (by omega) (by omega)
    simp only [Nat.reduceAdd] at v1 v2 v3
    refine ⟨i, j, k, m, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    refine ⟨fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0
      else if r = 3 then p.getD m 0 else p.getD i 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> simp only [Nat.reduceLeDiff, reduceIte, Nat.reduceEqDiff] <;> omega
    · intro r hr1 hr2
      have hi : i < p.length := by omega
      have hj : j < p.length := by omega
      have hk : k < p.length := by omega
      have hm : m < p.length := by omega
      interval_cases r
      · simpa using mem_getD p hj
      · simpa using mem_getD p hk
      · simpa using mem_getD p hm
      · simpa using mem_getD p hi
    · have e : (([4, 1, 2, 3].map (fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0
        else if r = 3 then p.getD m 0 else p.getD i 0)))
          = [p.getD i 0, p.getD j 0, p.getD k 0, p.getD m 0] := rfl
      rw [e, sub4]
      exact ⟨i, j, k, m, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩

theorem occ3124 (p : List ℕ) : occurs [3, 1, 2, 4] p ↔
    ∃ i j k m, i < j ∧ j < k ∧ k < m ∧ m < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD i 0 ∧ p.getD i 0 < p.getD m 0 := by
  have hr : [3, 1, 2, 4].foldr max 0 = 4 := rfl
  unfold occurs
  rw [hr]
  constructor
  · rintro ⟨f, hf, -, hs⟩
    have e : ([3, 1, 2, 4].map f) = [f 3, f 1, f 2, f 4] := rfl
    rw [e, sub4] at hs
    obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc, hd⟩ := hs
    have v1 := hf 1 (by omega) (by omega)
    have v2 := hf 2 (by omega) (by omega)
    have v3 := hf 3 (by omega) (by omega)
    simp only [Nat.reduceAdd] at v1 v2 v3
    refine ⟨i, j, k, m, h1, h2, h3, h4, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    refine ⟨fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0
      else if r = 3 then p.getD i 0 else p.getD m 0, ?_, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> simp only [Nat.reduceLeDiff, reduceIte, Nat.reduceEqDiff] <;> omega
    · intro r hr1 hr2
      have hi : i < p.length := by omega
      have hj : j < p.length := by omega
      have hk : k < p.length := by omega
      have hm : m < p.length := by omega
      interval_cases r
      · simpa using mem_getD p hj
      · simpa using mem_getD p hk
      · simpa using mem_getD p hi
      · simpa using mem_getD p hm
    · have e : (([3, 1, 2, 4].map (fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0
        else if r = 3 then p.getD i 0 else p.getD m 0)))
          = [p.getD i 0, p.getD j 0, p.getD k 0, p.getD m 0] := rfl
      rw [e, sub4]
      exact ⟨i, j, k, m, h1, h2, h3, h4, rfl, rfl, rfl, rfl⟩

theorem occ312 (p : List ℕ) : occurs [3, 1, 2] p ↔
    ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD i 0 := by
  have hr : [3, 1, 2].foldr max 0 = 3 := rfl
  unfold occurs
  rw [hr]
  constructor
  · rintro ⟨f, hf, -, hs⟩
    have e : ([3, 1, 2].map f) = [f 3, f 1, f 2] := rfl
    rw [e, sub3] at hs
    obtain ⟨i, j, k, h1, h2, h3, ha, hb, hc⟩ := hs
    have v1 := hf 1 (by omega) (by omega)
    have v2 := hf 2 (by omega) (by omega)
    simp only [Nat.reduceAdd] at v1 v2
    refine ⟨i, j, k, h1, h2, h3, ?_, ?_⟩ <;> omega
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    refine ⟨fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0 else p.getD i 0,
      ?_, ?_, ?_⟩
    · intro r hr1 hr2
      interval_cases r <;> simp only [Nat.reduceLeDiff, reduceIte, Nat.reduceEqDiff] <;> omega
    · intro r hr1 hr2
      have hi : i < p.length := by omega
      have hj : j < p.length := by omega
      have hk : k < p.length := by omega
      interval_cases r
      · simpa using mem_getD p hj
      · simpa using mem_getD p hk
      · simpa using mem_getD p hi
    · have e : (([3, 1, 2].map (fun r => if r ≤ 1 then p.getD j 0 else if r = 2 then p.getD k 0
        else p.getD i 0))) = [p.getD i 0, p.getD j 0, p.getD k 0] := rfl
      rw [e, sub3]
      exact ⟨i, j, k, h1, h2, h3, rfl, rfl, rfl⟩

-- Basic facts about permutations of 1..n.

abbrev IsP (n : ℕ) (p : List ℕ) : Prop := p.Perm (List.range' 1 n)

theorem isp_len {n : ℕ} {p : List ℕ} (h : IsP n p) : p.length = n := by
  rw [h.length_eq, List.length_range']

theorem isp_nodup {n : ℕ} {p : List ℕ} (h : IsP n p) : p.Nodup :=
  h.nodup_iff.mpr (List.nodup_range')

theorem isp_mem {n : ℕ} {p : List ℕ} (h : IsP n p) (x : ℕ) : x ∈ p ↔ 1 ≤ x ∧ x ≤ n := by
  rw [h.mem_iff, List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩

theorem isp_getD {n : ℕ} {p : List ℕ} (h : IsP n p) {i : ℕ} (hi : i < p.length) :
    1 ≤ p.getD i 0 ∧ p.getD i 0 ≤ n :=
  (isp_mem h _).mp (mem_getD p hi)

def ps (p : List ℕ) (x : ℕ) : ℕ := p.idxOf x

theorem ps_lt {p : List ℕ} {x : ℕ} (h : x ∈ p) : ps p x < p.length :=
  List.idxOf_lt_length_iff.mpr h

theorem ps_getD {p : List ℕ} {x : ℕ} (h : x ∈ p) : p.getD (ps p x) 0 = x := by
  rw [gdz p _ (ps_lt h)]
  exact List.getElem_idxOf (ps_lt h)

theorem ps_unique {p : List ℕ} (hn : p.Nodup) {i x : ℕ} (hi : i < p.length)
    (h : p.getD i 0 = x) : ps p x = i := by
  rw [gdz p i hi] at h
  subst h
  exact hn.idxOf_getElem i hi

theorem isp_ps_lt {n : ℕ} {p : List ℕ} (h : IsP n p) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    ps p x < p.length := ps_lt ((isp_mem h x).mpr ⟨h1, h2⟩)

theorem isp_ps_getD {n : ℕ} {p : List ℕ} (h : IsP n p) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) :
    p.getD (ps p x) 0 = x := ps_getD ((isp_mem h x).mpr ⟨h1, h2⟩)

theorem isp_getD_inj {n : ℕ} {p : List ℕ} (h : IsP n p) {i j : ℕ} (hi : i < p.length)
    (hj : j < p.length) (e : p.getD i 0 = p.getD j 0) : i = j := by
  have := isp_nodup h
  rw [gdz p i hi, gdz p j hj] at e
  exact this.getElem_inj_iff.mp e

theorem lem11 {n : ℕ} {p : List ℕ} (hp : IsP n p) (hF : isFishburn p)
    (h321 : ¬ occurs [3, 2, 1] p) : ps p 1 = 0 ∨ ps p 1 = 1 := by
  have hn := isp_len hp
  by_contra hcon
  push Not at hcon
  obtain ⟨hne0, hne1⟩ := hcon
  have hn1 : 1 ≤ n := by
    by_contra h0
    have hl : p.length = 0 := by omega
    have : ps p 1 = 0 := by
      unfold ps
      have := List.idxOf_le_length (a := 1) (l := p)
      omega
    omega
  have h1mem : 1 ∈ p := (isp_mem hp 1).mpr ⟨le_rfl, hn1⟩
  set t := ps p 1 with ht
  have htlt : t < p.length := ps_lt h1mem
  have ht2 : 2 ≤ t := by omega
  have htv : p.getD t 0 = 1 := ps_getD h1mem
  have hx := isp_getD hp (i := 0) (by omega)
  have hy := isp_getD hp (i := 1) (by omega)
  have hx1 : p.getD 0 0 ≠ 1 := by
    intro e
    have := ps_unique (isp_nodup hp) (i := 0) (by omega) e
    omega
  have hy1 : p.getD 1 0 ≠ 1 := by
    intro e
    have := ps_unique (isp_nodup hp) (i := 1) (by omega) e
    omega
  by_cases hxy : p.getD 1 0 < p.getD 0 0
  · apply h321
    rw [occ321]
    exact ⟨0, 1, t, by omega, by omega, htlt, by omega, hxy⟩
  · have hx2 : 2 ≤ p.getD 0 0 := by omega
    have hxy' : p.getD 0 0 < p.getD 1 0 := by
      have : p.getD 0 0 ≠ p.getD 1 0 := fun e => by
        have := isp_getD_inj hp (i := 0) (j := 1) (by omega) (by omega) e
        omega
      omega
    set z := p.getD 0 0 - 1 with hz
    have hzmem : z ∈ p := (isp_mem hp z).mpr ⟨by omega, by omega⟩
    have hzlt : ps p z < p.length := ps_lt hzmem
    have hzv : p.getD (ps p z) 0 = z := ps_getD hzmem
    have hz0 : ps p z ≠ 0 := by
      intro h; rw [h] at hzv; omega
    by_cases hz1 : ps p z = 1
    · rw [hz1] at hzv
      apply h321
      rw [occ321]
      refine ⟨0, 1, t, by omega, by omega, htlt, ?_, ?_⟩ <;> omega
    · have hzpos : 1 < ps p z := by omega
      apply hF 0 (ps p z) (by omega) hzlt
      constructor
      · rw [hzv]; rw [hz]; omega
      · rw [hzv]; rw [hz]; rw [Nat.sub_add_cancel hx.1]; omega

-- index arithmetic on cons lists
theorem getD_cons0 (a : ℕ) (t : List ℕ) : (a :: t).getD 0 0 = a := rfl
theorem getD_consS (a : ℕ) (t : List ℕ) (i : ℕ) : (a :: t).getD (i + 1) 0 = t.getD i 0 := rfl

-- removing a leading 1 and decreasing the remaining entries by one
def drop1 (p : List ℕ) : List ℕ := p.tail.map (· - 1)
-- putting a leading 1 back
def add1 (q : List ℕ) : List ℕ := 1 :: q.map (· + 1)

theorem range'_succ (n : ℕ) : List.range' 1 (n + 1) = 1 :: List.range' 2 n := by
  rw [List.range'_succ]

theorem drop1_add1 (q : List ℕ) : drop1 (add1 q) = q := by
  simp [drop1, add1, List.map_map, Function.comp_def]

theorem add1_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    add1 (drop1 p) = p := by
  cases p with
  | nil => simp [IsP] at hp
  | cons a t =>
    simp only [getD_cons0] at h0
    subst h0
    simp only [drop1, add1, List.tail_cons, List.map_map]
    congr 1
    rw [List.map_congr_left (g := id) ?_, List.map_id]
    intro x hx
    have hmem : x ∈ (1 :: t) := List.mem_cons_of_mem _ hx
    have := (isp_mem (show IsP (n+1) (1 :: t) from hp) x).mp hmem
    simp only [Function.comp_apply, id_eq]
    omega

theorem isp_add1 {n : ℕ} {q : List ℕ} (hq : IsP n q) : IsP (n + 1) (add1 q) := by
  unfold IsP at *
  rw [range'_succ]
  apply List.Perm.cons
  have h2 : List.range' 2 n = (List.range' 1 n).map (· + 1) := by
    rw [← List.range'_succ_left]
  rw [h2]
  exact hq.map _

theorem isp_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    IsP n (drop1 p) := by
  have h := isp_add1 (n := n) (q := drop1 p)
  -- deduce from add1 (drop1 p) = p
  have e := add1_drop1 hp h0
  unfold IsP at *
  rw [range'_succ] at hp
  cases p with
  | nil => simp at hp
  | cons a t =>
    simp only [getD_cons0] at h0
    subst h0
    have ht : t.Perm (List.range' 2 n) := hp.cons_inv
    have h2 : List.range' 2 n = (List.range' 1 n).map (· + 1) := by
      rw [← List.range'_succ_left]
    simp only [drop1, List.tail_cons]
    rw [h2] at ht
    have h3 := ht.map (· - 1)
    rw [List.map_map] at h3
    have h5 : List.map ((fun x => x - 1) ∘ (fun x => x + 1)) (List.range' 1 n) = List.range' 1 n := by
      rw [List.map_congr_left (g := id) ?_, List.map_id]
      intro x _; simp
    rw [h5] at h3
    exact h3

theorem drop1_len (p : List ℕ) : (drop1 p).length = p.length - 1 := by
  simp [drop1]

theorem drop1_getD (p : List ℕ) {i : ℕ} (h : i < (drop1 p).length) :
    (drop1 p).getD i 0 = p.getD (i + 1) 0 - 1 := by
  have h' : i < p.tail.length := by simpa [drop1] using h
  rw [gdz _ i h, gdz _ (i+1) (by simp at h'; omega)]
  simp only [drop1, List.getElem_map]
  cases p with
  | nil => simp at h'
  | cons a t => simp

theorem add1_len (q : List ℕ) : (add1 q).length = q.length + 1 := by simp [add1]

theorem add1_getD0 (q : List ℕ) : (add1 q).getD 0 0 = 1 := rfl

theorem add1_getD (q : List ℕ) {i : ℕ} (h : i < q.length) :
    (add1 q).getD (i + 1) 0 = q.getD i 0 + 1 := by
  rw [gdz _ _ (by simp [add1]; omega), gdz _ _ h]
  simp [add1]

theorem tail_ge {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1)
    {i : ℕ} (hi : i + 1 < p.length) : 2 ≤ p.getD (i + 1) 0 := by
  have hb := isp_getD hp hi
  have hne : p.getD (i + 1) 0 ≠ 1 := by
    intro e
    have := isp_getD_inj hp (i := i + 1) (j := 0) hi (by omega) (by omega)
    omega
  omega

theorem drop1_rel {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1)
    {i : ℕ} (hi : i < (drop1 p).length) :
    p.getD (i + 1) 0 = (drop1 p).getD i 0 + 1 := by
  have hl := drop1_len p
  have := tail_ge hp h0 (i := i) (by omega)
  rw [drop1_getD p hi]
  omega

theorem fish_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1)
    (hF : isFishburn p) : isFishburn (drop1 p) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := drop1_len p
  have hjp : j + 1 < p.length := by omega
  have e1 := drop1_rel hp h0 (i := i) (by omega)
  have e2 := drop1_rel hp h0 (i := j) (by omega)
  have e3 := drop1_rel hp h0 (i := i + 1) (by omega)
  apply hF (i + 1) (j + 1) (by omega) hjp
  obtain ⟨ha, hb⟩ := hbad
  constructor <;> omega

theorem fish_add1 {n : ℕ} {q : List ℕ} (hq : IsP n q) (hF : isFishburn q) :
    isFishburn (add1 q) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := add1_len q
  -- i cannot be 0, because add1 starts with 1 and 1 = something + 1 is impossible? 
  -- if i = 0, getD 0 = 1 = getD j + 1 ≥ 2, contradiction
  cases i with
  | zero =>
    obtain ⟨ha, hb⟩ := hbad
    have : j = (j - 1) + 1 := by omega
    rw [this, add1_getD q (i := j - 1) (by omega)] at ha
    simp only [add1_getD0, Nat.zero_add] at ha
    omega
  | succ i =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have := hF i j' (by omega) (by simp [add1] at hj; omega)
    apply this
    obtain ⟨ha, hb⟩ := hbad
    rw [add1_getD q (i := i) (by simp [add1] at hj; omega)] at ha
    rw [add1_getD q (i := j') (by simp [add1] at hj; omega)] at ha hb
    have e3 : (add1 q).getD (i + 1 + 1) 0 = q.getD (i + 1) 0 + 1 :=
      add1_getD q (i := i + 1) (by simp [add1] at hj; omega)
    rw [e3] at hb
    constructor <;> omega

-- transport of indexed occurrences between p (starting with 1) and drop1 p
theorem occ321_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    occurs [3, 2, 1] (drop1 p) ↔ occurs [3, 2, 1] p := by
  have hl := drop1_len p
  have hpl := isp_len hp
  rw [occ321, occ321]
  constructor
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    have e1 := drop1_rel hp h0 (i := i) (by omega)
    have e2 := drop1_rel hp h0 (i := j) (by omega)
    have e3 := drop1_rel hp h0 (i := k) (by omega)
    exact ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    -- i ≥ 1 since p.getD i 0 is the largest of the three, hence ≥ 3
    have hi0 : i ≠ 0 := by
      intro e; subst e
      have := isp_getD hp (i := k) (by omega)
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 := drop1_rel hp h0 (i := i') (by omega)
    have e2 := drop1_rel hp h0 (i := j') (by omega)
    have e3 := drop1_rel hp h0 (i := k') (by omega)
    exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

theorem occ312_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    occurs [3, 1, 2] (drop1 p) ↔ occurs [3, 1, 2] p := by
  have hl := drop1_len p
  rw [occ312, occ312]
  constructor
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    have e1 := drop1_rel hp h0 (i := i) (by omega)
    have e2 := drop1_rel hp h0 (i := j) (by omega)
    have e3 := drop1_rel hp h0 (i := k) (by omega)
    exact ⟨i + 1, j + 1, k + 1, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, h1, h2, h3, ha, hb⟩
    have hi0 : i ≠ 0 := by
      intro e; subst e
      have := isp_getD hp (i := j) (by omega)
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e1 := drop1_rel hp h0 (i := i') (by omega)
    have e2 := drop1_rel hp h0 (i := j') (by omega)
    have e3 := drop1_rel hp h0 (i := k') (by omega)
    exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

theorem occ4123_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    occurs [4, 1, 2, 3] (drop1 p) ↔ occurs [4, 1, 2, 3] p := by
  have hl := drop1_len p
  rw [occ4123, occ4123]
  constructor
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    have e1 := drop1_rel hp h0 (i := i) (by omega)
    have e2 := drop1_rel hp h0 (i := j) (by omega)
    have e3 := drop1_rel hp h0 (i := k) (by omega)
    have e4 := drop1_rel hp h0 (i := m) (by omega)
    exact ⟨i+1, j+1, k+1, m+1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    have hi0 : i ≠ 0 := by
      intro e; subst e
      have := isp_getD hp (i := j) (by omega)
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 := drop1_rel hp h0 (i := i') (by omega)
    have e2 := drop1_rel hp h0 (i := j') (by omega)
    have e3 := drop1_rel hp h0 (i := k') (by omega)
    have e4 := drop1_rel hp h0 (i := m') (by omega)
    exact ⟨i', j', k', m', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem occ3124_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    occurs [3, 1, 2, 4] (drop1 p) ↔ occurs [3, 1, 2, 4] p := by
  have hl := drop1_len p
  rw [occ3124, occ3124]
  constructor
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    have e1 := drop1_rel hp h0 (i := i) (by omega)
    have e2 := drop1_rel hp h0 (i := j) (by omega)
    have e3 := drop1_rel hp h0 (i := k) (by omega)
    have e4 := drop1_rel hp h0 (i := m) (by omega)
    exact ⟨i+1, j+1, k+1, m+1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩
    -- j is the smallest value of the pattern, and j > i ≥ 0 so j ≠ 0
    have hi0 : i ≠ 0 := by
      intro e; subst e
      have := isp_getD hp (i := j) (by omega)
      omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e1 := drop1_rel hp h0 (i := i') (by omega)
    have e2 := drop1_rel hp h0 (i := j') (by omega)
    have e3 := drop1_rel hp h0 (i := k') (by omega)
    have e4 := drop1_rel hp h0 (i := m') (by omega)
    exact ⟨i', j', k', m', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem occ312_of_occ1423 {q : List ℕ} (h : occurs [1, 4, 2, 3] q) : occurs [3, 1, 2] q := by
  rw [occ1423] at h
  rw [occ312]
  obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩ := h
  exact ⟨j, k, m, by omega, by omega, h4, hb, hc⟩

theorem occ1423_drop1 {n : ℕ} {p : List ℕ} (hp : IsP (n + 1) p) (h0 : p.getD 0 0 = 1) :
    occurs [1, 4, 2, 3] p ↔ occurs [3, 1, 2] (drop1 p) := by
  have hl := drop1_len p
  constructor
  · intro h
    rw [occ1423] at h
    obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩ := h
    by_cases hi : i = 0
    · subst hi
      rw [occ312]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e2 := drop1_rel hp h0 (i := j') (by omega)
      have e3 := drop1_rel hp h0 (i := k') (by omega)
      have e4 := drop1_rel hp h0 (i := m') (by omega)
      exact ⟨j', k', m', by omega, by omega, by omega, by omega, by omega⟩
    · apply occ312_of_occ1423
      rw [occ1423]
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have e1 := drop1_rel hp h0 (i := i') (by omega)
      have e2 := drop1_rel hp h0 (i := j') (by omega)
      have e3 := drop1_rel hp h0 (i := k') (by omega)
      have e4 := drop1_rel hp h0 (i := m') (by omega)
      exact ⟨i', j', k', m', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    rw [occ312] at h
    rw [occ1423]
    obtain ⟨j, k, m, h1, h2, h3, ha, hb⟩ := h
    have e2 := drop1_rel hp h0 (i := j) (by omega)
    have e3 := drop1_rel hp h0 (i := k) (by omega)
    have e4 := drop1_rel hp h0 (i := m) (by omega)
    have hv := tail_ge hp h0 (i := k) (by omega)
    refine ⟨0, j + 1, k + 1, m + 1, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩ <;> omega

def SA (n : ℕ) : Set (List ℕ) := avoiders n [[3, 2, 1], [1, 4, 2, 3], [4, 1, 2, 3]]
def SB (n : ℕ) : Set (List ℕ) := avoiders n [[3, 2, 1], [3, 1, 2, 4], [4, 1, 2, 3]]
def SC (n : ℕ) : Set (List ℕ) := avoiders n [[3, 2, 1], [3, 1, 2]]

theorem mem_avoiders {n : ℕ} {pats : List (List ℕ)} {p : List ℕ} :
    p ∈ avoiders n pats ↔ IsP n p ∧ isFishburn p ∧ ∀ pat ∈ pats, ¬ occurs pat p := Iff.rfl

theorem mem_SA {n : ℕ} {p : List ℕ} : p ∈ SA n ↔
    IsP n p ∧ isFishburn p ∧ ¬ occurs [3, 2, 1] p ∧ ¬ occurs [1, 4, 2, 3] p ∧
      ¬ occurs [4, 1, 2, 3] p := by
  rw [SA, mem_avoiders]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]


theorem mem_SB {n : ℕ} {p : List ℕ} : p ∈ SB n ↔
    IsP n p ∧ isFishburn p ∧ ¬ occurs [3, 2, 1] p ∧ ¬ occurs [3, 1, 2, 4] p ∧
      ¬ occurs [4, 1, 2, 3] p := by
  rw [SB, mem_avoiders]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]


theorem mem_SC {n : ℕ} {p : List ℕ} : p ∈ SC n ↔
    IsP n p ∧ isFishburn p ∧ ¬ occurs [3, 2, 1] p ∧ ¬ occurs [3, 1, 2] p := by
  rw [SC, mem_avoiders]
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]


theorem finite_perms (n : ℕ) : {p : List ℕ | IsP n p}.Finite := by
  apply Set.Finite.subset (List.finite_toSet (List.range' 1 n).permutations)
  intro p hp
  simp only [Set.mem_setOf_eq] at hp
  simpa using hp

theorem finite_SA (n : ℕ) : (SA n).Finite :=
  Set.Finite.subset (finite_perms n) (fun p hp => (mem_SA.mp hp).1)
theorem finite_SB (n : ℕ) : (SB n).Finite :=
  Set.Finite.subset (finite_perms n) (fun p hp => (mem_SB.mp hp).1)
theorem finite_SC (n : ℕ) : (SC n).Finite :=
  Set.Finite.subset (finite_perms n) (fun p hp => (mem_SC.mp hp).1)

def A1 (n : ℕ) : Set (List ℕ) := {p | p ∈ SA n ∧ p.getD 0 0 = 1}
def A2 (n : ℕ) : Set (List ℕ) := {p | p ∈ SA n ∧ p.getD 0 0 ≠ 1}
def B1 (n : ℕ) : Set (List ℕ) := {p | p ∈ SB n ∧ p.getD 0 0 = 1}
def B2 (n : ℕ) : Set (List ℕ) := {p | p ∈ SB n ∧ p.getD 0 0 ≠ 1}
def C1 (n : ℕ) : Set (List ℕ) := {p | p ∈ SC n ∧ p.getD 0 0 = 1}
def C2 (n : ℕ) : Set (List ℕ) := {p | p ∈ SC n ∧ p.getD 0 0 ≠ 1}

theorem split_card (S T U : Set (List ℕ)) (hT : T = {p | p ∈ S ∧ p.getD 0 0 = 1})
    (hU : U = {p | p ∈ S ∧ p.getD 0 0 ≠ 1}) (hS : S.Finite) : S.ncard = T.ncard + U.ncard := by
  have e : S = T ∪ U := by
    subst hT hU
    ext p
    simp only [Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hd : Disjoint T U := by
    subst hT hU
    rw [Set.disjoint_left]
    intro p hp hq
    exact hq.2 hp.2
  rw [e]
  exact Set.ncard_union_eq hd (hS.subset (by subst hT; exact fun p hp => hp.1))
    (hS.subset (by subst hU; exact fun p hp => hp.1))

theorem pos1_of_head {n : ℕ} {p : List ℕ} (hp : IsP n p) (hn : 1 ≤ n) :
    (p.getD 0 0 = 1 ↔ ps p 1 = 0) := by
  have h1 : 1 ∈ p := (isp_mem hp 1).mpr ⟨le_rfl, hn⟩
  constructor
  · intro h
    exact ps_unique (isp_nodup hp) (by
      have := isp_len hp
      omega) h
  · intro h
    rw [← ps_getD h1, h]

theorem A1_drop {n : ℕ} {p : List ℕ} (hp : p ∈ A1 (n + 1)) : drop1 p ∈ SC n := by
  obtain ⟨hpA, h0⟩ := hp
  obtain ⟨hP, hF, h321, h1423, h4123⟩ := mem_SA.mp hpA
  rw [mem_SC]
  refine ⟨isp_drop1 hP h0, fish_drop1 hP h0 hF, ?_, ?_⟩
  · rwa [occ321_drop1 hP h0]
  · rw [← occ1423_drop1 hP h0]
    exact h1423

theorem A1_add {n : ℕ} {q : List ℕ} (hq : q ∈ SC n) : add1 q ∈ A1 (n + 1) := by
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hq
  have hP' : IsP (n + 1) (add1 q) := isp_add1 hP
  have h0 : (add1 q).getD 0 0 = 1 := rfl
  have hd : drop1 (add1 q) = q := drop1_add1 q
  refine ⟨mem_SA.mpr ⟨hP', fish_add1 hP hF, ?_, ?_, ?_⟩, h0⟩
  · rw [← occ321_drop1 hP' h0, hd]; exact h321
  · rw [occ1423_drop1 hP' h0, hd]; exact h312
  · rw [← occ4123_drop1 hP' h0, hd]
    intro h
    exact h312 (by
      rw [occ4123] at h
      rw [occ312]
      obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩ := h
      exact ⟨i, j, k, by omega, by omega, by omega, ha, by omega⟩)

theorem card_A1 (n : ℕ) : (A1 (n + 1)).ncard = (SC n).ncard := by
  apply Set.ncard_congr (fun p _ => drop1 p)
  · intro p hp; exact A1_drop hp
  · intro p q hp hq e
    obtain ⟨hpA, h0⟩ := hp
    obtain ⟨hqA, h0'⟩ := hq
    have hP := (mem_SA.mp hpA).1
    have hQ := (mem_SA.mp hqA).1
    rw [← add1_drop1 hP h0, ← add1_drop1 hQ h0', e]
  · intro q hq
    exact ⟨add1 q, A1_add hq, drop1_add1 q⟩

theorem B1_drop {n : ℕ} {p : List ℕ} (hp : p ∈ B1 (n + 1)) : drop1 p ∈ SB n := by
  obtain ⟨hpB, h0⟩ := hp
  obtain ⟨hP, hF, h321, h3124, h4123⟩ := mem_SB.mp hpB
  rw [mem_SB]
  refine ⟨isp_drop1 hP h0, fish_drop1 hP h0 hF, ?_, ?_, ?_⟩
  · rwa [occ321_drop1 hP h0]
  · rwa [occ3124_drop1 hP h0]
  · rwa [occ4123_drop1 hP h0]

theorem B1_add {n : ℕ} {q : List ℕ} (hq : q ∈ SB n) : add1 q ∈ B1 (n + 1) := by
  obtain ⟨hP, hF, h321, h3124, h4123⟩ := mem_SB.mp hq
  have hP' : IsP (n + 1) (add1 q) := isp_add1 hP
  have h0 : (add1 q).getD 0 0 = 1 := rfl
  have hd : drop1 (add1 q) = q := drop1_add1 q
  refine ⟨mem_SB.mpr ⟨hP', fish_add1 hP hF, ?_, ?_, ?_⟩, h0⟩
  · rw [← occ321_drop1 hP' h0, hd]; exact h321
  · rw [← occ3124_drop1 hP' h0, hd]; exact h3124
  · rw [← occ4123_drop1 hP' h0, hd]; exact h4123

theorem card_B1 (n : ℕ) : (B1 (n + 1)).ncard = (SB n).ncard := by
  apply Set.ncard_congr (fun p _ => drop1 p)
  · intro p hp; exact B1_drop hp
  · intro p q hp hq e
    obtain ⟨hpB, h0⟩ := hp
    obtain ⟨hqB, h0'⟩ := hq
    have hP := (mem_SB.mp hpB).1
    have hQ := (mem_SB.mp hqB).1
    rw [← add1_drop1 hP h0, ← add1_drop1 hQ h0', e]
  · intro q hq
    exact ⟨add1 q, B1_add hq, drop1_add1 q⟩

theorem C1_drop {n : ℕ} {p : List ℕ} (hp : p ∈ C1 (n + 1)) : drop1 p ∈ SC n := by
  obtain ⟨hpC, h0⟩ := hp
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hpC
  rw [mem_SC]
  refine ⟨isp_drop1 hP h0, fish_drop1 hP h0 hF, ?_, ?_⟩
  · rwa [occ321_drop1 hP h0]
  · rwa [occ312_drop1 hP h0]

theorem C1_add {n : ℕ} {q : List ℕ} (hq : q ∈ SC n) : add1 q ∈ C1 (n + 1) := by
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hq
  have hP' : IsP (n + 1) (add1 q) := isp_add1 hP
  have h0 : (add1 q).getD 0 0 = 1 := rfl
  have hd : drop1 (add1 q) = q := drop1_add1 q
  refine ⟨mem_SC.mpr ⟨hP', fish_add1 hP hF, ?_, ?_⟩, h0⟩
  · rw [← occ321_drop1 hP' h0, hd]; exact h321
  · rw [← occ312_drop1 hP' h0, hd]; exact h312

theorem card_C1 (n : ℕ) : (C1 (n + 1)).ncard = (SC n).ncard := by
  apply Set.ncard_congr (fun p _ => drop1 p)
  · intro p hp; exact C1_drop hp
  · intro p q hp hq e
    obtain ⟨hpC, h0⟩ := hp
    obtain ⟨hqC, h0'⟩ := hq
    have hP := (mem_SC.mp hpC).1
    have hQ := (mem_SC.mp hqC).1
    rw [← add1_drop1 hP h0, ← add1_drop1 hQ h0', e]
  · intro q hq
    exact ⟨add1 q, C1_add hq, drop1_add1 q⟩

-- ======== Head classification ========

theorem isp_idx {n : ℕ} {p : List ℕ} (hp : IsP n p) {i : ℕ} (hi : i < p.length) :
    ps p (p.getD i 0) = i := ps_unique (isp_nodup hp) hi rfl

-- If 1 is not first, then 1 is second.
theorem second_eq_one {n : ℕ} {p : List ℕ} (hp : IsP n p) (hF : isFishburn p)
    (h321 : ¬ occurs [3, 2, 1] p) (hn1 : 1 ≤ n) (h0 : p.getD 0 0 ≠ 1) :
    2 ≤ p.length ∧ p.getD 1 0 = 1 := by
  have hn := isp_len hp
  have hpos := lem11 hp hF h321
  have h1mem : 1 ∈ p := (isp_mem hp 1).mpr ⟨le_rfl, hn1⟩
  have hps1 : ps p 1 = 1 := by
    rcases hpos with h | h
    · exfalso; apply h0
      have hv := ps_getD h1mem; rw [h] at hv; exact hv
    · exact h
  have := ps_lt h1mem
  refine ⟨by omega, ?_⟩
  have hv := ps_getD h1mem; rw [hps1] at hv; exact hv

theorem pos_ge_two {n : ℕ} {p : List ℕ} (hp : IsP n p) (hp1 : p.getD 1 0 = 1)
    (hlen2 : 2 ≤ p.length) {x : ℕ} (hx : x ∈ p) (hx1 : x ≠ 1)
    (hx0 : p.getD 0 0 ≠ x) : 2 ≤ ps p x := by
  have hlt := ps_lt hx
  have hv := ps_getD hx
  by_contra hc
  have : ps p x = 0 ∨ ps p x = 1 := by omega
  rcases this with h | h
  · rw [h] at hv; exact hx0 hv
  · rw [h] at hv; exact hx1 (by omega)

theorem head23 {n : ℕ} {p : List ℕ} (hp : IsP n p) (hF : isFishburn p)
    (h321 : ¬ occurs [3, 2, 1] p) (h4123 : ¬ occurs [4, 1, 2, 3] p)
    (hn1 : 1 ≤ n) (h0 : p.getD 0 0 ≠ 1) : p.getD 0 0 = 2 ∨ p.getD 0 0 = 3 := by
  have hn := isp_len hp
  obtain ⟨hlen2, hp1⟩ := second_eq_one hp hF h321 hn1 h0
  have ha := isp_getD hp (i := 0) (by omega)
  by_contra hcon
  push Not at hcon
  have ha4 : 4 ≤ p.getD 0 0 := by omega
  have h2mem : 2 ∈ p := (isp_mem hp 2).mpr ⟨by omega, by omega⟩
  have h3mem : 3 ∈ p := (isp_mem hp 3).mpr ⟨by omega, by omega⟩
  have h2lt := ps_lt h2mem
  have h3lt := ps_lt h3mem
  have h2v := ps_getD h2mem
  have h3v := ps_getD h3mem
  have h2ge : 2 ≤ ps p 2 := pos_ge_two hp hp1 hlen2 h2mem (by omega) (by omega)
  have h3ge : 2 ≤ ps p 3 := pos_ge_two hp hp1 hlen2 h3mem (by omega) (by omega)
  have hne23 : ps p 2 ≠ ps p 3 := by
    intro e
    rw [e] at h2v
    omega
  by_cases h23 : ps p 2 < ps p 3
  · apply h4123
    rw [occ4123]
    refine ⟨0, 1, ps p 2, ps p 3, by omega, by omega, h23, h3lt, ?_, ?_, ?_⟩
    · rw [hp1, h2v]; omega
    · rw [h2v, h3v]; omega
    · rw [h3v]; omega
  · apply h321
    rw [occ321]
    refine ⟨0, ps p 3, ps p 2, by omega, by omega, h2lt, ?_, ?_⟩
    · rw [h2v, h3v]; omega
    · rw [h3v]; omega

theorem headC {n : ℕ} {p : List ℕ} (hp : IsP n p) (hF : isFishburn p)
    (h321 : ¬ occurs [3, 2, 1] p) (h312 : ¬ occurs [3, 1, 2] p)
    (hn1 : 1 ≤ n) (h0 : p.getD 0 0 ≠ 1) : p.getD 0 0 = 2 := by
  have hn := isp_len hp
  obtain ⟨hlen2, hp1⟩ := second_eq_one hp hF h321 hn1 h0
  have ha := isp_getD hp (i := 0) (by omega)
  by_contra hcon
  have ha3 : 3 ≤ p.getD 0 0 := by omega
  have h2mem : 2 ∈ p := (isp_mem hp 2).mpr ⟨by omega, by omega⟩
  have h2lt := ps_lt h2mem
  have h2v := ps_getD h2mem
  have h2ge : 2 ≤ ps p 2 := pos_ge_two hp hp1 hlen2 h2mem (by omega) (by omega)
  apply h312
  rw [occ312]
  refine ⟨0, 1, ps p 2, by omega, h2ge, h2lt, ?_, ?_⟩
  · rw [hp1, h2v]; omega
  · rw [h2v]; omega

-- ======== Removing a leading "2 1" ========

def drop2 (p : List ℕ) : List ℕ := p.tail.tail.map (· - 2)
def add2 (q : List ℕ) : List ℕ := 2 :: 1 :: q.map (· + 2)

theorem drop2_add2 (q : List ℕ) : drop2 (add2 q) = q := by
  simp [drop2, add2, List.map_map, Function.comp_def]

theorem getD_tail (l : List ℕ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l with
  | nil => simp
  | cons a t => rfl

theorem getD_tail2 (l : List ℕ) (i : ℕ) : l.tail.tail.getD i 0 = l.getD (i + 2) 0 := by
  rw [getD_tail, getD_tail]

theorem drop2_len (p : List ℕ) : (drop2 p).length = p.length - 2 := by
  simp [drop2]; omega

theorem drop2_getD (p : List ℕ) {i : ℕ} (h : i < (drop2 p).length) :
    (drop2 p).getD i 0 = p.getD (i + 2) 0 - 2 := by
  have h' : i < p.tail.tail.length := by simpa [drop2] using h
  rw [gdz _ i h, ← getD_tail2]
  simp only [drop2, List.getElem_map]
  rw [gdz _ i h']

theorem tail2_ge {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) {i : ℕ} (hi : i + 2 < p.length) : 3 ≤ p.getD (i + 2) 0 := by
  have hb := isp_getD hp hi
  have hne2 : p.getD (i + 2) 0 ≠ 2 := by
    intro e
    have := isp_getD_inj hp (i := i + 2) (j := 0) hi (by omega) (by omega)
    omega
  have hne1 : p.getD (i + 2) 0 ≠ 1 := by
    intro e
    have := isp_getD_inj hp (i := i + 2) (j := 1) hi (by omega) (by omega)
    omega
  omega

theorem drop2_rel {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) {i : ℕ} (hi : i < (drop2 p).length) :
    p.getD (i + 2) 0 = (drop2 p).getD i 0 + 2 := by
  have hl := drop2_len p
  have := tail2_ge hp h0 h1 (i := i) (by omega)
  rw [drop2_getD p hi]
  omega

theorem range'_succ2 (n : ℕ) : List.range' 1 (n + 2) = 1 :: 2 :: List.range' 3 n := by
  rw [List.range'_succ]
  simp [List.range'_succ]

theorem isp_add2 {n : ℕ} {q : List ℕ} (hq : IsP n q) : IsP (n + 2) (add2 q) := by
  unfold IsP at *
  rw [range'_succ2]
  have h3 : List.range' 3 n = (List.range' 1 n).map (· + 2) := by
    have e1 := List.range'_eq_map_range (s := 3) (n := n) 
    have e2 := List.range'_eq_map_range (s := 1) (n := n) 
    rw [e1, e2, List.map_map]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply]
    omega
  rw [h3]
  have hp1 : (1 :: 2 :: (List.range' 1 n).map (· + 2)).Perm
      (2 :: 1 :: (List.range' 1 n).map (· + 2)) := List.Perm.swap 2 1 _
  show (2 :: 1 :: q.map (· + 2)).Perm _
  refine List.Perm.trans ?_ hp1.symm
  apply List.Perm.cons
  apply List.Perm.cons
  exact hq.map _

theorem add2_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : add2 (drop2 p) = p := by
  have hl := isp_len hp
  match p, hp, h0, h1 with
  | a :: b :: t, hp, h0, h1 =>
    simp only [getD_cons0] at h0
    simp only [getD_consS, getD_cons0] at h1
    subst h0; subst h1
    simp only [drop2, add2, List.tail_cons, List.map_map]
    congr 2
    rw [List.map_congr_left (g := id) ?_, List.map_id]
    intro x hx
    have hmem : x ∈ (2 :: 1 :: t) := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    have := (isp_mem (show IsP (n+2) (2 :: 1 :: t) from hp) x).mp hmem
    have hnd := isp_nodup (show IsP (n+2) (2 :: 1 :: t) from hp)
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hx2 : x ≠ 2 := fun e => hnd.1.2 (by subst e; exact hx)
    have hx1 : x ≠ 1 := fun e => hnd.2.1 (by subst e; exact hx)
    simp only [Function.comp_apply, id_eq]
    omega

theorem isp_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : IsP n (drop2 p) := by
  have e := add2_drop2 hp h0 h1
  have h := isp_add2 (n := n) (q := drop2 p)
  rw [e] at h
  -- h : IsP (n+2) p, useless. Direct:
  have hl := isp_len hp
  match p, hp, h0, h1 with
  | a :: b :: t, hp, h0, h1 =>
    simp only [getD_cons0] at h0
    simp only [getD_consS, getD_cons0] at h1
    subst h0; subst h1
    unfold IsP at hp ⊢
    rw [range'_succ2] at hp
    have hp' : (2 :: 1 :: t).Perm (2 :: 1 :: List.range' 3 n) :=
      hp.trans (List.Perm.swap 2 1 _)
    have ht : t.Perm (List.range' 3 n) := hp'.cons_inv.cons_inv
    have h3 : List.range' 3 n = (List.range' 1 n).map (· + 2) := by
      have e1 := List.range'_eq_map_range (s := 3) (n := n) 
      have e2 := List.range'_eq_map_range (s := 1) (n := n) 
      rw [e1, e2, List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply]
      omega
    simp only [drop2, List.tail_cons]
    rw [h3] at ht
    have h4 := ht.map (· - 2)
    rw [List.map_map] at h4
    have h5 : List.map ((fun x => x - 2) ∘ (fun x => x + 2)) (List.range' 1 n) =
        List.range' 1 n := by
      rw [List.map_congr_left (g := id) ?_, List.map_id]
      intro x _; simp
    rw [h5] at h4
    exact h4

theorem add2_len (q : List ℕ) : (add2 q).length = q.length + 2 := by simp [add2]

theorem add2_getD0 (q : List ℕ) : (add2 q).getD 0 0 = 2 := rfl
theorem add2_getD1 (q : List ℕ) : (add2 q).getD 1 0 = 1 := rfl

theorem add2_getD (q : List ℕ) {i : ℕ} (h : i < q.length) :
    (add2 q).getD (i + 2) 0 = q.getD i 0 + 2 := by
  rw [gdz _ _ (by simp [add2]; omega), gdz _ _ h]
  simp [add2]

theorem add2_rel {n : ℕ} {q : List ℕ} (hq : IsP n q) {i : ℕ} (hi : i < q.length) :
    (add2 q).getD (i + 2) 0 = q.getD i 0 + 2 := add2_getD q hi

-- Fishburn transport
theorem fish_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) (hF : isFishburn p) : isFishburn (drop2 p) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := drop2_len p
  have hjp : j + 2 < p.length := by omega
  have e1 := drop2_rel hp h0 h1 (i := i) (by omega)
  have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
  have e3 := drop2_rel hp h0 h1 (i := i + 1) (by omega)
  rw [show i + 1 + 2 = i + 2 + 1 by omega] at e3
  apply hF (i + 2) (j + 2) (by omega) hjp
  obtain ⟨ha, hb⟩ := hbad
  constructor <;> omega

theorem fish_add2 {n : ℕ} {q : List ℕ} (hq : IsP n q) (hF : isFishburn q) :
    isFishburn (add2 q) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := add2_len q
  have hql := isp_len hq
  obtain ⟨ha, hb⟩ := hbad
  -- the entry at j is at least 1, so entry at i is at least 2
  have hjm : (add2 q).getD j 0 ∈ add2 q := mem_getD _ hj
  have hjv := (isp_mem (isp_add2 hq) _).mp hjm
  rcases i with _ | _ | i
  · -- i = 0: entry 2, so entry j = 1, which is at position 1, but j > 1
    simp only [add2_getD0] at ha
    have hj1 : (add2 q).getD j 0 = 1 := by omega
    have := isp_getD_inj (isp_add2 hq) (i := j) (j := 1) hj (by omega) (by rw [hj1, add2_getD1])
    omega
  · -- i = 1: entry 1 = something + 1 implies something = 0
    have h11 : (add2 q).getD (0 + 1) 0 = 1 := rfl
    rw [h11] at ha
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    have e1 := add2_getD q (i := i) (by omega)
    have e2 := add2_getD q (i := j') (by omega)
    have e3 := add2_getD q (i := i + 1) (by omega)
    apply hF i j' (by omega) (by omega)
    rw [e1] at ha
    rw [e2] at ha hb
    rw [show i + 1 + 1 + 1 = i + 1 + 2 by omega, e3] at hb
    constructor <;> omega

-- occurrences cannot start in the leading "2 1" for 321, 4123, 3124
theorem occ321_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : occurs [3, 2, 1] (drop2 p) ↔ occurs [3, 2, 1] p := by
  have hl := drop2_len p
  rw [occ321, occ321]
  constructor
  · rintro ⟨i, j, k, h1', h2, h3, ha, hb⟩
    have e1 := drop2_rel hp h0 h1 (i := i) (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k) (by omega)
    exact ⟨i + 2, j + 2, k + 2, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, h1', h2, h3, ha, hb⟩
    have hk := isp_getD hp (i := k) (by omega)
    have hi2 : 2 ≤ i := by
      by_contra hc
      have : i = 0 ∨ i = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hb; omega
      · rw [e, h1] at hb; omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have e1 := drop2_rel hp h0 h1 (i := i') (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
    exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

theorem occ4123_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : occurs [4, 1, 2, 3] (drop2 p) ↔ occurs [4, 1, 2, 3] p := by
  have hl := drop2_len p
  rw [occ4123, occ4123]
  constructor
  · rintro ⟨i, j, k, m, h1', h2, h3, h4, ha, hb, hc⟩
    have e1 := drop2_rel hp h0 h1 (i := i) (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k) (by omega)
    have e4 := drop2_rel hp h0 h1 (i := m) (by omega)
    exact ⟨i+2, j+2, k+2, m+2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, m, h1', h2, h3, h4, ha, hb, hc⟩
    have hj := isp_getD hp (i := j) (by omega)
    have hi2 : 2 ≤ i := by
      by_contra hc'
      have : i = 0 ∨ i = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hc; omega
      · rw [e, h1] at hc; omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have e1 := drop2_rel hp h0 h1 (i := i') (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
    have e4 := drop2_rel hp h0 h1 (i := m') (by omega)
    exact ⟨i', j', k', m', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem occ3124_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : occurs [3, 1, 2, 4] (drop2 p) ↔ occurs [3, 1, 2, 4] p := by
  have hl := drop2_len p
  rw [occ3124, occ3124]
  constructor
  · rintro ⟨i, j, k, m, h1', h2, h3, h4, ha, hb, hc⟩
    have e1 := drop2_rel hp h0 h1 (i := i) (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k) (by omega)
    have e4 := drop2_rel hp h0 h1 (i := m) (by omega)
    exact ⟨i+2, j+2, k+2, m+2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, m, h1', h2, h3, h4, ha, hb, hc⟩
    have hj := isp_getD hp (i := j) (by omega)
    have hk := isp_getD hp (i := k) (by omega)
    have hi2 : 2 ≤ i := by
      by_contra hc'
      have : i = 0 ∨ i = 1 := by omega
      rcases this with e | e
      · -- i = 0, p i = 2. j > i so j ≥ 1. p j < p k < 2, p j ≥ 1 so p j = 1, j = 1.
        rw [e, h0] at hb hc
        have hj1 : j = 1 := by
          have hjv : p.getD j 0 = 1 := by omega
          have := isp_getD_inj hp (i := j) (j := 1) (by omega) (by omega) (by rw [hjv, h1])
          exact this
        -- k > j = 1 so k ≥ 2, p k ≥ 3
        have hk3 : 3 ≤ p.getD k 0 := by
          have := tail2_ge hp h0 h1 (i := k - 2) (by omega)
          rwa [show k - 2 + 2 = k by omega] at this
        omega
      · rw [e, h1] at hb hc
        omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    have e1 := drop2_rel hp h0 h1 (i := i') (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
    have e4 := drop2_rel hp h0 h1 (i := m') (by omega)
    exact ⟨i', j', k', m', by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem occ312_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : occurs [3, 1, 2] (drop2 p) ↔ occurs [3, 1, 2] p := by
  have hl := drop2_len p
  rw [occ312, occ312]
  constructor
  · rintro ⟨i, j, k, h1', h2, h3, ha, hb⟩
    have e1 := drop2_rel hp h0 h1 (i := i) (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k) (by omega)
    exact ⟨i + 2, j + 2, k + 2, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, h1', h2, h3, ha, hb⟩
    have hj := isp_getD hp (i := j) (by omega)
    have hk := isp_getD hp (i := k) (by omega)
    have hi2 : 2 ≤ i := by
      by_contra hc'
      have : i = 0 ∨ i = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hb
        have hj1 : j = 1 := by
          have hjv : p.getD j 0 = 1 := by omega
          have := isp_getD_inj hp (i := j) (j := 1) (by omega) (by omega) (by rw [hjv, h1])
          exact this
        have hk3 : 3 ≤ p.getD k 0 := by
          have := tail2_ge hp h0 h1 (i := k - 2) (by omega)
          rwa [show k - 2 + 2 = k by omega] at this
        omega
      · rw [e, h1] at hb
        omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have e1 := drop2_rel hp h0 h1 (i := i') (by omega)
    have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
    exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

-- 1423 in p starting with 2 1 corresponds to 312 in the tail
theorem occ1423_drop2 {n : ℕ} {p : List ℕ} (hp : IsP (n + 2) p) (h0 : p.getD 0 0 = 2)
    (h1 : p.getD 1 0 = 1) : occurs [1, 4, 2, 3] p ↔ occurs [3, 1, 2] (drop2 p) := by
  have hl := drop2_len p
  constructor
  · intro h
    rw [occ1423] at h
    obtain ⟨i, j, k, m, h1', h2, h3, h4, ha, hb, hc⟩ := h
    have hi := isp_getD hp (i := i) (by omega)
    rw [occ312]
    by_cases hi2 : 2 ≤ i
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have e1 := drop2_rel hp h0 h1 (i := i') (by omega)
      have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
      have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
      have e4 := drop2_rel hp h0 h1 (i := m') (by omega)
      -- 1423 tail gives 312 on j,k,m
      exact ⟨j', k', m', by omega, by omega, by omega, by omega, by omega⟩
    · -- i = 0 or 1
      have hj2 : 2 ≤ j := by
        by_contra hc'
        have : j = 1 := by omega
        rw [this, h1] at hc
        have hk := isp_getD hp (i := k) (by omega)
        omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 2 := ⟨j - 2, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
      have e2 := drop2_rel hp h0 h1 (i := j') (by omega)
      have e3 := drop2_rel hp h0 h1 (i := k') (by omega)
      have e4 := drop2_rel hp h0 h1 (i := m') (by omega)
      exact ⟨j', k', m', by omega, by omega, by omega, by omega, by omega⟩
  · intro h
    rw [occ312] at h
    rw [occ1423]
    obtain ⟨j, k, m, h1', h2, h3, ha, hb⟩ := h
    have e2 := drop2_rel hp h0 h1 (i := j) (by omega)
    have e3 := drop2_rel hp h0 h1 (i := k) (by omega)
    have e4 := drop2_rel hp h0 h1 (i := m) (by omega)
    have hk3 : 3 ≤ p.getD (k + 2) 0 := tail2_ge hp h0 h1 (i := k) (by omega)
    refine ⟨0, j + 2, k + 2, m + 2, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [h0]; omega
    · omega
    · omega

theorem occ312_of_occ4123 {q : List ℕ} (h : occurs [4, 1, 2, 3] q) : occurs [3, 1, 2] q := by
  rw [occ4123] at h
  rw [occ312]
  obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩ := h
  exact ⟨i, k, m, by omega, by omega, h4, by omega, by omega⟩

theorem occ312_of_occ3124 {q : List ℕ} (h : occurs [3, 1, 2, 4] q) : occurs [3, 1, 2] q := by
  rw [occ3124] at h
  rw [occ312]
  obtain ⟨i, j, k, m, h1, h2, h3, h4, ha, hb, hc⟩ := h
  exact ⟨i, j, k, by omega, by omega, by omega, ha, hb⟩

theorem SC_sub_SA (n : ℕ) : SC n ⊆ SA n := by
  intro p hp
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hp
  exact mem_SA.mpr ⟨hP, hF, h321, fun h => h312 (occ312_of_occ1423 h),
    fun h => h312 (occ312_of_occ4123 h)⟩

theorem SC_sub_SB (n : ℕ) : SC n ⊆ SB n := by
  intro p hp
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hp
  exact mem_SB.mpr ⟨hP, hF, h321, fun h => h312 (occ312_of_occ3124 h),
    fun h => h312 (occ312_of_occ4123 h)⟩

-- generic card congruence
theorem card_congr_of {S T : Set (List ℕ)} (f g : List ℕ → List ℕ)
    (hf : ∀ p ∈ S, f p ∈ T) (hg : ∀ q ∈ T, g q ∈ S)
    (hfg : ∀ p ∈ S, g (f p) = p) (hgf : ∀ q ∈ T, f (g q) = q) : S.ncard = T.ncard := by
  apply Set.ncard_congr (fun p _ => f p)
  · intro p hp; exact hf p hp
  · intro p q hp hq e
    rw [← hfg p hp, ← hfg q hq, e]
  · intro q hq
    exact ⟨g q, hg q hq, hgf q hq⟩

def C2' (n : ℕ) : Set (List ℕ) := {p | p ∈ SC n ∧ p.getD 0 0 ≠ 1}
def A21 (n : ℕ) : Set (List ℕ) := {p | p ∈ SA n ∧ p.getD 0 0 = 2}
def A31 (n : ℕ) : Set (List ℕ) := {p | p ∈ SA n ∧ p.getD 0 0 = 3}
def B21 (n : ℕ) : Set (List ℕ) := {p | p ∈ SB n ∧ p.getD 0 0 = 2}
def B31 (n : ℕ) : Set (List ℕ) := {p | p ∈ SB n ∧ p.getD 0 0 = 3}

theorem C2_head {n : ℕ} {p : List ℕ} (hp : p ∈ C2' (n + 2)) :
    p.getD 0 0 = 2 ∧ p.getD 1 0 = 1 := by
  obtain ⟨hpC, h0⟩ := hp
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hpC
  exact ⟨headC hP hF h321 h312 (by omega) h0, (second_eq_one hP hF h321 (by omega) h0).2⟩

theorem C2_drop {n : ℕ} {p : List ℕ} (hp : p ∈ C2' (n + 2)) : drop2 p ∈ SC n := by
  obtain ⟨h0, h1⟩ := C2_head hp
  obtain ⟨hpC, -⟩ := hp
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hpC
  rw [mem_SC]
  refine ⟨isp_drop2 hP h0 h1, fish_drop2 hP h0 h1 hF, ?_, ?_⟩
  · rwa [occ321_drop2 hP h0 h1]
  · rwa [occ312_drop2 hP h0 h1]

theorem C2_add {n : ℕ} {q : List ℕ} (hq : q ∈ SC n) : add2 q ∈ C2' (n + 2) := by
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hq
  have hP' : IsP (n + 2) (add2 q) := isp_add2 hP
  have h0 : (add2 q).getD 0 0 = 2 := rfl
  have h1 : (add2 q).getD 1 0 = 1 := rfl
  have hd : drop2 (add2 q) = q := drop2_add2 q
  refine ⟨mem_SC.mpr ⟨hP', fish_add2 hP hF, ?_, ?_⟩, by rw [h0]; omega⟩
  · rw [← occ321_drop2 hP' h0 h1, hd]; exact h321
  · rw [← occ312_drop2 hP' h0 h1, hd]; exact h312

theorem card_C2 (n : ℕ) : (C2' (n + 2)).ncard = (SC n).ncard := by
  apply card_congr_of drop2 add2
  · intro p hp; exact C2_drop hp
  · intro q hq; exact C2_add hq
  · intro p hp
    obtain ⟨h0, h1⟩ := C2_head hp
    exact add2_drop2 (mem_SC.mp hp.1).1 h0 h1
  · intro q _; exact drop2_add2 q

theorem A21_head {n : ℕ} {p : List ℕ} (hp : p ∈ A21 (n + 2)) : p.getD 1 0 = 1 := by
  obtain ⟨hpA, h0⟩ := hp
  obtain ⟨hP, hF, h321, -, -⟩ := mem_SA.mp hpA
  exact (second_eq_one hP hF h321 (by omega) (by omega)).2

theorem A21_drop {n : ℕ} {p : List ℕ} (hp : p ∈ A21 (n + 2)) : drop2 p ∈ SC n := by
  have h1 := A21_head hp
  obtain ⟨hpA, h0⟩ := hp
  obtain ⟨hP, hF, h321, h1423, -⟩ := mem_SA.mp hpA
  rw [mem_SC]
  refine ⟨isp_drop2 hP h0 h1, fish_drop2 hP h0 h1 hF, ?_, ?_⟩
  · rwa [occ321_drop2 hP h0 h1]
  · rwa [← occ1423_drop2 hP h0 h1]

theorem A21_add {n : ℕ} {q : List ℕ} (hq : q ∈ SC n) : add2 q ∈ A21 (n + 2) := by
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hq
  obtain ⟨-, -, -, h1423, h4123⟩ := mem_SA.mp (SC_sub_SA n hq)
  have hP' : IsP (n + 2) (add2 q) := isp_add2 hP
  have h0 : (add2 q).getD 0 0 = 2 := rfl
  have h1 : (add2 q).getD 1 0 = 1 := rfl
  have hd : drop2 (add2 q) = q := drop2_add2 q
  refine ⟨mem_SA.mpr ⟨hP', fish_add2 hP hF, ?_, ?_, ?_⟩, h0⟩
  · rw [← occ321_drop2 hP' h0 h1, hd]; exact h321
  · rw [occ1423_drop2 hP' h0 h1, hd]; exact h312
  · rw [← occ4123_drop2 hP' h0 h1, hd]; exact h4123

theorem card_A21 (n : ℕ) : (A21 (n + 2)).ncard = (SC n).ncard := by
  apply card_congr_of drop2 add2
  · intro p hp; exact A21_drop hp
  · intro q hq; exact A21_add hq
  · intro p hp
    have h1 := A21_head hp
    exact add2_drop2 (mem_SA.mp hp.1).1 hp.2 h1
  · intro q _; exact drop2_add2 q

theorem B21_head {n : ℕ} {p : List ℕ} (hp : p ∈ B21 (n + 2)) : p.getD 1 0 = 1 := by
  obtain ⟨hpB, h0⟩ := hp
  obtain ⟨hP, hF, h321, -, -⟩ := mem_SB.mp hpB
  exact (second_eq_one hP hF h321 (by omega) (by omega)).2

theorem B21_drop {n : ℕ} {p : List ℕ} (hp : p ∈ B21 (n + 2)) : drop2 p ∈ SB n := by
  have h1 := B21_head hp
  obtain ⟨hpB, h0⟩ := hp
  obtain ⟨hP, hF, h321, h3124, h4123⟩ := mem_SB.mp hpB
  rw [mem_SB]
  refine ⟨isp_drop2 hP h0 h1, fish_drop2 hP h0 h1 hF, ?_, ?_, ?_⟩
  · rwa [occ321_drop2 hP h0 h1]
  · rwa [occ3124_drop2 hP h0 h1]
  · rwa [occ4123_drop2 hP h0 h1]

theorem B21_add {n : ℕ} {q : List ℕ} (hq : q ∈ SB n) : add2 q ∈ B21 (n + 2) := by
  obtain ⟨hP, hF, h321, h3124, h4123⟩ := mem_SB.mp hq
  have hP' : IsP (n + 2) (add2 q) := isp_add2 hP
  have h0 : (add2 q).getD 0 0 = 2 := rfl
  have h1 : (add2 q).getD 1 0 = 1 := rfl
  have hd : drop2 (add2 q) = q := drop2_add2 q
  refine ⟨mem_SB.mpr ⟨hP', fish_add2 hP hF, ?_, ?_, ?_⟩, h0⟩
  · rw [← occ321_drop2 hP' h0 h1, hd]; exact h321
  · rw [← occ3124_drop2 hP' h0 h1, hd]; exact h3124
  · rw [← occ4123_drop2 hP' h0 h1, hd]; exact h4123

theorem card_B21 (n : ℕ) : (B21 (n + 2)).ncard = (SB n).ncard := by
  apply card_congr_of drop2 add2
  · intro p hp; exact B21_drop hp
  · intro q hq; exact B21_add hq
  · intro p hp
    have h1 := B21_head hp
    exact add2_drop2 (mem_SB.mp hp.1).1 hp.2 h1
  · intro q _; exact drop2_add2 q

-- ======== The "3 1" class for B ========

def beta (n : ℕ) : List ℕ := 3 :: 1 :: (List.range' 4 n ++ [2])

theorem beta_len (n : ℕ) : (beta n).length = n + 3 := by simp [beta]

theorem beta_getD_mid (n : ℕ) {i : ℕ} (hi : i < n) : (beta n).getD (i + 2) 0 = i + 4 := by
  rw [gdz _ _ (by rw [beta_len]; omega)]
  simp only [beta, List.getElem_cons_succ]
  rw [List.getElem_append_left (by simpa using hi)]
  simp
  omega

theorem beta_getD_last (n : ℕ) : (beta n).getD (n + 2) 0 = 2 := by
  rw [gdz _ _ (by rw [beta_len]; omega)]
  simp only [beta, List.getElem_cons_succ]
  rw [List.getElem_append_right (by simp)]
  simp

theorem incr_chain (p : List ℕ) (hincr : ∀ i j, 2 ≤ i → i < j → j < p.length → p.getD i 0 < p.getD j 0)
    (hbase : 4 ≤ p.getD 2 0) :
    ∀ i, 2 ≤ i → i < p.length → i + 2 ≤ p.getD i 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi2 hil
    by_cases h2 : i = 2
    · subst h2; omega
    · have hprev := ih (i - 1) (by omega) (by omega) (by omega)
      have := hincr (i - 1) i (by omega) (by omega) hil
      omega

theorem B31_unique {n : ℕ} {p : List ℕ} (hp : p ∈ B31 (n + 3)) : p = beta n := by
  obtain ⟨hpB, h0⟩ := hp
  obtain ⟨hP, hF, h321, h3124, h4123⟩ := mem_SB.mp hpB
  have hl := isp_len hP
  have h1 : p.getD 1 0 = 1 := (second_eq_one hP hF h321 (by omega) (by omega)).2
  have h2mem : 2 ∈ p := (isp_mem hP 2).mpr ⟨by omega, by omega⟩
  have h2lt := ps_lt h2mem
  have h2v := ps_getD h2mem
  have h2ge : 2 ≤ ps p 2 := pos_ge_two hP h1 (by omega) h2mem (by omega) (by omega)
  have h2ne2 : ps p 2 ≠ 2 ∨ p.length = 3 := by
    by_cases hl3 : p.length = 3
    · exact Or.inr hl3
    left
    intro e
    rw [e] at h2v
    have h4mem : 4 ∈ p := (isp_mem hP 4).mpr ⟨by omega, by omega⟩
    have h4lt := ps_lt h4mem
    have h4v := ps_getD h4mem
    have h4ge : 2 ≤ ps p 4 := pos_ge_two hP h1 (by omega) h4mem (by omega) (by omega)
    have h4ne : ps p 4 ≠ 2 := by
      intro e'; rw [e'] at h4v; omega
    apply h3124
    rw [occ3124]
    refine ⟨0, 1, 2, ps p 4, by omega, by omega, by omega, h4lt, ?_, ?_, ?_⟩
    · rw [h1, h2v]; omega
    · rw [h2v, h0]; omega
    · rw [h0, h4v]; omega
  have h2ge3 : 3 ≤ ps p 2 ∨ p.length = 3 := by
    rcases h2ne2 with h | h
    · left; omega
    · right; exact h
  have h2last : ps p 2 = p.length - 1 := by
    by_contra hc
    have hps3 : 3 ≤ ps p 2 := by
      rcases h2ge3 with h | h
      · exact h
      · omega
    have hj : ps p 2 + 1 < p.length := by omega
    have hy := isp_getD hP hj
    have hyne : p.getD (ps p 2 + 1) 0 ≠ 2 := by
      intro e
      have := isp_getD_inj hP (i := ps p 2 + 1) (j := ps p 2) hj h2lt (by rw [e, h2v])
      omega
    have hy1 : p.getD (ps p 2 + 1) 0 ≠ 1 := by
      intro e
      have := isp_getD_inj hP (i := ps p 2 + 1) (j := 1) hj (by omega) (by rw [e, h1])
      omega
    have hy3 : p.getD (ps p 2 + 1) 0 ≠ 3 := by
      intro e
      have := isp_getD_inj hP (i := ps p 2 + 1) (j := 0) hj (by omega) (by rw [e, h0])
      omega
    apply h3124
    rw [occ3124]
    refine ⟨0, 1, ps p 2, ps p 2 + 1, by omega, by omega, by omega, hj, ?_, ?_, ?_⟩
    · rw [h1, h2v]; omega
    · rw [h2v, h0]; omega
    · rw [h0]; omega
  have hlastv : p.getD (p.length - 1) 0 = 2 := by rw [← h2last]; exact h2v
  have hincr : ∀ i j, 2 ≤ i → i < j → j + 1 < p.length → p.getD i 0 < p.getD j 0 := by
    intro i j hi hij hj
    by_contra hc
    have hne : p.getD i 0 ≠ p.getD j 0 := by
      intro e; have := isp_getD_inj hP (i := i) (j := j) (by omega) (by omega) e; omega
    have hji : p.getD j 0 < p.getD i 0 := by omega
    have hjl := isp_getD hP (i := j) (by omega)
    have hjne2 : p.getD j 0 ≠ 2 := by
      intro e
      have := isp_getD_inj hP (i := j) (j := p.length - 1) (by omega) (by omega) (by rw [e, hlastv])
      omega
    have hjne1 : p.getD j 0 ≠ 1 := by
      intro e
      have := isp_getD_inj hP (i := j) (j := 1) (by omega) (by omega) (by rw [e, h1])
      omega
    apply h321
    rw [occ321]
    refine ⟨i, j, p.length - 1, hij, ?_, ?_, ?_, hji⟩
    · omega
    · omega
    · rw [hlastv]; omega
  by_cases hn0 : n = 0
  · -- length 3: p = [3, 1, 2]
    subst hn0
    have hlen3 : p.length = 3 := by omega
    have hlast2 : p.getD 2 0 = 2 := by
      have := hlastv; rwa [show p.length - 1 = 2 by omega] at this
    apply List.ext_getElem
    · rw [beta_len]; omega
    · intro i hi hi'
      rw [← gdz p i hi]
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl
      · simpa [beta] using h0
      · simpa [beta] using h1
      · rw [hlast2]; rfl
  -- value at position 2 is at least 4
  have hp2ge : 4 ≤ p.getD 2 0 := by
    have hb := isp_getD hP (i := 2) (by omega)
    have hne1 : p.getD 2 0 ≠ 1 := by
      intro e; have := isp_getD_inj hP (i := 2) (j := 1) (by omega) (by omega) (by rw [e, h1]); omega
    have hne3 : p.getD 2 0 ≠ 3 := by
      intro e; have := isp_getD_inj hP (i := 2) (j := 0) (by omega) (by omega) (by rw [e, h0]); omega
    have hne2 : p.getD 2 0 ≠ 2 := by
      intro e
      have := isp_getD_inj hP (i := 2) (j := p.length - 1) (by omega) (by omega) (by rw [e, hlastv])
      omega
    omega
  have hchain : ∀ i, 2 ≤ i → i + 1 < p.length → i + 2 ≤ p.getD i 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi2 him
      by_cases h2 : i = 2
      · subst h2; omega
      · have hprev := ih (i - 1) (by omega) (by omega) (by omega)
        have := hincr (i - 1) i (by omega) (by omega) (by omega)
        omega
  have hgd : ∀ i, i < p.length → p.getD i 0 = (beta n).getD i 0 := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; rw [h0]; rfl
    by_cases hi1 : i = 1
    · subst hi1; rw [h1]; rfl
    by_cases hilast : i = p.length - 1
    · rw [hilast, hlastv, show p.length - 1 = n + 2 by omega, beta_getD_last]
    · have hi2 : 2 ≤ i := by omega
      have himid : i + 1 < p.length := by omega
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
      have hi'n : i' < n := by omega
      have hlow := hchain (i' + 2) (by omega) (by omega)
      have hdown : ∀ d i, i + d = n + 1 → 2 ≤ i → p.getD i 0 + d ≤ p.getD (n + 1) 0 := by
        intro d
        induction d with
        | zero => intro i hi _; have hiz : p.getD i 0 = p.getD (n + 1) 0 := congrArg (fun t => p.getD t 0) (show i = n + 1 by omega); omega
        | succ d ih =>
          intro i hi hi2
          have h1 := ih (i + 1) (by omega) (by omega)
          have h2 := hincr i (i + 1) (by omega) (by omega) (by omega)
          omega
      have hcl := hchain (n + 1) (by omega) (by omega)
      have hv := isp_getD hP (i := n + 1) (by omega)
      have hne2 : p.getD (n + 1) 0 ≠ 2 := by
        intro e
        have := isp_getD_inj hP (i := n + 1) (j := p.length - 1) (by omega) (by omega)
          (by rw [e, hlastv])
        omega
      have htop : p.getD (n + 1) 0 = n + 3 := by omega
      have hd := hdown (n + 1 - (i' + 2)) (i' + 2) (by omega) (by omega)
      rw [beta_getD_mid n hi'n]
      omega
  apply List.ext_getElem
  · rw [beta_len]; omega
  · intro i hi hi'
    rw [← gdz p i hi, ← gdz (beta n) i hi']
    exact hgd i hi

theorem beta_getD_all (n : ℕ) {k : ℕ} (hk : k < n + 3) :
    (k = 0 ∧ (beta n).getD k 0 = 3) ∨ (k = 1 ∧ (beta n).getD k 0 = 1) ∨
    (2 ≤ k ∧ k ≤ n + 1 ∧ (beta n).getD k 0 = k + 2) ∨ (k = n + 2 ∧ (beta n).getD k 0 = 2) := by
  rcases k with _ | _ | i
  · left; exact ⟨rfl, rfl⟩
  · right; left; exact ⟨rfl, rfl⟩
  · by_cases hi : i < n
    · right; right; left
      exact ⟨by omega, by omega, beta_getD_mid n hi⟩
    · right; right; right
      have : i + 2 = n + 2 := by omega
      refine ⟨this, ?_⟩
      rw [this]; exact beta_getD_last n

theorem beta_isp (n : ℕ) : IsP (n + 3) (beta n) := by
  have hnd : (beta n).Nodup := by
    rw [beta]
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ?_⟩⟩
    · simp
    · simp
    · apply List.nodup_append.mpr
      refine ⟨List.nodup_range', by simp, ?_⟩
      intro a ha b hb
      simp at hb
      rw [List.mem_range'] at ha
      omega
  unfold IsP
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range']
  intro x
  constructor
  · intro hx
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hx
    have hkl : k < n + 3 := by rw [← beta_len n]; exact hk
    rw [← gdz _ k hk] at hkv
    rw [List.mem_range']
    rcases beta_getD_all n hkl with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> rw [h] at hkv <;>
      exact ⟨x - 1, by omega, by omega⟩
  · intro hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    -- x = 1 + i, 0 ≤ i < n+3
    by_cases h1 : i = 0
    · subst h1
      have : (beta n).getD 1 0 = 1 := rfl
      have hm := mem_getD (beta n) (i := 1) (by rw [beta_len]; omega)
      rw [this] at hm; simpa using hm
    by_cases h2 : i = 1
    · subst h2
      have : (beta n).getD (n + 2) 0 = 2 := beta_getD_last n
      have hm := mem_getD (beta n) (i := n+2) (by rw [beta_len]; omega)
      rw [this] at hm; rw [show 1 + 1 = 2 by omega]; exact hm
    by_cases h3 : i = 2
    · subst h3
      have : (beta n).getD 0 0 = 3 := rfl
      have hm := mem_getD (beta n) (i := 0) (by rw [beta_len]; omega)
      rw [this] at hm; rw [show 1 + 2 = 3 by omega]; exact hm
    · have : (beta n).getD (i - 1) 0 = 1 + i := by
        have := beta_getD_mid n (i := i - 3) (by omega)
        rw [show i - 3 + 2 = i - 1 by omega] at this
        omega
      have hm := mem_getD (beta n) (i := i - 1) (by rw [beta_len]; omega)
      rw [this] at hm; simpa using hm

theorem beta_ge2 (n : ℕ) {k : ℕ} (hk2 : 2 ≤ k) (hk : k < n + 3) : 2 ≤ (beta n).getD k 0 := by
  rcases beta_getD_all n hk with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega

theorem beta_mid_eq (n : ℕ) {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < n + 3) :
    (beta n).getD k 0 = k + 2 := by
  rcases beta_getD_all n (k := k) (by omega) with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨h, _⟩ <;> omega

theorem beta_fish (n : ℕ) : isFishburn (beta n) := by
  unfold isFishburn
  intro i j hij hj hbad
  rw [beta_len] at hj
  obtain ⟨ha, hb⟩ := hbad
  rcases i with _ | _ | i
  · have h0 : (beta n).getD 0 0 = 3 := rfl
    have h1 : (beta n).getD (0 + 1) 0 = 1 := rfl
    omega
  · have h1 : (beta n).getD (0 + 1) 0 = 1 := rfl
    have := beta_ge2 n (k := j) (by omega) hj
    omega
  · by_cases hlast : i + 2 + 1 + 1 < n + 3
    · have e1 := beta_mid_eq n (k := i + 2) (by omega) (by omega)
      have e3 := beta_mid_eq n (k := i + 2 + 1) (by omega) (by omega)
      rw [e1] at ha
      rw [show i + 1 + 1 + 1 = i + 2 + 1 by omega] at hb
      rw [e3] at hb
      by_cases hjl : j + 1 < n + 3
      · have := beta_mid_eq n (k := j) (by omega) hjl
        omega
      · have : j = n + 2 := by omega
        rw [this, beta_getD_last] at ha
        omega
    · have hje : j = n + 2 := by omega
      rw [hje, beta_getD_last] at ha
      have hpi := beta_ge2 n (k := i + 1 + 1) (by omega) (by omega)
      omega

-- value facts for beta
theorem beta_pos0 (n : ℕ) : (beta n).getD 0 0 = 3 := rfl
theorem beta_pos1 (n : ℕ) : (beta n).getD 1 0 = 1 := rfl

theorem beta_ge4_of_mid (n : ℕ) {k : ℕ} (hk2 : 2 ≤ k) (hk : k + 1 < n + 3) :
    4 ≤ (beta n).getD k 0 := by
  have := beta_mid_eq n hk2 hk; omega

theorem beta_no321 (n : ℕ) : ¬ occurs [3, 2, 1] (beta n) := by
  rw [occ321]
  rintro ⟨i, j, k, hij, hjk, hk, hkj, hji⟩
  rw [beta_len] at hk
  -- k ≤ n+2
  by_cases hi0 : i = 0
  · subst hi0
    rw [beta_pos0] at hji
    -- p[j] < 3, j ≥ 1
    by_cases hj1 : j = 1
    · subst hj1
      rw [beta_pos1] at hkj hji
      have := beta_ge2 n (k := k) (by omega) hk
      omega
    · -- j ≥ 2, p[j] < 3 and p[j] ≥ 2 so p[j] = 2, so j last
      have hj2 : 2 ≤ j := by omega
      by_cases hjl : j + 1 < n + 3
      · have := beta_ge4_of_mid n hj2 hjl
        omega
      · omega
  · by_cases hi1 : i = 1
    · subst hi1
      rw [beta_pos1] at hji
      have := beta_ge2 n (k := j) (by omega) (by omega)
      omega
    · have hi2 : 2 ≤ i := by omega
      -- i middle or last; if last no j
      by_cases hil : i + 1 < n + 3
      · have ei := beta_mid_eq n hi2 hil
        -- j > i ≥ 2
        by_cases hjl : j + 1 < n + 3
        · have ej := beta_mid_eq n (k := j) (by omega) hjl
          omega
        · -- j is last, k > j impossible
          omega
      · omega

theorem beta_no3124 (n : ℕ) : ¬ occurs [3, 1, 2, 4] (beta n) := by
  rw [occ3124]
  rintro ⟨i, j, k, m, hij, hjk, hkm, hm, hjk', hki', him⟩
  rw [beta_len] at hm
  -- p[m] > p[i] ≥ p[k]+1 ≥ p[j]+2 ≥ ...
  -- m cannot be 1 (value 1). if m last, value 2, then p[i] < 2 impossible? p[i] ≥ 1
  -- Show every entry ≥ 1, and if m = n+2, p[m]=2 so p[i]=1, so i=1.
  have hpi1 : 1 ≤ (beta n).getD i 0 := by
    by_cases h : i = 0
    · subst h; rw [beta_pos0]; omega
    · by_cases h' : i = 1
      · subst h'; rw [beta_pos1]
      · exact le_trans (by omega) (beta_ge2 n (by omega) (by omega))
  by_cases hml : m + 1 < n + 3
  · -- m not last, m ≥ 3
    have hmz : 2 ≤ m := by omega
    have em := beta_mid_eq n hmz hml
    -- p[i] < p[m] = m+2, and p[i] > p[k] > p[j]
    -- consider i
    by_cases hi0 : i = 0
    · subst hi0
      rw [beta_pos0] at hki' him
      -- p[k] < 3, k ≥ 2
      have hk2 : 2 ≤ k := by omega
      by_cases hkl : k + 1 < n + 3
      · have := beta_ge4_of_mid n hk2 hkl; omega
      · -- k last, but m > k
        omega
    · by_cases hi1 : i = 1
      · subst hi1
        rw [beta_pos1] at hki'
        have := beta_ge2 n (k := k) (by omega) (by omega)
        omega
      · have hi2 : 2 ≤ i := by omega
        by_cases hil : i + 1 < n + 3
        · have ei := beta_mid_eq n hi2 hil
          -- k > i so k ≥ i+1, k middle since k < m and m not last? k could be last? k < m and m ≤ n+1 so k ≤ n
          have hkl : k + 1 < n + 3 := by omega
          have ek := beta_mid_eq n (k := k) (by omega) hkl
          omega
        · omega
  · -- m last
    have hme : m = n + 2 := by omega
    rw [hme, beta_getD_last] at him
    -- p[i] < 2 and ≥ 1 so = 1, i = 1
    have hi1 : i = 1 := by
      by_contra hne
      by_cases hi0 : i = 0
      · subst hi0; rw [beta_pos0] at him; omega
      · have := beta_ge2 n (k := i) (by omega) (by omega); omega
    subst hi1
    rw [beta_pos1] at hki'
    have := beta_ge2 n (k := k) (by omega) (by omega)
    omega

theorem beta_no4123 (n : ℕ) : ¬ occurs [4, 1, 2, 3] (beta n) := by
  rw [occ4123]
  rintro ⟨i, j, k, m, hij, hjk, hkm, hm, hjk', hkm', hmi⟩
  rw [beta_len] at hm
  -- p[m] < p[i], p[j] < p[k] < p[m]
  -- i cannot be 1 (value 1, nothing smaller positive? values ≥1, p[m] ≥1 not <1)
  by_cases hi1 : i = 1
  · subst hi1
    rw [beta_pos1] at hmi
    have : 1 ≤ (beta n).getD m 0 := by
      by_cases h : m = 0
      · omega
      · by_cases h' : m = 1
        · omega
        · exact beta_ge2 n (by omega) (by omega) |> le_trans (by omega)
    omega
  · by_cases hi0 : i = 0
    · subst hi0
      rw [beta_pos0] at hmi
      -- p[m] < 3, m ≥ 3
      have hm2 : 2 ≤ m := by omega
      by_cases hml : m + 1 < n + 3
      · have := beta_ge4_of_mid n hm2 hml; omega
      · -- m last, p[m]=2
        have : m = n + 2 := by omega
        rw [this, beta_getD_last] at hkm' hmi
        -- p[k] < 2, k ≥ 2, k < m so k not last, so p[k] ≥ 4
        have := beta_ge4_of_mid n (k := k) (by omega) (by omega)
        omega
    · -- i ≥ 2
      have hi2 : 2 ≤ i := by omega
      by_cases hil : i + 1 < n + 3
      · have ei := beta_mid_eq n hi2 hil
        -- j > i ≥ 2, j < k < m so j not last
        have ej := beta_mid_eq n (k := j) (by omega) (by omega)
        have ek := beta_mid_eq n (k := k) (by omega) (by omega)
        -- m > k > j > i so m > i, if m not last, em = m+2 > i+2 = ei, so p[m] > p[i], contradicts p[m] < p[i]
        by_cases hml : m + 1 < n + 3
        · have em := beta_mid_eq n (k := m) (by omega) hml
          omega
        · -- m last = 2, p[k] < 2 but p[k] = k+2 ≥ 4
          have : m = n + 2 := by omega
          rw [this, beta_getD_last] at hkm'
          omega
      · -- i last, no j > i
        omega

theorem beta_mem (n : ℕ) : beta n ∈ B31 (n + 3) := by
  refine ⟨mem_SB.mpr ⟨beta_isp n, beta_fish n, beta_no321 n, beta_no3124 n, beta_no4123 n⟩, rfl⟩

theorem card_B31 (n : ℕ) : (B31 (n + 3)).ncard = 1 := by
  have : B31 (n + 3) = {beta n} := by
    ext p
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hp => B31_unique hp, fun h => h ▸ beta_mem n⟩
  rw [this, Set.ncard_singleton]

-- ======== A31: removing a leading "3 1 2" ========

def drop3 (p : List ℕ) : List ℕ := p.tail.tail.tail.map (· - 3)
def add3 (q : List ℕ) : List ℕ := 3 :: 1 :: 2 :: q.map (· + 3)

theorem getD_tail3 (l : List ℕ) (i : ℕ) : l.tail.tail.tail.getD i 0 = l.getD (i + 3) 0 := by
  rw [getD_tail, getD_tail, getD_tail]

theorem drop3_len (p : List ℕ) : (drop3 p).length = p.length - 3 := by
  simp [drop3]; omega

theorem drop3_getD (p : List ℕ) {i : ℕ} (h : i < (drop3 p).length) :
    (drop3 p).getD i 0 = p.getD (i + 3) 0 - 3 := by
  have h' : i < p.tail.tail.tail.length := by simpa [drop3] using h
  rw [gdz _ i h, ← getD_tail3]
  simp only [drop3, List.getElem_map]
  rw [gdz _ i h']

theorem add3_len (q : List ℕ) : (add3 q).length = q.length + 3 := by simp [add3]
theorem add3_getD0 (q : List ℕ) : (add3 q).getD 0 0 = 3 := rfl
theorem add3_getD1 (q : List ℕ) : (add3 q).getD 1 0 = 1 := rfl
theorem add3_getD2 (q : List ℕ) : (add3 q).getD 2 0 = 2 := rfl

theorem add3_getD (q : List ℕ) {i : ℕ} (h : i < q.length) :
    (add3 q).getD (i + 3) 0 = q.getD i 0 + 3 := by
  rw [gdz _ _ (by simp [add3]; omega), gdz _ _ h]
  simp [add3]

theorem drop3_add3 (q : List ℕ) : drop3 (add3 q) = q := by
  simp only [drop3, add3, List.tail_cons, List.map_map]
  rw [List.map_congr_left (g := id) ?_, List.map_id]
  intro x _; simp

-- tail entries are ≥ 4
theorem tail3_ge {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) {i : ℕ} (hi : i + 3 < p.length) :
    4 ≤ p.getD (i + 3) 0 := by
  have hb := isp_getD hp hi
  have hne : ∀ k, k < 3 → p.getD (i + 3) 0 ≠ p.getD k 0 := by
    intro k hk e
    have := isp_getD_inj hp (i := i + 3) (j := k) hi (by omega) e
    omega
  have e0 := hne 0 (by omega)
  have e1 := hne 1 (by omega)
  have e2 := hne 2 (by omega)
  omega

theorem drop3_rel {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) {i : ℕ} (hi : i < (drop3 p).length) :
    p.getD (i + 3) 0 = (drop3 p).getD i 0 + 3 := by
  have hl := drop3_len p
  have := tail3_ge hp h0 h1 h2 (i := i) (by omega)
  rw [drop3_getD p hi]
  omega

theorem isp_add3 {n : ℕ} {q : List ℕ} (hq : IsP n q) : IsP (n + 3) (add3 q) := by
  have hnd : (add3 q).Nodup := by
    have hqn := isp_nodup hq
    have hm : (q.map (· + 3)).Nodup := hqn.map (fun a b h => by omega)
    have hnot : ∀ c, c < 3 → ∀ y ∈ q, ¬ (y + 3 = c) := by
      intro c hc y hy e; omega
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hm⟩⟩⟩
    · simp only [List.mem_cons, List.mem_map, not_or]
      refine ⟨by omega, by omega, ?_⟩
      intro h; obtain ⟨y, hy, e⟩ := h; have := (isp_mem hq y).mp hy; omega
    · simp only [List.mem_cons, List.mem_map, not_or]
      refine ⟨by omega, ?_⟩
      intro h; obtain ⟨y, hy, e⟩ := h; have := (isp_mem hq y).mp hy; omega
    · simp only [List.mem_map]
      intro h; obtain ⟨y, hy, e⟩ := h; have := (isp_mem hq y).mp hy; omega
  unfold IsP
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range']
  intro x
  constructor
  · intro hx
    simp only [add3, List.mem_cons, List.mem_map] at hx
    rw [List.mem_range']
    rcases hx with rfl | rfl | rfl | ⟨y, hy, rfl⟩
    · exact ⟨2, by omega, by omega⟩
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
    · have := (isp_mem hq y).mp hy
      exact ⟨y + 3 - 1, by omega, by omega⟩
  · intro hx
    rw [List.mem_range'] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [add3, List.mem_cons, List.mem_map]
    by_cases h0 : i = 0
    · right; left; omega
    by_cases h1 : i = 1
    · right; right; left; omega
    by_cases h2 : i = 2
    · left; omega
    · right; right; right
      refine ⟨1 + i - 3, (isp_mem hq _).mpr ⟨by omega, by omega⟩, by omega⟩

theorem add3_drop3 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) : add3 (drop3 p) = p := by
  have hl := isp_len hp
  have hdl := drop3_len p
  have hgd : ∀ k, k < p.length → p.getD k 0 = (add3 (drop3 p)).getD k 0 := by
    intro k hk
    rcases k with _ | _ | _ | i
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · have e1 := drop3_rel hp h0 h1 h2 (i := i) (by omega)
      have e2 := add3_getD (drop3 p) (i := i) (by omega)
      rw [show i + 1 + 1 + 1 = i + 3 by omega]
      omega
  apply List.ext_getElem
  · rw [add3_len]; omega
  · intro i hi hi'
    rw [← gdz p i hi', ← gdz (add3 (drop3 p)) i hi]
    exact (hgd i hi').symm

theorem isp_drop3 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) : IsP n (drop3 p) := by
  have hl := isp_len hp
  have hdl := drop3_len p
  have hnd : (drop3 p).Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro a b hab
    have ha : a.1 < (drop3 p).length := a.2
    have hb : b.1 < (drop3 p).length := b.2
    have ea := drop3_rel hp h0 h1 h2 (i := a.1) ha
    have eb := drop3_rel hp h0 h1 h2 (i := b.1) hb
    simp only at hab
    rw [← gdz _ _ ha, ← gdz _ _ hb] at hab
    have := isp_getD_inj hp (i := a.1 + 3) (j := b.1 + 3) (by omega) (by omega) (by omega)
    exact Fin.ext (by omega)
  unfold IsP
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range']
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hx
    have e := drop3_rel hp h0 h1 h2 (i := i) hi
    rw [gdz _ _ hi] at e
    have hb := isp_getD hp (i := i + 3) (by omega)
    rw [List.mem_range']
    have hge4 := tail3_ge hp h0 h1 h2 (i := i) (by omega)
    exact ⟨x - 1, by omega, by omega⟩
  · intro hx
    rw [List.mem_range'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    -- value 1+t+3 = 4+t occurs in p at some position ≥ 3
    have hmem : 1 + t + 3 ∈ p := (isp_mem hp _).mpr ⟨by omega, by omega⟩
    obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
    rw [← gdz _ k hk] at hkv
    have hk3 : 3 ≤ k := by
      by_contra hc
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 3 := ⟨k - 3, by omega⟩
    have e := drop3_rel hp h0 h1 h2 (i := i) (by omega)
    have : (drop3 p).getD i 0 = 1 + t := by omega
    have hm := mem_getD (drop3 p) (i := i) (by omega)
    rw [this] at hm
    simpa using hm

theorem fish_drop3 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) (hF : isFishburn p) : isFishburn (drop3 p) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := drop3_len p
  have hpl := isp_len hp
  have e1 := drop3_rel hp h0 h1 h2 (i := i) (by omega)
  have e2 := drop3_rel hp h0 h1 h2 (i := j) (by omega)
  have e3 := drop3_rel hp h0 h1 h2 (i := i + 1) (by omega)
  rw [show i + 1 + 3 = i + 3 + 1 by omega] at e3
  apply hF (i + 3) (j + 3) (by omega) (by omega)
  obtain ⟨ha, hb⟩ := hbad
  constructor <;> omega

theorem fish_add3 {n : ℕ} {q : List ℕ} (hq : IsP n q) (hF : isFishburn q) :
    isFishburn (add3 q) := by
  unfold isFishburn at *
  intro i j hij hj hbad
  have hl := add3_len q
  have hql := isp_len hq
  obtain ⟨ha, hb⟩ := hbad
  have hjm : (add3 q).getD j 0 ∈ add3 q := mem_getD _ hj
  have hjv := (isp_mem (isp_add3 hq) _).mp hjm
  have hP' := isp_add3 hq
  rcases i with _ | _ | _ | i
  · -- i = 0: p[0] = 3 = p[j]+1, p[j] = 2 at position 2, j > 1
    have e0 : (add3 q).getD 0 0 = 3 := rfl
    have e0' : (add3 q).getD (0 + 1) 0 = 1 := rfl
    rw [e0] at ha
    rw [e0'] at hb
    have hj2 : (add3 q).getD j 0 = 2 := by omega
    have := isp_getD_inj hP' (i := j) (j := 2) hj (by omega) (by rw [hj2]; rfl)
    omega
  · -- i = 1: p[1] = 1
    have e1 : (add3 q).getD (0 + 1) 0 = 1 := rfl
    rw [e1] at ha
    omega
  · -- i = 2: p[2] = 2 = p[j] + 1, p[j] = 1 at position 1 < j
    have e2 : (add3 q).getD (1 + 1) 0 = 2 := rfl
    rw [e2] at ha
    have e2' : (add3 q).getD (1 + 1 + 1) 0 = (add3 q).getD (0 + 1 + 1 + 1) 0 := rfl
    have hj1 : (add3 q).getD j 0 = 1 := by omega
    have := isp_getD_inj hP' (i := j) (j := 1) hj (by omega) (by rw [hj1]; rfl)
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
    have e1 := add3_getD q (i := i) (by omega)
    have e2 := add3_getD q (i := j') (by omega)
    have e3 := add3_getD q (i := i + 1) (by omega)
    apply hF i j' (by omega) (by omega)
    rw [show i + 1 + 1 + 1 = i + 3 by omega] at ha
    rw [e1] at ha
    rw [e2] at ha hb
    rw [show i + 1 + 1 + 1 + 1 = i + 1 + 3 by omega, e3] at hb
    constructor <;> omega

theorem occ321_drop3 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) : occurs [3, 2, 1] (drop3 p) ↔ occurs [3, 2, 1] p := by
  have hl := drop3_len p
  have hpl := isp_len hp
  rw [occ321, occ321]
  constructor
  · rintro ⟨i, j, k, h1', h2', h3, ha, hb⟩
    have e1 := drop3_rel hp h0 h1 h2 (i := i) (by omega)
    have e2 := drop3_rel hp h0 h1 h2 (i := j) (by omega)
    have e3 := drop3_rel hp h0 h1 h2 (i := k) (by omega)
    exact ⟨i + 3, j + 3, k + 3, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨i, j, k, h1', h2', h3, ha, hb⟩
    have hge : ∀ t, 3 ≤ t → t < p.length → 4 ≤ p.getD t 0 := by
      intro t ht htl
      have := tail3_ge hp h0 h1 h2 (i := t - 3) (by omega)
      rwa [show t - 3 + 3 = t by omega] at this
    have hi2 : 3 ≤ i := by
      by_contra hc
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with e | e | e
      · rw [e, h0] at hb
        by_cases hj1 : j = 1
        · rw [hj1, h1] at ha
          have hkb := isp_getD hp (i := k) h3
          omega
        · by_cases hj2 : j = 2
          · rw [hj2, h2] at ha
            have := hge k (by omega) h3
            omega
          · have := hge j (by omega) (by omega)
            omega
      · rw [e, h1] at hb
        have hjb := isp_getD hp (i := j) (by omega)
        omega
      · rw [e, h2] at hb
        have := hge j (by omega) (by omega)
        omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
    have e1 := drop3_rel hp h0 h1 h2 (i := i') (by omega)
    have e2 := drop3_rel hp h0 h1 h2 (i := j') (by omega)
    have e3 := drop3_rel hp h0 h1 h2 (i := k') (by omega)
    exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

theorem occ1423_drop3 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) :
    occurs [1, 4, 2, 3] p ↔ occurs [3, 1, 2] (drop3 p) := by
  have hl := drop3_len p
  have hpl := isp_len hp
  have hge : ∀ t, 3 ≤ t → t < p.length → 4 ≤ p.getD t 0 := by
    intro t ht htl
    have := tail3_ge hp h0 h1 h2 (i := t - 3) (by omega)
    rwa [show t - 3 + 3 = t by omega] at this
  constructor
  · intro h
    rw [occ1423] at h
    obtain ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩ := h
    rw [occ312]
    -- j ≥ 3 always, since p[j] is the largest of the four and > p[m] > p[k] > p[i] ≥ 1
    have hpi := isp_getD hp (i := i) (by omega)
    have hj3 : 3 ≤ j := by
      by_contra hcj
      have : j = 1 ∨ j = 2 := by omega
      rcases this with e | e
      · rw [e, h1] at hc
        have := isp_getD hp (i := m) (by omega)
        omega
      · rw [e, h2] at hc
        -- p[m] < 2 and p[k] < p[m], p[i] < p[k]; positions m > k > j = 2 so m,k ≥ 3
        have hmk := hge m (by omega) hm
        omega
    -- k, m ≥ 3
    by_cases hk3 : 3 ≤ k
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
      have e2 := drop3_rel hp h0 h1 h2 (i := j') (by omega)
      have e3 := drop3_rel hp h0 h1 h2 (i := k') (by omega)
      have e4 := drop3_rel hp h0 h1 h2 (i := m') (by omega)
      exact ⟨j', k', m', by omega, by omega, by omega, by omega, by omega⟩
    · -- k ≤ 2, but k > j ≥ 3
      omega
  · intro h
    rw [occ312] at h
    obtain ⟨j, k, m, hjk, hkm, hm, ha, hb⟩ := h
    rw [occ1423]
    have e2 := drop3_rel hp h0 h1 h2 (i := j) (by omega)
    have e3 := drop3_rel hp h0 h1 h2 (i := k) (by omega)
    have e4 := drop3_rel hp h0 h1 h2 (i := m) (by omega)
    have hk4 := hge (k + 3) (by omega) (by omega)
    refine ⟨1, j + 3, k + 3, m + 3, by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · rw [h1]; omega
    · omega
    · omega

theorem no4123_of_lead312 {n : ℕ} {p : List ℕ} (hp : IsP (n + 3) p) (h0 : p.getD 0 0 = 3)
    (h1 : p.getD 1 0 = 1) (h2 : p.getD 2 0 = 2) (hF : isFishburn p)
    (h321 : ¬ occurs [3, 2, 1] p) (h1423 : ¬ occurs [1, 4, 2, 3] p) : ¬ occurs [4, 1, 2, 3] p := by
  intro h
  rw [occ4123] at h
  obtain ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩ := h
  have hpl := isp_len hp
  have hge : ∀ t, 3 ≤ t → t < p.length → 4 ≤ p.getD t 0 := by
    intro t ht htl
    have := tail3_ge hp h0 h1 h2 (i := t - 3) (by omega)
    rwa [show t - 3 + 3 = t by omega] at this
  have hmj := isp_getD hp (i := j) (by omega)
  -- p[i] > p[m] > p[k] > p[j] ≥ 1 so p[i] ≥ 4, hence i ≥ 3 or i = 0
  by_cases hi0 : i = 0
  · rw [hi0, h0] at hc
    -- p[m] < 3, m > k > j > 0
    by_cases hm2 : m = 2
    · -- m = 2, k = ?, j
      omega
    · by_cases hm1 : m = 1
      · omega
      · have := hge m (by omega) hm
        omega
  · by_cases hi1 : i = 1
    · rw [hi1, h1] at hc
      have := isp_getD hp (i := m) hm
      omega
    · by_cases hi2 : i = 2
      · rw [hi2, h2] at hc
        -- p[m] < 2, m ≥ 3? m > i = 2 so m ≥ 3, p[m] ≥ 4
        have := hge m (by omega) hm
        omega
      · -- i ≥ 3, all four in tail: 4123 gives 312 in tail gives 1423
        have hi3 : 3 ≤ i := by omega
        apply h1423
        rw [occ1423_drop3 hp h0 h1 h2, occ312]
        have hl := drop3_len p
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 3 := ⟨i - 3, by omega⟩
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 3 := ⟨k - 3, by omega⟩
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 3 := ⟨m - 3, by omega⟩
        have e1 := drop3_rel hp h0 h1 h2 (i := i') (by omega)
        have e2 := drop3_rel hp h0 h1 h2 (i := j') (by omega)
        have e3 := drop3_rel hp h0 h1 h2 (i := k') (by omega)
        have e4 := drop3_rel hp h0 h1 h2 (i := m') (by omega)
        exact ⟨i', j', k', by omega, by omega, by omega, by omega, by omega⟩

def A312 (n : ℕ) : Set (List ℕ) := {p | p ∈ A31 n ∧ p.getD 2 0 = 2}
def A314 (n : ℕ) : Set (List ℕ) := {p | p ∈ A31 n ∧ p.getD 2 0 ≠ 2}

theorem A31_second {n : ℕ} {p : List ℕ} (hp : p ∈ A31 (n + 3)) : p.getD 1 0 = 1 := by
  obtain ⟨hpA, h0⟩ := hp
  obtain ⟨hP, hF, h321, -, -⟩ := mem_SA.mp hpA
  exact (second_eq_one hP hF h321 (by omega) (by omega)).2

theorem A312_drop {n : ℕ} {p : List ℕ} (hp : p ∈ A312 (n + 3)) : drop3 p ∈ SC n := by
  obtain ⟨hpA, h2⟩ := hp
  have h1 := A31_second hpA
  obtain ⟨hpSA, h0⟩ := hpA
  obtain ⟨hP, hF, h321, h1423, -⟩ := mem_SA.mp hpSA
  rw [mem_SC]
  refine ⟨isp_drop3 hP h0 h1 h2, fish_drop3 hP h0 h1 h2 hF, ?_, ?_⟩
  · rwa [occ321_drop3 hP h0 h1 h2]
  · rwa [← occ1423_drop3 hP h0 h1 h2]

theorem A312_add {n : ℕ} {q : List ℕ} (hq : q ∈ SC n) : add3 q ∈ A312 (n + 3) := by
  obtain ⟨hP, hF, h321, h312⟩ := mem_SC.mp hq
  have hP' : IsP (n + 3) (add3 q) := isp_add3 hP
  have h0 : (add3 q).getD 0 0 = 3 := rfl
  have h1 : (add3 q).getD 1 0 = 1 := rfl
  have h2 : (add3 q).getD 2 0 = 2 := rfl
  have hd : drop3 (add3 q) = q := drop3_add3 q
  have hFish := fish_add3 hP hF
  have h321' : ¬ occurs [3, 2, 1] (add3 q) := by
    rwa [← occ321_drop3 hP' h0 h1 h2, hd]
  have h1423' : ¬ occurs [1, 4, 2, 3] (add3 q) := by
    rwa [occ1423_drop3 hP' h0 h1 h2, hd]
  have h4123' := no4123_of_lead312 hP' h0 h1 h2 hFish h321' h1423'
  exact ⟨⟨mem_SA.mpr ⟨hP', hFish, h321', h1423', h4123'⟩, h0⟩, h2⟩

theorem card_A312 (n : ℕ) : (A312 (n + 3)).ncard = (SC n).ncard := by
  apply card_congr_of drop3 add3
  · intro p hp; exact A312_drop hp
  · intro q hq; exact A312_add hq
  · intro p hp
    obtain ⟨hpA, h2⟩ := hp
    have h1 := A31_second hpA
    exact add3_drop3 (mem_SA.mp hpA.1).1 hpA.2 h1 h2
  · intro q _; exact drop3_add3 q

theorem A314_third {n : ℕ} {p : List ℕ} (hp : p ∈ A314 (n + 4)) : p.getD 2 0 = 4 := by
  obtain ⟨⟨hpSA, h0⟩, hne2⟩ := hp
  have hpA : p ∈ A31 (n + 4) := ⟨hpSA, h0⟩
  obtain ⟨hP, hF, h321, h1423, h4123⟩ := mem_SA.mp hpSA
  have h1 := A31_second (n := n + 1) hpA
  have hpl := isp_len hP
  have hlen : 3 ≤ p.length := by
    by_contra hc
    have hb := isp_getD hP (i := 2) (by omega)
    omega
  have hb := isp_getD hP (i := 2) (by omega)
  have hne1 : p.getD 2 0 ≠ 1 := by
    intro e; have := isp_getD_inj hP (i := 2) (j := 1) (by omega) (by omega) (by rw [e, h1]); omega
  have hne3 : p.getD 2 0 ≠ 3 := by
    intro e; have := isp_getD_inj hP (i := 2) (j := 0) (by omega) (by omega) (by rw [e, h0]); omega
  have hge4 : 4 ≤ p.getD 2 0 := by omega
  by_contra hne4
  have hge5 : 5 ≤ p.getD 2 0 := by omega
  have h4mem : 4 ∈ p := (isp_mem hP 4).mpr ⟨by omega, by omega⟩
  have h2mem : 2 ∈ p := (isp_mem hP 2).mpr ⟨by omega, by omega⟩
  have h4lt := ps_lt h4mem
  have h2lt := ps_lt h2mem
  have h4v := ps_getD h4mem
  have h2v := ps_getD h2mem
  have h4ge : 3 ≤ ps p 4 := by
    have := pos_ge_two hP h1 (by omega) h4mem (by omega) (by omega)
    by_contra hc
    have he : ps p 4 = 2 := by omega
    rw [he] at h4v
    omega
  have h2ge : 3 ≤ ps p 2 := by
    have := pos_ge_two hP h1 (by omega) h2mem (by omega) (by omega)
    by_contra hc
    have he : ps p 2 = 2 := by omega
    rw [he] at h2v
    omega
  by_cases h24 : ps p 2 < ps p 4
  · apply h1423
    rw [occ1423]
    refine ⟨1, 2, ps p 2, ps p 4, by omega, h2ge, h24, h4lt, ?_, ?_, ?_⟩
    · rw [h1, h2v]; omega
    · rw [h2v, h4v]; omega
    · rw [h4v]; omega
  · have h42 : ps p 4 < ps p 2 := by
      have : ps p 4 ≠ ps p 2 := by
        intro e; rw [e] at h4v; omega
      omega
    apply h321
    rw [occ321]
    refine ⟨2, ps p 4, ps p 2, h4ge, h42, h2lt, ?_, ?_⟩
    · rw [h2v, h4v]; omega
    · rw [h4v]; omega

-- ======== A31: removing the "4" at position 2 ========

def dn4 (x : ℕ) : ℕ := if x > 4 then x - 1 else x
def up4 (x : ℕ) : ℕ := if x ≥ 4 then x + 1 else x

def del4 (p : List ℕ) : List ℕ := p.take 2 ++ (p.drop 3).map dn4
def ins4 (q : List ℕ) : List ℕ := q.take 2 ++ 4 :: (q.drop 2).map up4

theorem dn4_up4 (x : ℕ) : dn4 (up4 x) = x := by
  unfold dn4 up4; split_ifs <;> omega

theorem up4_dn4 {x : ℕ} (hx : x ≠ 4) : up4 (dn4 x) = x := by
  unfold dn4 up4; split_ifs <;> omega

theorem dn4_lt_dn4 {a b : ℕ} (ha : a ≠ 4) (hb : b ≠ 4) (h : a < b) : dn4 a < dn4 b := by
  unfold dn4; split_ifs <;> omega

theorem dn4_le {a : ℕ} : dn4 a ≤ a := by unfold dn4; split_ifs <;> omega

theorem up4_lt_up4 {a b : ℕ} (h : a < b) : up4 a < up4 b := by
  unfold up4; split_ifs <;> omega

theorem del4_len (p : List ℕ) (h : 3 ≤ p.length) : (del4 p).length = p.length - 1 := by
  simp [del4]; omega

theorem ins4_len (q : List ℕ) (h : 2 ≤ q.length) : (ins4 q).length = q.length + 1 := by
  simp [ins4]; omega

theorem del4_getD_lo (p : List ℕ) {i : ℕ} (hi : i < 2) (hl : 2 ≤ p.length) :
    (del4 p).getD i 0 = p.getD i 0 := by
  have : i < (p.take 2).length := by simp; omega
  rw [del4, List.getD_append _ _ _ _ this, List.getD_eq_getElem _ _ this,
    List.getD_eq_getElem _ _ (by omega)]
  simp

theorem del4_getD_hi (p : List ℕ) {i : ℕ} (hi : i + 1 < p.length) (hi2 : 2 ≤ i) :
    (del4 p).getD i 0 = dn4 (p.getD (i + 1) 0) := by
  have ht : (p.take 2).length = 2 := by simp; omega
  have hge : ¬ i < (p.take 2).length := by omega
  rw [del4, List.getD_append_right _ _ _ _ (by omega)]
  rw [ht]
  have hd : i - 2 < ((p.drop 3).map dn4).length := by simp; omega
  rw [gdz _ _ hd]
  simp only [List.getElem_map, List.getElem_drop]
  rw [gdz p (i + 1) (by omega)]
  congr 2
  omega

theorem ins4_getD_lo (q : List ℕ) {i : ℕ} (hi : i < 2) (hl : 2 ≤ q.length) :
    (ins4 q).getD i 0 = q.getD i 0 := by
  have : i < (q.take 2).length := by simp; omega
  rw [ins4, List.getD_append _ _ _ _ this, List.getD_eq_getElem _ _ this,
    List.getD_eq_getElem _ _ (by omega)]
  simp

theorem ins4_getD_two (q : List ℕ) (hl : 2 ≤ q.length) : (ins4 q).getD 2 0 = 4 := by
  have ht : (q.take 2).length = 2 := by simp; omega
  rw [ins4, List.getD_append_right _ _ _ _ (by omega), ht]
  rfl

theorem ins4_getD_hi (q : List ℕ) {i : ℕ} (hi : i < q.length) (hi2 : 2 ≤ i) :
    (ins4 q).getD (i + 1) 0 = up4 (q.getD i 0) := by
  have ht : (q.take 2).length = 2 := by simp; omega
  rw [ins4, List.getD_append_right _ _ _ _ (by omega), ht]
  rw [show i + 1 - 2 = (i - 2) + 1 by omega, getD_consS]
  have hd : i - 2 < ((q.drop 2).map up4).length := by simp; omega
  rw [gdz _ _ hd]
  simp only [List.getElem_map, List.getElem_drop]
  rw [gdz q i hi]
  congr 2
  omega

def Ok4 (n : ℕ) (p : List ℕ) : Prop :=
  IsP (n + 4) p ∧ p.getD 0 0 = 3 ∧ p.getD 1 0 = 1 ∧ p.getD 2 0 = 4

theorem ok4_of_A314 {n : ℕ} {p : List ℕ} (hp : p ∈ A314 (n + 4)) : Ok4 n p :=
  ⟨(mem_SA.mp hp.1.1).1, hp.1.2, A31_second (n := n + 1) hp.1, A314_third hp⟩

theorem A314_len {n : ℕ} {p : List ℕ} (hp : Ok4 n p) : p.length = n + 4 :=
  isp_len hp.1

theorem A314_ne4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {k : ℕ} (hk : k ≠ 2)
    (hkl : k < p.length) : p.getD k 0 ≠ 4 := by
  intro e
  have h3 := hp.2.2.2
  have hP := hp.1
  have := isp_getD_inj hP (i := k) (j := 2) hkl (by have := A314_len hp; omega) (by omega)
  exact hk this

-- entries of del4 in terms of p
theorem del4_entry {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {i : ℕ}
    (hi : i < (del4 p).length) :
    (i < 2 ∧ (del4 p).getD i 0 = p.getD i 0) ∨
    (2 ≤ i ∧ (del4 p).getD i 0 = dn4 (p.getD (i + 1) 0) ∧ p.getD (i + 1) 0 ≠ 4) := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  by_cases h : i < 2
  · left; exact ⟨h, del4_getD_lo p h (by omega)⟩
  · right
    refine ⟨by omega, del4_getD_hi p (by omega) (by omega), ?_⟩
    exact A314_ne4 hp (by omega) (by omega)

theorem del4_isp {n : ℕ} {p : List ℕ} (hp : Ok4 n p) : IsP (n + 3) (del4 p) := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  have hP := hp.1
  have h0 : p.getD 0 0 = 3 := hp.2.1
  have h4 := hp.2.2.2
  have hnd : (del4 p).Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro a b hab
    simp only at hab
    have ha : a.1 < (del4 p).length := a.2
    have hb : b.1 < (del4 p).length := b.2
    rw [← gdz _ _ ha, ← gdz _ _ hb] at hab
    -- compare source positions
    have key : ∀ x y, x < (del4 p).length → y < (del4 p).length →
        (del4 p).getD x 0 = (del4 p).getD y 0 → x = y := by
      intro x y hx hy e
      -- source index
      let src := fun t => if t < 2 then t else t + 1
      have hsx : src x < p.length := by simp only [src]; split_ifs <;> omega
      have hsy : src y < p.length := by simp only [src]; split_ifs <;> omega
      have vx : (del4 p).getD x 0 = dn4 (p.getD (src x) 0) := by
        rcases del4_entry hp hx with ⟨h, hv⟩ | ⟨h, hv, _⟩
        · simp only [src, if_pos h]; rw [hv]; unfold dn4
          have : ¬ p.getD x 0 > 4 ∨ True := Or.inr trivial
          -- p[x] is 3 or 1
          have hx01 : x = 0 ∨ x = 1 := by omega
          rcases hx01 with rfl | rfl
          · rw [h0]; simp [dn4]
          · have h1 := hp.2.2.1
            rw [h1]; simp [dn4]
        · simp only [src, if_neg (by omega : ¬ x < 2)]; exact hv
      have vy : (del4 p).getD y 0 = dn4 (p.getD (src y) 0) := by
        rcases del4_entry hp hy with ⟨h, hv⟩ | ⟨h, hv, _⟩
        · simp only [src, if_pos h]; rw [hv]
          have hy01 : y = 0 ∨ y = 1 := by omega
          rcases hy01 with rfl | rfl
          · rw [h0]; simp [dn4]
          · have h1 := hp.2.2.1
            rw [h1]; simp [dn4]
        · simp only [src, if_neg (by omega : ¬ y < 2)]; exact hv
      have nx : p.getD (src x) 0 ≠ 4 := by
        by_cases h : x < 2
        · have hx01 : x = 0 ∨ x = 1 := by omega
          simp only [src, if_pos h]
          rcases hx01 with rfl | rfl
          · rw [h0]; omega
          · have h1 := hp.2.2.1
            rw [h1]; omega
        · simp only [src, if_neg h]
          exact A314_ne4 hp (by omega) (by omega)
      have ny : p.getD (src y) 0 ≠ 4 := by
        by_cases h : y < 2
        · have hy01 : y = 0 ∨ y = 1 := by omega
          simp only [src, if_pos h]
          rcases hy01 with rfl | rfl
          · rw [h0]; omega
          · have h1 := hp.2.2.1
            rw [h1]; omega
        · simp only [src, if_neg h]
          exact A314_ne4 hp (by omega) (by omega)
      have ev : p.getD (src x) 0 = p.getD (src y) 0 := by
        have := congrArg up4 (vx.symm.trans (e.trans vy))
        rwa [up4_dn4 nx, up4_dn4 ny] at this
      have := isp_getD_inj hP hsx hsy ev
      -- src injective
      simp only [src] at this
      split_ifs at this <;> omega
    exact Fin.ext (key a.1 b.1 ha hb hab)
  unfold IsP
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range']
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hx
    rw [← gdz _ _ hi] at hiv
    rw [List.mem_range']
    rcases del4_entry hp hi with ⟨h, hv⟩ | ⟨h, hv, hne⟩
    · rw [hv] at hiv
      have hsmall : p.getD i 0 ≤ 3 := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · omega
        · have h1 := hp.2.2.1
          omega
      have := isp_getD hP (i := i) (by omega)
      exact ⟨x - 1, by omega, by omega⟩
    · rw [hv] at hiv
      have := isp_getD hP (i := i + 1) (by omega)
      have hd : dn4 (p.getD (i + 1) 0) ≤ n + 3 := by
        unfold dn4; split_ifs <;> omega
      have hd1 : 1 ≤ dn4 (p.getD (i + 1) 0) := by
        unfold dn4; split_ifs <;> omega
      exact ⟨x - 1, by omega, by omega⟩
  · intro hx
    rw [List.mem_range'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    -- value v = 1+t ∈ 1..n+3. If v < 4, same value in p; if v ≥ 4, value v+1 in p.
    by_cases hv4 : 1 + t < 4
    · have hmem : 1 + t ∈ p := (isp_mem hP _).mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
      rw [← gdz _ k hk] at hkv
      have hk2 : k ≠ 2 := by
        intro e; rw [e, h4] at hkv; omega
      by_cases hk : k < 2
      · have := del4_getD_lo p hk (by omega)
        have hm := mem_getD (del4 p) (i := k) (by omega)
        rw [this, hkv] at hm
        simpa using hm
      · -- k ≥ 3
        have := del4_getD_hi p (i := k - 1) (by omega) (by omega)
        have hm := mem_getD (del4 p) (i := k - 1) (by omega)
        rw [this, show k - 1 + 1 = k by omega, hkv] at hm
        have : dn4 (1 + t) = 1 + t := by unfold dn4; split_ifs <;> omega
        rw [this] at hm
        simpa using hm
    · have hmem : 1 + t + 1 ∈ p := (isp_mem hP _).mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
      rw [← gdz _ k hk] at hkv
      have hk3 : 3 ≤ k := by
        by_contra hc
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        have h1 := hp.2.2.1
        rcases this with rfl | rfl | rfl <;> omega
      have := del4_getD_hi p (i := k - 1) (by omega) (by omega)
      have hm := mem_getD (del4 p) (i := k - 1) (by omega)
      rw [this, show k - 1 + 1 = k by omega, hkv] at hm
      have : dn4 (1 + t + 1) = 1 + t := by unfold dn4; split_ifs <;> omega
      rw [this] at hm
      simpa using hm

theorem A31_len {n : ℕ} {p : List ℕ} (hp : p ∈ A31 n) : p.length = n :=
  isp_len (mem_SA.mp hp.1).1

theorem A31_second' {n : ℕ} {p : List ℕ} (hp : p ∈ A31 (n + 2)) : p.getD 1 0 = 1 := by
  obtain ⟨hpSA, h0⟩ := hp
  obtain ⟨hP, hF, h321, -, -⟩ := mem_SA.mp hpSA
  exact (second_eq_one hP hF h321 (by omega) (by omega)).2

theorem ins4_del4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) : ins4 (del4 p) = p := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  have hil := ins4_len (del4 p) (by omega)
  have h4 := hp.2.2.2
  apply List.ext_getElem
  · omega
  · intro i hi hi'
    rw [← gdz _ _ hi, ← gdz _ _ hi']
    by_cases hi2 : i < 2
    · rw [ins4_getD_lo _ hi2 (by omega), del4_getD_lo p hi2 (by omega)]
    by_cases hi3 : i = 2
    · subst hi3; rw [ins4_getD_two _ (by omega), h4]
    · -- i ≥ 3
      have := ins4_getD_hi (del4 p) (i := i - 1) (by omega) (by omega)
      rw [show i - 1 + 1 = i by omega] at this
      rw [this, del4_getD_hi p (i := i - 1) (by omega) (by omega)]
      rw [show i - 1 + 1 = i by omega]
      exact up4_dn4 (A314_ne4 hp (by omega) (by omega))

theorem del4_ins4 {n : ℕ} {q : List ℕ} (hq : q ∈ A31 (n + 3)) : del4 (ins4 q) = q := by
  have hl := A31_len hq
  have h0 : q.getD 0 0 = 3 := hq.2
  have h1 := A31_second' (n := n + 1) hq
  have hil := ins4_len q (by omega)
  have hdl := del4_len (ins4 q) (by omega)
  apply List.ext_getElem
  · omega
  · intro i hi hi'
    rw [← gdz _ _ hi, ← gdz _ _ hi']
    by_cases hi2 : i < 2
    · rw [del4_getD_lo _ hi2 (by omega), ins4_getD_lo q hi2 (by omega)]
    · rw [del4_getD_hi _ (i := i) (by omega) (by omega), ins4_getD_hi q (i := i) hi' (by omega)]
      exact dn4_up4 _

theorem ins4_entry {n : ℕ} {q : List ℕ} (hq : q ∈ A31 (n + 3)) {i : ℕ}
    (hi : i < (ins4 q).length) :
    (i < 2 ∧ (ins4 q).getD i 0 = q.getD i 0) ∨ (i = 2 ∧ (ins4 q).getD i 0 = 4) ∨
    (3 ≤ i ∧ (ins4 q).getD i 0 = up4 (q.getD (i - 1) 0)) := by
  have hl := A31_len hq
  have hil := ins4_len q (by omega)
  by_cases h : i < 2
  · left; exact ⟨h, ins4_getD_lo q h (by omega)⟩
  by_cases h2 : i = 2
  · right; left; exact ⟨h2, by rw [h2]; exact ins4_getD_two q (by omega)⟩
  · right; right
    refine ⟨by omega, ?_⟩
    have := ins4_getD_hi q (i := i - 1) (by omega) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this

theorem ins4_isp {n : ℕ} {q : List ℕ} (hq : q ∈ A31 (n + 3)) : IsP (n + 4) (ins4 q) := by
  have hl := A31_len hq
  have hil := ins4_len q (by omega)
  have hP := (mem_SA.mp hq.1).1
  have h0 : q.getD 0 0 = 3 := hq.2
  have h1 := A31_second' (n := n + 1) hq
  have hup4ne : ∀ x, up4 x ≠ 4 := by intro x; unfold up4; split_ifs <;> omega
  have hnd : (ins4 q).Nodup := by
    apply List.nodup_iff_injective_getElem.mpr
    intro a b hab
    simp only at hab
    have ha : a.1 < (ins4 q).length := a.2
    have hb : b.1 < (ins4 q).length := b.2
    rw [← gdz _ _ ha, ← gdz _ _ hb] at hab
    apply Fin.ext
    -- source
    rcases ins4_entry hq ha with ⟨hxa, hva⟩ | ⟨hxa, hva⟩ | ⟨hxa, hva⟩ <;>
    rcases ins4_entry hq hb with ⟨hxb, hvb⟩ | ⟨hxb, hvb⟩ | ⟨hxb, hvb⟩
    · rw [hva, hvb] at hab
      exact isp_getD_inj hP (by omega) (by omega) hab
    · exfalso
      rw [hva, hvb] at hab
      have : a.1 = 0 ∨ a.1 = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hab; omega
      · rw [e, h1] at hab; omega
    · exfalso
      rw [hva, hvb] at hab
      have hq' := isp_getD hP (i := b.1 - 1) (by omega)
      have : a.1 = 0 ∨ a.1 = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hab
        have hne3 : q.getD (b.1 - 1) 0 ≠ 3 := by
          intro ee; have := isp_getD_inj hP (i := b.1 - 1) (j := 0) (by omega) (by omega) (by rw [ee, h0]); omega
        have hne1 : q.getD (b.1 - 1) 0 ≠ 1 := by
          intro ee; have := isp_getD_inj hP (i := b.1 - 1) (j := 1) (by omega) (by omega) (by rw [ee, h1]); omega
        unfold up4 at hab; split_ifs at hab <;> omega
      · rw [e, h1] at hab
        have hne3 : q.getD (b.1 - 1) 0 ≠ 3 := by
          intro ee; have := isp_getD_inj hP (i := b.1 - 1) (j := 0) (by omega) (by omega) (by rw [ee, h0]); omega
        have hne1 : q.getD (b.1 - 1) 0 ≠ 1 := by
          intro ee; have := isp_getD_inj hP (i := b.1 - 1) (j := 1) (by omega) (by omega) (by rw [ee, h1]); omega
        unfold up4 at hab; split_ifs at hab <;> omega
    · exfalso
      rw [hva, hvb] at hab
      have : b.1 = 0 ∨ b.1 = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hab; omega
      · rw [e, h1] at hab; omega
    · omega
    · exfalso
      rw [hva, hvb] at hab
      exact hup4ne _ hab.symm
    · exfalso
      rw [hva, hvb] at hab
      have hq' := isp_getD hP (i := a.1 - 1) (by omega)
      have : b.1 = 0 ∨ b.1 = 1 := by omega
      rcases this with e | e
      · rw [e, h0] at hab
        have hne3 : q.getD (a.1 - 1) 0 ≠ 3 := by
          intro ee; have := isp_getD_inj hP (i := a.1 - 1) (j := 0) (by omega) (by omega) (by rw [ee, h0]); omega
        have hne1 : q.getD (a.1 - 1) 0 ≠ 1 := by
          intro ee; have := isp_getD_inj hP (i := a.1 - 1) (j := 1) (by omega) (by omega) (by rw [ee, h1]); omega
        unfold up4 at hab; split_ifs at hab <;> omega
      · rw [e, h1] at hab
        have hne3 : q.getD (a.1 - 1) 0 ≠ 3 := by
          intro ee; have := isp_getD_inj hP (i := a.1 - 1) (j := 0) (by omega) (by omega) (by rw [ee, h0]); omega
        have hne1 : q.getD (a.1 - 1) 0 ≠ 1 := by
          intro ee; have := isp_getD_inj hP (i := a.1 - 1) (j := 1) (by omega) (by omega) (by rw [ee, h1]); omega
        unfold up4 at hab; split_ifs at hab <;> omega
    · exfalso
      rw [hva, hvb] at hab
      exact hup4ne _ hab
    · rw [hva, hvb] at hab
      have := up4_lt_up4 (a := q.getD (a.1 - 1) 0) (b := q.getD (b.1 - 1) 0)
      have hinj : q.getD (a.1 - 1) 0 = q.getD (b.1 - 1) 0 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := up4_lt_up4 hlt; omega
        · have := up4_lt_up4 hgt; omega
      have := isp_getD_inj hP (i := a.1 - 1) (j := b.1 - 1) (by omega) (by omega) hinj
      omega
  unfold IsP
  rw [List.perm_ext_iff_of_nodup hnd List.nodup_range']
  intro x
  constructor
  · intro hx
    obtain ⟨i, hi, hiv⟩ := List.mem_iff_getElem.mp hx
    rw [← gdz _ _ hi] at hiv
    rw [List.mem_range']
    rcases ins4_entry hq hi with ⟨h, hv⟩ | ⟨h, hv⟩ | ⟨h, hv⟩
    · rw [hv] at hiv
      have := isp_getD hP (i := i) (by omega)
      have hs : q.getD i 0 ≤ 3 := by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> omega
      exact ⟨x - 1, by omega, by omega⟩
    · rw [hv] at hiv
      exact ⟨x - 1, by omega, by omega⟩
    · rw [hv] at hiv
      have := isp_getD hP (i := i - 1) (by omega)
      unfold up4 at hiv
      split_ifs at hiv <;> exact ⟨x - 1, by omega, by omega⟩
  · intro hx
    rw [List.mem_range'] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    by_cases hv4 : 1 + t = 4
    · have hm := mem_getD (ins4 q) (i := 2) (by omega)
      rw [ins4_getD_two q (by omega)] at hm
      rw [show 1 + 1 * t = 4 by omega]; exact hm
    by_cases hlt : 1 + t < 4
    · have hmem : 1 + t ∈ q := (isp_mem hP _).mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
      rw [← gdz _ k hk] at hkv
      by_cases hk2 : k < 2
      · have hm := mem_getD (ins4 q) (i := k) (by omega)
        rw [ins4_getD_lo q hk2 (by omega), hkv] at hm
        simpa using hm
      · have hm := mem_getD (ins4 q) (i := k + 1) (by omega)
        rw [ins4_getD_hi q (i := k) hk (by omega), hkv] at hm
        have : up4 (1 + t) = 1 + t := by unfold up4; split_ifs <;> omega
        rw [this] at hm
        simpa using hm
    · -- value ≥ 5 comes from value - 1 ≥ 4 in q
      have hmem : 1 + t - 1 ∈ q := (isp_mem hP _).mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp hmem
      rw [← gdz _ k hk] at hkv
      have hk2 : 2 ≤ k := by
        by_contra hc
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have hm := mem_getD (ins4 q) (i := k + 1) (by omega)
      rw [ins4_getD_hi q (i := k) hk hk2, hkv] at hm
      have : up4 (1 + t - 1) = 1 + t := by unfold up4; split_ifs <;> omega
      rw [this] at hm
      simpa using hm

-- index correspondence between p and del4 p
def src4 (i : ℕ) : ℕ := if i < 2 then i else i + 1

theorem src4_lt {i : ℕ} (h : i < 2) : src4 i = i := by simp [src4, h]
theorem src4_ge {i : ℕ} (h : 2 ≤ i) : src4 i = i + 1 := by simp [src4]; omega

theorem src4_mono {i j : ℕ} (h : i < j) : src4 i < src4 j := by
  unfold src4; split_ifs <;> omega

theorem src4_le (i : ℕ) : i ≤ src4 i := by unfold src4; split_ifs <;> omega

theorem del4_val {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {i : ℕ}
    (hi : i < (del4 p).length) : (del4 p).getD i 0 = dn4 (p.getD (src4 i) 0) := by
  rcases del4_entry hp hi with ⟨h, hv⟩ | ⟨h, hv, _⟩
  · rw [src4_lt h, hv]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : p.getD 0 0 = 3 := hp.2.1
      rw [h0]; simp [dn4]
    · have h1 := hp.2.2.1
      rw [h1]; simp [dn4]
  · rw [src4_ge h]; exact hv

theorem del4_src_ne4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {i : ℕ}
    (hi : i < (del4 p).length) : p.getD (src4 i) 0 ≠ 4 := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  by_cases h : i < 2
  · rw [src4_lt h]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · have h0 : p.getD 0 0 = 3 := hp.2.1
      omega
    · have h1 := hp.2.2.1
      omega
  · rw [src4_ge (by omega)]
    exact A314_ne4 hp (by omega) (by omega)

theorem src4_surj {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {k : ℕ} (hk : k < p.length)
    (hk2 : k ≠ 2) : ∃ i, i < (del4 p).length ∧ src4 i = k := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  by_cases h : k < 2
  · exact ⟨k, by omega, src4_lt h⟩
  · exact ⟨k - 1, by omega, by rw [src4_ge (by omega)]; omega⟩

-- order preservation
theorem del4_lt_iff {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {i j : ℕ}
    (hi : i < (del4 p).length) (hj : j < (del4 p).length) :
    (del4 p).getD i 0 < (del4 p).getD j 0 ↔ p.getD (src4 i) 0 < p.getD (src4 j) 0 := by
  rw [del4_val hp hi, del4_val hp hj]
  have ni := del4_src_ne4 hp hi
  have nj := del4_src_ne4 hp hj
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases Nat.lt_or_ge (p.getD (src4 j) 0) (p.getD (src4 i) 0) with hlt | hge
    · have := dn4_lt_dn4 nj ni hlt; omega
    · have : p.getD (src4 i) 0 = p.getD (src4 j) 0 := by omega
      rw [this] at h; omega
  · intro h
    exact dn4_lt_dn4 ni nj h

-- ======== Fishburn and patterns under del4 ========

theorem A314_start {n : ℕ} {p : List ℕ} (hp : Ok4 n p) :
    p.getD 0 0 = 3 ∧ p.getD 1 0 = 1 ∧ p.getD 2 0 = 4 :=
  ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩

theorem val3_pos {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {k : ℕ} (hk : k < p.length)
    (h : p.getD k 0 = 3) : k = 0 := by
  have hP := hp.1
  exact isp_getD_inj hP hk (by have := A314_len hp; omega) (by rw [h]; exact hp.2.1.symm)

theorem src4_succ {i : ℕ} (h : i ≠ 1) : src4 (i + 1) = src4 i + 1 := by
  unfold src4; split_ifs <;> omega

theorem src4_lt_len {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {i : ℕ}
    (hi : i < (del4 p).length) : src4 i < p.length := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  unfold src4; split_ifs <;> omega

-- dn4 preserves "successor" relations except for the pair (5, 3)
theorem dn4_succ_iff {x y : ℕ} (hx : x ≠ 4) (hy : y ≠ 4) (hy3 : y ≠ 3) :
    dn4 x = dn4 y + 1 ↔ x = y + 1 := by
  unfold dn4; split_ifs <;> omega

theorem dn4_lt_iff_val {x y : ℕ} (hx : x ≠ 4) (hy : y ≠ 4) : dn4 x < dn4 y ↔ x < y := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    rcases Nat.lt_or_ge x y with hlt | hge
    · omega
    · rcases Nat.lt_or_ge y x with hlt | hge'
      · have := dn4_lt_dn4 hy hx hlt; omega
      · have : x = y := by omega
        rw [this] at h; omega
  · exact dn4_lt_dn4 hx hy

theorem fish_del4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) :
    isFishburn (del4 p) ↔ isFishburn p := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  have hP := hp.1
  obtain ⟨h0, h1, h4⟩ := A314_start hp
  have hd1 : (del4 p).getD 1 0 = 1 := by rw [del4_getD_lo p (by omega) (by omega), h1]
  constructor
  · intro hF
    unfold isFishburn at *
    intro i j hij hj hbad
    obtain ⟨ha, hb⟩ := hbad
    -- j ≠ 2
    have hj2 : j ≠ 2 := by
      intro e; rw [e, h4] at ha
      -- p i = 5, i + 1 < 2 so i = 0
      have : i = 0 := by omega
      rw [this, h0] at ha; omega
    have hi2 : i ≠ 2 := by
      intro e; rw [e, h4] at ha
      -- p j = 3 so j = 0
      have := val3_pos hp (by omega) (by omega)
      omega
    have hi1 : i ≠ 1 := by
      intro e; rw [e, h1] at ha
      have := isp_getD hP (i := j) hj
      omega
    obtain ⟨i', hi', hsi⟩ := src4_surj hp (k := i) (by omega) hi2
    obtain ⟨j', hj', hsj⟩ := src4_surj hp (k := j) (by omega) hj2
    -- successor
    have hi'1 : i' ≠ 1 := by
      intro e
      have : src4 i' = 1 := by rw [e]; rfl
      omega
    have hsucc : src4 (i' + 1) = i + 1 := by rw [src4_succ hi'1, hsi]
    have hi'1l : i' + 1 < (del4 p).length := by
      -- i' + 1 ≤ j' - 1 < ...
      have := src4_mono (i := i') (j := j') 
      -- src i' = i, src j' = j, i + 1 < j
      by_contra hc
      push Not at hc
      have : j' ≤ i' + 1 := by omega
      rcases Nat.lt_or_ge i' j' with hlt | hge
      · have hs := src4_mono hlt
        rw [hsi, hsj] at hs
        have : j' = i' + 1 := by omega
        rw [this, src4_succ hi'1, hsi] at hsj
        omega
      · have : src4 j' ≤ src4 i' := by
          unfold src4; split_ifs <;> omega
        rw [hsi, hsj] at this
        omega
    have hij' : i' + 1 < j' := by
      by_contra hc
      have hle : j' ≤ i' + 1 := by omega
      rcases Nat.lt_or_ge i' j' with hlt | hge
      · have : j' = i' + 1 := by omega
        have hs := src4_succ hi'1
        rw [← this, hsj, hsi] at hs
        omega
      · have : src4 j' ≤ src4 i' := by unfold src4; split_ifs <;> omega
        rw [hsi, hsj] at this; omega
    apply hF i' j' hij' hj'
    have vi := del4_val hp hi'
    have vj := del4_val hp hj'
    have vs := del4_val hp hi'1l
    rw [hsi] at vi
    rw [hsj] at vj
    rw [hsucc] at vs
    have ni := del4_src_ne4 hp hi'
    have nj := del4_src_ne4 hp hj'
    have ns := del4_src_ne4 hp hi'1l
    rw [hsi] at ni
    rw [hsj] at nj
    rw [hsucc] at ns
    have hj3 : p.getD j 0 ≠ 3 := by
      intro e; have := val3_pos hp hj e; omega
    rw [vi, vj, vs]
    constructor
    · rw [dn4_succ_iff ni nj hj3]; exact ha
    · have e : dn4 (p.getD j 0 + 1) = dn4 (p.getD j 0) + 1 := by unfold dn4; split_ifs <;> omega
      have := (dn4_lt_iff_val (x := p.getD j 0 + 1) (y := p.getD (i + 1) 0) (by omega) ns).mpr hb
      omega
  · intro hF
    unfold isFishburn at *
    intro i j hij hj hbad
    obtain ⟨ha, hb⟩ := hbad
    have hsi := src4_lt_len hp (i := i) (by omega)
    have hsj := src4_lt_len hp (i := j) hj
    have hi1 : i ≠ 1 := by
      intro e; rw [e, hd1] at ha
      have := isp_getD hP (i := src4 j) hsj
      -- del4 value ≥ 1
      have hv := del4_val hp hj
      have : 1 ≤ (del4 p).getD j 0 := by
        rw [hv]; unfold dn4
        have := isp_getD hP hsj
        split_ifs <;> omega
      omega
    have hsucc : src4 (i + 1) = src4 i + 1 := src4_succ hi1
    have hi1l : i + 1 < (del4 p).length := by omega
    have hs1 := src4_lt_len hp hi1l
    have hidx : src4 i + 1 < src4 j := by
      have := src4_mono hij
      rw [hsucc] at this
      exact this
    apply hF (src4 i) (src4 j) hidx hsj
    have vi := del4_val hp (i := i) (by omega)
    have vj := del4_val hp hj
    have vs := del4_val hp hi1l
    rw [hsucc] at vs
    have ni := del4_src_ne4 hp (i := i) (by omega)
    have nj := del4_src_ne4 hp hj
    have ns := del4_src_ne4 hp hi1l
    rw [hsucc] at ns
    have hj3 : p.getD (src4 j) 0 ≠ 3 := by
      intro e
      have := val3_pos hp hsj e
      have := src4_le j
      omega
    rw [vi] at ha
    rw [vj] at ha hb
    rw [vs] at hb
    constructor
    · rwa [dn4_succ_iff ni nj hj3] at ha
    · have e : dn4 (p.getD (src4 j) 0 + 1) = dn4 (p.getD (src4 j) 0) + 1 := by unfold dn4; split_ifs <;> omega
      have := (dn4_lt_iff_val (x := p.getD (src4 j) 0 + 1) (y := p.getD (src4 i + 1) 0) (by omega) ns).mp (by omega)
      exact this

def idx4 (k : ℕ) : ℕ := if k < 2 then k else k - 1

theorem idx4_src4 {k : ℕ} (h : k ≠ 2) : src4 (idx4 k) = k := by
  unfold idx4 src4; split_ifs <;> omega

theorem idx4_lt_len {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {k : ℕ} (hk : k < p.length)
    (hk2 : k ≠ 2) : idx4 k < (del4 p).length := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  unfold idx4; split_ifs <;> omega

theorem idx4_mono {a b : ℕ} (h : a < b) (hb : b ≠ 2) : idx4 a < idx4 b := by
  unfold idx4; split_ifs <;> omega

-- comparison between del4 at idx4 k and p at k
theorem del4_idx_lt {n : ℕ} {p : List ℕ} (hp : Ok4 n p) {a b : ℕ}
    (ha : a < p.length) (hb : b < p.length) (ha2 : a ≠ 2) (hb2 : b ≠ 2) :
    (del4 p).getD (idx4 a) 0 < (del4 p).getD (idx4 b) 0 ↔ p.getD a 0 < p.getD b 0 := by
  have := del4_lt_iff hp (idx4_lt_len hp ha ha2) (idx4_lt_len hp hb hb2)
  rwa [idx4_src4 ha2, idx4_src4 hb2] at this

theorem occ321_del4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) :
    occurs [3, 2, 1] (del4 p) ↔ occurs [3, 2, 1] p := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  obtain ⟨h0, h1, h4⟩ := A314_start hp
  have hP := hp.1
  rw [occ321, occ321]
  constructor
  · rintro ⟨i, j, k, hij, hjk, hk, ha, hb⟩
    have hsi := src4_lt_len hp (i := i) (by omega)
    have hsj := src4_lt_len hp (i := j) (by omega)
    have hsk := src4_lt_len hp hk
    refine ⟨src4 i, src4 j, src4 k, src4_mono hij, src4_mono hjk, hsk, ?_, ?_⟩
    · exact (del4_lt_iff hp hk (by omega)).mp ha
    · exact (del4_lt_iff hp (by omega) (by omega)).mp hb
  · rintro ⟨i, j, k, hij, hjk, hk, ha, hb⟩
    -- if none is 2, transfer
    by_cases hi2 : i = 2
    · -- p i = 4 > p j > p k, all later; replace i by 0 (value 3)
      subst hi2
      rw [h4] at hb
      -- p j < 4, j ≥ 3 so p j ≠ 3, hence p j ≤ 2 < 3
      have hj3 : p.getD j 0 ≠ 3 := by intro e; have := val3_pos hp (by omega) e; omega
      have hjl : j < p.length := by omega
      have hjb := isp_getD hP hjl
      have hjne4 := A314_ne4 hp (by omega) hjl
      have hjne1 : p.getD j 0 ≠ 1 := by
        intro e
        have := isp_getD_inj hP hjl (j := 1) (by omega) (by rw [e, h1]); omega
      -- p j ≤ 2
      have hpos0 : idx4 0 < (del4 p).length := idx4_lt_len hp (by omega) (by omega)
      refine ⟨idx4 0, idx4 j, idx4 k, idx4_mono (by omega) (by omega), idx4_mono hjk (by omega),
        idx4_lt_len hp hk (by omega), ?_, ?_⟩
      · exact (del4_idx_lt hp hk hjl (by omega) (by omega)).mpr ha
      · apply (del4_idx_lt hp (a := j) (b := 0) hjl (by omega) (by omega) (by omega)).mpr
        show p.getD j 0 < p.getD 0 0
        rw [h0]; omega
    by_cases hj2 : j = 2
    · subst hj2
      rw [h4] at ha hb
      -- p i > 4, i < 2: p i is 3 or 1
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> omega
    by_cases hk2 : k = 2
    · subst hk2
      rw [h4] at ha
      have hj1 : j = 1 := by omega
      rw [hj1, h1] at ha
      omega
    · refine ⟨idx4 i, idx4 j, idx4 k, idx4_mono hij hj2, idx4_mono hjk hk2,
        idx4_lt_len hp hk hk2, ?_, ?_⟩
      · exact (del4_idx_lt hp hk (by omega) hk2 hj2).mpr ha
      · exact (del4_idx_lt hp (a := j) (b := i) (by omega) (by omega) hj2 hi2).mpr hb

theorem occ1423_del4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) :
    occurs [1, 4, 2, 3] (del4 p) ↔ occurs [1, 4, 2, 3] p := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  obtain ⟨h0, h1, h4⟩ := A314_start hp
  have hP := hp.1
  rw [occ1423, occ1423]
  constructor
  · rintro ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩
    refine ⟨src4 i, src4 j, src4 k, src4 m, src4_mono hij, src4_mono hjk, src4_mono hkm,
      src4_lt_len hp hm, ?_, ?_, ?_⟩
    · exact (del4_lt_iff hp (by omega) (by omega)).mp ha
    · exact (del4_lt_iff hp (by omega) hm).mp hb
    · exact (del4_lt_iff hp hm (by omega)).mp hc
  · rintro ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩
    -- ha : p i < p k, hb : p k < p m, hc : p m < p j
    by_cases hi2 : i = 2
    · -- p i = 4, replace by position 1
      subst hi2
      -- j, k, m > 2
      have hj2 : j ≠ 2 := by omega
      have hk2 : k ≠ 2 := by omega
      have hm2 : m ≠ 2 := by omega
      refine ⟨idx4 1, idx4 j, idx4 k, idx4 m, idx4_mono (by omega) hj2, idx4_mono hjk hk2,
        idx4_mono hkm hm2, idx4_lt_len hp hm hm2, ?_, ?_, ?_⟩
      · apply (del4_idx_lt hp (a := 1) (b := k) (by omega) (by omega) (by omega) hk2).mpr
        rw [h1]
        have := isp_getD hP (i := k) (by omega)
        have hk4 := A314_ne4 hp hk2 (by omega)
        have hk3 : p.getD k 0 ≠ 3 := by intro e; have := val3_pos hp (by omega) e; omega
        -- p i = 4 < p k
        rw [h4] at ha
        omega
      · exact (del4_idx_lt hp (by omega) hm hk2 hm2).mpr hb
      · exact (del4_idx_lt hp hm (by omega) hm2 hj2).mpr hc
    by_cases hj2 : j = 2
    · exfalso
      subst hj2
      rw [h4] at hc
      -- p m < 4, m > 2
      have hml := hm
      have hmb := isp_getD hP hml
      have hm4 := A314_ne4 hp (by omega) hml
      have hm3 : p.getD m 0 ≠ 3 := by intro e; have := val3_pos hp hml e; omega
      have hk3 : p.getD k 0 ≠ 3 := by intro e; have := val3_pos hp (by omega) e; omega
      have hkb := isp_getD hP (i := k) (by omega)
      have hk4 := A314_ne4 hp (by omega) (by omega)
      -- p k < p m < 4, both ≥ 1, not 3, so {1,2}
      -- i = 0 or 1
      have hi : i = 0 ∨ i = 1 := by omega
      -- p i < p k
      rcases hi with rfl | rfl
      · rw [h0] at ha; omega
      · rw [h1] at ha
        -- p k ≥ 2, p m > p k so p m ≥ 3, p m < 4 so p m = 3 contradiction
        have hmj : p.getD k 0 ≠ 1 := by
          intro e
          have := isp_getD_inj hP (i := k) (j := 1) (by omega) (by omega) (by rw [e, h1]); omega
        omega
    by_cases hk2 : k = 2
    · exfalso
      subst hk2
      rw [h4] at ha hb
      -- p m > 4 and p m < p j, p j < 4 because j < 2
      have hjb := isp_getD hP (i := j) (by omega)
      have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> omega
    by_cases hm2 : m = 2
    · omega
    · refine ⟨idx4 i, idx4 j, idx4 k, idx4 m, idx4_mono hij hj2, idx4_mono hjk hk2,
        idx4_mono hkm hm2, idx4_lt_len hp hm hm2, ?_, ?_, ?_⟩
      · exact (del4_idx_lt hp (by omega) (by omega) hi2 hk2).mpr ha
      · exact (del4_idx_lt hp (by omega) hm hk2 hm2).mpr hb
      · exact (del4_idx_lt hp hm (by omega) hm2 hj2).mpr hc

theorem occ4123_del4 {n : ℕ} {p : List ℕ} (hp : Ok4 n p) :
    occurs [4, 1, 2, 3] (del4 p) ↔ occurs [4, 1, 2, 3] p := by
  have hl := A314_len hp
  have hdl := del4_len p (by omega)
  obtain ⟨h0, h1, h4⟩ := A314_start hp
  have hP := hp.1
  rw [occ4123, occ4123]
  constructor
  · rintro ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩
    refine ⟨src4 i, src4 j, src4 k, src4 m, src4_mono hij, src4_mono hjk, src4_mono hkm,
      src4_lt_len hp hm, ?_, ?_, ?_⟩
    · exact (del4_lt_iff hp (by omega) (by omega)).mp ha
    · exact (del4_lt_iff hp (by omega) hm).mp hb
    · exact (del4_lt_iff hp hm (by omega)).mp hc
  · rintro ⟨i, j, k, m, hij, hjk, hkm, hm, ha, hb, hc⟩
    -- ha : p j < p k, hb : p k < p m, hc : p m < p i
    have hno2 : i ≠ 2 ∧ j ≠ 2 ∧ k ≠ 2 ∧ m ≠ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e
        subst e
        rw [h4] at hc
        -- later j,k,m increasing and < 4, and j ≥ 3
        have hjb := isp_getD hP (i := j) (by omega)
        have hj4 := A314_ne4 hp (k := j) (by omega) (by omega)
        have hj3 : p.getD j 0 ≠ 3 := by intro e; have := val3_pos hp (by omega) e; omega
        have hkb := isp_getD hP (i := k) (by omega)
        have hk4 := A314_ne4 hp (k := k) (by omega) (by omega)
        have hk3 : p.getD k 0 ≠ 3 := by intro e; have := val3_pos hp (by omega) e; omega
        have hmb := isp_getD hP hm
        have hm4 := A314_ne4 hp (by omega) hm
        have hm3 : p.getD m 0 ≠ 3 := by intro e; have := val3_pos hp hm e; omega
        have hjne1 : p.getD j 0 ≠ 1 := by
          intro e; have := isp_getD_inj hP (i := j) (j := 1) (by omega) (by omega) (by rw [e, h1]); omega
        have hkne1 : p.getD k 0 ≠ 1 := by
          intro e; have := isp_getD_inj hP (i := k) (j := 1) (by omega) (by omega) (by rw [e, h1]); omega
        have hmne1 : p.getD m 0 ≠ 1 := by
          intro e; have := isp_getD_inj hP (i := m) (j := 1) hm (by omega) (by rw [e, h1]); omega
        omega
      · intro e
        subst e
        rw [h4] at ha
        -- p i > p m > p k > 4, i < 2
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl <;> omega
      · intro e
        subst e
        rw [h4] at ha hb
        -- p m > 4, p m < p i, i < j < 2 so i = 0
        have : i = 0 := by omega
        rw [this, h0] at hc
        omega
      · intro e
        omega
    obtain ⟨hi2, hj2, hk2, hm2⟩ := hno2
    refine ⟨idx4 i, idx4 j, idx4 k, idx4 m, idx4_mono hij hj2, idx4_mono hjk hk2,
      idx4_mono hkm hm2, idx4_lt_len hp hm hm2, ?_, ?_, ?_⟩
    · exact (del4_idx_lt hp (by omega) (by omega) hj2 hk2).mpr ha
    · exact (del4_idx_lt hp (by omega) hm hk2 hm2).mpr hb
    · exact (del4_idx_lt hp hm (by omega) hm2 hi2).mpr hc

theorem ok4_ins4 {n : ℕ} {q : List ℕ} (hq : q ∈ A31 (n + 3)) : Ok4 n (ins4 q) := by
  have hl := A31_len hq
  refine ⟨ins4_isp hq, ?_, ?_, ins4_getD_two q (by omega)⟩
  · rw [ins4_getD_lo q (by omega) (by omega)]; exact hq.2
  · rw [ins4_getD_lo q (by omega) (by omega)]; exact A31_second' (n := n + 1) hq

theorem A314_del {n : ℕ} {p : List ℕ} (hp : p ∈ A314 (n + 4)) : del4 p ∈ A31 (n + 3) := by
  have hok := ok4_of_A314 hp
  obtain ⟨hpSA, h0⟩ := hp.1
  obtain ⟨hP, hF, h321, h1423, h4123⟩ := mem_SA.mp hpSA
  have hl := A314_len hok
  refine ⟨mem_SA.mpr ⟨del4_isp hok, (fish_del4 hok).mpr hF, ?_, ?_, ?_⟩, ?_⟩
  · rwa [occ321_del4 hok]
  · rwa [occ1423_del4 hok]
  · rwa [occ4123_del4 hok]
  · rw [del4_getD_lo p (by omega) (by omega)]; exact h0

theorem A31_ins {n : ℕ} {q : List ℕ} (hq : q ∈ A31 (n + 3)) : ins4 q ∈ A314 (n + 4) := by
  have hok := ok4_ins4 hq
  have hd : del4 (ins4 q) = q := del4_ins4 hq
  obtain ⟨hqSA, h0⟩ := hq
  obtain ⟨hP, hF, h321, h1423, h4123⟩ := mem_SA.mp hqSA
  have hhead : (ins4 q).getD 0 0 = 3 := hok.2.1
  have hthird : (ins4 q).getD 2 0 = 4 := hok.2.2.2
  refine ⟨⟨mem_SA.mpr ⟨hok.1, ?_, ?_, ?_, ?_⟩, hhead⟩, by omega⟩
  · rw [← fish_del4 hok, hd]; exact hF
  · rw [← occ321_del4 hok, hd]; exact h321
  · rw [← occ1423_del4 hok, hd]; exact h1423
  · rw [← occ4123_del4 hok, hd]; exact h4123

theorem card_A314 (n : ℕ) : (A314 (n + 4)).ncard = (A31 (n + 3)).ncard := by
  apply card_congr_of del4 ins4
  · intro p hp; exact A314_del hp
  · intro q hq; exact A31_ins hq
  · intro p hp; exact ins4_del4 (ok4_of_A314 hp)
  · intro q hq; exact del4_ins4 hq

theorem card_A31_split (n : ℕ) : (A31 (n + 3)).ncard = (A312 (n + 3)).ncard + (A314 (n + 3)).ncard := by
  have e : A31 (n + 3) = A312 (n + 3) ∪ A314 (n + 3) := by
    ext p
    simp only [A312, A314, Set.mem_union, Set.mem_setOf_eq]
    tauto
  have hd : Disjoint (A312 (n + 3)) (A314 (n + 3)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    exact hq.2 hp.2
  rw [e]
  exact Set.ncard_union_eq hd ((finite_SA _).subset (fun p hp => hp.1.1))
    ((finite_SA _).subset (fun p hp => hp.1.1))

-- ======== Cardinality splits ========

theorem head_cases_SA {n : ℕ} {p : List ℕ} (hp : p ∈ SA (n + 1)) :
    p.getD 0 0 = 1 ∨ p.getD 0 0 = 2 ∨ p.getD 0 0 = 3 := by
  obtain ⟨hP, hF, h321, -, h4123⟩ := mem_SA.mp hp
  by_cases h : p.getD 0 0 = 1
  · exact Or.inl h
  · rcases head23 hP hF h321 h4123 (by omega) h with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

theorem head_cases_SB {n : ℕ} {p : List ℕ} (hp : p ∈ SB (n + 1)) :
    p.getD 0 0 = 1 ∨ p.getD 0 0 = 2 ∨ p.getD 0 0 = 3 := by
  obtain ⟨hP, hF, h321, -, h4123⟩ := mem_SB.mp hp
  by_cases h : p.getD 0 0 = 1
  · exact Or.inl h
  · rcases head23 hP hF h321 h4123 (by omega) h with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)

theorem card_SA_split (n : ℕ) :
    (SA (n + 1)).ncard = (A1 (n + 1)).ncard + (A21 (n + 1)).ncard + (A31 (n + 1)).ncard := by
  have e : SA (n + 1) = A1 (n + 1) ∪ (A21 (n + 1) ∪ A31 (n + 1)) := by
    ext p
    simp only [A1, A21, A31, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hp
      rcases head_cases_SA hp with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · intro hp
      rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have d1 : Disjoint (A21 (n + 1)) (A31 (n + 1)) := by
    rw [Set.disjoint_left]; intro p hp hq; have := hp.2; have := hq.2; omega
  have d2 : Disjoint (A1 (n + 1)) (A21 (n + 1) ∪ A31 (n + 1)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    rcases hq with hq | hq
    · have := hp.2; have := hq.2; omega
    · have := hp.2; have := hq.2; omega
  have fS := finite_SA (n + 1)
  rw [e, Set.ncard_union_eq d2 (fS.subset (fun p hp => hp.1))
    (fS.subset (fun p hp => by rcases hp with hp | hp <;> exact hp.1)),
    Set.ncard_union_eq d1 (fS.subset (fun p hp => hp.1)) (fS.subset (fun p hp => hp.1))]
  omega

theorem card_SB_split (n : ℕ) :
    (SB (n + 1)).ncard = (B1 (n + 1)).ncard + (B21 (n + 1)).ncard + (B31 (n + 1)).ncard := by
  have e : SB (n + 1) = B1 (n + 1) ∪ (B21 (n + 1) ∪ B31 (n + 1)) := by
    ext p
    simp only [B1, B21, B31, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hp
      rcases head_cases_SB hp with h | h | h
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr (Or.inl ⟨hp, h⟩)
      · exact Or.inr (Or.inr ⟨hp, h⟩)
    · intro hp
      rcases hp with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  have d1 : Disjoint (B21 (n + 1)) (B31 (n + 1)) := by
    rw [Set.disjoint_left]; intro p hp hq; have := hp.2; have := hq.2; omega
  have d2 : Disjoint (B1 (n + 1)) (B21 (n + 1) ∪ B31 (n + 1)) := by
    rw [Set.disjoint_left]
    intro p hp hq
    rcases hq with hq | hq
    · have := hp.2; have := hq.2; omega
    · have := hp.2; have := hq.2; omega
  have fS := finite_SB (n + 1)
  rw [e, Set.ncard_union_eq d2 (fS.subset (fun p hp => hp.1))
    (fS.subset (fun p hp => by rcases hp with hp | hp <;> exact hp.1)),
    Set.ncard_union_eq d1 (fS.subset (fun p hp => hp.1)) (fS.subset (fun p hp => hp.1))]
  omega

theorem card_SC_split (n : ℕ) : (SC (n + 1)).ncard = (C1 (n + 1)).ncard + (C2' (n + 1)).ncard := by
  have := split_card (SC (n + 1)) (C1 (n + 1)) (C2' (n + 1)) rfl rfl (finite_SC (n + 1))
  exact this

-- ======== Small values ========

theorem perm_small {n : ℕ} {p : List ℕ} (hp : IsP n p) (hn : n ≤ 2) :
    p = [] ∨ p = [1] ∨ p = [1, 2] ∨ p = [2, 1] := by
  have hl := isp_len hp
  match p, hp, hl with
  | [], _, _ => exact Or.inl rfl
  | [a], hp, hl =>
    right; left
    have ha := isp_getD hp (i := 0) (by simp)
    simp only [getD_cons0] at ha
    simp only [List.length_cons, List.length_nil] at hl
    have : a = 1 := by omega
    rw [this]
  | [a, b], hp, hl =>
    right; right
    have ha := isp_getD hp (i := 0) (by simp)
    have hb := isp_getD hp (i := 1) (by simp)
    simp only [getD_cons0] at ha
    simp only [getD_consS, getD_cons0] at hb
    simp only [List.length_cons, List.length_nil] at hl
    have hnd := isp_nodup hp
    have hab : a ≠ b := by
      intro e
      subst e
      simp at hnd
    have : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | a :: b :: c :: t, _, hl =>
    simp only [List.length_cons] at hl
    omega

theorem A31_small {n : ℕ} (hn : n ≤ 2) : (A31 n).ncard = 0 := by
  rw [Set.ncard_eq_zero (s := A31 n) ((finite_SA n).subset (fun p hp => hp.1))]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have hP := (mem_SA.mp hp.1).1
  have hl := isp_len hP
  have h0 := hp.2
  rcases perm_small hP (show n ≤ 2 by omega) with rfl | rfl | rfl | rfl
  · simp at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0

theorem B31_small {n : ℕ} (hn : n ≤ 2) : (B31 n).ncard = 0 := by
  rw [Set.ncard_eq_zero (s := B31 n) ((finite_SB n).subset (fun p hp => hp.1))]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have hP := (mem_SB.mp hp.1).1
  have h0 := hp.2
  rcases perm_small hP (show n ≤ 2 by omega) with rfl | rfl | rfl | rfl
  · simp at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0

theorem A21_small {n : ℕ} (hn : n ≤ 1) : (A21 n).ncard = 0 := by
  rw [Set.ncard_eq_zero (s := A21 n) ((finite_SA n).subset (fun p hp => hp.1))]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have hP := (mem_SA.mp hp.1).1
  have h0 := hp.2
  rcases perm_small hP (show n ≤ 2 by omega) with rfl | rfl | rfl | rfl
  · simp at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0
  · have hl := isp_len hP; simp at hl; omega

theorem B21_small {n : ℕ} (hn : n ≤ 1) : (B21 n).ncard = 0 := by
  rw [Set.ncard_eq_zero (s := B21 n) ((finite_SB n).subset (fun p hp => hp.1))]
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have hP := (mem_SB.mp hp.1).1
  have h0 := hp.2
  rcases perm_small hP (show n ≤ 2 by omega) with rfl | rfl | rfl | rfl
  · simp at h0
  · simp [getD_cons0] at h0
  · simp [getD_cons0] at h0
  · have hl := isp_len hP; simp at hl; omega

-- ======== Recurrences ========

theorem A31_zero : (A31 0).ncard = 0 := A31_small (by omega)

theorem A31_rec (n : ℕ) : (A31 (n + 4)).ncard = (SC (n + 1)).ncard + (A31 (n + 3)).ncard := by
  rw [card_A31_split (n + 1), card_A312 (n + 1), card_A314 n]

theorem SC_rec (n : ℕ) : (SC (n + 3)).ncard = (SC (n + 2)).ncard + (SC (n + 1)).ncard := by
  rw [card_SC_split (n + 2), card_C1 (n + 2), card_C2 (n + 1)]

theorem card_SC_one : (SC 1).ncard = 1 := by
  have e : SC 1 = {[1]} := by
    ext p
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hp
      have hP := (mem_SC.mp hp).1
      rcases perm_small hP (n := 1) (by omega) with rfl | rfl | rfl | rfl
      · have := isp_len hP; simp at this
      · rfl
      · have := isp_len hP; simp at this
      · have := isp_len hP; simp at this
    · intro h; subst h
      rw [mem_SC]
      refine ⟨?_, ?_, ?_, ?_⟩
      · show IsP 1 [1]
        unfold IsP; decide
      · intro i j hij hj; simp at hj; omega
      · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
      · rw [occ312]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
  rw [e, Set.ncard_singleton]

theorem card_SC_two : (SC 2).ncard = 2 := by
  rw [card_SC_split 1, card_C1 1, card_C2 0]
  -- C2 0 = SC 0
  have h0 : (SC 0).ncard = 1 := by
    have e : SC 0 = {[]} := by
      ext p
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hp
        have hP := (mem_SC.mp hp).1
        have := isp_len hP
        exact List.eq_nil_of_length_eq_zero this
      · intro h; subst h
        rw [mem_SC]
        refine ⟨List.Perm.refl _, ?_, ?_, ?_⟩
        · intro i j _ hj; simp at hj
        · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk
        · rw [occ312]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk
    rw [e, Set.ncard_singleton]
  rw [card_SC_one, h0]

theorem SC_closed : ∀ n, 1 ≤ n → (SC n).ncard = Nat.fib (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · omega
    · rw [card_SC_one]; rfl
    · rw [card_SC_two]; rfl
    · rw [SC_rec n]
      rw [ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]
      have f1 := Nat.fib_add_two (n := n + 1)
      have f2 := Nat.fib_add_two (n := n + 2)
      have f3 := Nat.fib_add_two (n := n + 3)
      simp only [show n + 1 + 2 = n + 3 by omega, show n + 2 + 2 = n + 4 by omega,
        show n + 3 + 2 = n + 5 by omega, show n + 1 + 1 = n + 2 by omega,
        show n + 2 + 1 = n + 3 by omega, show n + 3 + 1 = n + 4 by omega] at f1 f2 f3
      simp only [show n + 1 + 1 + 1 + 1 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega,
        show n + 1 + 1 = n + 2 by omega, show n + 3 + 1 = n + 4 by omega]
      omega

theorem A31_closed : ∀ n, (A31 n).ncard + 1 = Nat.fib n ∨ (n = 0 ∧ (A31 n).ncard = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | _ | _ | n
    · right; exact ⟨rfl, A31_zero⟩
    · left; rw [A31_small (by omega)]; rfl
    · left; rw [A31_small (by omega)]; rfl
    · left
      -- A31 3 = A312 3 ∪ A314 3; A314 3 empty? size 3 third ≠ 2 maybe
      have hs := card_A31_split 0
      rw [card_A312 0] at hs
      have h0 : (SC 0).ncard = 1 := by
        have e : SC 0 = {[]} := by
          ext p
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hp
            exact List.eq_nil_of_length_eq_zero (isp_len (mem_SC.mp hp).1)
          · intro h; subst h
            rw [mem_SC]
            refine ⟨List.Perm.refl _, ?_, ?_, ?_⟩
            · intro i j _ hj; simp at hj
            · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk
            · rw [occ312]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk
        rw [e, Set.ncard_singleton]
      have hA : (A314 3).ncard = 0 := by
        -- A314 3 ⊆ A31 3, and if third ≠ 2 and starts 3,1 then length 3 forces third = 2
        rw [Set.ncard_eq_zero ((finite_SA 3).subset (fun p hp => hp.1.1))]
        ext p
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hp
        have hP := (mem_SA.mp hp.1.1).1
        have hl := isp_len hP
        have h0 : p.getD 0 0 = 3 := hp.1.2
        have h1 := A31_second (n := 0) hp.1
        have hne := hp.2
        -- entries are 1,2,3; position 2 is 2
        match p, hP, hl with
        | [a, b, c], hP, hl =>
          have hc := isp_getD hP (i := 2) (by simp)
          simp only [getD_consS, getD_cons0] at hc hne h0 h1
          have ha := isp_getD hP (i := 0) (by simp)
          have hb := isp_getD hP (i := 1) (by simp)
          simp only [getD_cons0] at ha
          simp only [getD_consS, getD_cons0] at hb
          have hnd := isp_nodup hP
          have hab : a ≠ b := by intro e; subst e; simp at hnd
          have hac : a ≠ c := by intro e; subst e; simp at hnd
          have hbc : b ≠ c := by intro e; subst e; simp at hnd
          omega
        | [], _, hl => simp at hl
        | [_], _, hl => simp at hl
        | [_, _], _, hl => simp at hl
        | _ :: _ :: _ :: _ :: _, _, hl => simp at hl
      rw [hs, h0, hA]
      rfl
    · left
      have hr := A31_rec n
      have ih1 := ih (n + 3) (by omega)
      have hsc := SC_closed (n + 1) (by omega)
      rcases ih1 with h1 | ⟨h1, -⟩
      · rw [hr, hsc]
        -- fib (n+1+1) + (fib (n+3) - 1) ... h1 : A31(n+3)+1 = fib(n+3)
        have f := Nat.fib_add_two (n := n + 2)
        simp only [show n + 2 + 2 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega] at f
        simp only [show n + 1 + 1 = n + 2 by omega, show n + 1 + 1 + 1 + 1 = n + 4 by omega]
        omega
      · omega

theorem A31_closed' {n : ℕ} (hn : 1 ≤ n) : (A31 n).ncard + 1 = Nat.fib n := by
  rcases A31_closed n with h | ⟨h, -⟩
  · exact h
  · omega

theorem SB_rec (n : ℕ) : (SB (n + 3)).ncard = (SB (n + 2)).ncard + (SB (n + 1)).ncard + 1 := by
  rw [card_SB_split (n + 2), card_B1 (n + 2), card_B21 (n + 1), card_B31 n]

theorem SA_rec (n : ℕ) :
    (SA (n + 3)).ncard = (SC (n + 2)).ncard + (SC (n + 1)).ncard + (A31 (n + 3)).ncard := by
  rw [card_SA_split (n + 2), card_A1 (n + 2), card_A21 (n + 1)]

theorem small_perm_cases {n : ℕ} {p : List ℕ} (hp : IsP n p) (hn : n ≤ 2) :
    p = [] ∨ p = [1] ∨ p = [1, 2] ∨ p = [2, 1] := perm_small hp hn

-- counts for n = 1, 2 by enumeration
theorem card_le_two_SA {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) : (SA n).ncard = Nat.fib (n + 2) - 1 := by
  have hsub : SA n ⊆ {p | p ∈ ({[]} ∪ {[1]} ∪ {[1, 2]} ∪ {[2, 1]} : Set (List ℕ))} := by
    intro p hp
    have := perm_small (mem_SA.mp hp).1 hn2
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_singleton_iff]
    tauto
  interval_cases n
  · -- n = 1: SA 1 = {[1]}
    have e : SA 1 = {[1]} := by
      ext p
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hp
        rcases perm_small (mem_SA.mp hp).1 (by omega) with rfl | rfl | rfl | rfl
        · have := isp_len (mem_SA.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · rfl
        · have := isp_len (mem_SA.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · have := isp_len (mem_SA.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
      · intro h; subst h
        rw [mem_SA]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · unfold IsP; decide
        · intro i j hij hj; simp at hj; omega
        · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
        · rw [occ1423]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
        · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
    rw [e, Set.ncard_singleton]; rfl
  · -- n = 2: SA 2 = {[1,2],[2,1]}
    have e : SA 2 = {[1, 2], [2, 1]} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hp
        rcases perm_small (mem_SA.mp hp).1 (by omega) with rfl | rfl | h | h
        · have := isp_len (mem_SA.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · have := isp_len (mem_SA.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · rw [mem_SA]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold IsP; decide
          · intro i j hij hj; simp at hj; omega
          · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
          · rw [occ1423]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
          · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
        · rw [mem_SA]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold IsP; decide
          · intro i j hij hj; simp at hj
            have : j < 2 := by simpa using hj
            omega
          · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
          · rw [occ1423]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
          · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
    rw [e, Set.ncard_pair (by decide)]; rfl

theorem card_le_two_SB {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) : (SB n).ncard = Nat.fib (n + 2) - 1 := by
  interval_cases n
  · have e : SB 1 = {[1]} := by
      ext p
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hp
        rcases perm_small (mem_SB.mp hp).1 (by omega) with rfl | rfl | rfl | rfl
        · have := isp_len (mem_SB.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · rfl
        · have := isp_len (mem_SB.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · have := isp_len (mem_SB.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
      · intro h; subst h
        rw [mem_SB]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · unfold IsP; decide
        · intro i j hij hj; simp at hj; omega
        · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
        · rw [occ3124]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
        · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
    rw [e, Set.ncard_singleton]; rfl
  · have e : SB 2 = {[1, 2], [2, 1]} := by
      ext p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hp
        rcases perm_small (mem_SB.mp hp).1 (by omega) with rfl | rfl | h | h
        · have := isp_len (mem_SB.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · have := isp_len (mem_SB.mp hp).1; simp only [List.length_cons, List.length_nil] at this; omega
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · rw [mem_SB]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold IsP; decide
          · intro i j hij hj; simp at hj; omega
          · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
          · rw [occ3124]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
          · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
        · rw [mem_SB]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · unfold IsP; decide
          · intro i j hij hj; simp at hj
            have : j < 2 := by simpa using hj
            omega
          · rw [occ321]; rintro ⟨i, j, k, _, _, hk, _, _⟩; simp at hk; omega
          · rw [occ3124]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
          · rw [occ4123]; rintro ⟨i, j, k, m, _, _, _, hm, _, _, _⟩; simp at hm; omega
    rw [e, Set.ncard_pair (by decide)]; rfl

theorem fib_pos_succ (n : ℕ) : 1 ≤ Nat.fib (n + 1) := Nat.fib_pos.mpr (by omega)

theorem SA_closed : ∀ n, 1 ≤ n → (SA n).ncard = Nat.fib (n + 2) - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · omega
    · exact card_le_two_SA (by omega) (by omega)
    · exact card_le_two_SA (by omega) (by omega)
    · have hr := SA_rec n
      rw [hr, SC_closed (n + 2) (by omega), SC_closed (n + 1) (by omega)]
      have hA := A31_closed' (n := n + 3) (by omega)
      have f1 := Nat.fib_add_two (n := n + 2)
      have f2 := Nat.fib_add_two (n := n + 3)
      simp only [show n + 2 + 2 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega] at f1
      simp only [show n + 3 + 2 = n + 5 by omega, show n + 3 + 1 = n + 4 by omega] at f2
      simp only [show n + 2 + 1 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega,
        show n + 3 + 2 = n + 5 by omega]
      have := fib_pos_succ (n + 4)
      omega

theorem SB_closed : ∀ n, 1 ≤ n → (SB n).ncard = Nat.fib (n + 2) - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases n with _ | _ | _ | n
    · omega
    · exact card_le_two_SB (by omega) (by omega)
    · exact card_le_two_SB (by omega) (by omega)
    · have hr := SB_rec n
      rw [hr, ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]
      have f1 := Nat.fib_add_two (n := n + 2)
      have f2 := Nat.fib_add_two (n := n + 3)
      simp only [show n + 2 + 2 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega] at f1
      simp only [show n + 3 + 2 = n + 5 by omega, show n + 3 + 1 = n + 4 by omega] at f2
      simp only [show n + 2 + 2 = n + 4 by omega, show n + 1 + 2 = n + 3 by omega,
        show n + 3 + 2 = n + 5 by omega]
      have h1 := fib_pos_succ (n + 3)
      have h2 := fib_pos_succ (n + 2)
      have h3 := fib_pos_succ (n + 4)
      simp only [show n + 3 + 1 = n + 4 by omega, show n + 2 + 1 = n + 3 by omega,
        show n + 4 + 1 = n + 5 by omega] at h1 h2 h3
      omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  exact ⟨SA_closed n hn, SB_closed n hn⟩
