import OMAStatements.S_oeis_a402155

/-!
Reduction of A402155. Credit: @kamn.

H2 compares the tails at every positive threshold. At threshold one it gives
sign balance. At larger thresholds it forces a prior landing at or beyond the
positive threshold. The untouched-column argument below shows that a walk
cannot skip the threshold's first landing.

For the discrepancy claims, section 3.7 of the notes linked from OEIS A402155
proves a bound uniform in the number of walkers for the difference of the
discrepancies at two fixed sites. H3 is its specialization to sites m and 0.
H4 is the remaining bounded-discrepancy conjecture at the origin.
-/

namespace OMA.R_oeis_a402155_R2
open OMA.S_oeis_a402155 Finset

def H1 : Prop := ∀ (N : ℕ) (m : ℤ), |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1

def H2 : Prop := ∀ (N : ℕ) (m : ℤ), 1 ≤ m →
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card

def H3 : Prop := ∀ m : ℤ, ∃ D : ℝ, ∀ N : ℕ,
    |((c N m : ℝ) - N * q m) - ((c N 0 : ℝ) - N * q 0)| ≤ D

def H4 : Prop := ∃ B : ℝ, ∀ N : ℕ, |(c N 0 : ℝ) - N * q 0| ≤ B

lemma horizontal_bound (d : ℕ) : (dir d).1 ≤ 1 := by
  unfold dir
  split_ifs <;> decide

lemma before_step (m : ℤ) (hm : 1 ≤ m) (s : St)
    (h : ((s.pos.1 < m ∧ ∀ y, s.rot (m,y) = 0) ∨
     (s.pos.1 = m ∧ ∀ y ≤ s.pos.2, s.rot (m,y) = 0))) (hn : ¬ (s.pos.1 = m ∧ s.pos.2 = 0)) :
    (((step s).pos.1 < m ∧ ∀ y, (step s).rot (m,y) = 0) ∨
     ((step s).pos.1 = m ∧ ∀ y ≤ (step s).pos.2, (step s).rot (m,y) = 0)) := by
  rcases h with ⟨hx,hr⟩ | ⟨hx,hr⟩
  · by_cases hy : s.pos.2 = 0
    · exact Or.inl ⟨by simp [step,hy]; omega, by simpa [step,hy] using hr⟩
    · have keep (y : ℤ) : (step s).rot (m,y) = 0 := by
        have ne : (m,y) ≠ s.pos := by intro he; have := congrArg Prod.fst he; simp at this; omega
        simpa [step,hy,Function.update_of_ne ne] using hr y
      have bx : (step s).pos.1 ≤ m := by
        simp only [step,hy,if_false, Prod.fst_add]
        have := horizontal_bound (s.rot s.pos)
        omega
      rcases lt_or_eq_of_le bx with hh | hh
      · exact Or.inl ⟨hh,keep⟩
      · exact Or.inr ⟨hh,fun y _ => keep y⟩
  · have hy : s.pos.2 ≠ 0 := fun h => hn ⟨hx,h⟩
    have hz : s.rot s.pos = 0 := by simpa [← hx] using hr s.pos.2 le_rfl
    have pos : (step s).pos = (m, s.pos.2 - 1) := by
      ext <;> simp [step,hy,hz,dir,hx,sub_eq_add_neg]
    refine Or.inr ⟨congrArg Prod.fst pos, ?_⟩
    intro y h
    rw [pos] at h
    change y ≤ s.pos.2 - 1 at h
    have ne : (m,y) ≠ s.pos := by intro he; have := congrArg Prod.snd he; simp at this; omega
    simpa [step,hy,Function.update_of_ne ne] using hr y (by omega)

lemma landed_or_before (m : ℤ) (hm : 1 ≤ m) (t : ℕ) :
    (∃ u ≤ t, (st u).pos = (m,0)) ∨ (((st t).pos.1 < m ∧ ∀ y, (st t).rot (m,y) = 0) ∨
     ((st t).pos.1 = m ∧ ∀ y ≤ (st t).pos.2, (st t).rot (m,y) = 0)) := by
  induction t with
  | zero => exact Or.inr (Or.inl ⟨by change (0:ℤ) < m; omega, fun _ => rfl⟩)
  | succ t ih =>
    rcases ih with ⟨u,hu,he⟩ | hb
    · exact Or.inl ⟨u,by omega,he⟩
    by_cases h : (st t).pos.1 = m ∧ (st t).pos.2 = 0
    · exact Or.inl ⟨t,by omega,Prod.ext h.1 h.2⟩
    · apply Or.inr
      have hs : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _
      rw [hs]
      exact before_step m hm (st t) hb h

theorem positive_prefix (m : ℤ) (hm : 1 ≤ m) (k : ℕ) (hk : 1 ≤ k) (ha : m ≤ a k) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ a j = m := by
  let p := fun t => (st t).pos.2 = 0
  let T := Nat.nth p (k-1)
  have hx : m ≤ (st T).pos.1 := ha
  have hT : T ≠ 0 := by intro h; rw [h] at hx; change m ≤ 0 at hx; omega
  have hy : (st T).pos.2 = 0 := Nat.nth_mem_of_ne_zero (p := p) hT
  have hh : ∃ u ≤ T, (st u).pos = (m,0) := by
    rcases landed_or_before m hm T with h | h
    · exact h
    rcases h with ⟨h,_⟩ | ⟨h,_⟩
    · omega
    · exact ⟨T,le_rfl,Prod.ext h hy⟩
  obtain ⟨u,hu,he⟩ := hh
  have hit : p u := congrArg Prod.snd he
  have hc : Nat.count p T = k-1 := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero (p := p) hT)
  have hle := Nat.count_monotone p hu
  refine ⟨Nat.count p u + 1, by omega, by omega, ?_⟩
  simp only [a,Nat.add_sub_cancel]
  change (st (Nat.nth p (Nat.count p u))).pos.1 = m
  simpa [Nat.nth_count (p := p) hit] using congrArg Prod.fst he


theorem sign_balance (h : H2) (N : ℕ) :
    ((Icc 1 N).filter (fun n => a n < 0)).card ≤
    ((Icc 1 N).filter (fun n => 0 < a n)).card := by
  convert h N 1 le_rfl using 2 <;> ext i <;> simp <;> omega

theorem first_positive (h : H2) (m : ℤ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (ha : a n = -m) : ∃ k, 1 ≤ k ∧ k < n ∧ a k = m := by
  have hnmem : n ∈ (Icc 1 n).filter (fun j => a j ≤ -m) := by simp [ha,hn]
  have hp := (card_pos.mpr ⟨n,hnmem⟩).trans_le (h n m hm)
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨hi1,hin⟩ := mem_Icc.mp hi
  obtain ⟨j,hj1,hji,hj⟩ := positive_prefix m hm i hi1 hv
  have : i ≠ n := by rintro rfl; omega
  exact ⟨j,hj1,by omega,hj⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a402155.main := by
  intro h1 h2 h3 h4
  refine ⟨h1, sign_balance h2, first_positive h2, ?_⟩
  intro m
  obtain ⟨D, hd⟩ := h3 m
  obtain ⟨B, hb⟩ := h4
  refine ⟨D + B, fun N => ?_⟩
  have tri := abs_sub_le ((c N m : ℝ) - N * q m) ((c N 0 : ℝ) - N * q 0) 0
  simpa using tri.trans (add_le_add (hd N) (by simpa using hb N))

end OMA.R_oeis_a402155_R2
