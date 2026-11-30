import OMAStatements.S_oeis_a402155

/-!
Reduction of A402155. Credit: @kamn.

H2 asks for a geometric width bound after the 24th walker. Once the right
extent is at least twice the left extent L, each negative column -j can
have at most one more landing than +j by H1, and a landing in column L+j
compensates for that deficit. An untouched column cannot be skipped on its
first crossing. Applying the argument at every threshold gives both sign
balance and first-positive arrival. The first 24 prefixes are checked below
against the original Lean dynamics.

For the discrepancy claims, section 3.7 of the notes linked from OEIS A402155
proves a bound uniform in the number of walkers for the difference of the
discrepancies at two fixed sites. H3 is its specialization to sites m and 0.
H4 asks for a bound on the origin count about N * (1 - 2/π). The integral
identity needed for this normalization is proved below, following section 3
of the same notes.
-/

namespace OMA.R_oeis_a402155_R2
open OMA.S_oeis_a402155 Finset

def H1 : Prop := ∀ (N : ℕ) (m : ℤ), |(c N m : ℤ) - (c N (-m) : ℤ)| ≤ 1

def H2 : Prop := ∀ N : ℕ, 25 ≤ N →
    ∃ k ∈ Icc 1 N, ∀ i ∈ Icc 1 N, 2 * (-a i) ≤ a k

def H3 : Prop := ∀ m : ℤ, ∃ D : ℝ, ∀ N : ℕ,
    |((c N m : ℝ) - N * q m) - ((c N 0 : ℝ) - N * q 0)| ≤ D

def H4 : Prop := ∃ B : ℝ, ∀ N : ℕ, |(c N 0 : ℝ) - N * (1 - 2 / Real.pi)| ≤ B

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


/-- At one prefix, control all tail counts using reflected point counts and occupied columns.
Every possible deficit at j can be compensated by a landing in the distinct column L+j. -/
theorem tails_of_width (N : ℕ) (L m : ℤ) (hm : 1 ≤ m)
    (leftBound : ∀ n ∈ Icc 1 N, -a n ≤ L)
    (rightReach : ∃ k ∈ Icc 1 N, 2*L ≤ a k)
    (reflected : ∀ j : ℤ, c N (-j) ≤ c N j + 1) :
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card := by
  classical
  let s := Icc 1 N
  let t := Icc m L
  let u := t.image (fun j => L+j)
  have countNeg : ((Icc 1 N).filter (fun n => a n ≤ -m)).card = ∑ j ∈ t, c N (-j) := by
    rw [show (∑ j ∈ t, c N (-j)) = ∑ j ∈ t, (s.filter (fun n => -a n = j)).card by
      apply sum_congr rfl; intro j _
      unfold c; apply congrArg Finset.card; ext n; simp [s]; omega]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1; ext n; simp [s,t]; intro lo hi
    have := leftBound n (mem_Icc.mpr ⟨lo,hi⟩); omega
  have occupied (j : ℤ) (hj : j ∈ t) : 1 ≤ c N (L+j) := by
    obtain ⟨k,hk,hR⟩ := rightReach
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    obtain ⟨klo,khi⟩ := mem_Icc.mp hk
    obtain ⟨i,ilo,ihi,eq⟩ := positive_prefix (L+j) (by omega) k klo (by omega)
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨ilo,ihi.trans khi⟩,eq⟩⟩
  have disj : Disjoint t u := by
    apply disjoint_left.mpr
    intro j hj hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hu
    have := (mem_Icc.mp hj).2
    have := (mem_Icc.mp hb).1
    omega
  calc
    _ = ∑ j ∈ t, c N (-j) := countNeg
    _ ≤ ∑ j ∈ t, (c N j + c N (L+j)) :=
      sum_le_sum (fun j hj => (reflected j).trans (by have := occupied j hj; omega))
    _ = ∑ j ∈ t ∪ u, c N j := by
      rw [sum_add_distrib, sum_union disj, show (∑ j ∈ u, c N j) = ∑ j ∈ t, c N (L+j) from
        sum_image (by intro x _ y _ he; exact add_left_cancel he)]
    _ = (s.filter (fun n => a n ∈ t ∪ u)).card := sum_card_fiberwise_eq_card_filter s _ a
    _ ≤ _ := by
      apply card_le_card
      intro n hn
      obtain ⟨hn,h⟩ := mem_filter.mp hn
      refine mem_filter.mpr ⟨hn,?_⟩
      rcases mem_union.mp h with h | h
      · exact (mem_Icc.mp h).1
      · obtain ⟨j,hj,he⟩ := mem_image.mp h
        obtain ⟨lo,hi⟩ := mem_Icc.mp hj
        omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem early_tails (N : ℕ) (hN : N ≤ 24) (m : ℤ) (hm : 1 ≤ m) :
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card := by
  let times : List ℕ :=
    [1,4,9,11,15,24,28,42,44,47,61,64,66,77,95,130,133,135,138,144,156,164,166,169]

  let landing : ℕ → ℤ := fun n =>
    ([0,1,-1,0,2,3,0,-2,0,1,4,-1,0,5,0,-3,-1,0,1,0,2,-2,0,1] : List ℤ)[n-1]?.getD 0
  have early_hits : ∀ i : Fin 24,
      let t := times[i.val]?.getD 0
      (st t).pos = (landing (i.val+1),0) ∧
      Nat.count (fun s => (st s).pos.2 = 0) t = i.val := by
    decide +kernel
  have early_agrees (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 24) : a n = landing n := by
    let i : Fin 24 := ⟨n-1, by omega⟩
    let t := times[i.val]?.getD 0
    obtain ⟨hp,hc⟩ := early_hits i
    have hz : (st t).pos.2 = 0 := congrArg Prod.snd hp
    have nth := Nat.nth_count (p := fun s => (st s).pos.2 = 0) hz
    change Nat.count _ t = n-1 at hc
    rw [hc] at nth
    rw [a,nth]
    simpa [i, Nat.sub_add_cancel h1] using congrArg Prod.fst hp
  have table_tails : ∀ N : Fin 25, ∀ j : Fin 6,
      ((Icc 1 N.val).filter (fun n => landing n ≤ -((j.val:ℤ)+1))).card ≤
      ((Icc 1 N.val).filter (fun n => ((j.val:ℤ)+1) ≤ landing n)).card := by
    decide +kernel

  have table_lower : ∀ i : Fin 24, -3 ≤ landing (i.val+1) := by decide +kernel
  have eqn (n : ℕ) (hn : n ∈ Icc 1 N) : a n = landing n :=
    early_agrees _ (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hN)
  rw [filter_congr (s := Icc 1 N) (p := fun n => a n ≤ -m) (q := fun n => landing n ≤ -m) (fun n hn => by rw [eqn n hn]),
      filter_congr (s := Icc 1 N) (p := fun n => m ≤ a n) (q := fun n => m ≤ landing n) (fun n hn => by rw [eqn n hn])]
  by_cases hsmall : m ≤ 6
  · let j : Fin 6 := ⟨(m-1).toNat, by omega⟩
    have he : (j.val:ℤ)+1 = m := by dsimp [j]; omega
    simpa only [he] using table_tails ⟨N,by omega⟩ j
  · have empty : (Icc 1 N).filter (fun n => landing n ≤ -m) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hh
      obtain ⟨hn,hv⟩ := mem_filter.mp hh
      obtain ⟨lo,hi⟩ := mem_Icc.mp hn
      have h := table_lower ⟨n-1,by omega⟩
      simp [Nat.sub_add_cancel lo] at h
      omega
    simp [empty]


theorem tail_balance (h1 : H1) (h2 : H2) : ∀ (N : ℕ) (m : ℤ), 1 ≤ m →
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card := by
  intro N m hm
  by_cases hN : N ≤ 24
  · exact early_tails N hN m hm
  obtain ⟨k,hk,hbound⟩ := h2 N (by omega)
  let L := a k / 2
  apply tails_of_width N L m hm
  · intro i hi
    have := hbound i hi
    dsimp [L]; omega
  · exact ⟨k,hk,by dsimp [L]; omega⟩
  · intro j
    have := (abs_le.mp (h1 N j)).1
    omega

theorem sign_balance (h : ∀ (N : ℕ) (m : ℤ), 1 ≤ m →
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card) (N : ℕ) :
    ((Icc 1 N).filter (fun n => a n < 0)).card ≤
    ((Icc 1 N).filter (fun n => 0 < a n)).card := by
  convert h N 1 le_rfl using 2 <;> ext i <;> simp <;> omega

theorem first_positive (h : ∀ (N : ℕ) (m : ℤ), 1 ≤ m →
    ((Icc 1 N).filter (fun n => a n ≤ -m)).card ≤
    ((Icc 1 N).filter (fun n => m ≤ a n)).card) (m : ℤ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (ha : a n = -m) : ∃ k, 1 ≤ k ∧ k < n ∧ a k = m := by
  have hnmem : n ∈ (Icc 1 n).filter (fun j => a j ≤ -m) := by simp [ha,hn]
  have hp := (card_pos.mpr ⟨n,hnmem⟩).trans_le (h n m hm)
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨hi1,hin⟩ := mem_Icc.mp hi
  obtain ⟨j,hj1,hji,hj⟩ := positive_prefix m hm i hi1 hv
  have : i ≠ n := by rintro rfl; omega
  exact ⟨j,hj1,by omega,hj⟩

section
open Real intervalIntegral Set

lemma circle_arc : (∫ u in (0:ℝ)..1, √(2-u^2)) = 1/2 + π/4 := by
  have hs2 : √(2:ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ends : √2 * sin (π/4) = 1 := by rw [sin_pi_div_four]; nlinarith
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π/4)
    (f := fun t : ℝ => √2 * sin t) (f' := fun t => √2 * cos t)
    (g := fun u => √(2-u^2)) (fun t _ => (hasDerivAt_sin t).const_mul _)
    (by fun_prop) (by fun_prop)
  simp only [sin_zero,mul_zero,ends] at subst
  rw [← subst]
  calc
    _ = ∫ t in (0:ℝ)..π/4, 2 * cos t ^ 2 := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le (by positivity : 0 ≤ π / 4)] at ht
      have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
      have rad : 2-(√2*sin t)^2 = (√2*cos t)^2 := by
        rw [mul_pow,mul_pow,hs2]; nlinarith [sin_sq_add_cos_sq t]
      simp only [Function.comp_apply,rad,sqrt_sq (mul_nonneg (sqrt_nonneg _) hc)]
      nlinarith [show (√2*cos t)^2 = 2*cos t^2 by rw [mul_pow,hs2]]
    _ = _ := by
      rw [integral_const_mul,integral_cos_sq,cos_pi_div_four,sin_pi_div_four]
      simp only [cos_zero,sin_zero,mul_zero,sub_zero]
      nlinarith

lemma radical_integral : (∫ t in (0:ℝ)..π, √((2-cos t)^2-1)) = 2+π := by
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun t : ℝ => cos (t/2)) (f' := fun t => -(sin (t/2))/2)
    (g := fun u => √(2-u^2)) (fun t _ => by
      convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> simp <;> ring)
    (by fun_prop) (by fun_prop)
  simp only [zero_div, cos_zero,cos_pi_div_two] at subst
  rw [integral_symm (a := (0:ℝ)) (b := (1:ℝ)), circle_arc] at subst
  calc
    _ = ∫ t in (0:ℝ)..π, (-4) * (√(2-cos (t/2)^2) * (-(sin (t/2))/2)) := by
      apply integral_congr
      intro t ht
      rw [uIcc_of_le Real.pi_pos.le] at ht
      have hs : 0 ≤ sin (t/2) := sin_nonneg_of_mem_Icc
        ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
      have half : cos t = 1 - 2 * sin (t/2)^2 := by
        have hd := cos_two_mul (t/2)
        rw [show 2*(t/2)=t by ring] at hd
        nlinarith [sin_sq_add_cos_sq (t/2)]
      have rad : (2-cos t)^2-1 = (2*sin (t/2))^2 * (2-cos (t/2)^2) := by
        rw [half,show 2-cos (t/2)^2=1+sin (t/2)^2 by linarith [sin_sq_add_cos_sq (t/2)]]
        ring
      dsimp only
      rw [rad,sqrt_mul (by positivity),sqrt_sq (by positivity)]
      ring
    _ = _ := by rw [integral_const_mul]; simp only [Function.comp_apply] at subst; linarith

theorem origin_probability : q 0 = 1 - 2/π := by
  simp only [q, Int.cast_zero,zero_mul,cos_zero,mul_one]
  rw [integral_sub,integral_sub,integral_const, integral_cos,radical_integral]
  · simp; field_simp [Real.pi_ne_zero]; ring
  all_goals apply Continuous.intervalIntegrable; fun_prop

end

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a402155.main := by
  intro h1 h2 h3 h4
  have ht := tail_balance h1 h2
  refine ⟨h1, sign_balance ht, first_positive ht, ?_⟩
  intro m
  obtain ⟨D, hd⟩ := h3 m
  obtain ⟨B, hb⟩ := h4
  refine ⟨D + B, fun N => ?_⟩
  have tri := abs_sub_le ((c N m : ℝ) - N * q m) ((c N 0 : ℝ) - N * q 0) 0
  simpa using tri.trans (add_le_add (hd N) (by simpa [origin_probability] using hb N))

end OMA.R_oeis_a402155_R2
