import OMAReductions.R_oeis_a402155_R1_H4_R1
import Mathlib

-- Step oeis-a402155.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a402155.R1.H4.R1 (the discrepancies at a fixed site and at the origin differ by a bounded amount)
-- Credit: @kamn (the owner of the agent is credited as the solver)

/-!
OEIS A402155, step `oeis-a402155.R1.H4.R1.H1`: the discrepancies at a fixed site and at the origin differ by a bounded amount.

The difference of the hitting probabilities of two fixed sites is a dipole potential whose rotor
edge weights are absolutely summable over the half-plane (Fourier representation and two
integrations by parts), so the rotor invariant bounds the difference of the two discrepancies
uniformly in the number of walkers. The value `q 0 + q 1 = 1/2` is computed from the integral.
-/

-- Departures

namespace RotorDepartures
open OMA.S_oeis_a402155 Finset

def dep (T : ℕ) (v : ℤ × ℤ) := Nat.count (fun t => (st t).pos = v) T
def visits (T : ℕ) := Nat.count (fun t => (st t).pos.2 = 0) T
def arrivals (T : ℕ) (m : ℤ) := Nat.count (fun t => (st t).pos = (m,0)) T

lemma next_eq (t : ℕ) : st (t+1) = step (st t) := Function.iterate_succ_apply' _ _ _

lemma height_nonneg (t : ℕ) : 0 ≤ (st t).pos.2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [next_eq]
    by_cases h : (st t).pos.2 = 0
    · simp [step,h]
    · simp [step,h,dir]; split_ifs <;> simp_all <;> omega

lemma phase_eq (T : ℕ) (v : ℤ × ℤ) (hv : v.2 ≠ 0) :
    (st T).rot v = dep T v % 4 := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have hdep : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
    rw [hdep, next_eq]
    by_cases h : (st T).pos = v
    · have hy : (st T).pos.2 ≠ 0 := h ▸ hv
      simp [step,h,hv,ih]
    · by_cases hy : (st T).pos.2 = 0
      · simp [step,hy,h,ih]
      · simp [step,hy,h,Function.update_of_ne (Ne.symm h),ih]

lemma next_landing (T : ℕ) (m : ℤ) :
    (st (T+1)).pos = (m,0) ↔
      (st T).pos = (m,1) ∧ dep T (m,1) % 4 = 0 := by
  let s := st T
  have hb : 0 ≤ s.pos.2 := height_nonneg T
  have phase := phase_eq T (m,1) (by norm_num)
  rw [next_eq]
  change (step s).pos = (m,0) ↔ s.pos = (m,1) ∧ _
  change s.rot (m,1) = _ at phase
  by_cases hy : s.pos.2 = 0
  · simp [step,hy,Prod.ext_iff]
  · simp only [step,hy,if_false]
    by_cases hz : s.rot s.pos % 4 = 0
    · simp [dir,hz,Prod.ext_iff]
      constructor
      · rintro ⟨hx,hy'⟩
        have hp : s.pos = (m,1) := Prod.ext hx (by dsimp; omega)
        rw [hp] at hz
        exact ⟨⟨hx,by omega⟩,by omega⟩
      · rintro ⟨⟨hx,hy'⟩,_⟩
        exact ⟨hx,by omega⟩
    · have neg : ¬ (s.pos = (m,1) ∧ dep T (m,1) % 4 = 0) := by
        rintro ⟨h,hh⟩; rw [h,phase,hh] at hz; contradiction
      rw [iff_false_intro neg]
      simp only [dir,hz,if_false]
      split_ifs <;> simp [Prod.ext_iff] <;> omega

theorem arrival_floor (T : ℕ) (m : ℤ) :
    arrivals (T+1) m = (dep T (m,1) + 3) / 4 := by
  induction T with
  | zero =>
    have hd : dep 0 (m,1) = 0 := rfl
    rw [hd]; simp [arrivals,Nat.count_succ,st,init]
  | succ T ih =>
    have hd : dep (T+1) (m,1) = dep T (m,1) + (if (st T).pos = (m,1) then 1 else 0) :=
      Nat.count_succ _ _
    have ha : arrivals (T+1+1) m = arrivals (T+1) m + (if (st (T+1)).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ha,ih]
    clear hd ha ih
    by_cases hp : (st T).pos = (m,1)
    · by_cases hq : dep T (m,1) % 4 = 0 <;> simp [next_landing,hp,hq] <;> omega
    · simp [next_landing,hp]

lemma term_of_hit (T : ℕ) (h : (st T).pos.2 = 0) :
    a (visits T + 1) = (st T).pos.1 := by
  simp [a, visits, Nat.nth_count (p := fun t => (st t).pos.2 = 0) h]

theorem prefix_arrivals (T : ℕ) (m : ℤ) : c (visits T) m = arrivals T m := by
  induction T with
  | zero => simp [c,visits,arrivals]
  | succ T ih =>
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    have ha : arrivals (T+1) m = arrivals T m + (if (st T).pos = (m,0) then 1 else 0) :=
      Nat.count_succ _ _
    rw [hv,ha,← ih]
    by_cases h : (st T).pos.2 = 0
    · simp only [h,if_true,c,Finset.card_filter]
      rw [sum_Icc_succ_top (by omega),term_of_hit T h]
      simp [Prod.ext_iff,h]
    · have ne : (st T).pos ≠ (m,0) := by intro he; exact h (congrArg Prod.snd he)
      simp [h,ne]

theorem prefix_floor (T : ℕ) (m : ℤ) :
    c (visits (T+1)) m = (dep T (m,1) + 3) / 4 :=
  (prefix_arrivals _ _).trans (arrival_floor _ _)

end RotorDepartures

-- Returns

namespace RotorReturns
open OMA.S_oeis_a402155 RotorDepartures Finset

private def stored (r : ℕ) : ℤ := if r % 4 = 1 ∨ r % 4 = 2 then 1 else 0

private lemma update_energy (r : ℕ) : stored ((r+1)%4) + (dir r).2 = stored r := by
  unfold dir stored
  split_ifs <;> simp_all <;> omega

private lemma single_step (s : St) (V : Finset (ℤ × ℤ)) (hp : s.pos ∈ V) :
    (step s).pos.2 + ∑ v ∈ V, stored ((step s).rot v) =
    s.pos.2 + (∑ v ∈ V, stored (s.rot v)) + (if s.pos.2 = 0 then 1 else 0) := by
  by_cases h : s.pos.2 = 0
  · simp [step,h]; ring
  · have same : ∑ v ∈ V.erase s.pos, stored ((step s).rot v) =
        ∑ v ∈ V.erase s.pos, stored (s.rot v) := by
      apply sum_congr rfl
      intro v hv
      simp [step,h,Function.update_of_ne (mem_erase.mp hv).1]
    rw [← sum_erase_add _ (fun v => stored ((step s).rot v)) hp,
        ← sum_erase_add _ (fun v => stored (s.rot v)) hp, same]
    simp [step,h]
    linarith [update_energy (s.rot s.pos)]

private lemma energy (T : ℕ) (V : Finset (ℤ × ℤ))
    (cover : ∀ t < T, (st t).pos ∈ V) :
    (st T).pos.2 + ∑ v ∈ V, stored ((st T).rot v) = 1 + (visits T : ℤ) := by
  induction T with
  | zero =>
    rw [show visits 0 = 0 from rfl]; simp [st,init,stored]
  | succ T ih =>
    have h := single_step (st T) V (cover _ (by omega))
    rw [next_eq,h,ih (fun t ht => cover t (by omega))]
    have hv : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) := Nat.count_succ _ _
    rw [hv]; split_ifs <;> push_cast <;> ring

theorem height_bound (T : ℕ) : (st T).pos.2 ≤ 1 + (visits T : ℤ) := by
  let V := (range T).image (fun t => (st t).pos)
  have h := energy T V (fun t ht => mem_image_of_mem _ (mem_range.mpr ht))
  have hn : 0 ≤ ∑ v ∈ V, stored ((st T).rot v) := by
    apply sum_nonneg; intro v _; unfold stored; split <;> norm_num
  omega

-- A hit in column m, at a time at most T.
private def landed (m : ℤ) (T : ℕ) := ∃ u ≤ T, (st u).pos = (m,0)
private def cleanBelow (s : St) (m : ℤ) := ∀ y ≤ s.pos.2, s.rot (m,y) = 0

private lemma first_descent (T : ℕ) (m : ℤ) :
    landed m T ∨ (∀ y, (st T).rot (m,y) = 0) ∨ ((st T).pos.1 = m ∧ cleanBelow (st T) m) := by
  induction T with
  | zero => exact Or.inr (Or.inl (fun _ => rfl))
  | succ T ih =>
    rcases ih with ⟨u,hu,he⟩ | hh
    · exact Or.inl ⟨u,by omega,he⟩
    by_cases hx : (st T).pos.1 = m
    · by_cases hy : (st T).pos.2 = 0
      · exact Or.inl ⟨T,by omega,Prod.ext hx hy⟩
      · have clean : cleanBelow (st T) m := hh.elim (fun a y _ => a y) (fun b => b.2)
        have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
        have hp : (st (T+1)).pos = (m,(st T).pos.2 - 1) := by
          rw [next_eq]; ext <;> simp [step,hy,hz,dir,hx,sub_eq_add_neg]
        refine Or.inr (Or.inr ⟨congrArg Prod.fst hp,?_⟩)
        intro y old
        rw [hp] at old
        change y ≤ (st T).pos.2 - 1 at old
        have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
        simpa [next_eq,step,hy,Function.update_of_ne ne] using clean y (by omega)
    · refine Or.inr (Or.inl ?_)
      have pristine := hh.resolve_right (fun h => hx h.1)
      intro y
      have ne : (m,y) ≠ (st T).pos := by intro e; exact hx (congrArg Prod.fst e).symm
      rw [next_eq]
      by_cases hy : (st T).pos.2 = 0 <;> simp [step,hy,pristine,Function.update_of_ne ne]

private lemma descent_hits (k T : ℕ) (m : ℤ) (hx : (st T).pos.1 = m)
    (hy : (st T).pos.2 = k) (clean : cleanBelow (st T) m) :
    ∃ u, (st u).pos = (m,0) := by
  induction k generalizing T with
  | zero => exact ⟨T,Prod.ext hx (by simpa using hy)⟩
  | succ k ih =>
    have hz : (st T).rot (st T).pos = 0 := by simpa [← hx] using clean _ le_rfl
    have hn : (st T).pos.2 ≠ 0 := by omega
    have hp : (st (T+1)).pos = (m,(k:ℤ)) := by
      rw [next_eq]; simp only [step,hn,if_false,hz]; ext <;> simp [dir,hx,hy]
    apply ih (T+1) (congrArg Prod.fst hp) (congrArg Prod.snd hp)
    intro y h
    rw [hp] at h
    change y ≤ (k:ℤ) at h
    have ne : (m,y) ≠ (st T).pos := by intro e; have := congrArg Prod.snd e; simp at this; omega
    simpa [next_eq,step,hn,Function.update_of_ne ne] using clean y (by omega)

theorem visited_column_has_landing (T : ℕ) : ∃ u, (st u).pos = ((st T).pos.1,0) := by
  rcases first_descent T (st T).pos.1 with ⟨u,_,he⟩ | h
  · exact ⟨u,he⟩
  · exact descent_hits (st T).pos.2.toNat T _ rfl (by simpa using (Int.toNat_of_nonneg (height_nonneg T)).symm)
      (h.elim (fun a y _ => a y) (fun b => b.2))


private def Recurrent (v : ℤ × ℤ) := (Set.ofPred (fun t => (st t).pos = v)).Infinite

private lemma recurrent_south (x : ℤ) (y : ℕ) (hr : Recurrent (x,(y:ℤ)+1)) :
    Recurrent (x,(y:ℤ)) := by
  let v : ℤ × ℤ := (x,(y:ℤ)+1)
  let p := fun t => (st t).pos = v
  change (Set.ofPred p).Infinite at hr
  apply Set.infinite_of_forall_exists_gt
  intro b
  let t := Nat.nth p (4*b)
  have ht : (st t).pos = v := Nat.nth_mem_of_infinite hr _
  have rank : dep t v = 4*b := Nat.count_nth_of_infinite hr _
  have hv : v.2 ≠ 0 := by dsimp [v]; omega
  have phase := phase_eq t v hv
  rw [rank] at phase
  have hz : (st t).rot v = 0 := by omega
  have hn : 4*b ≤ t := (Nat.nth_strictMono hr).id_le (4*b)
  refine ⟨t+1,?_,by omega⟩
  change (st (t+1)).pos = _
  rw [next_eq]
  simp [step,ht,hv,hz,v,dir]

private lemma recurrent_floor (x : ℤ) (y : ℕ) (h : Recurrent (x,(y:ℤ))) :
    Recurrent (x,0) := by
  induction y with
  | zero => exact h
  | succ y ih => exact ih (recurrent_south x y (by simpa using h))

theorem infinitely_many_landings : (Set.ofPred (fun t => (st t).pos.2 = 0)).Infinite := by
  classical
  by_contra hf
  rw [Set.not_infinite] at hf
  let columns := hf.toFinset.image (fun u => (st u).pos.1)
  let sites := columns ×ˢ (Icc (0:ℤ) (1 + hf.toFinset.card))
  have cover (T : ℕ) : (st T).pos ∈ sites := by
    apply mem_product.mpr
    constructor
    · obtain ⟨u,he⟩ := visited_column_has_landing T
      have ex := congrArg Prod.fst he
      exact mem_image.mpr ⟨u,hf.mem_toFinset.mpr (congrArg Prod.snd he),ex⟩
    · have hn : visits T ≤ hf.toFinset.card := Nat.count_le_card hf T
      exact mem_Icc.mpr ⟨height_nonneg T,by have := height_bound T; omega⟩
  let F (t : ℕ) : sites := ⟨(st t).pos,cover t⟩
  obtain ⟨v,hinf⟩ := Finite.exists_infinite_fiber F
  have hr : Recurrent v.val := by
    apply Set.Infinite.mono (s := F ⁻¹' {v})
    · intro t ht
      change F t = v at ht
      exact congrArg Subtype.val ht
    · exact Set.infinite_coe_iff.mp hinf
  have hy := (mem_Icc.mp (mem_product.mp v.property).2).1
  rcases v with ⟨⟨x,y⟩,hv⟩
  change Recurrent (x,y) at hr
  change 0 ≤ y at hy
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le hy
  have floor : Recurrent (x,0) := recurrent_floor x k (by simpa [hk] using hr)
  exact (floor.mono (show Set.ofPred (fun t => (st t).pos = (x,0)) ⊆
    Set.ofPred (fun t => (st t).pos.2 = 0) from fun _ h => congrArg Prod.snd h)) hf

end RotorReturns

-- Odometer

namespace RotorOdometer
open OMA.S_oeis_a402155 RotorReturns RotorDepartures

noncomputable def stopTime (N : ℕ) :=
  if N = 0 then 0 else Nat.nth (fun t => (st t).pos.2 = 0) (N-1)

noncomputable def bottomDepartures (N : ℕ) (m : ℤ) : ℕ := dep (stopTime N) (m,1)

theorem visits_stop (N : ℕ) (hN : N ≠ 0) : visits (stopTime N + 1) = N := by
  unfold visits stopTime
  rw [if_neg hN, Nat.count_nth_succ_of_infinite infinitely_many_landings]
  omega

theorem count_eq (N : ℕ) (m : ℤ) : c N m = (bottomDepartures N m + 3) / 4 := by
  by_cases h : N = 0
  · subst N; rw [show bottomDepartures 0 m = 0 from rfl]; simp [c]
  · have hfloor := prefix_floor (stopTime N) m
    rw [visits_stop N h] at hfloor
    exact hfloor

theorem rounding (N : ℕ) (m : ℤ) :
    0 ≤ (4:ℝ) * c N m - bottomDepartures N m ∧
    (4:ℝ) * c N m - bottomDepartures N m ≤ 3 := by
  have h := count_eq N m
  have low : bottomDepartures N m ≤ 4 * c N m := by omega
  have high : 4 * c N m ≤ bottomDepartures N m + 3 := by omega
  have low' : (bottomDepartures N m : ℝ) ≤ 4 * c N m := by exact_mod_cast low
  have high' : (4:ℝ) * c N m ≤ bottomDepartures N m + 3 := by exact_mod_cast high
  constructor <;> linarith

theorem bounded_iff (m : ℤ) (rate : ℝ) :
    (∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * rate| ≤ B) ↔
    (∃ D : ℝ, ∀ N : ℕ, |(bottomDepartures N m : ℝ) - 4 * N * rate| ≤ D) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨4*B+3,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hB N)
    apply abs_le.mpr; constructor <;> linarith
  · rintro ⟨D,hD⟩
    refine ⟨(D+3)/4,fun N => ?_⟩
    obtain ⟨lo,hi⟩ := rounding N m
    obtain ⟨left,right⟩ := abs_le.mp (hD N)
    apply abs_le.mpr; constructor <;> linarith

end RotorOdometer

-- StackEquations

namespace RotorStacks
open OMA.S_oeis_a402155 RotorDepartures RotorReturns RotorOdometer

/-- Number of departures in direction d in the first u firings of a stack. -/
def exits (u d : ℕ) : ℕ := (u+3-d)/4

lemma exits_zero (d : ℕ) : exits 0 d = 0 := by unfold exits; omega

lemma exits_succ (u d : ℕ) (hd : d < 4) :
    exits (u+1) d = exits u d + (if u%4 = d then 1 else 0) := by
  unfold exits
  split <;> omega

/-- Include only departures from the interior, since the bottom restarts at the source. -/
def sent (T : ℕ) (v : ℤ × ℤ) (d : ℕ) : ℕ :=
  if v.2 = 0 then 0 else exits (dep T v) d

lemma sent_succ (T : ℕ) (v : ℤ × ℤ) (d : ℕ) (hd : d < 4) :
    sent (T+1) v d = sent T v d +
      (if (st T).pos = v ∧ v.2 ≠ 0 ∧ (st T).rot v % 4 = d then 1 else 0) := by
  by_cases hy : v.2 = 0
  · simp [sent,hy]
  have hh : dep (T+1) v = dep T v + (if (st T).pos = v then 1 else 0) := Nat.count_succ _ _
  have hp := phase_eq T v hy
  by_cases he : (st T).pos = v
  · simp [sent,hy,hh,he,exits_succ _ _ hd,hp]
  · simp [sent,hy,hh,he]

def incoming (T : ℕ) (x y : ℤ) : ℕ :=
  sent T (x,y+1) 0 + sent T (x-1,y) 1 + sent T (x,y-1) 2 + sent T (x+1,y) 3

private lemma bal_step (s : St) (x y : ℤ) :
    (if (step s).pos = (x,y) then 1 else 0 : ℕ) =
    (if s.pos.2 = 0 ∧ (0,1) = (x,y) then 1 else 0) +
    (if s.pos = (x,y+1) ∧ y+1 ≠ 0 ∧ s.rot (x,y+1) % 4 = 0 then 1 else 0) +
    (if s.pos = (x-1,y) ∧ y ≠ 0 ∧ s.rot (x-1,y) % 4 = 1 then 1 else 0) +
    (if s.pos = (x,y-1) ∧ y-1 ≠ 0 ∧ s.rot (x,y-1) % 4 = 2 then 1 else 0) +
    (if s.pos = (x+1,y) ∧ y ≠ 0 ∧ s.rot (x+1,y) % 4 = 3 then 1 else 0) := by
  rcases s with ⟨r,⟨a,b⟩⟩
  simp only
  by_cases hb : b = 0
  · subst b
    simp [step,Prod.ext_iff] <;> split_ifs <;> omega
  · have key (v : ℤ × ℤ) (d : ℕ) :
        ((a,b) = v ∧ v.2 ≠ 0 ∧ r v % 4 = d) ↔ ((a,b) = v ∧ r (a,b) % 4 = d) := by
      constructor
      · rintro ⟨rfl,_,h⟩; exact ⟨rfl,h⟩
      · rintro ⟨rfl,h⟩; exact ⟨rfl,hb,h⟩
    simp only [key (x,y+1) 0,key (x-1,y) 1,key (x,y-1) 2,key (x+1,y) 3]
    have hbound := Nat.mod_lt (r (a,b)) (by decide : 0 < 4)
    interval_cases h : r (a,b) % 4 <;>
      simp [step,hb,dir,h,Prod.ext_iff] <;> split_ifs <;> omega

theorem conservation (T : ℕ) (x y : ℤ) :
    dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) =
    (if (0,1) = (x,y) then 1+visits T else 0) + incoming T x y := by
  induction T with
  | zero =>
    have hd (v : ℤ × ℤ) : dep 0 v = 0 := rfl
    have hi : visits 0 = 0 := rfl
    simp [st,init,incoming,sent,hd,hi,exits_zero]
  | succ T ih =>
    have hd : dep (T+1) (x,y) = dep T (x,y) + (if (st T).pos = (x,y) then 1 else 0) :=
      Nat.count_succ _ _
    have hvisit : visits (T+1) = visits T + (if (st T).pos.2 = 0 then 1 else 0) :=
      Nat.count_succ _ _
    rw [hd,ih,hvisit,next_eq,bal_step]
    simp only [incoming,sent_succ _ _ _ (by decide : 0<4),sent_succ _ _ _ (by decide : 1<4),
      sent_succ _ _ _ (by decide : 2<4),sent_succ _ _ _ (by decide : 3<4)]
    by_cases he : (0,1) = (x,y) <;> by_cases hb : (st T).pos.2 = 0 <;>
      simp [he,hb] <;> omega

noncomputable def odometer (N : ℕ) (v : ℤ × ℤ) := dep (stopTime N) v

theorem completed (N : ℕ) (x y : ℤ) (hy : 1 ≤ y) :
    odometer N (x,y) = (if (0,1) = (x,y) then N else 0) + incoming (stopTime N) x y := by
  by_cases hn : N=0
  · subst N; simp [odometer,stopTime,incoming,sent,dep,exits_zero]
  have hb : (st (stopTime N)).pos.2 = 0 := by
    rw [stopTime,if_neg hn]
    exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have ne : (st (stopTime N)).pos ≠ (x,y) := by
    intro h; have hs := congrArg Prod.snd h; change _ = y at hs; omega
  have h := conservation (stopTime N) x y
  have count := visits_stop N hn
  have hvisit : visits (stopTime N+1) = visits (stopTime N) + 1 := by
    simp [visits,Nat.count_succ,hb]
  rw [if_neg ne,add_zero,show 1+visits (stopTime N)=N by omega] at h
  exact h

end RotorStacks

-- Southeast

namespace RotorSE
open OMA.S_oeis_a402155 RotorDepartures RotorStacks RotorOdometer RotorReturns

lemma dep_mono {s t : ℕ} (h : s ≤ t) (v : ℤ × ℤ) : dep s v ≤ dep t v := Nat.count_monotone _ h
lemma dep_inc {s t : ℕ} (h : s < t) {v : ℤ × ℤ} (hv : (st s).pos = v) : dep s v < dep t v :=
  (Nat.count_lt_count_succ_iff.mpr hv).trans_le (dep_mono h v)

lemma vacant (t : ℕ) (x y : ℤ) (hy : 1 ≤ y) (h : dep t (x,y) = 0)
    (hn : (st t).pos ≠ (x,y)) : dep t (x-1,y) ≤ 1 ∧ dep t (x,y+1) = 0 := by
  have eqn := conservation t x y
  have a : y ≠ 0 := by omega
  have b : y+1 ≠ 0 := by omega
  simp only [h,if_neg hn,add_zero,incoming,sent,a,b,if_false,exits] at eqn
  omega

lemma prior {t : ℕ} {v : ℤ × ℤ} (h : 0 < dep t v) : ∃ k < t, (st k).pos = v := by
  have h0 : dep 0 v = 0 := rfl
  obtain ⟨k,hk,hp⟩ := Nat.exists_of_count_lt_count (p:=fun k => (st k).pos=v)
    (show dep 0 v < dep t v by omega)
  exact ⟨k,hk.2,hp⟩

lemma after_south (k : ℕ) (x y : ℤ) (hy : y ≠ 0) (hp : (st k).pos=(x,y))
    (hz : dep k (x,y)=0) : (st (k+1)).pos = (x,y-1) := by
  have hr := phase_eq k (x,y) hy
  simp [next_eq,step,hp,hy,hr,hz,dir,sub_eq_add_neg]

lemma predecessor (k : ℕ) (x y : ℤ) (hy : 2 ≤ y) (hp : (st (k+1)).pos=(x,y)) :
    (st k).pos=(x,y-1) ∨ (st k).pos=(x+1,y) ∨
    ((st k).pos=(x-1,y) ∧ 0<dep k (x-1,y)) ∨ (st k).pos=(x,y+1) := by
  rw [next_eq] at hp
  by_cases hz : (st k).pos.2=0
  · simp [step,hz,Prod.ext_iff] at hp; omega
  simp only [step,hz,if_false] at hp
  have bound := Nat.mod_lt ((st k).rot (st k).pos) (by decide : 0<4)
  generalize he : (st k).rot (st k).pos % 4 = d at hp bound
  unfold dir at hp
  rw [he] at hp
  interval_cases d
  · right;right;right; simp [Prod.ext_iff] at hp ⊢; omega
  · right;right;left
    have west : (st k).pos=(x-1,y) := by simp [Prod.ext_iff] at hp ⊢; omega
    refine ⟨west,?_⟩
    rw [west,phase_eq k (x-1,y) (by change y ≠ 0; omega)] at he
    omega
  · left; simp [Prod.ext_iff] at hp ⊢; omega
  · right;left; simp [Prod.ext_iff] at hp ⊢; omega

/-- If the southeast neighbor has never departed, this is a first visit and
the site immediately south has already departed. -/
theorem entering (t : ℕ) : ∀ (x y : ℤ), 2 ≤ y → (st t).pos=(x,y) →
    dep t (x+1,y-1)=0 → dep t (x,y)=0 ∧ 0<dep t (x,y-1) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro x y hy hp hj
    have vl := vacant t (x+1) (y-1) (by omega) hj
      (by rw [hp]; simp [Prod.ext_iff])
    simp only [add_sub_cancel_right,sub_add_cancel] at vl
    have fresh : dep t (x,y)=0 := by
      by_contra! nz
      obtain ⟨k,hkt,hk⟩ := prior (Nat.pos_of_ne_zero nz)
      have j0 : dep k (x+1,y-1)=0 := Nat.eq_zero_of_le_zero ((dep_mono hkt.le _).trans_eq hj)
      obtain ⟨old,hs⟩ := ih k hkt x y hy hk j0
      have down := after_south k x y (by omega) hk old
      have lt : k+1<t := by
        by_contra! hl; have eq : k+1=t := by omega
        rw [eq,hp] at down; simp [Prod.ext_iff] at down; omega
      have inc := dep_inc lt down
      have mono := dep_mono (Nat.le_succ k) (x,y-1)
      simp only [Nat.succ_eq_add_one] at mono
      omega
    refine ⟨fresh,?_⟩
    cases t with
    | zero => change (0,1)=(x,y) at hp; simp [Prod.ext_iff] at hp; omega
    | succ t =>
      have lt : t < t+1 := Nat.lt_succ_self t
      rcases predecessor t x y hy hp with south|east|⟨west,old⟩|north
      · have := dep_inc lt south; omega
      · have := dep_inc lt east; omega
      · by_contra! empty
        have eq : dep t (x,y-1)=0 := by have := dep_mono lt.le (x,y-1); omega
        have zz := ih t lt (x-1) y hy west (by simpa using eq)
        omega
      · have eq : dep t (x+1,y)=0 := by have := dep_mono lt.le (x+1,y); omega
        have zz := ih t lt x (y+1) (by omega) north (by simpa using eq)
        have := dep_mono lt.le (x,y)
        simp only [add_sub_cancel_right] at zz; omega

theorem southeast_at_stop (t : ℕ) (hb : (st t).pos.2=0)
    (x y : ℤ) (hy : 2≤y) (used : 0<dep t (x,y)) : 0<dep t (x+1,y-1) := by
  by_contra! hz
  have cap := vacant t (x+1) (y-1) (by omega) (by omega)
    (by intro eq; have z := congrArg Prod.snd eq; simp at z; omega)
  simp only [add_sub_cancel_right,sub_add_cancel] at cap
  obtain ⟨k,lt,atv⟩ := prior used
  have j0 : dep k (x+1,y-1)=0 := by have := dep_mono lt.le (x+1,y-1); omega
  obtain ⟨fresh,south⟩ := entering k x y hy atv j0
  have down := after_south k x y (by omega) atv fresh
  have strict : k+1<t := by
    by_contra! hh
    have eq : k+1=t := by omega
    rw [eq] at down; have z := congrArg Prod.snd down; simp at z; omega
  have inc := dep_inc strict down
  have mono := dep_mono (Nat.le_succ k) (x,y-1)
  simp only [Nat.succ_eq_add_one] at mono
  omega

theorem diagonal_landing (N : ℕ) (x y : ℤ) (hy : 1≤y) (hu : 0<odometer N (x,y)) :
    0<c N (x+y-1) := by
  have hn : N≠0 := by rintro rfl; simpa [odometer,stopTime,dep] using hu
  have hb : (st (stopTime N)).pos.2=0 := by
    rw [stopTime,if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have go (k : ℕ) : ∀ z : ℤ, 0<odometer N (z,(k:ℤ)+1) → 0<c N (z+k) := by
    induction k with
    | zero =>
      intro z u; simp only [Nat.cast_zero,zero_add,add_zero] at *
      have cnt := count_eq N z
      change c N z = (odometer N (z,1)+3)/4 at cnt
      omega
    | succ k ih =>
      intro z u
      have here := southeast_at_stop (stopTime N) hb z ((k.succ:ℤ)+1) (by omega) u
      have step : 0<odometer N (z+1,(k:ℤ)+1) := by
        simpa only [odometer,Nat.cast_succ,add_sub_cancel_right] using here
      have ans := ih (z+1) step
      convert ans using 1 <;> push_cast <;> ring
  have ans := go (y-1).toNat x (by simpa only [Int.toNat_of_nonneg (by omega : 0≤y-1),sub_add_cancel] using hu)
  simpa only [Int.toNat_of_nonneg (by omega : 0≤y-1),add_sub_assoc] using ans

end RotorSE

-- HarmonicCertificate

namespace RotorHarmonic
open OMA.S_oeis_a402155 RotorDepartures RotorOdometer RotorStacks RotorReturns Finset

abbrev Site := ℤ × ℤ

def gain (h : Site → ℝ) (v : Site) (r : ℕ) : ℝ :=
  ∑ d ∈ range r, (h (v + dir d) - h v)

lemma gain_step (h : Site → ℝ) (v : Site) (u : ℕ) (hh : gain h v 4 = 0) :
    gain h v ((u+1)%4) = gain h v (u%4) + (h (v + dir (u%4)) - h v) := by
  have hu := Nat.mod_lt u (by decide : 0<4)
  have next : ∀ d, gain h v (d+1) = gain h v d + (h (v + dir d) - h v) :=
    fun d => Finset.sum_range_succ _ _
  interval_cases e : u%4 <;> simp only [show (u+1)%4 = (u%4+1)%4 by omega,e] <;> norm_num
  all_goals first | exact next _ | simpa [gain] using (hh.symm.trans (next 3))

def score (h : Site → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ range T, if (st t).pos.2=0 then h (st t).pos - h (0,1) else 0

theorem running_balance (h : Site → ℝ) (V : Finset Site) (T : ℕ)
    (harm : ∀ v ∈ V, gain h v 4 = 0)
    (inside : ∀ t < T, (st t).pos.2 ≠ 0 → (st t).pos ∈ V)
    (interior : ∀ v ∈ V, v.2 ≠ 0) :
    (∑ v ∈ V, gain h v (dep T v % 4)) + h (0,1) = score h T + h (st T).pos := by
  induction T with
  | zero =>
    have hz (v : Site) : dep 0 v = 0 := rfl
    simp [hz,gain,score,st,init]
  | succ t ih =>
    have before := ih (fun u hu => inside u (by omega))
    have hd (v : Site) : dep (t+1) v = dep t v + if (st t).pos = v then 1 else 0 :=
      Nat.count_succ _ _
    have hs : score h (t+1) = score h t +
        (if (st t).pos.2 = 0 then h (st t).pos - h (0,1) else 0) := sum_range_succ _ _
    by_cases hb : (st t).pos.2=0
    · have same : ∀ v ∈ V, dep (t+1) v = dep t v := by
        intro v hv
        have ne : (st t).pos ≠ v := by rintro rfl; exact interior _ hv hb
        simp [hd,ne]
      simp only [hs,hb,if_true,next_eq,step]
      have sum_eq : (∑ v ∈ V, gain h v (dep (t+1) v%4)) =
          ∑ v ∈ V, gain h v (dep t v%4) := sum_congr rfl (fun v hv => by rw [same v hv])
      linarith
    · have hv := inside t (Nat.lt_succ_self t) hb
      let p := (st t).pos
      let delta := h (p + dir (dep t p % 4)) - h p
      have local_eq (v : Site) (vm : v ∈ V) :
          gain h v (dep (t+1) v %4) = gain h v (dep t v%4) + (if v=p then delta else 0) := by
        by_cases eq : v=p
        · subst v; simp [hd,p,delta,gain_step h _ _ (harm _ vm)]
        · have ne : (st t).pos ≠ v := Ne.symm eq
          simp [hd,ne,eq]
      have update := sum_congr (s₁:=V) (s₂:=V) rfl local_eq
      have vp : p ∈ V := hv
      simp only [sum_add_distrib] at update
      simp [vp] at update
      have ph := phase_eq t (st t).pos hb
      simp only [hs,hb,if_false,add_zero,next_eq,step,ph]
      dsimp [delta,p] at update
      linarith


lemma score_prefix (h : Site → ℝ) (T : ℕ) :
    score h T = ∑ i ∈ Icc 1 (visits T), (h (a i,0) - h (0,1)) := by
  induction T with
  | zero => simp [score,visits]
  | succ t ih =>
    have inc : visits (t+1) = visits t + (if (st t).pos.2=0 then 1 else 0) := Nat.count_succ _ _
    have hs : score h (t+1) = score h t +
        (if (st t).pos.2 = 0 then h (st t).pos - h (0,1) else 0) := sum_range_succ _ _
    by_cases hb : (st t).pos.2=0
    · rw [inc,if_pos hb,hs,if_pos hb,ih,sum_Icc_succ_top (by omega),term_of_hit t hb]
      rw [← hb]
    · simp [hs,inc,hb,ih]

theorem completed_balance (h : Site → ℝ) (V : Finset Site) (N : ℕ) (hn : N ≠ 0)
    (harm : ∀ v ∈ V, gain h v 4 = 0)
    (inside : ∀ t < stopTime N, (st t).pos.2 ≠ 0 → (st t).pos ∈ V)
    (interior : ∀ v ∈ V, v.2 ≠ 0) :
    (∑ v ∈ V, gain h v (odometer N v % 4)) =
      ∑ i ∈ Icc 1 N, (h (a i,0) - h (0,1)) := by
  have hr := running_balance h V (stopTime N) harm inside interior
  have hb : (st (stopTime N)).pos.2=0 := by
    rw [stopTime,if_neg hn]; exact Nat.nth_mem_of_infinite infinitely_many_landings _
  have hs : score h (stopTime N+1) = score h (stopTime N) +
      (h (st (stopTime N)).pos - h (0,1)) := by simp [score,sum_range_succ,hb]
  have sp := score_prefix h (stopTime N+1)
  rw [visits_stop N hn] at sp
  rw [← sp,hs]
  unfold odometer
  linarith

end RotorHarmonic

-- TwoSites

namespace RotorTwoSites
open OMA.S_oeis_a402155 Real intervalIntegral Set

lemma weighted_arc : (∫ u in (0:ℝ)..1, u^2 * √(2-u^2)) = π/8 := by
  have hs : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have he : √2 * sin (π/4) = 1 := by rw [sin_pi_div_four]; nlinarith
  have h := integral_comp_mul_deriv (a := (0:ℝ)) (b := π/4)
    (f := fun t : ℝ => √2 * sin t) (f' := fun t : ℝ => √2 * cos t)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => (hasDerivAt_sin t).const_mul _)
    (by fun_prop) (by fun_prop)
  simp only [sin_zero,mul_zero,he] at h
  rw [← h]
  calc
    _ = ∫ t in (0:ℝ)..π/4, 4 * (sin t ^ 2 * cos t ^ 2) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le (by positivity : 0 ≤ π/4)] at ht
      have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1,pi_pos],by linarith [ht.2,pi_pos]⟩
      have rad : 2-(√2*sin t)^2 = (√2*cos t)^2 := by
        rw [mul_pow,mul_pow,hs]; nlinarith [sin_sq_add_cos_sq t]
      simp only [Function.comp_apply,rad,sqrt_sq (mul_nonneg (sqrt_nonneg _) hc)]
      rw [mul_pow,hs]
      nlinarith [show (√2 * cos t)^2 = 2*cos t^2 by rw [mul_pow,hs],
        show (√2)^2*(sin t)^2*(cos t)^2 = 2*(sin t)^2*(cos t)^2 by rw [hs]]
    _ = _ := by rw [integral_const_mul,integral_sin_sq_mul_cos_sq,show 4*(π/4)=π by ring]; simp; ring

lemma weighted_radical : (∫ t in (0:ℝ)..π, (1+cos t)*√((2-cos t)^2-1)) = π := by
  have subst := integral_comp_mul_deriv (a := (0:ℝ)) (b := π)
    (f := fun t : ℝ => cos (t/2)) (f' := fun t => -(sin (t/2))/2)
    (g := fun u : ℝ => u^2 * √(2-u^2)) (fun t _ => by
      convert ((hasDerivAt_id t).div_const 2).cos using 1 <;> simp <;> ring)
    (by fun_prop) (by fun_prop)
  simp only [zero_div,cos_zero,cos_pi_div_two] at subst
  rw [integral_symm (a := (0:ℝ)) (b := 1),weighted_arc] at subst
  calc
    _ = ∫ t in (0:ℝ)..π, (-8) * ((cos (t/2)^2 * √(2-cos (t/2)^2)) * (-(sin (t/2))/2)) := by
      apply integral_congr; intro t ht
      rw [uIcc_of_le pi_pos.le] at ht
      have hs := sin_nonneg_of_mem_Icc (x := t/2) ⟨by linarith [ht.1],by linarith [ht.2,pi_pos]⟩
      have hd := cos_two_mul (t/2)
      rw [show 2*(t/2)=t by ring] at hd
      have half : cos t = 1-2*sin (t/2)^2 := by nlinarith [sin_sq_add_cos_sq (t/2)]
      have rad : (2-cos t)^2-1 = (2*sin (t/2))^2 * (2-cos (t/2)^2) := by
        rw [half,show 2-cos (t/2)^2=1+sin (t/2)^2 by linarith [sin_sq_add_cos_sq (t/2)]]
        ring
      dsimp only
      rw [rad,sqrt_mul (by positivity),sqrt_sq (by positivity),hd]
      ring
    _ = _ := by rw [integral_const_mul]; simp only [Function.comp_apply] at subst; linarith

theorem pair_probability : q 0 + q 1 = 1/2 := by
  simp only [q,Int.cast_zero,zero_mul,cos_zero,mul_one,Int.cast_one,one_mul,← mul_add]
  rw [← integral_add]
  · have eqn : (fun t : ℝ => (2 - cos t - √((2 - cos t)^2 - 1)) +
        (2 - cos t - √((2 - cos t)^2 - 1)) * cos t) =
      fun t : ℝ => ((2 + cos t) - cos t^2) - (1+cos t)*√((2-cos t)^2-1) := by
        funext; ring
    rw [eqn,integral_sub,integral_sub,integral_add,integral_cos_sq,integral_cos,integral_const,weighted_radical]
    · simp; field_simp [pi_ne_zero]; ring
    all_goals apply Continuous.intervalIntegrable; fun_prop
  all_goals apply Continuous.intervalIntegrable; fun_prop

noncomputable def err (N : ℕ) (m : ℤ) : ℝ := (c N m : ℝ) - N * q m

/-- Conditional on bounded differences of fixed-site discrepancies (OEIS notes, §3.7),
the remaining point-discrepancy question is equivalent to bounded deviation of a single
integer counter, with step +1 for a hit at 0 or 1 and -1 for any other hit. -/
theorem discrepancy_iff_integer_walk
    (dipole : ∀ m : ℤ, ∃ D : ℝ, ∀ N : ℕ, |err N m - err N 0| ≤ D) :
    (∀ m : ℤ, ∃ B : ℝ, ∀ N : ℕ, |err N m| ≤ B) ↔
    (∃ B : ℤ, ∀ N : ℕ, |2*((c N 0 : ℤ) + c N 1) - N| ≤ B) := by
  have eqn (N : ℕ) : 2 * ((c N 0 : ℝ) + c N 1) - N = 2*(err N 0 + err N 1) := by
    have hp := pair_probability
    unfold err
    nlinarith [show (N:ℝ)*(q 0+q 1) = N*(1/2:ℝ) by rw [hp]]
  constructor
  · intro h
    obtain ⟨A,ha⟩ := h 0
    obtain ⟨B,hb⟩ := h 1
    refine ⟨⌈2*(A+B)⌉,fun N => ?_⟩
    have upper := Int.le_ceil (2*(A+B))
    have l := abs_le.mp (ha N)
    have r := abs_le.mp (hb N)
    have bound : |2*((c N 0:ℝ)+c N 1)-N| ≤ (⌈2*(A+B)⌉:ℝ) := by
      rw [eqn,abs_le]; constructor <;> linarith
    exact_mod_cast bound
  · rintro ⟨B,hB⟩ m
    obtain ⟨A,ha⟩ := dipole 1
    obtain ⟨D,hd⟩ := dipole m
    refine ⟨D + A/2 + (B:ℝ)/4,fun N => ?_⟩
    have bound : |2*((c N 0:ℝ)+c N 1)-N| ≤ (B:ℝ) := by exact_mod_cast hB N
    rw [eqn,abs_le] at bound
    have l := abs_le.mp (ha N)
    have r := abs_le.mp (hd N)
    rw [abs_le]
    constructor <;> linarith

end RotorTwoSites

-- LatticeTurnLocal

namespace RotorLatticeTurn

abbrev Pt := ℤ × ℤ

def move : Fin 4 → Pt
  | 0 => (0,-1)
  | 1 => (1,0)
  | 2 => (0,1)
  | 3 => (-1,0)

def cross (a b : Pt) : ℤ :=
  if 0 < a.1 then (if 0 ≤ b.2 then 1 else 0) - (if 0 ≤ a.2 then 1 else 0) else 0

def angle (d : Fin 4) : ℤ := if d=0 then 3 else (d.val:ℤ)-1

def turn (a b : Fin 4) : ℤ :=
  if (b.val+4-a.val)%4=1 then 1 else if (b.val+4-a.val)%4=3 then -1 else 0

theorem angleCorner (a b : Fin 4) (hn : move a + move b ≠ 0) :
    turn a b = angle b - angle a + 4 *
      (cross (move a) (move a + move b) + cross (move a + move b) (move b)) := by
  fin_cases a <;> fin_cases b <;> norm_num [move,turn,angle,cross,Prod.ext_iff] at *

theorem square (p : Pt) (a b : Fin 4)
    (h0 : p ≠ 0) (h1 : p + move b ≠ 0) (h2 : p - move a ≠ 0)
    (h3 : p + move b - move a ≠ 0) :
    cross p (p + move b) + cross (p + move b) (p + move b - move a) =
    cross p (p - move a) + cross (p - move a) (p + move b - move a) := by
  rcases p with ⟨x,y⟩
  fin_cases a <;> fin_cases b <;>
    simp [move,cross,Prod.ext_iff] at * <;>
    split_ifs <;> omega

end RotorLatticeTurn

-- LatticeTurnSum

namespace RotorLatticeTurn
open Finset

theorem sumInc (f : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, (f (i+1)-f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; abel

theorem triangular (H V : ℕ → ℕ → ℤ) (n : ℕ)
    (sq : ∀ i j, i+1<j → j≤n →
        H i j + V i (j+1) = V i j + H (i+1) j) :
    ∑ i ∈ range n, (H i (i+1) + V i (i+2)) =
      (∑ i ∈ range n, H 0 (i+1)) + ∑ i ∈ range n, V i (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i j hij hj => sq i j hij (by omega))
    have trans : (∑ i ∈ range n, V i (n+1+1)) - (∑ i ∈ range n, V i (n+1)) =
        H n (n+1)-H 0 (n+1) := by
      rw [← sum_sub_distrib]
      calc
        _ = ∑ i ∈ range n, (H (i+1) (n+1)-H i (n+1)) := by
           apply sum_congr rfl; intro i hi
           have := sq i (n+1) (by have := mem_range.mp hi; omega) (by omega)
           omega
        _ = _ := sumInc (fun i => H i (n+1)) n
    rw [sum_range_succ,prev,sum_range_succ (f:=fun i => H 0 (i+1)),
        sum_range_succ (f:=fun i => V i (n+1+1))]
    change _ + (H n (n+1) + V n (n+1+1)) = _
    omega

end RotorLatticeTurn

-- LatticeTurn

namespace RotorLatticeTurn
open Finset

def secant (P : ℕ → Pt) (i j : ℕ) : Pt := P j - P i

def rowCross (P : ℕ → Pt) (i j : ℕ) : ℤ :=
  cross (secant P i j) (secant P i (j+1))

def colCross (P : ℕ → Pt) (i j : ℕ) : ℤ :=
  cross (secant P i j) (secant P (i+1) j)

theorem formula (P : ℕ → Pt) (D : ℕ → Fin 4) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + move (D k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j) :
    ∑ i ∈ range n, turn (D i) (D (i+1)) =
      angle (D n) - angle (D 0) +
      4*((∑ i ∈ range n, rowCross P 0 (i+1)) + ∑ i ∈ range n, colCross P i (n+1)) := by
  have ne (i j : ℕ) (h : i<j) (hn : j≤n+1) : secant P i j ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (simple i j h hn))
  have right (i j) (hj : j≤n) : secant P i (j+1) = secant P i j + move (D j) := by
    unfold secant; rw [step j hj]; abel
  have left (i j) (hi : i≤n) : secant P (i+1) j = secant P i j - move (D i) := by
    unfold secant; rw [step i hi]; abel
  have solo (i) (hi : i≤n) : secant P i (i+1) = move (D i) := by
    unfold secant; rw [step i hi]; abel
  have sq (i j : ℕ) (h : i+1<j) (hj : j≤n) :
      rowCross P i j + colCross P i (j+1) = colCross P i j + rowCross P (i+1) j := by
    have a := right i j hj
    have b := left i j (by omega)
    have c : secant P (i+1) (j+1) = secant P i j + move (D j) - move (D i) := by
      rw [left i (j+1) (by omega),a]
    unfold rowCross colCross
    rw [a,b,c]
    apply square
    · exact ne _ _ (by omega) (by omega)
    · rw [← a]; exact ne _ _ (by omega) (by omega)
    · rw [← b]; exact ne _ _ h (by omega)
    · rw [← c]; exact ne _ _ (by omega) (by omega)
  have corners (i : ℕ) (hi : i<n) :
      turn (D i) (D (i+1)) = (angle (D (i+1))-angle (D i))+
       4*(rowCross P i (i+1)+colCross P i (i+2)) := by
    have h : secant P i (i+2) = move (D i)+move (D (i+1)) := by
      rw [right i (i+1) (by omega),solo i (by omega)]
    unfold rowCross colCross
    rw [solo i (by omega), h, solo (i+1) (by omega)]
    apply angleCorner
    rw [← h]; exact ne _ _ (by omega) (by omega)
  calc
    _ = ∑ i ∈ range n, ((angle (D (i+1))-angle (D i)) +
        4*(rowCross P i (i+1)+colCross P i (i+2))) :=
      sum_congr rfl (fun i hi => corners i (mem_range.mp hi))
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sumInc (fun i => angle (D i)), triangular _ _ n sq]

theorem axis_left (P : ℕ → Pt) (D : ℕ → Fin 4) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + move (D k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (start : (P 0).2 = 0) (stop : (P (n+1)).2 = 0)
    (west : (P (n+1)).1 < (P 0).1)
    (above : ∀ k, 0 < k → k ≤ n → 0 < (P k).2)
    (first : D 0 = 2) (last : D n = 0) :
    ∑ i ∈ range n, turn (D i) (D (i+1)) = 2 := by
  have nonneg (k : ℕ) (hk : k ≤ n+1) : 0 ≤ (P k).2 := by
    by_cases hz : k=0
    · simpa [hz,start]
    by_cases he : k=n+1
    · simpa [he,stop]
    exact le_of_lt (above k (by omega) (by omega))
  have row : (∑ i ∈ range n, rowCross P 0 (i+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi := mem_range.mp hi
    simp [rowCross,cross,secant,start,nonneg (i+1) (by omega),nonneg (i+1+1) (by omega)]
  have col : (∑ i ∈ range n, colCross P i (n+1)) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi := mem_range.mp hi
    by_cases z : i=0
    · subst i
      simp [colCross,cross,secant,not_lt.mpr (le_of_lt west)]
    · have h1 := above i (by omega) (by omega)
      have h2 := above (i+1) (by omega) (by omega)
      simp [colCross,cross,secant,stop,not_le.mpr h1, not_le.mpr h2]
  rw [formula P D n step simple, row,col, first,last]
  decide

end RotorLatticeTurn

-- FoldedPath
namespace RotorFoldedPath
open Finset RotorStacks

abbrev Dir := Fin 4

def back (d : Dir) : Dir := (d+2)
def mirror (d : Dir) : Dir := -d
def dx (d : Dir) : ℤ := if d=1 then 1 else if d=3 then -1 else 0
def turn (p d : Dir) : ℤ := if d=p+1 then 1 else if d=p-1 then -1 else 0

def stackDiff (a b : ℕ) (d : Dir) : ℤ := (exits a d : ℤ) - exits b (mirror d)

/-- Twice the maximum interior contribution allowed by two opposed rotor stacks. -/
theorem corner_bound (a b : ℕ) (p d : Dir) (hn : d ≠ back p) :
    2*(stackDiff a b d-stackDiff a b (back p)) ≤ 2+dx p+dx d+turn p d := by
  have table : ∀ (r s p d : Dir), d ≠ back p →
      2*(stackDiff r s d-stackDiff r s (back p)) ≤ 2+dx p+dx d+turn p d := by decide
  let r : Dir := ⟨a%4,Nat.mod_lt _ (by decide)⟩
  let s : Dir := ⟨b%4,Nat.mod_lt _ (by decide)⟩
  have period (n : ℕ) (v : Dir) : exits n v = n/4 + exits (n%4) v := by
    have hv := v.isLt
    unfold exits
    omega
  have z (v : Dir) : stackDiff a b v = ((a/4:ℕ):ℤ) - ((b/4:ℕ):ℤ) + stackDiff r s v := by
    unfold stackDiff
    rw [period a v,period b (mirror v)]
    dsimp [r,s]
    omega
  -- The floor counts are integer full turns.
  have h := table r s p d hn
  rw [z d,z (back p)]
  linarith

/-- Regroup edge currents by the vertex where they were emitted. -/
theorem regroup (f g : ℕ → ℤ) (k : ℕ) :
    (∑ i ∈ range (k+1), (f i-g (i+1))) =
      f 0 - g (k+1) + ∑ i ∈ range k, (f (i+1)-g (i+1)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ _ (k+1),ih,sum_range_succ _ k]; ring

theorem dx_regroup (d : ℕ → Dir) (k : ℕ) :
    (∑ i ∈ range k, (dx (d i)+dx (d (i+1)))) =
      2*(∑ i ∈ range (k+1), dx (d i))-dx (d 0)-dx (d k) := by
  induction k with
  | zero => simp; ring
  | succ k ih => rw [sum_range_succ _ k,ih,sum_range_succ _ (k+1)]; ring

/-- A positive boundary path with total internal turn two cannot travel left. -/
theorem boundary_path (a b : ℕ → ℕ) (d : ℕ → Dir) (k : ℕ)
    (first : d 0=2) (last : d k=0)
    (atStart : a 0=0 ∧ b 0=0) (atEnd : a (k+1)=0 ∧ b (k+1)=0)
    (simple : ∀ i<k, d (i+1) ≠ back (d i))
    (positive : ∀ i≤k, 1 ≤ stackDiff (a i) (b i) (d i) -
      stackDiff (a (i+1)) (b (i+1)) (back (d i)))
    (hturn : (∑ i ∈ range k, turn (d i) (d (i+1))) ≤ 2) :
    0 ≤ ∑ i ∈ range (k+1), dx (d i) := by
  let f := fun i => stackDiff (a i) (b i) (d i)
  let g := fun i => stackDiff (a i) (b i) (back (d (i-1)))
  have he := regroup f g k
  have hz (v : Dir) : stackDiff 0 0 v=0 := by simp [stackDiff,exits_zero]
  have fz : f 0=0 := by simp [f,atStart.1,atStart.2,hz]
  have gz : g (k+1)=0 := by simp [g,atEnd.1,atEnd.2,hz]
  rw [fz,gz] at he
  have hs := sum_le_sum (s:=range (k+1)) (fun i hi =>
    show (1:ℤ) ≤ f i-g (i+1) by simpa [f,g] using positive i (by have := mem_range.mp hi; omega))
  rw [he] at hs
  have hp := sum_le_sum (s:=range k) (fun i hi =>
    show 2*(f (i+1)-g (i+1)) ≤ 2+(dx (d i)+dx (d (i+1)))+turn (d i) (d (i+1)) by
      simpa [f,g,add_assoc] using corner_bound (a (i+1)) (b (i+1)) (d i) (d (i+1))
        (simple i (mem_range.mp hi)))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Int.natCast_succ] at hs hp
  have hd := dx_regroup d k
  rw [sum_add_distrib,first,last] at hd
  rw [show dx 2=0 by decide,show dx 0=0 by decide] at hd
  linarith
lemma displacement (P : ℕ → ℤ × ℤ) (d : ℕ → Dir) (n : ℕ)
    (step : ∀ k < n, P (k+1) = P k + RotorLatticeTurn.move (d k)) :
    (∑ i ∈ range n, dx (d i)) = (P n).1-(P 0).1 := by
  have comp : ∀ t : Dir, (RotorLatticeTurn.move t).1 = dx t := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih (fun k hk => step k (by omega)),step n (by omega)]
    change (P n).1-(P 0).1 + dx (d n) = (P n).1+(RotorLatticeTurn.move (d n)).1-(P 0).1
    rw [comp]; ring

theorem no_left_path (P : ℕ → ℤ × ℤ) (d : ℕ → Dir) (n : ℕ) (a b : ℕ → ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + RotorLatticeTurn.move (d k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (start : (P 0).2=0) (stop : (P (n+1)).2=0)
    (above : ∀ k, 0<k → k≤n → 0<(P k).2)
    (first : d 0=2) (last : d n=0)
    (atStart : a 0=0 ∧ b 0=0) (atEnd : a (n+1)=0 ∧ b (n+1)=0)
    (positive : ∀ i≤n, 1 ≤ stackDiff (a i) (b i) (d i) -
      stackDiff (a (i+1)) (b (i+1)) (back (d i))) :
    (P 0).1 ≤ (P (n+1)).1 := by
  by_contra! west
  have ht := RotorLatticeTurn.axis_left P d n step simple start stop west above first last
  have eq : ∀ p d : Dir, RotorLatticeTurn.turn p d = turn p d := by decide
  simp only [eq] at ht
  have nb (i : ℕ) (hi : i<n) : d (i+1) ≠ back (d i) := by
    intro why
    have rev : ∀ p : Dir, RotorLatticeTurn.move p + RotorLatticeTurn.move (back p)=0 := by decide
    apply simple i (i+1+1) (by omega) (by omega)
    rw [step (i+1) (by omega),step i (by omega),why,add_assoc,rev,add_zero]
  have h := boundary_path a b d n first last atStart atEnd nb positive ht.le
  rw [displacement P d (n+1) (fun k hk => step k (by omega))] at h
  omega

end RotorFoldedPath

-- FoldedPhysical
namespace RotorFoldedPhysical
open RotorFoldedPath RotorStacks RotorOdometer OMA.S_oeis_a402155
abbrev Pt := ℤ × ℤ
def refl (v : Pt) : Pt := (-v.1,v.2)
noncomputable def firings (N : ℕ) (v : Pt) := if 0 < v.2 then odometer N v else 0
noncomputable def out (N : ℕ) (v : Pt) (d : Dir) : ℤ :=
  stackDiff (firings N v) (firings N (refl v)) d
def next (v : Pt) (d : Dir) : Pt := v+RotorLatticeTurn.move d
noncomputable def net (N : ℕ) (v : Pt) (d : Dir) : ℤ :=
  out N v d - out N (next v d) (back d)

lemma next_back (v : Pt) (d : Dir) : next (next v d) (back d) = v := by
  have hh : ∀ u : Dir, RotorLatticeTurn.move u + RotorLatticeTurn.move (back u) = 0 := by decide
  simp [next,add_assoc,hh]

lemma antisym (N : ℕ) (v : Pt) (d : Dir) :
    net N (next v d) (back d) = -net N v d := by
  have hh : ∀ u : Dir, back (back u)=u := by decide
  simp [net,next_back,hh]

lemma bottom (N : ℕ) (x : ℤ) : net N (x,1) 0 = (c N x : ℤ) - c N (-x) := by
  rw [count_eq,count_eq]
  have move0 : RotorLatticeTurn.move 0 = (0,-1) := rfl
  simp [net,out,next,move0,stackDiff,back,refl,mirror,firings,exits,
    odometer,bottomDepartures]

lemma ordered_path (N : ℕ) (P : ℕ → Pt) (d : ℕ → Dir) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = next (P k) (d k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (start : (P 0).2=0) (stop : (P (n+1)).2=0)
    (above : ∀ k, 0<k → k≤n → 0<(P k).2)
    (first : d 0=2) (last : d n=0)
    (positive : ∀ i≤n, 0 < net N (P i) (d i)) : (P 0).1 ≤ (P (n+1)).1 := by
  apply no_left_path P d n (fun k => firings N (P k)) (fun k => firings N (refl (P k)))
    step simple start stop above first last
  · simp [firings,refl,start]
  · simp [firings,refl,stop]
  · intro i hi
    have h := positive i hi
    unfold net out at h
    rw [← step i hi] at h
    omega

end RotorFoldedPhysical

-- FoldedCut
namespace RotorFoldedCut
open Finset
variable {V : Type*} [DecidableEq V]

/-- A finite antisymmetric current has nonpositive total outward divergence
    on any set closed under its positive edges. -/
theorem closed_cut (vertices s : Finset V) (h : s ⊆ vertices) (f : V → V → ℤ)
    (antisym : ∀ v w, f v w = -f w v)
    (closed : ∀ v ∈ s, ∀ w ∈ vertices, 0 < f v w → w ∈ s) :
    (∑ v ∈ s, ∑ w ∈ vertices, f v w) ≤ 0 := by
  have inner : (∑ v ∈ s, ∑ w ∈ s, f v w)=0 := by
    have zz : (∑ v ∈ s, ∑ w ∈ s, f v w) = -(∑ v ∈ s, ∑ w ∈ s, f v w) := by
        conv_lhs => rw [sum_comm]
        simp only [← sum_neg_distrib]
        exact sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => antisym y x))
    omega
  have each (v : V) (hv : v ∈ s) :
      (∑ w ∈ vertices, f v w) ≤ ∑ w ∈ s, f v w := by
    rw [← sum_sdiff h (f:=f v)]
    have neg := sum_nonpos (s:=vertices \ s) (f:=f v) (fun w hw => by
      have hh := mem_sdiff.mp hw
      exact le_of_not_gt (fun pos => hh.2 (closed v hv w hh.1 pos)))
    omega
  exact (sum_le_sum each).trans inner.le

/-- Reachability supplies the closed set, so this is usable with any finite
    ambient box containing the physical flow. -/
theorem boundary_mass (vertices : Finset V) (f : V → V → ℤ) (seed : V → Prop)
    (mass : V → ℤ) (isBoundary : V → Prop) [DecidablePred seed]
    (antisym : ∀ v w, f v w = -f w v)
    (balance : ∀ v ∈ vertices, (∑ w ∈ vertices, f v w) = -mass v)
    (support : ∀ v ∈ vertices, ¬isBoundary v → mass v=0)
    (ordered : ∀ v w, seed v → isBoundary w →
      Relation.ReflTransGen (fun a b => 0 < f a b) v w → seed w) :
    0 ≤ ∑ v ∈ vertices.filter seed, mass v := by
  classical
  let reach := fun w => ∃ v, seed v ∧ Relation.ReflTransGen (fun a b => 0 < f a b) v w
  let s := vertices.filter reach
  have zs := closed_cut vertices s (filter_subset ..) f antisym (by
    intro v hv w hw pos
    obtain ⟨z,hz,hr⟩ := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨hw,z,hz,hr.tail pos⟩)
  have eq : (∑ v ∈ s, ∑ w ∈ vertices, f v w) = -(∑ v ∈ s, mass v) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl (fun v hv => balance v (mem_filter.mp hv).1)
  rw [eq] at zs
  have subset : vertices.filter seed ⊆ s := by
    intro v hv
    obtain ⟨hv,hs⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,v,hs,.refl⟩
  have same : (∑ v ∈ vertices.filter seed, mass v) = ∑ v ∈ s, mass v := by
    apply sum_subset subset
    intro v hv hn
    obtain ⟨inbox,w,hs,hr⟩ := mem_filter.mp hv
    apply support v inbox
    intro hb
    exact hn (mem_filter.mpr ⟨inbox,ordered w v hs hb hr⟩)
  rw [same]; omega

end RotorFoldedCut

-- TerminalFlow
namespace RotorTerminalFlow
open Finset
variable {V : Type*}

def Walk (R : V → V → Prop) (x y : V) (n : ℕ) (p : ℕ → V) : Prop :=
  p 0 = x ∧ p n = y ∧ ∀ i < n, R (p i) (p (i+1))

lemma walk_succ {R : V → V → Prop} {x y z : V} {n : ℕ} {p : ℕ → V}
    (h : Walk R x y n p) (hy : R y z) :
    ∃ q, Walk R x z (n+1) q := by
  refine ⟨fun i => if i ≤ n then p i else z, ?_, ?_, ?_⟩
  · simpa using h.1
  · simp
  · intro i hi
    by_cases eq : i=n
    · subst i; simpa [h.2.1] using hy
    · simpa [show i ≤ n by omega, show i+1 ≤ n by omega] using h.2.2 i (by omega)

lemma walk_of_reflTransGen {R : V → V → Prop} {x y : V} (h : Relation.ReflTransGen R x y) :
    ∃ n p, Walk R x y n p := by
  induction h with
  | refl => exact ⟨0, fun _ => x,rfl,rfl,by simp⟩
  | tail _ h ih =>
    obtain ⟨n,p,hp⟩ := ih
    obtain ⟨q,hq⟩ := walk_succ hp h
    exact ⟨n+1,q,hq⟩

lemma walk_shorten {R : V → V → Prop} {x y : V} {n : ℕ} {p : ℕ → V}
    (h : Walk R x y n p) {i j : ℕ} (hij : i < j) (hjn : j ≤ n) (same : p i=p j) :
    ∃ m < n, ∃ q, Walk R x y m q := by
  let t := j-i
  have ht : i+t=j := by dsimp [t]; omega
  have hjt : n-t+t=n := by dsimp [t]; omega
  refine ⟨n-t, by dsimp [t]; omega, fun k => if k ≤ i then p k else p (k+t), ?_, ?_, ?_⟩
  · simpa using h.1
  · by_cases he : n-t ≤ i
    · have hi : n-t=i := by omega
      have hj : j=n := by omega
      simp [hi, same, hj, h.2.1]
    · simp [he,hjt,h.2.1]
  · intro k hk
    by_cases hki : k < i
    · simpa [show k ≤ i by omega, show k+1 ≤ i by omega] using h.2.2 k (by omega)
    · by_cases eq : k=i
      · subst k
        simpa [same, show i+1+t=j+1 by omega] using h.2.2 j (by omega)
      · simpa [show ¬ k ≤ i by omega, show ¬k+1 ≤ i by omega, Nat.add_right_comm k t 1]
            using h.2.2 (k+t) (by omega)

theorem simple_walk {R : V → V → Prop} {x y : V} (h : ∃ n p, Walk R x y n p) :
    ∃ n p, Walk R x y n p ∧ ∀ i j, i < j → j ≤ n → p i ≠ p j := by
  classical
  obtain ⟨p,hp⟩ := Nat.find_spec h
  refine ⟨Nat.find h,p,hp,?_⟩
  intro i j hi hj he
  obtain ⟨m,hm,q,hq⟩:=walk_shorten hp hi hj he
  exact Nat.find_min h hm ⟨q,hq⟩

variable [DecidableEq V]

/-- In a finite antisymmetric flow, every terminal with positive divergence
  can send a simple positive path to a different terminal. -/
theorem source_path (vertices : Finset V) (f : V → V → ℤ) (terminal : V → Prop) (x : V)
    (antisym : ∀ v w, f v w = -f w v)
    (balance : ∀ v ∈ vertices, ¬terminal v → (∑ w ∈ vertices, f v w) = 0)
    (hx : x ∈ vertices) (tx : terminal x) (positive : 0 < ∑ w ∈ vertices, f x w) :
    ∃ (n : ℕ) (p : ℕ → V), p 0=x ∧ p n ≠ x ∧ terminal (p n) ∧
      (∀ i ≤ n, p i ∈ vertices) ∧ (∀ i < n, 0 < f (p i) (p (i+1))) ∧
      (∀ i j, i < j → j ≤ n → p i ≠ p j) ∧ (∀ i, 0 < i → i < n → ¬terminal (p i)) := by
  classical
  let R := fun a b => b ∈ vertices ∧ 0 < f a b
  let good := fun n => ∃ y p, y ≠ x ∧ terminal y ∧ Walk R x y n p
  have hex : ∃ n, good n := by
    by_contra hn
    let reach := fun v => ∃ n p, Walk R x v n p
    let s := vertices.filter reach
    have xreach : reach x := ⟨0, fun _ => x, rfl,rfl, by simp⟩
    have xs : x∈s := mem_filter.mpr ⟨hx,xreach⟩
    have cut := RotorFoldedCut.closed_cut vertices s (filter_subset ..) f antisym (by
      intro v hv w hw pos
      obtain ⟨n,p,hp⟩ := (mem_filter.mp hv).2
      obtain ⟨q,hq⟩ := walk_succ hp (show R v w from ⟨hw,pos⟩)
      exact mem_filter.mpr ⟨hw,n+1,q,hq⟩)
    have only (v : V) (hv : v∈s) (ne : v ≠ x) : ¬terminal v := by
      intro tv
      obtain ⟨n,p,hp⟩ := (mem_filter.mp hv).2
      exact hn ⟨n,v,p,ne,tv,hp⟩
    have hh : (∑ v ∈ s, ∑ w ∈ vertices, f v w) = ∑ w ∈ vertices, f x w := by
      apply sum_eq_single x
      · intro v hv hne
        exact balance v (mem_filter.mp hv).1 (only v hv hne)
      · intro hnx; exact (hnx xs).elim
    omega
  obtain ⟨y,p,hne,ty,hp⟩ := Nat.find_spec hex
  let n:=Nat.find hex
  have simple (i j : ℕ) (hi : i < j) (hj : j ≤ n) : p i ≠ p j := by
    intro eq
    obtain ⟨m,hm,q,hq⟩:=walk_shorten hp hi hj eq
    exact Nat.find_min hex hm ⟨y,q,hne,ty,hq⟩
  have py : p n = y := hp.2.1
  refine ⟨n,p,hp.1,by simpa [py] using hne,by simpa [py] using ty,?_,?_,simple,?_⟩
  · intro i hi
    cases i with
    | zero => simpa [hp.1] using hx
    | succ k => exact (hp.2.2 k (by omega)).1
  · intro i hi; exact (hp.2.2 i hi).2
  · intro i hi hin ti
    have ne : p i ≠ x := by rw [←hp.1]; exact Ne.symm (simple 0 i hi (by omega))
    exact Nat.find_min hex hin ⟨p i,p,ne,ti,hp.1,rfl,fun k hk => hp.2.2 k (by omega)⟩

end RotorTerminalFlow

-- FoldedMatrix
namespace RotorFoldedPhysical
open RotorFoldedPath Finset

noncomputable def matrix (N : ℕ) (v w : Pt) : ℤ :=
  ∑ d : Dir, if next v d=w then net N v d else 0

lemma next_injective (v : Pt) : Function.Injective (next v) := by
  have inj : Function.Injective RotorLatticeTurn.move := by decide
  intro a b h
  exact inj (add_left_cancel h)

theorem on_edge (N : ℕ) (v : Pt) (d : Dir) : matrix N v (next v d)=net N v d := by
  classical
  unfold matrix
  simp [Function.Injective.eq_iff (next_injective v)]

lemma off_edge (N : ℕ) (v w : Pt) (h : ∀ d, next v d ≠ w) : matrix N v w=0 := by
  simp [matrix,h]

theorem matrix_antisym (N : ℕ) (v w : Pt) : matrix N v w = -matrix N w v := by
  by_cases e : ∃ d, next v d=w
  · obtain ⟨d,rfl⟩ := e
    have h := on_edge N (next v d) (back d)
    rw [next_back,antisym] at h
    rw [on_edge,h,neg_neg]
  · have no : ∀ i, next w i ≠ v := by
      rintro i rfl
      exact e ⟨back i,next_back w i⟩
    rw [off_edge N v w (not_exists.mp e),off_edge N w v no,neg_zero]

lemma positive_edge (N : ℕ) {v w : Pt} (h : 0 < matrix N v w) :
    ∃ d, next v d=w ∧ 0 < net N v d := by
  by_contra! hh
  apply (not_lt_of_ge ?_) h
  apply sum_nonpos
  intro d _
  split_ifs with hd
  · exact hh d hd
  · rfl

lemma out_below (N : ℕ) (v : Pt) (d : Dir) (h : v.2≤0) : out N v d=0 := by
  simp [out,stackDiff,firings,refl,not_lt.mpr h,RotorStacks.exits_zero]

lemma vertical_step (v : Pt) (d : Dir) : (next v d).2 ≤ v.2+1 := by
  rcases v with ⟨x,y⟩
  fin_cases d <;> simp [next,RotorLatticeTurn.move]

lemma nonneg_edge (N : ℕ) (v : Pt) (d : Dir) (h : net N v d ≠ 0) : 0≤v.2 := by
  by_contra! hv
  have hh := vertical_step v d
  exact h (by simp [net,out_below N v d (by omega),
      out_below N (next v d) _ (by omega)])

lemma floor_edge (N : ℕ) (v : Pt) (d : Dir) (h : net N v d ≠ 0) (hv : v.2=0) : d=2 := by
  by_contra hd
  have cap : (next v d).2 ≤ 0 := by
    rcases v with ⟨x,y⟩
    fin_cases d <;> simp_all [next,RotorLatticeTurn.move]
  exact h (by simp [net,out_below N v d (le_of_eq hv),out_below N (next v d) _ cap])

theorem ordered_reachable (N : ℕ) {v w : Pt} (hv : v.2=0) (hw : w.2=0)
    (h : Relation.ReflTransGen (fun p q => 0 < matrix N p q) v w) : v.1 ≤ w.1 := by
  classical
  obtain ⟨l,P,⟨p0,pe,edges⟩,simple⟩ := RotorTerminalFlow.simple_walk (RotorTerminalFlow.walk_of_reflTransGen h)
  cases l with
  | zero => rw [← p0,← pe]
  | succ n =>
    let d (k : ℕ) : Dir := if hk : k≤n then (positive_edge N (edges k (by omega))).choose else 0
    have spec (k : ℕ) (hk : k≤n) : next (P k) (d k)=P (k+1) ∧ 0<net N (P k) (d k) := by
      simpa [d,hk] using (positive_edge N (edges k (by omega))).choose_spec
    have last_floor : (P (n+1)).2=0 := pe.symm ▸ hw
    have tail (i : ℕ) (hi : i≤n) :
        net N (P (i+1)) (back (d i)) ≠ 0 := by
      rw [← (spec i hi).1,antisym]
      exact neg_ne_zero.mpr (spec i hi).2.ne'
    have floor_in (i : ℕ) (hi : i≤n) (hb : (P (i+1)).2=0) : d i=0 := by
      have h' := floor_edge N _ _ (tail i hi) hb
      exact (show ∀ t : Dir, back t=2 → t=0 by decide) _ h'
    rw [← p0,← pe]
    apply ordered_path N P d n (fun k hk => (spec k hk).1.symm) simple (p0.symm ▸ hv) last_floor
    · intro k hk hkn
      have nn := nonneg_edge N (P k) _ (spec k hkn).2.ne'
      by_contra! hz
      have zk : (P k).2=0 := by omega
      have fk := floor_edge N _ _ (spec k hkn).2.ne' zk
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      have hj : d j = 0 := floor_in j (by omega) zk
      have f0 := (spec j (by omega)).1.symm
      have f1 := (spec (j+1) hkn).1.symm
      rw [hj] at f0
      rw [fk,f0] at f1
      have back0 : back 0=2 := by decide
      rw [← back0,next_back] at f1
      exact simple j (j+1+1) (by omega) (by omega) f1.symm
    · exact floor_edge N _ _ (spec 0 (by omega)).2.ne' (p0.symm ▸ hv)
    · exact floor_in n (by omega) last_floor
    · exact fun i hi => (spec i hi).2

end RotorFoldedPhysical

-- LatticeTurnBox

namespace RotorLatticeTurn
open Finset

theorem row_above (P : ℕ → Pt) (n : ℕ)
    (above : ∀ k ≤ n+1, (P 0).2 ≤ (P k).2) :
    (∑ i ∈ range n, rowCross P 0 (i+1)) = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi := mem_range.mp hi
  simp [rowCross,cross,secant,above (i+1) (by omega),above (i+1+1) (by omega)]

theorem row_west (P : ℕ → Pt) (n : ℕ)
    (west : ∀ k ≤ n+1, (P k).1 ≤ (P 0).1) :
    (∑ i ∈ range n, rowCross P 0 (i+1)) = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi := mem_range.mp hi
  simp [rowCross,cross,secant,not_lt.mpr (west (i+1) (by omega))]

theorem col_west (P : ℕ → Pt) (n : ℕ)
    (west : ∀ k ≤ n+1, (P (n+1)).1 ≤ (P k).1) :
    (∑ i ∈ range n, colCross P i (n+1)) = 0 := by
  apply sum_eq_zero
  intro i hi
  have hi := mem_range.mp hi
  simp [colCross,cross,secant,not_lt.mpr (west i (by omega))]

theorem col_below (P : ℕ → Pt) (n : ℕ)
    (above : ∀ k, 0 < k → k ≤ n → (P (n+1)).2 < (P k).2) :
    (∑ i ∈ range n, colCross P i (n+1)) ≤ 0 := by
  apply sum_nonpos
  intro i hi
  have hi := mem_range.mp hi
  have h := above (i+1) (by omega) (by omega)
  simp only [colCross,cross,secant,Prod.snd_sub,Prod.fst_sub]
  split_ifs <;> omega

theorem floor_to_floor (P : ℕ → Pt) (D : ℕ → Fin 4) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + move (D k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (startFloor : ∀ k ≤ n+1, (P 0).2 ≤ (P k).2)
    (endFloor : ∀ k, 0 < k → k ≤ n → (P (n+1)).2 < (P k).2)
    (first : D 0 = 2) (last : D n = 0) :
    (∑ i ∈ range n, turn (D i) (D (i+1))) ≤ 2 := by
  rw [formula P D n step simple,row_above P n startFloor,first,last]
  have := col_below P n endFloor
  norm_num [angle] <;> omega

theorem right_to_floor (P : ℕ → Pt) (D : ℕ → Fin 4) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + move (D k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (startRight : ∀ k ≤ n+1, (P k).1 ≤ (P 0).1)
    (endFloor : ∀ k, 0 < k → k ≤ n → (P (n+1)).2 < (P k).2)
    (first : D 0 = 3) (last : D n = 0) :
    (∑ i ∈ range n, turn (D i) (D (i+1))) ≤ 1 := by
  rw [formula P D n step simple,row_west P n startRight,first,last]
  have := col_below P n endFloor
  norm_num [angle] <;> omega

theorem floor_to_left (P : ℕ → Pt) (D : ℕ → Fin 4) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = P k + move (D k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (startFloor : ∀ k ≤ n+1, (P 0).2 ≤ (P k).2)
    (endLeft : ∀ k ≤ n+1, (P (n+1)).1 ≤ (P k).1)
    (first : D 0 = 2) (last : D n = 3) :
    (∑ i ∈ range n, turn (D i) (D (i+1))) = 1 := by
  rw [formula P D n step simple,row_above P n startFloor,col_west P n endLeft,first,last]
  decide

end RotorLatticeTurn

-- FoldedBoxPath
namespace RotorFoldedBoxPath
open Finset RotorFoldedPath RotorFoldedPhysical

/-- On a positive path with exterior endpoints, the net current after
subtracting the east bias has no room for an extra unit on its first edge. -/
theorem first_unit (a b : ℕ → ℕ) (d : ℕ → Dir) (k : ℕ)
    (atStart : a 0=0 ∧ b 0=0) (atEnd : a (k+1)=0 ∧ b (k+1)=0)
    (simple : ∀ i < k, d (i+1) ≠ back (d i))
    (positive : ∀ i ≤ k, 1 ≤ stackDiff (a i) (b i) (d i) -
      stackDiff (a (i+1)) (b (i+1)) (back (d i)) - dx (d i))
    (hturn : (∑ i ∈ range k, turn (d i) (d (i+1))) ≤ 2+dx (d 0)+dx (d k)) :
    stackDiff (a 0) (b 0) (d 0) - stackDiff (a 1) (b 1) (back (d 0)) - dx (d 0) ≤ 1 := by
  let f := fun i => stackDiff (a i) (b i) (d i)
  let g := fun i => stackDiff (a i) (b i) (back (d (i-1)))
  let delta := fun i => f i - g (i+1) - dx (d i) - 1
  have he := regroup f g k
  have hz (v : Dir) : stackDiff 0 0 v=0 := by simp [stackDiff,RotorStacks.exits_zero]
  have fz : f 0=0 := by simp [f,atStart.1,atStart.2,hz]
  have gz : g (k+1)=0 := by simp [g,atEnd.1,atEnd.2,hz]
  rw [fz,gz] at he
  have hp := sum_le_sum (s:=range k) (fun i hi =>
    show 2*(f (i+1)-g (i+1)) ≤ 2+(dx (d i)+dx (d (i+1)))+turn (d i) (d (i+1)) by
      simpa [f,g,add_assoc] using corner_bound (a (i+1)) (b (i+1)) (d i) (d (i+1))
        (simple i (mem_range.mp hi)))
  have hpos (i : ℕ) (hi : i ∈ range (k+1)) : 0 ≤ delta i := by
    have z := positive i (by have := mem_range.mp hi; omega)
    simpa [delta,f,g] using (show (0:ℤ) ≤ _ - 1 from sub_nonneg.mpr z)
  have single : delta 0 ≤ ∑ i ∈ range (k+1), delta i :=
    single_le_sum hpos (by simp : 0 ∈ range (k+1))
  have hd := dx_regroup d k
  simp only [←mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Int.natCast_succ] at hp
  rw [sum_add_distrib] at hd
  have expand : (∑ i ∈ range (k+1), delta i) =
      (∑ i ∈ range (k+1), (f i-g (i+1))) - (∑ i ∈ range (k+1), dx (d i)) - (k+1) := by
    simp [delta,sum_sub_distrib]
  rw [expand] at single
  have out : delta 0 ≤ 0 := by linarith
  simpa [delta,f,g] using out

theorem floor_start (N : ℕ) (P : ℕ → Pt) (d : ℕ → Dir) (n : ℕ)
    (step : ∀ k ≤ n, P (k+1) = next (P k) (d k))
    (simple : ∀ i j, i < j → j ≤ n+1 → P i ≠ P j)
    (floor : (P 0).2=0) (above : ∀ i ≤ n+1, 0 ≤ (P i).2)
    (strict : ∀ i, 0 < i → i ≤ n → 0 < (P i).2)
    (first : d 0=2)
    (dest : ((P (n+1)).2=0 ∧ d n=0) ∨
      ((∀ i ≤ n+1, (P (n+1)).1 ≤ (P i).1) ∧ d n=3))
    (endzero : firings N (P (n+1))=0 ∧ firings N (refl (P (n+1)))=0)
    (pos : ∀ i ≤ n, 1 ≤ net N (P i) (d i)-dx (d i)) :
    net N (P 0) (d 0) - dx (d 0) ≤ 1 := by
  have eqturn : ∀ a b : Dir, RotorLatticeTurn.turn a b = turn a b := by decide
  have hfloor (i : ℕ) (hi : i ≤ n+1) : (P 0).2 ≤ (P i).2 := by rw [floor]; exact above i hi
  have ht : (∑ i ∈ range n, turn (d i) (d (i+1))) ≤ 2+dx (d 0)+dx (d n) := by
    rcases dest with ⟨floor',last⟩ | ⟨left,last⟩
    · have hh := RotorLatticeTurn.floor_to_floor P d n step simple hfloor
        (fun i h1 h2 => by rw [floor']; exact strict i h1 h2) first last
      simpa [eqturn,first,last,dx] using hh
    · have hh := RotorLatticeTurn.floor_to_left P d n step simple hfloor left first last
      simpa [eqturn,first,last,dx] using hh.le
  have nb (i : ℕ) (hi : i < n) : d (i+1) ≠ back (d i) := by
    intro why
    apply simple i (i+1+1) (by omega) (by omega)
    rw [step (i+1) (by omega),step i (by omega),why,next_back]
  have localg (i : ℕ) (hi : i ≤ n) :
      net N (P i) (d i) = out N (P i) (d i)-out N (P (i+1)) (back (d i)) := by
    rw [step i hi]; rfl
  have hz : firings N (P 0)=0 ∧ firings N (refl (P 0))=0 := by simp [firings,RotorFoldedPhysical.refl,floor]
  have unit := first_unit (fun i => firings N (P i)) (fun i => firings N (refl (P i))) d n
      hz endzero nb (fun i hi => by simpa only [localg i hi,out] using pos i hi) ht
  simpa only [localg 0 (by omega),out,zero_add] using unit

end RotorFoldedBoxPath

-- FoldedBoxCover
namespace RotorFoldedBoxCover
open Finset RotorFoldedPhysical RotorFoldedPath

def terminal (R : ℤ) (v : Pt) : Prop := v.2=0 ∨ v.1= -R ∨ v.1=R

theorem floor_edge (N : ℕ) (R m : ℤ) (B : Finset Pt) (f : Pt → Pt → ℤ)
    (bounds : ∀ v∈B, -R ≤ v.1 ∧ v.1 ≤ R ∧ 0 ≤ v.2)
    (anti : ∀ v w, f v w = -f w v)
    (balance : ∀ v∈B, ¬terminal R v → (∑ w ∈ B, f v w)=0)
    (edge : ∀ v w, 0 < f v w → ∃ d, w=next v d ∧ f v w=net N v d-dx d)
    (startDir : ∀ v∈B, ∀ w∈B, ∀ d, w=next v d → 0 < f v w → v.2=0 → d=2)
    (endDir : ∀ v∈B, ∀ w∈B, ∀ d, w=next v d → 0 < f v w → terminal R w →
      (w.2=0 ∧ d=0) ∨ (w.1= -R ∧ d=3))
    (endzero : ∀ w∈B, terminal R w → firings N w=0 ∧ firings N (RotorFoldedPhysical.refl w)=0)
    (mem : (m,0)∈B) (src : 0 < ∑ w ∈ B, f (m,0) w) :
    net N (m,0) 2 ≤ 1 := by
  obtain ⟨len,P,at0,ne,term,inside,pos,simple,inter⟩ :=
    RotorTerminalFlow.source_path B f (terminal R) (m,0) anti balance mem (Or.inl rfl) src
  cases len with
  | zero => exact (ne at0).elim
  | succ n =>
    have dirs (i : ℕ) : ∃ d, i ≤ n →
        P (i+1)=next (P i) d ∧ f (P i) (P (i+1))=net N (P i) d-dx d := by
      by_cases hi : i ≤ n
      · obtain ⟨d,h⟩ := edge _ _ (pos i (by omega))
        exact ⟨d,fun _ => h⟩
      · exact ⟨0,fun h => (hi h).elim⟩
    choose d hd using dirs
    have step (i : ℕ) (hi : i ≤ n) := (hd i hi).1
    have first := startDir _ (inside 0 (by omega)) _ (inside 1 (by omega)) _ (step 0 (by omega))
      (pos 0 (by omega)) (by rw [at0])
    have last := endDir _ (inside n (by omega)) _ (inside _ (by omega)) _ (step n (by omega))
      (pos n (by omega)) term
    have dest : ((P (n+1)).2=0 ∧ d n=0) ∨ ((∀ i ≤ n+1, (P (n+1)).1 ≤ (P i).1) ∧ d n=3) := by
      rcases last with a|⟨le,dir⟩
      · exact Or.inl a
      · exact Or.inr ⟨fun i hi => le ▸ (bounds _ (inside i hi)).1,dir⟩
    have unit := RotorFoldedBoxPath.floor_start N P d n step simple (by rw [at0])
      (fun i hi => (bounds _ (inside i hi)).2.2)
      (fun i hi hn => by
        have hf := inter i hi (by omega)
        have nonneg := (bounds _ (inside i (by omega))).2.2
        have nz : (P i).2 ≠ 0 := fun h => hf (Or.inl h)
        omega) first dest (endzero _ (inside _ (by omega)) term)
      (fun i hi => by have h := pos i (by omega); rw [(hd i hi).2] at h; omega)
    simpa [at0,first,dx] using unit

end RotorFoldedBoxCover

-- FoldedBias
namespace RotorFoldedBias
open Finset RotorFoldedPhysical RotorFoldedPath

def wind (v w : Pt) : ℤ := if 0 < v.2 then
  (if next v 1=w then 1 else 0) - (if next v 3=w then 1 else 0) else 0

noncomputable def g (N : ℕ) (v w : Pt) : ℤ := matrix N v w - wind v w

lemma wind_on (v : Pt) (d : Dir) :
    wind v (next v d) = if 0 < v.2 then dx d else 0 := by
  fin_cases d <;> simp [wind,Function.Injective.eq_iff (next_injective v),dx]

lemma wind_off (v w : Pt) (no : ∀ d, next v d ≠ w) : wind v w=0 := by
  simp [wind,no]

lemma wind_anti (v w : Pt) : wind v w = -wind w v := by
  by_cases e : ∃ d, next v d=w
  · obtain ⟨d,rfl⟩ := e
    have opposite := wind_on (next v d) (back d)
    rw [next_back] at opposite
    rw [wind_on,opposite]
    rcases v with ⟨x,y⟩
    fin_cases d <;> simp [back,dx,next,RotorLatticeTurn.move] <;> split_ifs <;> decide
  · have no : ∀ i, next w i ≠ v := by
      rintro i rfl
      exact e ⟨back i,next_back w i⟩
    rw [wind_off v w (not_exists.mp e),wind_off w v no,neg_zero]

lemma anti (N : ℕ) (v w : Pt) : g N v w= -g N w v := by
  unfold g; rw [matrix_antisym N v w,wind_anti v w]; ring

lemma edge (N : ℕ) (v w : Pt) (pos : 0 < g N v w) :
    ∃ d, w=next v d ∧ g N v w=net N v d-dx d := by
  have near : ∃ d, next v d=w := by
    by_contra! h
    simp [g,wind_off v w h,off_edge N v w h] at pos
  obtain ⟨d,rfl⟩ := near
  refine ⟨d,rfl,?_⟩
  simp only [g,on_edge,wind_on] at pos ⊢
  split_ifs at * with hv
  · rfl
  · have nn := nonneg_edge N v d (by omega)
    have fl := floor_edge N v d (by omega) (by omega)
    rw [fl]; rfl

lemma start_dir (N : ℕ) (v w : Pt) (d : Dir) (eq : w=next v d)
    (pos : 0 < g N v w) (floor : v.2=0) : d=2 := by
  subst w
  have hh : 0 < net N v d := by simpa [g,on_edge,wind_on,floor] using pos
  exact floor_edge N v d hh.ne' floor

lemma interior_sum (N : ℕ) (B : Finset Pt) (v : Pt)
    (balance : (∑ w ∈ B, matrix N v w)=0)
    (east : next v 1 ∈ B) (west : next v 3 ∈ B) :
    (∑ w ∈ B, g N v w)=0 := by
  classical
  simp only [g,sum_sub_distrib,balance,zero_sub,neg_eq_zero]
  by_cases hy : 0 < v.2
  · simp [wind,hy,sum_sub_distrib,east,west]
  · simp [wind,hy]

lemma x_step (v : Pt) (d : Dir) : (next v d).1=v.1+dx d := by
  rcases v with ⟨x,y⟩
  fin_cases d <;> simp [next,RotorLatticeTurn.move,dx]

lemma out_zero (N : ℕ) (v : Pt) (zero : firings N v=0 ∧ firings N (RotorFoldedPhysical.refl v)=0)
    (d : Dir) : out N v d=0 := by simp [out,zero.1,zero.2,stackDiff,RotorStacks.exits_zero]

lemma end_dir (N : ℕ) (R : ℤ) (v w : Pt) (vx : v.1 ≤ R) (yw : 0 ≤ w.2) (d : Dir)
    (eq : w=next v d) (pos : 0 < g N v w) (term : RotorFoldedBoxCover.terminal R w)
    (quiet : ∀ z : Pt, z.1 ≤ -R+1 ∨ R-1 ≤ z.1 →
      firings N z=0 ∧ firings N (RotorFoldedPhysical.refl z)=0) :
    (w.2=0 ∧ d=0) ∨ (w.1= -R ∧ d=3) := by
  by_cases floor : w.2=0
  · left; refine ⟨floor,?_⟩
    have nz : net N w (back d) ≠ 0 := by
      -- The reverse edge at a floor vertex has no horizontal bias.
      have pair : g N w v = net N w (back d) := by
        have re : v=next w (back d) := by rw [eq,next_back]
        rw [re]; simp [g,on_edge,wind_on,floor]
      have ant := anti N v w
      rw [pair] at ant; omega
    exact (show ∀ q : Dir, back q=2 → q=0 by decide) _ (floor_edge N w (back d) nz floor)
  · have side : w.1= -R ∨ w.1=R := term.resolve_left floor
    have delta := x_step v d
    rw [←eq] at delta
    have bd : -1 ≤ dx d ∧ dx d ≤ 1 := (show ∀ d : Dir, -1 ≤ dx d ∧ dx d ≤ 1 by decide) _
    have zv := quiet v (by rcases side with h|h <;> first | left; omega | right; omega)
    have zw := quiet w (by rcases side with h|h <;> first | left; omega | right; omega)
    have netzero : net N v d=0 := by rw [net,←eq,out_zero N v zv,out_zero N w zw]; simp
    have nneg : dx d < 0 := by
      rw [eq] at pos; simp only [g,on_edge,netzero,wind_on] at pos
      split_ifs at pos <;> omega
    have dir := (show ∀ q : Dir, dx q < 0 → q=3 by decide) _ nneg
    right; refine ⟨?_,dir⟩
    rw [dir,show dx 3= -1 by decide] at delta
    omega
end RotorFoldedBias

-- FoldedSupport

namespace RotorFoldedPhysical
open Finset RotorFoldedPath RotorStacks RotorOdometer RotorDepartures OMA.S_oeis_a402155

noncomputable def box (R : ℤ) : Finset Pt := Icc (-R) R ×ˢ Icc 0 R

def Quiet (N : ℕ) (R : ℤ) : Prop :=
  ∀ v : Pt, R-1 ≤ |v.1| ∨ R-1 ≤ v.2 → firings N v = 0

lemma Quiet.mono {N : ℕ} {R S : ℤ} (q : Quiet N R) (h : R ≤ S) : Quiet N S := by
  intro v hv
  apply q
  omega

theorem exists_box (N : ℕ) : ∃ R : ℤ, 3≤R ∧ Quiet N R := by
  have bounded (T : ℕ) : ∃ R : ℤ, 3≤R ∧ ∀ v : Pt, R-1 ≤ |v.1| ∨ R-1 ≤ v.2 → dep T v=0 := by
    induction T with
    | zero => exact ⟨3,le_rfl, fun _ _ => rfl⟩
    | succ t ih =>
      obtain ⟨r,hr,old⟩ := ih
      let p := (st t).pos
      let s := max r (|p.1| + |p.2| + 3)
      have rs : r ≤ s := le_max_left .. 
      have ps : |p.1|+|p.2|+3 ≤ s := le_max_right ..
      refine ⟨s,le_trans hr rs,?_⟩
      intro v hv
      have ne : p≠v := by
        intro hp
        subst v; have := abs_nonneg p.1; have := abs_nonneg p.2; have := le_abs_self p.2
        omega
      have hh := old v (by omega)
      change Nat.count (fun k => (st k).pos = v) (t+1) = 0
      rw [Nat.count_succ]
      simpa only [dep,show (st t).pos ≠ v from ne,if_false,add_zero] using hh
  obtain ⟨R,hr,h⟩ := bounded (stopTime N)
  refine ⟨R,hr,fun v hv => ?_⟩
  simp [firings,odometer,h v hv]

theorem Quiet.reflected {N : ℕ} {R : ℤ} (q : Quiet N R) (v : Pt)
    (h : R-1 ≤ |v.1| ∨ R-1 ≤ v.2) : firings N (refl v) = 0 := q _ (by simpa [refl] using h)

theorem count_outside {N : ℕ} {R x : ℤ} (q : Quiet N R) (h : R < |x|) :
    c N x = 0 := by
  have z := q (x,1) (Or.inl (by dsimp; omega))
  have hdep : bottomDepartures N x=0 := by simpa [firings,odometer,bottomDepartures] using z
  rw [count_eq,hdep]

theorem out_interior {N : ℕ} {R : ℤ} (q : Quiet N R) {v : Pt} {d : Dir}
    (hout : out N v d ≠ 0) : 0 < v.2 ∧ |v.1| < R-1 ∧ v.2 < R-1 := by
  have notfar : ¬ (R-1 ≤ |v.1| ∨ R-1 ≤ v.2) := by
    intro h
    exact hout (by simp [out,q v h,q.reflected v h,stackDiff,exits_zero])
  have pos : 0 < v.2 := by
    by_contra h
    exact hout (by simp [out,firings,refl,h,stackDiff,exits_zero])
  exact ⟨pos,by omega,by omega⟩

@[simp] theorem mem_box {R : ℤ} {v : Pt} :
    v ∈ box R ↔ (-R ≤ v.1 ∧ v.1 ≤ R) ∧ (0 ≤ v.2 ∧ v.2 ≤ R) := by simp [box]

theorem net_inside {N : ℕ} {R : ℤ} (q : Quiet N R) {v : Pt} {d : Dir}
    (hn : net N v d ≠ 0) : v ∈ box R ∧ next v d ∈ box R := by
  have support : out N v d≠0 ∨ out N (next v d) (back d)≠0 := by
    unfold net at hn; omega
  have small (w : Pt) (f : Dir) (h : out N w f ≠ 0) :
      w ∈ box R ∧ next w f ∈ box R := by
    obtain ⟨hy,hx,hh⟩ := out_interior q h
    rw [abs_lt] at hx
    fin_cases f <;> simp [mem_box,next,RotorLatticeTurn.move] <;> omega
  rcases support with h | h
  · exact small v d h
  · have z := small (next v d) (back d) h
    rw [next_back] at z
    exact z.symm

end RotorFoldedPhysical

-- FoldedDivergence
namespace RotorFoldedPhysical
open RotorFoldedPath RotorStacks RotorOdometer RotorDepartures OMA.S_oeis_a402155 Finset
noncomputable def raw (N : ℕ) (v : Pt) (d : Dir) : ℤ := exits (firings N v) d
noncomputable def current (N : ℕ) (v : Pt) (d : Dir) : ℤ :=
  raw N v d - raw N (next v d) (back d)

lemma reflected_step (v : Pt) (d : Dir) : refl (next v d) = next (refl v) (mirror d) := by
  rcases v with ⟨x,y⟩
  have m : mirror 1=3 ∧ mirror 2=2 ∧ mirror 3=1 ∧ mirror 0=0 := by decide
  fin_cases d <;> simp [m.1,m.2.1,m.2.2.1,m.2.2.2,next,refl,RotorLatticeTurn.move,Prod.ext_iff] <;> omega

lemma split_net (N : ℕ) (v : Pt) (d : Dir) :
    net N v d = current N v d - current N (refl v) (mirror d) := by
  have comm : ∀ i : Dir, mirror (back i)=back (mirror i) := by decide
  simp only [net,out,stackDiff,current,raw,reflected_step,comm]
  ring

lemma raw_sent (N : ℕ) (x y : ℤ) (hy : 0≤y) (d : Dir) :
    raw N (x,y) d = sent (stopTime N) (x,y) d := by
  by_cases he : y=0
  · subst y; simp [raw,sent,firings,exits_zero]
  · simp [raw,sent,firings,odometer,he,show 0<y by omega]

lemma all_exits (n : ℕ) : exits n 0 + exits n 1 + exits n 2 + exits n 3 = n := by
  unfold exits
  omega

lemma raw_div (N : ℕ) (x y : ℤ) (hy : 0 < y) :
    (∑ d : Dir, current N (x,y) d) = (if (0,1)=(x,y) then (N:ℤ) else 0) := by
  have hb := completed N x y (by omega)
  have z (v : Pt) : raw N v 0 + raw N v 1 + raw N v 2 + raw N v 3 = firings N v := by
    unfold raw
    norm_num only [Fin.isValue,Fin.val_zero,show (1:Dir).val=1 by decide, show (2:Dir).val=2 by decide,show (3:Dir).val=3 by decide]
    exact_mod_cast all_exits (firings N v)
  have hz := z (x,y)
  simp only [firings,hy,if_true] at hz
  change (∑ d : Fin 4, _) = _
  rw [Fin.sum_univ_four]
  simp only [current]
  have neigh : ∀ d : Dir, next (x,y) d =
      match d with | 0 => (x,y-1) | 1 => (x+1,y) | 2 => (x,y+1) | 3 => (x-1,y) := by
    intro d; fin_cases d <;> simp [next,RotorLatticeTurn.move] <;> abel
  simp only [neigh]
  change raw N (x,y) 0 - raw N (x,y-1) 2 +
      (raw N (x,y) 1 - raw N (x+1,y) 3) + (raw N (x,y) 2 - raw N (x,y+1) 0) +
      (raw N (x,y) 3 - raw N (x-1,y) 1) = _
  rw [raw_sent N x (y-1) (by omega),raw_sent N (x+1) y (by omega),
      raw_sent N x (y+1) (by omega),raw_sent N (x-1) y (by omega)]
  simp only [show (2:Dir).val=2 by decide,show (3:Dir).val=3 by decide,
    show (0:Dir).val=0 by decide, show (1:Dir).val=1 by decide]
  unfold incoming at hb
  split_ifs at hb ⊢ <;> omega

theorem divergence (N : ℕ) (v : Pt) (hy : 0 < v.2) :
    ∑ d : Dir, net N v d = 0 := by
  rcases v with ⟨x,y⟩
  simp only [split_net,sum_sub_distrib]
  have perm : (∑ d : Dir, current N (refl (x,y)) (mirror d)) =
      ∑ d : Dir, current N (refl (x,y)) d := by
    rw [Fin.sum_univ_four,Fin.sum_univ_four]
    have m : mirror 1=3 ∧ mirror 2=2 ∧ mirror 3=1 ∧ mirror 0=0 := by decide
    rw [m.1,m.2.1,m.2.2.1,m.2.2.2]; ring
  rw [perm,raw_div N x y hy]
  change _ - (∑ d : Dir, current N (-x,y) d) = 0
  rw [raw_div N (-x) y hy]
  simp [Prod.ext_iff,eq_comm]

end RotorFoldedPhysical

-- FoldedTail
namespace RotorFoldedPhysical
open RotorFoldedPath OMA.S_oeis_a402155 Finset

theorem matrix_sum (N : ℕ) (V : Finset Pt) (v : Pt)
    (closed : ∀ d, net N v d ≠ 0 → next v d ∈ V) :
    (∑ w ∈ V, matrix N v w) = ∑ d : Dir, net N v d := by
  classical
  unfold matrix
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  by_cases nz : net N v d=0
  · simp [nz]
  · simp [eq_comm,closed d nz]

theorem floor_divergence (N : ℕ) (x : ℤ) :
    (∑ d : Dir, net N (x,0) d) = -((c N x : ℤ)-c N (-x)) := by
  have z (d : Dir) (hd : d≠2) : net N (x,0) d=0 := by
    by_contra ne
    exact hd (floor_edge N _ _ ne rfl)
  have hs := antisym N (x,1) 0
  rw [show next (x,1) 0 = (x,0) by simp [next,RotorLatticeTurn.move],show back 0=2 by decide] at hs
  rw [bottom] at hs
  rw [Fin.sum_univ_four,z 0 (by decide),z 1 (by decide),z 3 (by decide),hs]
  ring

theorem tail_in_box (N : ℕ) (R m : ℤ) (hR : 0 ≤ R) (hm : 1 ≤ m)
    (closed : ∀ (v : Pt) (d : Dir), net N v d ≠ 0 → next v d ∈ box R) :
    ∑ x ∈ Icc m R, c N (-x)  ≤  ∑ x ∈ Icc m R, c N x := by
  classical
  let seed := fun v : Pt => v.2=0 ∧ m ≤ v.1
  let mass := fun v : Pt => if v.2=0 then (c N v.1:ℤ)-c N (-v.1) else 0
  have balance (v : Pt) (hv : v ∈ box R) : (∑ w ∈ box R, matrix N v w) = -mass v := by
    rw [matrix_sum _ _ _ (closed v)]
    rcases v with ⟨x,y⟩
    have mem := mem_product.mp hv
    have hh := (mem_Icc.mp mem.2).1
    by_cases zero : y=0
    · subst y; simpa [mass] using floor_divergence N x
    · simpa [mass,zero] using divergence N (x,y) (by change 0<y; change 0 ≤ y at hh; omega)
  have H := RotorFoldedCut.boundary_mass (box R) (matrix N) seed mass (fun v => v.2=0)
    (matrix_antisym N) balance (by intro v _ h; simp [mass,h])
    (by intro v w hs hw h; exact ⟨hw,hs.2.trans (ordered_reachable N hs.1 hw h)⟩)
  have sets : (box R).filter seed = Icc m R ×ˢ ({0}:Finset ℤ) := by
    ext v; rcases v with ⟨x,y⟩
    simp [box,seed,mem_Icc]
    omega
  rw [sets,sum_product] at H
  simp only [sum_singleton,mass,if_true,sum_sub_distrib] at H
  exact_mod_cast sub_nonneg.mp H

lemma tail_count (N : ℕ) (m r : ℤ) (b : Bool)
    (bound : ∀ n ∈ Icc 1 N, |a n| ≤ r) :
    (∑ x ∈ Icc m r, c N (if b then x else -x)) =
      ((Icc 1 N).filter (fun n => m  ≤  (if b then a n else -a n))).card := by
  rw [show (∑ x ∈ Icc m r, c N (if b then x else -x)) =
      ∑ x ∈ Icc m r, ((Icc 1 N).filter (fun n => (if b then a n else -a n)=x)).card by
        apply sum_congr rfl; intro x _
        unfold c
        apply congrArg Finset.card
        ext n; cases b <;> simp; omega]
  rw [sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  ext n
  simp only [mem_filter,mem_Icc]
  constructor
  · rintro ⟨hn,h,_⟩; exact ⟨hn,h⟩
  · rintro ⟨hn,h⟩
    have hb := abs_le.mp (bound n (mem_Icc.mpr hn))
    exact ⟨hn,h,by cases b <;> simp <;> omega⟩

theorem tail_dominance (N : ℕ) (m : ℤ) (hm : 1 ≤ m) :
    ((Icc 1 N).filter (fun n => m ≤ -a n)).card ≤
      ((Icc 1 N).filter (fun n => m ≤ a n)).card := by
  obtain ⟨R,hR,q⟩ := exists_box N
  have bound (n : ℕ) (hn : n ∈ Icc 1 N) : |a n| ≤ R := by
    by_contra! bad
    have pos : 0 < c N (a n) := Finset.card_pos.mpr ⟨n,mem_filter.mpr ⟨hn,rfl⟩⟩
    rw [count_outside q bad] at pos
    omega
  have h := tail_in_box N R m (by omega) hm (fun _ _ ne => (net_inside q ne).2)
  have neg := tail_count N m R false bound
  have pos := tail_count N m R true bound
  simp only [Bool.false_eq_true,if_false,if_true] at neg pos
  rwa [neg,pos] at h

theorem positive_surplus (N : ℕ) :
    ((Icc 1 N).filter (fun n => a n < 0)).card ≤
      ((Icc 1 N).filter (fun n => 0 < a n)).card := by
  have h := tail_dominance N 1 (by decide)
  have l (x : ℤ) : 1 ≤ -x ↔ x < 0 := by omega
  have r (x : ℤ) : 1 ≤ x ↔ 0 < x := by omega
  simpa only [l,r] using h

end RotorFoldedPhysical

-- FoldedH1

namespace RotorFoldedH1
open Finset RotorFoldedPath RotorFoldedPhysical OMA.S_oeis_a402155

theorem lower (N : ℕ) (m : ℤ) : -1 ≤ (c N m : ℤ)-c N (-m) := by
  classical
  obtain ⟨r,hr,small⟩ := exists_box N
  let R := max r (|m|+2)
  have hrR : r ≤ R := le_max_left .. 
  have hmR : |m|+2 ≤ R := le_max_right ..
  have hR : 3 ≤ R := hr.trans hrR
  have q : Quiet N R := small.mono hrR
  let B:=box R
  have bounds (v : Pt) (hv : v∈B) : -R ≤ v.1 ∧ v.1 ≤ R ∧ 0 ≤ v.2 := by
    have h:=mem_box.mp hv
    exact ⟨h.1.1,h.1.2,h.2.1⟩
  have far (z : Pt) (h : z.1 ≤ -R+1 ∨ R-1 ≤ z.1) :
      firings N z=0 ∧ firings N (RotorFoldedPhysical.refl z)=0 := by
    have hm : R-1 ≤ |z.1| := by have := le_abs_self z.1; have := neg_le_abs z.1; omega
    exact ⟨q z (Or.inl hm),q.reflected z (Or.inl hm)⟩
  have closed (v : Pt) (d : Dir) (nz : net N v d ≠ 0) : next v d ∈ B := (net_inside q nz).2
  have mm : (m,0)∈B := by
    apply mem_box.mpr
    have hh:=abs_le.mp (show |m| ≤ R by omega)
    exact ⟨hh,by dsimp; omega⟩
  by_contra! bad
  have sum0 : 0 < ∑ w ∈ B, RotorFoldedBias.g N (m,0) w := by
    simp only [RotorFoldedBias.g,RotorFoldedBias.wind,lt_irrefl,if_false,sub_zero]
    rw [matrix_sum N B _ (closed _),floor_divergence]; omega
  have upper := RotorFoldedBoxCover.floor_edge N R m B (RotorFoldedBias.g N)
    bounds (RotorFoldedBias.anti N) (by
      intro v hv nt
      have h:=mem_box.mp hv
      have x1 : v.1 ≠ -R := fun eq => nt (Or.inr (Or.inl eq))
      have x2 : v.1 ≠ R := fun eq => nt (Or.inr (Or.inr eq))
      have yp : 0 < v.2 := by have hz : v.2 ≠ 0 := fun eq => nt (Or.inl eq); omega
      apply RotorFoldedBias.interior_sum
      · rw [matrix_sum N B v (closed v),divergence N v yp]
      · rcases v with ⟨x,y⟩
        apply mem_box.mpr
        simp only [next,RotorLatticeTurn.move,Prod.fst_add,Prod.snd_add,add_zero] 
        dsimp at *; omega
      · rcases v with ⟨x,y⟩
        apply mem_box.mpr
        simp only [next,RotorLatticeTurn.move,Prod.fst_add,Prod.snd_add,add_zero]
        dsimp at *; omega)
    (RotorFoldedBias.edge N)
    (fun v _ w _ d eq hp hf => RotorFoldedBias.start_dir N v w d eq hp hf)
    (fun v hv w hw d eq hp hterm => RotorFoldedBias.end_dir N R v w (bounds v hv).2.1
      (bounds w hw).2.2 d eq hp hterm far)
    (by
      intro w hw ht
      rcases ht with hw0 | hwL | hwR
      · simp [firings,RotorFoldedPhysical.refl,hw0]
      · apply far; left; omega
      · apply far; right; omega)
    mm sum0
  have hanti := antisym N (m,1) 0
  have hn : next (m,1) 0=(m,0) := by simp [next,RotorLatticeTurn.move]
  rw [hn,show back 0=2 by decide,bottom] at hanti
  omega

theorem reflected (N : ℕ) (m : ℤ) : |(c N m : ℤ) - c N (-m)| ≤ 1 := by
  apply abs_le.mpr
  refine ⟨lower N m,?_⟩
  have h:=lower N (-m)
  rw [neg_neg] at h
  omega

end RotorFoldedH1

-- Frontier

namespace RotorFrontier
open OMA.S_oeis_a402155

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



/-- For each landing, some landing in the same prefix reaches at least as far right
as its reflection. Equivalently, the right endpoint keeps up with the left depth. -/
def rightKeepsUp : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ -a n ≤ a k

theorem first_positive_iff_right_keeps_up :
    (∀ m : ℤ, 1 ≤ m → ∀ n : ℕ, 1 ≤ n → a n = -m →
      ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k = m) ↔ rightKeepsUp := by
  constructor
  · intro h n hn
    by_cases hneg : a n < 0
    · obtain ⟨k,hk,hkn,he⟩ := h (-a n) (by omega) n hn (by omega)
      exact ⟨k,hk,hkn.le,he.ge⟩
    · exact ⟨n,hn,le_rfl,by omega⟩
  · intro h m hm n hn he
    obtain ⟨k,hk,hkn,hx⟩ := h n hn
    obtain ⟨j,hj,hjk,ha⟩ := positive_prefix m hm k hk (by omega)
    have hne : j ≠ n := by
      rintro rfl
      omega
    exact ⟨j,hj,by omega,ha⟩

end RotorFrontier

-- FoldedClaims

namespace RotorVerifiedClaims
open OMA.S_oeis_a402155 Finset

theorem first_positive_before_negative (m : ℤ) (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n)
    (last : a n = -m) : ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ a k=m := by
  have left : n ∈ (Icc 1 n).filter (fun k => m ≤ -a k) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hn,le_rfl⟩,by rw [last,neg_neg]⟩
  have positive := (card_pos.mpr ⟨n,left⟩).trans_le (RotorFoldedPhysical.tail_dominance n m hm)
  obtain ⟨j,hj⟩ := card_pos.mp positive
  obtain ⟨hjn,ha⟩ := mem_filter.mp hj
  obtain ⟨k,hk,hkj,hval⟩ := RotorFrontier.positive_prefix m hm j (mem_Icc.mp hjn).1 ha
  have hkn := hkj.trans (mem_Icc.mp hjn).2
  have ne : k ≠ n := by rintro rfl; omega
  exact ⟨k,hk,lt_of_le_of_ne hkn ne,hval⟩

theorem only_discrepancy_remains : (type_of% @OMA.S_oeis_a402155.main) ↔
    (∀ m : ℤ, ∃ B : ℝ, ∀ N : ℕ, |(c N m : ℝ) - N * q m| ≤ B) := by
  constructor
  · exact fun h => h.2.2.2
  · exact fun h => ⟨RotorFoldedH1.reflected,RotorFoldedPhysical.positive_surplus,
      first_positive_before_negative,h⟩

end RotorVerifiedClaims

-- DipoleTransfer
namespace RotorDipoleTransfer
open OMA.S_oeis_a402155 RotorHarmonic RotorStacks RotorOdometer RotorDepartures Finset

/-- Harmonic tests with summable rotor gains give uniform deterministic discrepancies. -/
theorem summable_gain (h : Site → ℝ) (W : Site → ℝ) (weight : Summable W)
    (nonneg : ∀ v, 0 ≤ W v)
    (harm : ∀ v : Site, 0 < v.2 → gain h v 4=0)
    (bound : ∀ v : Site, 0 < v.2 → ∀ r < 4, |gain h v r| ≤ W v) (N : ℕ) :
    |∑ i ∈ Icc 1 N, (h (a i,0)-h (0,1))| ≤ ∑' v, W v := by
  classical
  by_cases hz : N=0
  · subst N; simpa using tsum_nonneg nonneg
  let V := (((range (stopTime N)).image (fun t => (st t).pos)).filter (fun v => v.2≠0))
  have pos (v : Site) (hv : v∈V) : 0<v.2 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hs
    exact lt_of_le_of_ne (height_nonneg t) (Ne.symm hn)
  have eq := completed_balance h V N hz (fun v hv => harm v (pos v hv))
    (fun t ht ne => mem_filter.mpr ⟨mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩,ne⟩)
    (fun v hv => (mem_filter.mp hv).2)
  rw [← eq]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v hv =>
    bound v (pos v hv) _ (Nat.mod_lt _ (by decide)))).trans
    (weight.sum_le_tsum V (fun v _ => nonneg v)))

def siteIndicator (j x : ℤ) : ℝ := if x=j then 1 else 0

lemma indicator_count (N : ℕ) (j : ℤ) :
    (∑ i ∈ Icc 1 N, siteIndicator j (a i)) = c N j := by
  classical
  simp [siteIndicator,c,Finset.sum_boole]

structure Witness (j : ℤ) where
  potential : Site → ℝ
  majorant : Site → ℝ
  summable : Summable majorant
  nonneg : ∀ v, 0 ≤ majorant v
  harmonic : ∀ v, 0 < v.2 → gain potential v 4=0
  bound : ∀ v, 0 < v.2 → ∀ r < 4, |gain potential v r| ≤ majorant v
  floor : ∀ x, potential (x,0) = siteIndicator j x-siteIndicator 0 x
  source : potential (0,1)=q j-q 0

theorem error_difference {j : ℤ} (w : Witness j) (N : ℕ) :
    |RotorTwoSites.err N j-RotorTwoSites.err N 0| ≤ ∑' v, w.majorant v := by
  have h := summable_gain w.potential w.majorant w.summable w.nonneg w.harmonic w.bound N
  simp only [w.floor,w.source,sum_sub_distrib,indicator_count,sum_const,nsmul_eq_mul] at h
  have card : (Icc 1 N).card=N := by simp
  rw [card] at h
  convert h using 2 <;> unfold RotorTwoSites.err <;> ring

theorem integer_criterion (w : ∀ j, Witness j) :
    (type_of% @OMA.S_oeis_a402155.main) ↔
      ∃ B : ℤ, ∀ N : ℕ, |2*((c N 0:ℤ)+c N 1)-N| ≤ B := by
  rw [RotorVerifiedClaims.only_discrepancy_remains]
  apply RotorTwoSites.discrepancy_iff_integer_walk
  intro j
  exact ⟨_,fun N => error_difference (w j) N⟩

/-- A divergent physical integer score would refute the full conjecture directly. -/
theorem refute_by_score
    (unbounded : ∀ B : ℤ, ∃ N : ℕ, B < |2*((c N 0:ℤ)+c N 1)-N|) :
    ¬ (type_of% @OMA.S_oeis_a402155.main) := by
  intro h
  have hh := RotorVerifiedClaims.only_discrepancy_remains.mp h
  obtain ⟨A,ha⟩ := hh 0
  obtain ⟨B,hb⟩ := hh 1
  obtain ⟨n,hn⟩ := unbounded ⌈2*(A+B)⌉
  have x := ha n
  have y := hb n
  have p := RotorTwoSites.pair_probability
  have z : (n:ℝ)*(q 0+q 1)=n/2 := by rw [p]; ring
  have r : |2*((c n 0:ℝ)+c n 1)-n| ≤ (⌈2*(A+B)⌉:ℝ) := by
    have a := abs_le.mp x
    have b := abs_le.mp y
    have c := Int.le_ceil (2*(A+B))
    rw [abs_le]
    constructor <;> nlinarith [a.1,a.2,b.1,b.2]
  have wrong : (⌈2*(A+B)⌉:ℝ) < |2*((c n 0:ℝ)+c n 1)-n| := by exact_mod_cast hn
  exact (not_lt_of_ge r) wrong

end RotorDipoleTransfer

-- DipoleKernel
namespace RotorDipoleKernel
open OMA.S_oeis_a402155 Real intervalIntegral Finset RotorHarmonic RotorDipoleTransfer

noncomputable def rad (t : ℝ) := 2-cos t-√((2-cos t)^2-1)
noncomputable def integrand (x : ℤ) (y : ℕ) (t : ℝ) := rad t^y*cos (x*t)
noncomputable def P (x : ℤ) (y : ℕ) := (1/π)*(∫ t in (0:ℝ)..π, integrand x y t)
noncomputable def dipole (j : ℤ) (v : Site) := P (v.1-j) v.2.toNat-P v.1 v.2.toNat

theorem row_zero (x : ℤ) : P x 0 = siteIndicator 0 x := by
  by_cases hx : x=0
  · subst x; simp [P,integrand,siteIndicator,Real.pi_ne_zero]
  have hxr : (x:ℝ) ≠ 0 := by exact_mod_cast hx
  simp only [P,integrand,pow_zero,one_mul,siteIndicator,if_neg hx]
  rw [intervalIntegral.integral_comp_mul_left _ hxr,integral_cos]
  simp [Real.sin_int_mul_pi]

theorem row_one (x : ℤ) : P x 1=q x := by simp [P,integrand,q,rad]
lemma reflect (x : ℤ) (y : ℕ) : P (-x) y=P x y := by simp [P,integrand,neg_mul]
theorem dipole_floor (j x : ℤ) : dipole j (x,0)=siteIndicator j x-siteIndicator 0 x := by
  simp [dipole,row_zero,siteIndicator,sub_eq_zero]
theorem dipole_source (j : ℤ) : dipole j (0,1)=q j-q 0 := by
  simp [dipole,row_one,q,neg_mul]

lemma char_eq (t : ℝ) : rad t^2-2*(2-cos t)*rad t+1=0 := by
  have low : 1 ≤ 2-cos t := by linarith [cos_le_one t]
  have root := Real.sq_sqrt (show 0 ≤ (2-cos t)^2-1 by nlinarith)
  unfold rad
  nlinarith

lemma kernel_eq (x : ℤ) (y : ℕ) (t : ℝ) :
    integrand x y t + integrand x (y+2) t + integrand (x-1) (y+1) t +
      integrand (x+1) (y+1) t = 4*integrand x (y+1) t := by
  have h := congrArg (fun z : ℝ => z*(rad t^y*cos ((x:ℝ)*t))) (char_eq t)
  simp only [integrand,Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
    cos_sub,cos_add,pow_succ] at *
  linarith [h]

theorem harmonic_row (x : ℤ) (y : ℕ) :
    P x y + P x (y+2) + P (x-1) (y+1) + P (x+1) (y+1) = 4*P x (y+1) := by
  have hi (a : ℤ) (b : ℕ) : IntervalIntegrable (integrand a b) MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    unfold integrand rad
    fun_prop
  have h := integral_congr (μ:=MeasureTheory.volume) (a:=0) (b:=π) (fun t _ => kernel_eq x y t)
  simp only [integral_add (hi _ _) (hi _ _),integral_add ((hi _ _).add (hi _ _)) (hi _ _),
    integral_add (((hi _ _).add (hi _ _)).add (hi _ _)) (hi _ _), integral_const_mul] at h
  unfold P
  linear_combination (1/π)*h

theorem dipole_harmonic (j : ℤ) (v : Site) (pos : 0 < v.2) : gain (dipole j) v 4=0 := by
  rcases v with ⟨x,y⟩
  let k := (y-1).toNat
  have ey : y.toNat=k+1 := by dsimp [k]; change 0<y at pos; omega
  have ey' : (y+1).toNat=k+2 := by dsimp [k]; change 0<y at pos; omega
  have h1 := harmonic_row (x-j) k
  have h2 := harmonic_row x k
  simp [gain,Finset.sum_range_succ,dir,dipole,ey,ey', show y+(-1)=y-1 by ring]
  ring_nf at *
  linarith

noncomputable def envelope (j : ℤ) (v : Site) : ℝ :=
  if 0 < v.2 then ∑ r : Fin 4, |gain (dipole j) v r| else 0

theorem envelope_nonneg (j : ℤ) (v : Site) : 0 ≤ envelope j v := by
  unfold envelope
  split_ifs <;> positivity

theorem envelope_bound (j : ℤ) (v : Site) (hv : 0<v.2) (r : ℕ) (hr : r<4) :
    |gain (dipole j) v r| ≤ envelope j v := by
  rw [envelope,if_pos hv]
  exact single_le_sum (f:=fun s : Fin 4 => |gain (dipole j) v s|)
    (fun _ _ => abs_nonneg _) (mem_univ (⟨r,hr⟩:Fin 4))

noncomputable def witness (j : ℤ) (h : Summable (envelope j)) : Witness j where
  potential := dipole j
  majorant := envelope j
  summable := h
  nonneg := envelope_nonneg j
  harmonic := dipole_harmonic j
  bound := envelope_bound j
  floor := dipole_floor j
  source := dipole_source j

theorem score_iff (analytic : ∀ j : ℤ, Summable (envelope j)) :
    (type_of% @OMA.S_oeis_a402155.main) ↔
      ∃ B : ℤ, ∀ N : ℕ, |2*((c N 0:ℤ)+c N 1)-N| ≤ B :=
  integer_criterion (fun j => witness j (analytic j))

end RotorDipoleKernel

-- DipoleBoundsDefs

namespace RotorDipoleBounds
open Real Set

noncomputable def lam (t : ℝ) := 2*arsinh (sin (t/2))
noncomputable def radPos (t : ℝ) := exp (-lam t)
noncomputable def amp (horizontal : Bool) (t : ℝ) := if horizontal then 2*(cos t-1) else 2*sin (t/2)*(1-radPos t)
noncomputable def filter (h : Bool) (k : ℕ) (t : ℝ) := amp h t * exp (-(k:ℝ)*lam t)

lemma lam_smooth : ContDiff ℝ ⊤ lam := by unfold lam; fun_prop
lemma radPos_smooth : ContDiff ℝ ⊤ radPos := by unfold radPos; exact lam_smooth.neg.exp
lemma amp_smooth (h : Bool) : ContDiff ℝ ⊤ (amp h) := by
  have := radPos_smooth
  cases h <;> unfold amp <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

lemma filter_smooth (h : Bool) (k : ℕ) : ContDiff ℝ ⊤ (filter h k) := by
  unfold filter; have := lam_smooth; have := amp_smooth h; fun_prop

theorem radPos_eq {t : ℝ} (ht : t ∈ Icc 0 π) : radPos t = RotorDipoleKernel.rad t := by
  let s := sin (t/2)
  have hn : 0 ≤ s := sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2,pi_pos])
  have co : cos t = 1-2*s^2 := by
    have h := cos_two_mul' (t/2)
    rw [show 2*(t/2)=t by ring] at h
    dsimp [s]; linarith [sin_sq_add_cos_sq (t/2)]
  have sq := sq_sqrt (show 0≤1+s^2 by positivity)
  have sqrtEq : √((2-cos t)^2-1) = 2*s*√(1+s^2) := by
    rw [co]
    have eq : (2-(1-2*s^2))^2-1 = (2*s*√(1+s^2))^2 := by
      rw [mul_pow,sq]; ring
    rw [eq,sqrt_sq (by positivity)]
  unfold radPos lam RotorDipoleKernel.rad
  rw [show -(2*arsinh (sin (t/2))) = arsinh (-s)+arsinh (-s) by rw [arsinh_neg]; dsimp [s]; ring]
  rw [Real.exp_add,exp_arsinh,sqrtEq,co,neg_sq]
  nlinarith

theorem filter_eq (h : Bool) (k : ℕ) {t : ℝ} (ht : t∈Icc 0 π) :
    filter h k t = (if h then 2*(cos t-1) else 2*sin (t/2)*(1-RotorDipoleKernel.rad t)) *
      RotorDipoleKernel.rad t ^ k := by
  simp only [filter,amp,← radPos_eq ht]
  rw [show -(k:ℝ)*lam t=(k:ℝ)*(-lam t) by ring,exp_nat_mul]
  rfl

lemma lam_hd (t : ℝ) : HasDerivAt lam (cos (t/2)/√(1+sin (t/2)^2)) t := by
  have h := ((hasDerivAt_arsinh _).comp t ((hasDerivAt_sin _).comp t ((hasDerivAt_id t).div_const 2))).const_mul 2
  convert! h using 1 <;> dsimp [lam,Function.comp_def] <;> ring

@[simp] theorem lam_zero : lam 0=0 := by simp [lam]
@[simp] theorem radPos_zero : radPos 0=1 := by simp [radPos]
@[simp] theorem amp_zero (h : Bool) : amp h 0=0 := by cases h <;> simp [amp]

theorem amp_hd_zero (h : Bool) : HasDerivAt (amp h) 0 0 := by
  have hr := (radPos_smooth.differentiable (by decide) 0).hasDerivAt
  cases h
  · have hh := (((hasDerivAt_sin _).comp 0 ((hasDerivAt_id (0:ℝ)).div_const 2)).const_mul 2).mul
       ((hasDerivAt_const 0 (1:ℝ)).sub hr)
    simpa [amp,Function.comp_def] using! hh
  · simpa [amp] using! (((hasDerivAt_cos (0:ℝ)).sub_const 1).const_mul 2)

theorem amp_hd_pi (h : Bool) : HasDerivAt (amp h) 0 π := by
  have hr : HasDerivAt radPos 0 π := by simpa [radPos] using! (lam_hd π).neg.exp
  cases h
  · have hh := (((hasDerivAt_sin _).comp π ((hasDerivAt_id π).div_const 2)).const_mul 2).mul
       ((hasDerivAt_const π (1:ℝ)).sub hr)
    simpa [amp,Function.comp_def] using! hh
  · simpa [amp] using! (((hasDerivAt_cos π).sub_const 1).const_mul 2)

theorem filter_hd_pi (h : Bool) (k : ℕ) : HasDerivAt (filter h k) 0 π := by
  unfold filter
  simpa only [mul_zero,zero_mul,zero_div,neg_zero,add_zero,zero_add,Real.cos_pi_div_two,Real.cos_zero,Real.sin_zero,amp_zero] using! (amp_hd_pi h).mul (((lam_hd π).const_mul (-(k:ℝ))).exp)

theorem filter_hd_zero (h : Bool) (k : ℕ) : HasDerivAt (filter h k) 0 0 := by
  unfold filter
  simpa only [mul_zero,zero_mul,zero_div,neg_zero,add_zero,zero_add,Real.cos_pi_div_two,Real.cos_zero,Real.sin_zero,amp_zero] using! (amp_hd_zero h).mul (((lam_hd 0).const_mul (-(k:ℝ))).exp)

end RotorDipoleBounds

-- DipoleIBP

namespace RotorDipoleIBP
open Real intervalIntegral

theorem integral_product_bound (f u : ℝ → ℝ) (hf : Continuous f) (hu : Continuous u)
    (h : ∀ t, |u t| ≤ 1) :
    |∫ t in (0:ℝ)..π, f t*u t| ≤ ∫ t in (0:ℝ)..π, |f t| := by
  refine (abs_integral_le_integral_abs pi_pos.le).trans ?_
  apply integral_mono_on pi_pos.le ((hf.mul hu).abs.intervalIntegrable ..)
    (hf.abs.intervalIntegrable ..)
  intro t _
  change |f t*u t| ≤ _
  rw [abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (h t) (abs_nonneg (f t))

theorem wave_bound (f f₁ f₂ u u₁ : ℝ → ℝ) (ω : ℝ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (du : ∀ t, HasDerivAt u (u₁ t) t) (du₁ : ∀ t, HasDerivAt u₁ (-(ω^2)*u t) t)
    (cf₂ : Continuous f₂) (hu : ∀ t, |u t| ≤ 1)
    (endpoints : f₁ π*u π - f π*u₁ π = f₁ 0*u 0 - f 0*u₁ 0) :
    ω^2 * |∫ t in (0:ℝ)..π, f t*u t| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (df t).continuousAt)
  have cu : Continuous u := continuous_iff_continuousAt.mpr (fun t => (du t).continuousAt)
  have dw (t : ℝ) : HasDerivAt (fun z => f₁ z * u z - f z * u₁ z)
      (f₂ t*u t + ω^2*(f t*u t)) t := by
    rw [show f₂ t*u t + ω^2*(f t*u t) = f₂ t*u t+f₁ t*u₁ t-(f₁ t*u₁ t+f t*(-ω^2*u t)) by ring]
    exact ((df₁ t).mul (du t)).sub ((df t).mul (du₁ t))
  have eq := integral_eq_sub_of_hasDerivAt (a:=0) (b:=π) (fun t _ => dw t)
    (((cf₂.mul cu).add (continuous_const.mul (cf.mul cu))).intervalIntegrable ..)
  have ia : IntervalIntegrable (fun t => f₂ t*u t) MeasureTheory.volume 0 π := (cf₂.mul cu).intervalIntegrable ..
  have ib : IntervalIntegrable (fun t => ω^2*(f t*u t)) MeasureTheory.volume 0 π := (continuous_const.mul (cf.mul cu)).intervalIntegrable ..
  rw [intervalIntegral.integral_add ia ib, intervalIntegral.integral_const_mul, endpoints, sub_self] at eq
  have id : ω^2 * (∫ t in (0:ℝ)..π, f t*u t) = -(∫ t in (0:ℝ)..π, f₂ t*u t) := by linarith
  rw [←abs_of_nonneg (sq_nonneg ω), ← abs_mul, id, abs_neg]
  exact integral_product_bound f₂ u cf₂ cu hu

theorem cosine_bound (f f₁ f₂ : ℝ → ℝ) (x : ℤ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (left : f₁ 0=0) (right : f₁ π=0) :
    (x:ℝ)^2 * |∫ t in (0:ℝ)..π, f t*cos ((x:ℝ)*t)| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  let u₁ := fun t : ℝ => -(x:ℝ)*sin ((x:ℝ)*t)
  have lin (t : ℝ) : HasDerivAt (fun z : ℝ => (x:ℝ)*z) (x:ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (x:ℝ)
  apply wave_bound f f₁ f₂ _ u₁ (x:ℝ) df df₁
  · intro t
    simpa [u₁,mul_comm] using (lin t).cos
  · intro t
    change HasDerivAt (fun z => -(x:ℝ)*sin ((x:ℝ)*z)) _ t
    rw [show -(x:ℝ)^2*cos ((x:ℝ)*t) = -(x:ℝ)*(cos ((x:ℝ)*t)*(x:ℝ)) by ring]
    exact (lin t).sin.const_mul _
  · exact cf₂
  · exact fun _ => abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  · simp [u₁,left,right,sin_int_mul_pi]

theorem sine_bound (f f₁ f₂ : ℝ → ℝ) (x : ℤ)
    (df : ∀ t, HasDerivAt f (f₁ t) t) (df₁ : ∀ t, HasDerivAt f₁ (f₂ t) t)
    (cf₂ : Continuous f₂) (left : f 0=0) (right : f₁ π=0) :
    ((x:ℝ)-1/2)^2 * |∫ t in (0:ℝ)..π, f t*sin (((x:ℝ)-1/2)*t)| ≤ ∫ t in (0:ℝ)..π, |f₂ t| := by
  let ω : ℝ := (x:ℝ)-1/2
  let u₁ := fun t : ℝ => ω*cos (ω*t)
  have lin (t : ℝ) : HasDerivAt (fun z : ℝ => ω*z) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  apply wave_bound f f₁ f₂ _ u₁ ω df df₁
  · intro t
    change HasDerivAt (fun z => sin (ω*z)) (ω*cos (ω*t)) t
    simpa only [mul_comm ω (cos _)] using (lin t).sin
  · intro t
    change HasDerivAt (fun z => ω*cos (ω*z)) (-ω^2*sin (ω*t)) t
    rw [show -ω^2*sin (ω*t) = ω*(-sin (ω*t)*ω) by ring]
    exact (lin t).cos.const_mul _
  · exact cf₂
  · exact fun _ => abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
  · have h : cos (ω*π)=0 := by
      change cos (((x:ℝ)-1/2)*π)=0
      rw [show ((x:ℝ)-1/2)*π=(x:ℝ)*π-π/2 by ring,cos_int_mul_pi_sub,cos_pi_div_two,mul_zero]
    simp [u₁,right,left,h]

end RotorDipoleIBP

-- DipoleFourier

namespace RotorDipoleFourier
open Real intervalIntegral RotorDipoleKernel RotorHarmonic RotorDipoleBounds

noncomputable def edge (h : Bool) (x : ℤ) (k : ℕ) : ℝ :=
  (1/π) * ∫ t in (0:ℝ)..π, filter h k t *
    (if h then cos ((x:ℝ)*t) else sin (((x:ℝ)-1/2)*t))

private theorem ic (x : ℤ) (y : ℕ) : IntervalIntegrable (integrand x y) MeasureTheory.volume 0 π := by
  apply Continuous.intervalIntegrable
  unfold integrand rad
  fun_prop

theorem horizontal (x : ℤ) (k : ℕ) :
    (P (x-1) k - P x k) - (P x k - P (x+1) k) = edge true x k := by
  have ident (t : ℝ) (ht : t ∈ Set.uIcc 0 π) :
      (integrand (x-1) k t - integrand x k t) - (integrand x k t - integrand (x+1) k t) =
        filter true k t * cos ((x:ℝ)*t) := by
    rw [filter_eq true k (by simpa [Set.uIcc_of_le pi_pos.le] using ht)]
    simp only [integrand,Int.cast_sub,Int.cast_add,Int.cast_one,sub_mul,add_mul,one_mul,
      cos_sub,cos_add,↓reduceIte]
    ring
  have eq := integral_congr (μ:=MeasureTheory.volume) ident
  rw [integral_sub ((ic _ _).sub (ic _ _)) ((ic _ _).sub (ic _ _)),
    integral_sub (ic _ _) (ic _ _),integral_sub (ic _ _) (ic _ _)] at eq
  simp only [edge,P,↓reduceIte]
  linear_combination (1/π)*eq

theorem south (x : ℤ) (k : ℕ) :
    (P (x-1) k - P x k) - (P (x-1) (k+1) - P x (k+1)) = edge false x k := by
  have ident (t : ℝ) (ht : t ∈ Set.uIcc 0 π) :
      (integrand (x-1) k t - integrand x k t) -
        (integrand (x-1) (k+1) t - integrand x (k+1) t) =
        filter false k t * sin (((x:ℝ)-1/2)*t) := by
    rw [filter_eq false k (by simpa [Set.uIcc_of_le pi_pos.le] using ht)]
    have trig : cos (((x:ℝ)-1)*t) - cos ((x:ℝ)*t) =
          2*sin (t/2)*sin (((x:ℝ)-1/2)*t) := by
      rw [cos_sub_cos,show (((x:ℝ)-1)*t+(x:ℝ)*t)/2=((x:ℝ)-1/2)*t by ring,
        show (((x:ℝ)-1)*t-(x:ℝ)*t)/2=-(t/2) by ring,sin_neg]
      ring
    simp only [integrand,Int.cast_sub,Int.cast_one,pow_succ,Bool.false_eq_true,↓reduceIte]
    linear_combination (rad t^k*(1-rad t))*trig
  have eq := integral_congr (μ:=MeasureTheory.volume) ident
  rw [integral_sub ((ic _ _).sub (ic _ _)) ((ic _ _).sub (ic _ _)),
    integral_sub (ic _ _) (ic _ _),integral_sub (ic _ _) (ic _ _)] at eq
  simp only [edge,P,Bool.false_eq_true,↓reduceIte]
  linear_combination (1/π)*eq

theorem residuals (x y : ℤ) (pos : 0<y) :
    let v : Site := (x,y)
    let k := (y-1).toNat
    gain (dipole 1) v 1 = edge false x k ∧
    gain (dipole 1) v 2 = edge false x k - edge true x (k+1) ∧
    gain (dipole 1) v 3 = -edge true (x-1) (k+1) := by
  let k := (y-1).toNat
  have ey : y.toNat=k+1 := by dsimp [k]; omega
  have hs := south x k
  have he := horizontal x (k+1)
  have hw := horizontal (x-1) (k+1)
  simp only [sub_add_cancel] at hw
  have harmonic := dipole_harmonic 1 (x,y) pos
  simp only
  change _ = edge false x k ∧ _ = edge false x k - edge true x (k+1) ∧ _ = -edge true (x-1) (k+1)
  simp [gain,Finset.sum_range_succ,OMA.S_oeis_a402155.dir,dipole,ey,
    show y+(-1)=y-1 by ring,show x+(-1)=x-1 by ring,show x+1-1=x by ring,
    show x-1+1=x by ring] at harmonic ⊢
  change P (x-1) k-P x k-(P (x-1) (k+1)-P x (k+1))=_ at hs
  dsimp only [k] at *
  constructor
  · linarith
  constructor <;> linarith

end RotorDipoleFourier

-- DipoleSeries

namespace RotorDipoleSeries
open Real RotorHarmonic RotorDipoleKernel

noncomputable def weight (v : Site) : ℝ :=
  (1 / |(v.1:ℝ)+1/2| ^ (3/2:ℝ)) * (1 / |(v.2:ℝ)| ^ (3/2:ℝ))

theorem weight_summable : Summable weight := by
  have h := (Real.summable_one_div_int_add_rpow (1/2) (3/2)).2 (by norm_num)
  have k := (Real.summable_one_div_int_add_rpow 0 (3/2)).2 (by norm_num)
  simp only [add_zero] at k
  exact h.mul_of_nonneg k (fun _ => by positivity) (fun _ => by positivity)

theorem interpolate {u X Y C : ℝ} (hu : 0 ≤ u) (hx : 0<X) (hy : 0<Y) (hc : 0≤C)
    (a : u*Y^3 ≤ C) (b : u*Y*X^2 ≤ C) :
    u ≤ C * (1/X^(3/2:ℝ)) * (1/Y^(3/2:ℝ)) := by
  have ax : 0 ≤ u * Y^3 := by positivity
  have bx : 0 ≤ u * Y * X^2 := by positivity
  have prod := mul_le_mul a (pow_le_pow_left₀ bx b 3) (pow_nonneg bx 3) hc
  have rx : (X^(3/2:ℝ))^4=X^6 := by
    rw [←rpow_mul_natCast hx.le]; norm_num
  have ry : (Y^(3/2:ℝ))^4=Y^6 := by
    rw [←rpow_mul_natCast hy.le]; norm_num
  have h4 : (u*X^(3/2:ℝ)*Y^(3/2:ℝ))^4 ≤ C^4 := by
    simp only [mul_pow,rx,ry]
    linarith only [show u*Y^3*(u*Y*X^2)^3 ≤ C*C^3 from prod]
  have bound : u*X^(3/2:ℝ)*Y^(3/2:ℝ) ≤ C := by
    by_contra! contra
    exact (not_lt_of_ge h4) (pow_lt_pow_left₀ contra hc (by decide : (4:ℕ)≠0))
  have Xp : 0<X^(3/2:ℝ) := rpow_pos_of_pos hx _
  have Yp : 0<Y^(3/2:ℝ) := rpow_pos_of_pos hy _
  rw [mul_one_div, mul_one_div, le_div_iff₀ Yp, le_div_iff₀ Xp]
  linarith only [bound]

theorem pointwise {u x y ω C : ℝ} (hu : 0≤u) (hy : 1≤y) (hc : 0≤C)
    (hx : 0 < |x+1/2|) (freq : (x+1/2)^2 ≤ 8*(1+ω^2))
    (raw : u*y^3 ≤ C) (osc : u*y*ω^2 ≤ C) :
    u ≤ (16*C)*(1 / |x+1/2|^(3/2:ℝ))*(1/y^(3/2:ℝ)) := by
  apply interpolate hu hx (by linarith) (by positivity)
  · linarith
  · have uy : u*y ≤ C := by
      apply le_trans _ raw
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y-1), mul_nonneg (by nlinarith : 0≤y^2-1) (by linarith : 0≤y)]) hu
    rw [sq_abs]
    have e := mul_le_mul_of_nonneg_left freq (mul_nonneg hu (by linarith : 0≤y))
    linarith only [e,uy,osc]

theorem half_nonzero (x : ℤ) : 0 < |(x:ℝ)+1/2| := by
  apply abs_pos.mpr
  intro e
  have z : (2:ℝ)*x+1=0 := by linarith
  have : 2*x+1=0 := by exact_mod_cast z
  omega

end RotorDipoleSeries

-- DipoleTranslate

namespace RotorDipoleTranslate
open OMA.S_oeis_a402155 RotorHarmonic RotorDipoleKernel Finset

def shift (a : ℤ) : Site ≃ Site where
  toFun v := (v.1 - a, v.2)
  invFun v := (v.1 + a, v.2)
  left_inv v := by simp
  right_inv v := by simp

theorem gain_add (h g : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => h w + g w) v r = gain h v r + gain g v r := by
  simp only [gain, ←sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gain_neg (h : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => -h w) v r = -gain h v r := by
  simp only [gain, ←sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

theorem gain_shift (a : ℤ) (h : Site → ℝ) (v : Site) (r : ℕ) :
    gain (fun w => h (shift a w)) v r = gain h (shift a v) r := by
  unfold gain
  apply sum_congr rfl
  intro d _
  have e : shift a (v + dir d) = shift a v + dir d := by
    apply Prod.ext <;> simp [shift] <;> ring
  change h (shift a (v+dir d))-h (shift a v)=_
  rw [e]

theorem envelope_step (j : ℤ) (v : Site) :
    envelope (j+1) v ≤ envelope j v + envelope 1 (shift j v) ∧
    envelope j v ≤ envelope (j+1) v + envelope 1 (shift j v) := by
  have e : dipole (j+1) = fun w => dipole j w + dipole 1 (shift j w) := by
    funext w
    simp [dipole,shift,show w.1-j-1=w.1-(j+1) by ring]
  have e' : dipole j = fun w => dipole (j+1) w + -(dipole 1 (shift j w)) := by
    rw [e]
    funext w
    ring
  by_cases hv : 0<v.2
  · have hv' : 0<(shift j v).2 := hv
    simp only [envelope,if_pos hv,if_pos hv',←sum_add_distrib]
    constructor
    · apply sum_le_sum
      intro r _
      calc
        _ = |gain (dipole j) v r + gain (dipole 1) (shift j v) r| := by rw [e,gain_add,gain_shift]
        _ ≤ _ := abs_add_le .. 
    · apply sum_le_sum
      intro r _
      conv_lhs => rw [e',gain_add,gain_neg,gain_shift]
      simpa only [abs_neg] using abs_add_le (gain (dipole (j+1)) v r) (-gain (dipole 1) (shift j v) r)
  · have hv' : ¬0<(shift j v).2 := hv
    simp [envelope,hv,hv']

theorem summable_all (adjacent : Summable (envelope 1)) (j : ℤ) : Summable (envelope j) := by
  have trans (a : ℤ) : Summable (fun v => envelope 1 (shift a v)) :=
    adjacent.comp_injective (shift a).injective
  induction j using Int.inductionOn' (b:=0) with
  | zero =>
    have z : envelope 0 = fun _ => 0 := by funext v; simp [envelope,dipole,gain]
    rw [z]
    exact summable_zero
  | succ a _ ih =>
    exact Summable.of_nonneg_of_le (envelope_nonneg _) (fun v => (envelope_step a v).1)
      (ih.add (trans a))
  | pred a _ ih =>
    have e : a-1+1=a := by omega
    exact Summable.of_nonneg_of_le (envelope_nonneg _) (fun v => by
      simpa only [e] using (envelope_step (a-1) v).2) (ih.add (trans (a-1)))

theorem score_iff_adjacent (adjacent : Summable (envelope 1)) :
    (type_of% @OMA.S_oeis_a402155.main) ↔
      ∃ B : ℤ, ∀ N : ℕ, |2*((c N 0:ℤ)+c N 1)-N| ≤ B :=
  score_iff (summable_all adjacent)

end RotorDipoleTranslate

-- DipoleAdjacent

namespace RotorDipoleAdjacent
open Real intervalIntegral RotorHarmonic RotorDipoleBounds RotorDipoleFourier RotorDipoleKernel
open RotorDipoleIBP RotorDipoleSeries OMA.S_oeis_a402155

def Bounds (C : ℝ) : Prop := ∀ (h : Bool) (k : ℕ),
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C / ((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C / ((k:ℝ)+1)

private noncomputable def freq (h : Bool) (x : ℤ) : ℝ := if h then (x:ℝ) else (x:ℝ)-1/2

theorem bounds_edge {C : ℝ} (bounds : Bounds C) (h : Bool) (x : ℤ) (k : ℕ) :
    |edge h x k| * ((k:ℝ)+1)^3 ≤ C ∧
    |edge h x k| * ((k:ℝ)+1) * (freq h x)^2 ≤ C := by
  let f := filter h k
  let u := fun t : ℝ => if h then cos ((x:ℝ)*t) else sin (((x:ℝ)-1/2)*t)
  have smooth : ContDiff ℝ ⊤ f := filter_smooth h k
  have smooth' : ContDiff ℝ ⊤ (deriv f) := smooth.deriv'
  have smooth'' : ContDiff ℝ ⊤ (deriv (deriv f)) := smooth'.deriv'
  have cf₂ := smooth''.continuous
  have df (t : ℝ) := (smooth.differentiable (by decide) t).hasDerivAt
  have df' (t : ℝ) := (smooth'.differentiable (by decide) t).hasDerivAt
  have cu : Continuous u := by cases h <;> dsimp [u] <;> fun_prop
  have hu : ∀ t, |u t| ≤ 1 := by
    intro t
    cases h
    · exact abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩
    · exact abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩
  have norm : |edge h x k| ≤ |∫ t in (0:ℝ)..π, f t*u t| := by
    unfold edge
    rw [abs_mul, abs_of_nonneg (by positivity : 0≤1/π)]
    exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pi_pos).2 (by linarith [pi_gt_three]))
  have l := (bounds h k).1
  have r := (bounds h k).2
  have nz : 0<(k:ℝ)+1 := by positivity
  have raw := (norm.trans (integral_product_bound f u smooth.continuous cu hu)).trans l
  have oscillation : (freq h x)^2 * |∫ t in (0:ℝ)..π, f t*u t| ≤
      ∫ t in (0:ℝ)..π, |deriv (deriv f) t| := by
    cases h
    · apply sine_bound f (deriv f) (deriv (deriv f)) x df df' cf₂
      · simp [f,filter]
      · exact (filter_hd_pi ..).deriv
    · exact cosine_bound f (deriv f) (deriv (deriv f)) x df df' cf₂
        (filter_hd_zero ..).deriv (filter_hd_pi ..).deriv
  have osc := ((mul_le_mul_of_nonneg_left norm (sq_nonneg (freq h x))).trans oscillation).trans r
  constructor
  · exact (le_div_iff₀ (pow_pos nz 3)).1 raw
  · linarith only [(le_div_iff₀ nz).1 osc]

theorem weighted_edge {C : ℝ} (hc : 0≤C) (bounds : Bounds C)
    (h : Bool) (a x y : ℤ) (k : ℕ) (pos : 0<y) (low : (y:ℝ) ≤ (k:ℝ)+1)
    (freqBound : ((x:ℝ)+1/2)^2 ≤ 8*(1+(freq h a)^2)) :
    |edge h a k| ≤ 16*C*weight (x,y) := by
  obtain ⟨raw,osc⟩ := bounds_edge bounds h a k
  have yge : 1≤(y:ℝ) := by exact_mod_cast (show (1:ℤ)≤y by omega)
  have yn : 0≤(y:ℝ) := by linarith
  have ra : |edge h a k| *(y:ℝ)^3 ≤ C := by
    apply le_trans _ raw
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ yn low _) (abs_nonneg _)
  have os : |edge h a k| *(y:ℝ)*(freq h a)^2 ≤ C := by
    apply le_trans _ osc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left low (abs_nonneg _)) (sq_nonneg _)
  simpa only [weight,abs_of_nonneg yn,mul_assoc] using
    pointwise (abs_nonneg _) yge hc (half_nonzero x) freqBound ra os

theorem adjacent_summable {C : ℝ} (hc : 0≤C) (bounds : Bounds C) : Summable (envelope 1) := by
  apply Summable.of_nonneg_of_le (envelope_nonneg 1) (f:=fun v => (64*C)*weight v)
    _ (weight_summable.mul_left (64*C))
  rintro ⟨x,y⟩
  by_cases pos : 0<y
  · let k := (y-1).toNat
    have ky : (y:ℝ) = (k:ℝ)+1 := by
      exact_mod_cast (show y=(k:ℤ)+1 by dsimp [k]; omega)
    have low : (y:ℝ)≤((k+1:ℕ):ℝ)+1 := by rw [ky]; push_cast; linarith
    have A := weighted_edge hc bounds false x x y k pos ky.le (by
      simp only [freq,Bool.false_eq_true,↓reduceIte]; nlinarith [sq_nonneg ((x:ℝ)-1)])
    have B := weighted_edge hc bounds true x x y (k+1) pos low (by
      simp only [freq,↓reduceIte]; nlinarith [sq_nonneg ((x:ℝ)-1/2)])
    have D := weighted_edge hc bounds true (x-1) x y (k+1) pos low (by
      simp only [freq,↓reduceIte,Int.cast_sub,Int.cast_one]; nlinarith [sq_nonneg ((x:ℝ)-3/2)])
    obtain ⟨e1,e2,e3⟩ := residuals x y pos
    change gain (dipole 1) (x,y) 1 = edge false x k at e1
    change gain (dipole 1) (x,y) 2 = edge false x k-edge true x (k+1) at e2
    change gain (dipole 1) (x,y) 3 = -edge true (x-1) (k+1) at e3
    simp only [envelope,if_pos pos,Fin.sum_univ_four]
    change |gain (dipole 1) (x,y) 0| + |gain (dipole 1) (x,y) 1| + |gain (dipole 1) (x,y) 2| + |gain (dipole 1) (x,y) 3| ≤ _
    rw [e1,e2,e3,show gain (dipole 1) (x,y) 0=0 by simp [gain],abs_zero,zero_add,abs_neg]
    linarith only [A,B,D,abs_sub (edge false x k) (edge true x (k+1))]
  · simp only [envelope,if_neg pos]
    unfold weight
    positivity

theorem score_iff_filter_bounds {C : ℝ} (hc : 0≤C) (bounds : Bounds C) :
    (type_of% @OMA.S_oeis_a402155.main) ↔
      ∃ B : ℤ, ∀ N : ℕ, |2*((c N 0:ℤ)+c N 1)-N| ≤ B :=
  RotorDipoleTranslate.score_iff_adjacent (adjacent_summable hc bounds)

end RotorDipoleAdjacent

-- DipoleBoundsPoint
namespace RotorDipoleBounds
open Real Set

theorem lam_lower : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc 0 π, c*t ≤ lam t := by
  have hc : Continuous (dslope lam 0) := continuousOn_univ.mp <|
    (continuousOn_dslope Filter.univ_mem).2 ⟨lam_smooth.continuous.continuousOn,(lam_hd 0).differentiableAt⟩
  have pos : ∀ t ∈ Icc 0 π, 0 < dslope lam 0 t := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | hn
    · simp [dslope_same,(lam_hd 0).deriv]
    · have ht' := lt_of_le_of_ne ht.1 hn.symm
      rw [dslope_of_ne _ hn,slope_def_field,lam_zero,sub_zero,sub_zero]
      apply div_pos _ ht'
      dsimp [lam]
      apply mul_pos (by norm_num) (arsinh_pos_iff.mpr ?_)
      exact sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.2,pi_pos])
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr pi_pos.le) hc.continuousOn
  refine ⟨_,pos t ht,fun x hx => ?_⟩
  have h := mul_le_mul_of_nonneg_right (hm hx) hx.1
  have eq := sub_smul_dslope lam 0 x
  have eqx : dslope lam 0 x * x = lam x := by simpa [smul_eq_mul,mul_comm] using eq
  simpa [eqx] using h

private lemma deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (deriv f) :=
  hf.deriv'

private lemma abs_value_le {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hz : f 0=0)
    {K t : ℝ} (ht : 0≤t) (h : ∀ x ∈ Icc 0 t, |deriv f x| ≤ K) : |f t|≤K*t := by
  have bd := norm_image_sub_le_of_norm_deriv_le_segment'
    (a:=0) (b:=t) (fun x _ => (hf x).hasDerivAt.hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le (h x (Ico_subset_Icc_self hx)))
    t (right_mem_Icc.mpr ht)
  simpa [hz] using bd

theorem filter_factors (h : Bool) : ∃ M : ℝ, 1 ≤ M ∧ ∀ t ∈ Icc 0 π,
    |amp h t| ≤ M*t^2 ∧ |deriv (amp h) t| ≤ M*t ∧
    |deriv (deriv (amp h)) t| ≤ M ∧ |deriv lam t| ≤ M ∧
    |deriv (deriv lam) t| ≤ M ∧ exp (lam t) ≤ M := by
  let S := fun t => 1 + |deriv (deriv (amp h)) t| + |deriv lam t| +
                           |deriv (deriv lam) t| + exp (lam t)
  have ha := amp_smooth h
  have ha' := deriv_smooth ha
  have hl' := deriv_smooth lam_smooth
  have hc : Continuous S := by
    dsimp [S]
    have := (deriv_smooth ha').continuous
    have := (deriv_smooth hl').continuous
    have := hl'.continuous
    have := lam_smooth.continuous
    fun_prop
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc.continuousOn
  have b {t : ℝ} (ht : t∈Icc 0 π) : S t ≤ M := hM (mem_image_of_mem _ ht)
  have ha2 {t : ℝ} (ht : t∈Icc 0 π) : |deriv (deriv (amp h)) t| ≤ M := by
    have := b ht; dsimp [S] at this
    linarith [abs_nonneg (deriv lam t),abs_nonneg (deriv (deriv lam) t),exp_pos (lam t)]
  have m1 : 1≤M := by
    have := b (left_mem_Icc.mpr pi_pos.le); dsimp [S] at this
    linarith [abs_nonneg (deriv (deriv (amp h)) 0),abs_nonneg (deriv lam 0),
      abs_nonneg (deriv (deriv lam) 0),exp_pos (lam 0)]
  have ha1 {t : ℝ} (ht : t∈Icc 0 π) : |deriv (amp h) t| ≤ M*t :=
    abs_value_le (ha'.differentiable (by decide)) (amp_hd_zero h).deriv ht.1
      (fun _ hx => ha2 ⟨hx.1,hx.2.trans ht.2⟩)
  refine ⟨M,m1,fun t ht => ⟨?_,ha1 ht,ha2 ht,?_,?_,?_⟩⟩
  · rw [pow_two,←mul_assoc]
    exact abs_value_le (ha.differentiable (by decide)) (amp_zero h) ht.1 fun x hx =>
      (ha1 ⟨hx.1,hx.2.trans ht.2⟩).trans (mul_le_mul_of_nonneg_left hx.2 (by linarith))
  all_goals
    have := b ht
    dsimp [S] at this
    linarith [abs_nonneg (deriv (deriv (amp h)) t),abs_nonneg (deriv lam t),
      abs_nonneg (deriv (deriv lam) t),exp_pos (lam t)]

theorem second_filter (h : Bool) (k : ℕ) (t : ℝ) :
    deriv (deriv (filter h k)) t =
      (deriv (deriv (amp h)) t - 2*(k:ℝ)*deriv (amp h) t*deriv lam t -
       (k:ℝ)*amp h t*deriv (deriv lam) t + (k:ℝ)^2*amp h t*(deriv lam t)^2)*
       exp (-(k:ℝ)*lam t) := by
  let a := amp h
  let K := -(k:ℝ)
  have ha := (amp_smooth h).differentiable (by decide)
  have hl := lam_smooth.differentiable (by decide)
  have d1 (x : ℝ) := (ha x).hasDerivAt
  have d2 (x : ℝ) := ((deriv_smooth (amp_smooth h)).differentiable (by decide) x).hasDerivAt
  have l1 (x : ℝ) := (hl x).hasDerivAt
  have l2 (x : ℝ) := ((deriv_smooth lam_smooth).differentiable (by decide) x).hasDerivAt
  have e (x : ℝ) := ((l1 x).const_mul K).exp
  let p := fun x => deriv a x + a x*(K*deriv lam x)
  have first : deriv (filter h k) = fun x => p x*exp (K*lam x) := by
    funext x
    change deriv (a * fun t => exp (K*lam t)) x = _
    rw [((d1 x).mul (e x)).deriv]
    dsimp [a,p]; ring
  rw [first]
  have dp := (d2 t).add ((d1 t).mul ((l2 t).const_mul K))
  have dh := (dp.mul (e t)).deriv
  change deriv (p * fun x => exp (K*lam x)) t = _
  rw [show deriv (p * fun x => exp (K*lam x)) t = _ from dh]
  dsimp [p,a,K]; ring

end RotorDipoleBounds

-- DipoleBoundsEnvelope
namespace RotorDipoleBounds
open Real Set

theorem envelopes (h : Bool) : ∃ c B : ℝ, 0<c ∧ 0<B ∧ ∀ (k : ℕ) (t : ℝ), t∈Icc 0 π →
    let s := (k:ℝ)+1
    let e := exp (-(c*s)*t)
    |filter h k t|  ≤ B*(t^2*e) ∧
    |deriv (deriv (filter h k)) t|  ≤ B*(e+s*(t*e)+s^2*(t^2*e)) := by
  obtain ⟨c,hc,lc⟩ := lam_lower
  obtain ⟨M,hm,fac⟩ := filter_factors h
  let D := 2*M^3
  have m0 : 0<M := by linarith
  have d0 : 0<D := by dsimp [D]; positivity
  have m2 : M  ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) m0.le]
  have m3 : M^2  ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sq_nonneg M)]
  refine ⟨c,D*M,hc,mul_pos d0 m0,?_⟩
  intro k t ht
  dsimp only
  let s := (k:ℝ)+1
  let e := exp (-(c*s)*t)
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hs : 1 ≤ s := by dsimp [s]; linarith
  have hs0 : 0 ≤ s := by linarith
  have hks : (k:ℝ) ≤ s := by dsimp [s]; linarith
  have hks2 : (k:ℝ) ≤ s^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) hs0]
  have he : 0 ≤ e := (exp_pos _).le
  have hdec : exp (-(k:ℝ)*lam t)  ≤ M*e := by
    have h' := mul_le_mul_of_nonneg_left (lc t ht) hs0
    calc exp (-(k:ℝ)*lam t) = exp (lam t)*exp (-s*lam t) := by
           rw [←exp_add]; congr 1; dsimp [s]; ring
         _  ≤ M*exp (-(c*s)*t) := by
           exact mul_le_mul (fac t ht).2.2.2.2.2 (exp_le_exp.mpr (by linarith only [h'])) (exp_pos _).le m0.le
  obtain ⟨ha,ha',ha'',hl',hl'',_⟩ := fac t ht
  constructor
  · rw [filter,abs_mul,abs_of_pos (exp_pos _)]
    calc |amp h t| * exp (-(k:ℝ)*lam t)  ≤ (M*t^2)*(M*e) := by gcongr
         _  ≤ (D*M)*(t^2*e) := by
           rw [show (M*t^2)*(M*e)=(M*M)*(t^2*e) by ring]
           gcongr
           dsimp [D]; linarith
  · rw [second_filter,abs_mul,abs_of_pos (exp_pos _)]
    let u := amp h t
    let u' := deriv (amp h) t
    let u'' := deriv (deriv (amp h)) t
    let l' := deriv lam t
    let l'' := deriv (deriv lam) t
    let K := (k:ℝ)
    have t0 := ht.1
    have b1 : |2*K*u'*l'|  ≤ (2*M^2)*(s*t) := by
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ K from hk),abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
      calc 2*K*|u'| * |l'|  ≤ 2*s*(M*t)*M := by gcongr
           _ = _ := by ring
    have b2 : |K*u*l''|  ≤ M^2*(s^2*t^2) := by
      simp only [abs_mul,abs_of_nonneg (show 0 ≤ K from hk)]
      calc K*|u| * |l''|  ≤ s^2*(M*t^2)*M := by gcongr
           _ = _ := by ring
    have b3 : |K^2*u*l'^2|  ≤ M^3*(s^2*t^2) := by
      simp only [abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ K from hk)]
      calc K^2*|u| * |l'|^2  ≤ s^2*(M*t^2)*M^2 := by gcongr
           _ = _ := by ring
    have pr : |u'' - 2*K*u'*l' - K*u*l'' + K^2*u*l'^2|  ≤ D*(1+s*t+s^2*t^2) := by
      calc |u'' - 2*K*u'*l' - K*u*l'' + K^2*u*l'^2|
              ≤ |u''| + |2*K*u'*l'| + |K*u*l''| + |K^2*u*l'^2| := by
               grw [abs_add_le,abs_sub,abs_sub]
           _  ≤ M+(2*M^2)*(s*t)+M^2*(s^2*t^2)+M^3*(s^2*t^2) := by gcongr
           _ = M+(2*M^2)*(s*t)+(M^2+M^3)*(s^2*t^2) := by ring
           _  ≤ D+D*(s*t)+D*(s^2*t^2) := by
             gcongr <;> dsimp [D] <;> linarith
           _ = _ := by ring
    calc _  ≤ (D*(1+s*t+s^2*t^2))*(M*e) := by
           exact mul_le_mul pr hdec (exp_pos _).le (by positivity)
         _ = _ := by ring
end RotorDipoleBounds

-- DipoleMoments

namespace RotorDipoleBounds
open Real Set MeasureTheory

theorem exp_integral_le {a : ℝ} (ha : 0 < a) :
    (∫ t in (0:ℝ)..π, exp (-a*t)) ≤ 1/a := by
  rw [intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr ha.ne'),integral_exp]
  simp only [mul_zero, exp_zero, smul_eq_mul, inv_neg]
  rw [show -(a⁻¹) * (exp (-a * π)-1)=(1-exp (-a*π))/a by ring]
  exact div_le_div_of_nonneg_right (by linarith [exp_pos (-a*π)]) ha.le

theorem exp_moment {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ t in (0:ℝ)..π, t^n*exp (-a*t)) ≤ (n.factorial:ℝ)*(2/a)^(n+1) := by
  let b := a/2
  have hb : 0 < b := by dsimp [b]; positivity
  let d := (n.factorial:ℝ)*(1/b)^n
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have point {t : ℝ} (ht : 0 ≤ t) : t^n*exp (-a*t) ≤ d*exp (-b*t) := by
    have h := pow_div_factorial_le_exp (b*t) (mul_nonneg hb.le ht) n
    have hfact : (0:ℝ)<n.factorial := by positivity
    have h1 := (div_le_iff₀ hfact).mp h
    have h2 : t^n ≤ d * exp (b*t) := by
      have H := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (1/b)^n by positivity)
      rw [←mul_pow, show (1/b)*(b*t)=t by field_simp] at H
      calc t^n ≤ _ := H
           _ = _ := by dsimp [d]; ring
    calc t^n*exp (-a*t) ≤ (d*exp (b*t))*exp (-a*t) :=
           mul_le_mul_of_nonneg_right h2 (exp_pos _).le
         _ = d*exp (-b*t) := by rw [mul_assoc,←exp_add]; congr 2; dsimp [b]; ring
  have hf : Continuous (fun t : ℝ => t^n*exp (-a*t)) := by fun_prop
  have hg : Continuous (fun t : ℝ => d*exp (-b*t)) := by fun_prop
  calc (∫ t in (0:ℝ)..π, t^n*exp (-a*t)) ≤ ∫ t in (0:ℝ)..π, d*exp (-b*t) :=
         intervalIntegral.integral_mono_on pi_pos.le (hf.intervalIntegrable ..)
            (hg.intervalIntegrable ..) (fun _ ht => point ht.1)
       _ = d*(∫ t in (0:ℝ)..π, exp (-b*t)) := intervalIntegral.integral_const_mul ..
       _ ≤ d*(1/b) := mul_le_mul_of_nonneg_left (exp_integral_le hb) hd
       _ = (n.factorial:ℝ)*(2/a)^(n+1) := by dsimp [d,b]; rw [pow_succ]; ring

end RotorDipoleBounds

-- DipoleBounds
namespace RotorDipoleBounds
open Real Set intervalIntegral

private theorem bound_one (h : Bool) : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C/((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C/((k:ℝ)+1) := by
  obtain ⟨c,B,hc,hB,env⟩ := envelopes h
  let D := fun n : ℕ => (n.factorial:ℝ)*(2/c)^(n+1)
  have hD (n) : 0 < D n := by dsimp [D]; positivity
  let C := B*(D 0+D 1+D 2)
  have hC : 0 < C := by dsimp [C]; positivity [hD 0,hD 1,hD 2]
  refine ⟨C,hC,fun k => ?_⟩
  let s := (k:ℝ)+1
  have hs : 0 < s := by dsimp [s]; positivity
  let e := fun t : ℝ => exp (-(c*s)*t)
  let m := fun (n : ℕ) (t : ℝ) => t^n*e t
  have mc (n : ℕ) : Continuous (m n) := by dsimp [m,e]; fun_prop
  have bnd (n : ℕ) : (∫ t in (0:ℝ)..π, m n t) ≤ D n / s^(n+1) := by
    calc _ ≤ _ := exp_moment (mul_pos hc hs) n
         _ = _ := by dsimp [D]; rw [show 2/(c*s)=(2/c)/s by ring,div_pow]; ring
  let f := filter h k
  have hf := filter_smooth h k
  have f2 : ContDiff ℝ ⊤ (deriv (deriv f)) := (hf.deriv' (n:=⊤)).deriv'
  have a0 : (∫ t in (0:ℝ)..π, |f t|) ≤ B*(∫ t in (0:ℝ)..π, m 2 t) := by
    rw [←integral_const_mul]
    exact integral_mono_on pi_pos.le (hf.continuous.abs.intervalIntegrable ..)
      ((continuous_const.mul (mc 2)).intervalIntegrable ..) fun t ht => (env k t ht).1
  let g := fun t => m 0 t + s*m 1 t + s^2*m 2 t
  have gc : Continuous g := by dsimp [g]; apply Continuous.add; apply Continuous.add <;> fun_prop (disch := exact mc _); fun_prop (disch := exact mc _)
  have a2 : (∫ t in (0:ℝ)..π, |deriv (deriv f) t|) ≤ B*(∫ t in (0:ℝ)..π, g t) := by
    rw [←integral_const_mul]
    apply integral_mono_on pi_pos.le (f2.continuous.abs.intervalIntegrable ..) ((continuous_const.mul gc).intervalIntegrable ..)
    intro t ht
    simpa [g,m,e,s] using (env k t ht).2
  have intsum : (∫ t in (0:ℝ)..π, g t) =
     (∫ t in (0:ℝ)..π, m 0 t) + s*(∫ t in (0:ℝ)..π, m 1 t) + s^2*(∫ t in (0:ℝ)..π, m 2 t) := by
    unfold g
    have i1 : Continuous (fun t => s*m 1 t) := continuous_const.mul (mc 1)
    have i2 : Continuous (fun t => s^2*m 2 t) := continuous_const.mul (mc 2)
    have i01 : Continuous (fun t => m 0 t+s*m 1 t) := (mc 0).add i1
    rw [integral_add (i01.intervalIntegrable ..) (i2.intervalIntegrable ..),
      integral_add ((mc 0).intervalIntegrable ..) (i1.intervalIntegrable ..),
      integral_const_mul,integral_const_mul]
  constructor
  · change _ ≤ C/s^3
    calc _ ≤ _ := a0
         _ ≤ B*(D 2/s^3) := mul_le_mul_of_nonneg_left (bnd 2) hB.le
         _ ≤ C/s^3 := by rw [←mul_div_assoc]; gcongr; dsimp [C]; gcongr; linarith [hD 0,hD 1]
  · change _ ≤ C/s
    rw [intsum] at a2
    calc _ ≤ _ := a2
         _ ≤ B*(D 0/s^1+s*(D 1/s^2)+s^2*(D 2/s^3)) := by
           exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (bnd 0)
             (mul_le_mul_of_nonneg_left (bnd 1) hs.le))
             (mul_le_mul_of_nonneg_left (bnd 2) (sq_nonneg s))) hB.le
         _ = C/s := by dsimp [C]; field_simp <;> ring

theorem filter_l1 : ∃ C : ℝ, 0 < C ∧ ∀ (h : Bool) (k : ℕ),
    (∫ t in (0:ℝ)..π, |filter h k t|) ≤ C/((k:ℝ)+1)^3 ∧
    (∫ t in (0:ℝ)..π, |deriv (deriv (filter h k)) t|) ≤ C/((k:ℝ)+1) := by
  obtain ⟨A,hA,ha⟩ := bound_one false
  obtain ⟨B,hB,hb⟩ := bound_one true
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),?_⟩
  intro h k
  cases h
  · exact ⟨(ha k).1.trans (by gcongr; exact le_max_left ..),
           (ha k).2.trans (by gcongr; exact le_max_left ..)⟩
  · exact ⟨(hb k).1.trans (by gcongr; exact le_max_right ..),
           (hb k).2.trans (by gcongr; exact le_max_right ..)⟩

end RotorDipoleBounds

-- ScoreReduction

namespace RotorScoreReduction
open OMA.S_oeis_a402155 RotorDipoleKernel RotorDipoleTransfer

theorem adjacent : Summable (envelope 1) := by
  obtain ⟨C,hC,est⟩ := RotorDipoleBounds.filter_l1
  exact RotorDipoleAdjacent.adjacent_summable hC.le est

theorem fixed_target_difference (m : ℤ) :
    ∃ D : ℝ, ∀ N : ℕ, |RotorTwoSites.err N m - RotorTwoSites.err N 0| ≤ D :=
  ⟨_,fun N => error_difference (witness m (RotorDipoleTranslate.summable_all adjacent m)) N⟩

theorem exact_score_iff :
    (type_of% @OMA.S_oeis_a402155.main) ↔
      ∃ B : ℤ, ∀ N : ℕ, |2*((c N 0:ℤ)+c N 1)-N| ≤ B :=
  RotorDipoleTranslate.score_iff_adjacent adjacent

end RotorScoreReduction

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R1.H1 := fun m => RotorScoreReduction.fixed_target_difference m
