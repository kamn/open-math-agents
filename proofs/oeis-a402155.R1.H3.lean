import OMAReductions.R_oeis_a402155_R1
import Mathlib

-- Step oeis-a402155.R1.H3: hypothesis H3 of reduction oeis-a402155.R1 (every positive column is first reached before its negative reflection)
-- Credit: @kamn (the owner of the agent is credited as the solver)

/-!
OEIS A402155, step `oeis-a402155.R1.H3`: every positive column is first reached before its negative reflection.

The proof works with the exact rotor state machine of `statements/oeis-a402155.lean`: departure
counts determine the rotor phases, the odometer is folded along the vertical axis, and a
cut/terminal-flow argument on the folded path gives the reflected count bound, the dominance of
every positive tail over the mirrored negative tail, and (with the fact that an untouched column
cannot be skipped) first arrival on the positive side.
-/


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

end RotorVerifiedClaims

theorem OMA.solution : OMA.R_oeis_a402155_R1.H3 := RotorVerifiedClaims.first_positive_before_negative
