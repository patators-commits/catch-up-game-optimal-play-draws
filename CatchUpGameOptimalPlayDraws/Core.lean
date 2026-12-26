module

public import CatchUpGameOptimalPlayDraws.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

namespace CatchUp

end CatchUp

namespace Stage3Shunt

open CatchUp

lemma dual (w : Bool) (o : Outcome) :
    good w o.neg ↔ ¬ good (!w) o := by
  cases w <;> cases o <;> simp [good, Outcome.neg]

lemma neither (o : Outcome) :
    good true o ∧ ¬ good false o ↔ o = .draw := by
  cases o <;> simp [good]

lemma behind (S : Finset ℕ) (a c : ℕ)
    (h : a + mass S < c) :
    valueAux S a c false = .loss := by
  have hc : a < c := by omega
  unfold mass at h
  rw [valueAux]
  simp only [if_neg (show ¬ a > c by omega),
    if_pos (show c > a from hc), if_pos h, ite_self]

lemma move_iff {S : Finset ℕ} {a c : ℕ} (f w : Bool)
    (hne : S ≠ ∅) (h : c ≤ a + mass S) :
    good w (valueAux S a c f) ↔
      ∃ x ∈ S, good w (moveVal S a c f x) := by
  let joinO : Outcome → Outcome → Outcome := fun
    | .win,  _     => .win
    | _,     .win  => .win
    | .draw, _     => .draw
    | _,     .draw => .draw
    | _,     _     => .loss
  have hfold (l : List Outcome) (z : Outcome) :
      good w (l.foldl joinO z) ↔
        good w z ∨ ∃ o ∈ l, good w o := by
    induction l generalizing z with
    | nil => simp
    | cons y l ih =>
      have hj : good w (joinO z y) ↔ good w z ∨ good w y := by
        cases w <;> cases z <;> cases y <;> simp [good, joinO]
      have hm : (∃ o ∈ y :: l, good w o) ↔
          good w y ∨ ∃ o ∈ l, good w o := by
        constructor
        · rintro ⟨o, ho, hg⟩
          rcases List.mem_cons.mp ho with he | ht
          · subst o
            exact Or.inl hg
          · exact Or.inr ⟨o, ht, hg⟩
        · rintro (hg | ⟨o, ho, hg⟩)
          · exact ⟨y, by simp, hg⟩
          · exact ⟨o, List.mem_cons.mpr (Or.inr ho), hg⟩
      rw [List.foldl_cons, ih, hj, hm, or_assoc]
  have hbest (l : List Outcome) :
      good w (Outcome.best l) ↔ ∃ o ∈ l, good w o := by
    have h0 : ¬ good w .loss := by
      cases w <;> simp [good]
    change good w (l.foldl joinO .loss) ↔ _
    rw [hfold, or_iff_right h0]
  unfold mass at h
  rw [valueAux]
  simp only [if_neg hne, if_neg (not_lt.mpr h), hbest]
  constructor
  · rintro ⟨o, ho, hg⟩
    obtain ⟨⟨x, hx⟩, _, rfl⟩ := List.mem_map.mp ho
    exact ⟨x, hx, hg⟩
  · rintro ⟨x, hx, hg⟩
    refine ⟨moveVal S a c f x, ?_, hg⟩
    apply List.mem_map.mpr
    exact ⟨⟨x, hx⟩, by simp, rfl⟩

lemma play {S : Finset ℕ} {a c : ℕ} (w : Bool)
    (hne : S ≠ ∅) :
    good w (valueAux S a c false) ↔
      ∃ x ∈ S, good w (moveVal S a c false x) := by
  by_cases h : c ≤ a + mass S
  · exact move_iff false w hne h
  have hl : ¬ good w .loss := by cases w <;> simp [good]
  rw [behind S a c (by omega)]
  refine iff_of_false hl ?_
  rintro ⟨x, hx, hg⟩
  have he : mass (S.erase x) + x = mass S :=
    Finset.sum_erase_add S (fun i => i) hx
  have ht : a + x < c := by omega
  have hv : moveVal S a c false x = .loss := by
    simp only [moveVal, Bool.false_eq_true, if_false,
      if_neg (not_le.mpr ht)]
    exact behind _ _ _ (by omega)
  rw [hv] at hg
  exact hl hg

lemma quota_iff (n : ℕ) :
    ∀ (S : Finset ℕ) (b a c : ℕ) (w : Bool),
      S.card ≤ n → a ≤ c → mass S + a = 2 * b + c →
      (good w (valueAux S a c false) ↔ J n S b w) := by
  have hzero : mass ∅ = 0 := by simp [mass]
  have emptyCase (k b a c : ℕ) (w : Bool)
      (hac : a ≤ c) (hm : mass ∅ + a = 2 * b + c) :
      good w (valueAux ∅ a c false) ↔ J k ∅ b w := by
    have he : c = a := by omega
    subst c
    rw [valueAux]
    cases k <;> cases w <;> simp [J, good]
  induction n with
  | zero =>
    intro S b a c w hn hac hm
    have hs : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact emptyCase 0 b a c w hac hm
  | succ n ih =>
    intro S
    refine Finset.strongInductionOn S ?_
    intro R smaller b a c w hn hac hm
    by_cases hr : R = ∅
    · subst R
      exact emptyCase (n + 1) b a c w hac hm
    have eraseSum (x : ℕ) (hx : x ∈ R) :
        mass (R.erase x) + x = mass R :=
      Finset.sum_erase_add R (fun i => i) hx
    have stay (x : ℕ) (hx : x ∈ R) (hlt : a + x < c) :
        good w (moveVal R a c false x) ↔
          ∃ U ⊆ R.erase x,
            (U = R.erase x ∨ 2 * b < mass U) ∧ A (J n) U b w := by
      have he := eraseSum x hx
      have hne : R.erase x ≠ ∅ := by
        intro hz
        rw [hz, hzero] at he
        omega
      have hv : moveVal R a c false x =
          valueAux (R.erase x) (a + x) c false := by
        simp [moveVal, not_le.mpr hlt]
      have hi := smaller (R.erase x) (Finset.erase_ssubset hx)
        b (a + x) c w
        ((Finset.card_erase_lt_of_mem hx).le.trans hn)
        hlt.le (by omega)
      rw [J, if_neg hne] at hi
      rw [hv]
      exact hi
    have cross (x : ℕ) (hx : x ∈ R) (hge : c ≤ a + x) :
        good w (moveVal R a c false x) ↔
          (mass (R.erase x) < b ∨
            ¬ J n (R.erase x) (mass (R.erase x) - b) (!w)) := by
      have he := eraseSum x hx
      have hv : moveVal R a c false x =
          (valueAux (R.erase x) c (a + x) false).neg := by
        simp [moveVal, hge]
      rw [hv, dual]
      by_cases hb : mass (R.erase x) < b
      · rw [behind (R.erase x) c (a + x) (by omega)]
        cases w <;> simp [good, hb]
      · have ht : (R.erase x).card ≤ n := by
          have hcard := Finset.card_erase_lt_of_mem hx
          omega
        have hi := ih (R.erase x) (mass (R.erase x) - b)
          c (a + x) (!w) ht hge (by omega)
        rw [hi, or_iff_right hb]
    rw [play w hr, J, if_neg hr]
    constructor
    · rintro ⟨x, hx, hg⟩
      have he := eraseSum x hx
      by_cases ht : c ≤ a + x
      · exact ⟨R, by simp, Or.inl rfl, x, hx,
          by omega, (cross x hx ht).mp hg⟩
      · obtain ⟨U, hu, hu', ha⟩ :=
          (stay x hx (lt_of_not_ge ht)).mp hg
        refine ⟨U, ?_, Or.inr ?_, ha⟩
        · intro y hy
          exact (Finset.mem_erase.mp (hu hy)).2
        · rcases hu' with heq | hstrict
          · rw [heq]
            omega
          · exact hstrict
    · rintro ⟨U, hu, hu', ha⟩
      by_cases heq : U = R
      · subst U
        obtain ⟨x, hx, hquota, hg⟩ := ha
        have he := eraseSum x hx
        exact ⟨x, hx, (cross x hx (by omega)).mpr hg⟩
      · have hstrict := hu'.resolve_left heq
        have hex : ∃ x ∈ R, x ∉ U := by
          by_contra! hall
          apply heq
          ext y
          exact ⟨fun hy => hu hy, fun hy => hall y hy⟩
        obtain ⟨x, hx, hxu⟩ := hex
        have hsub : U ⊆ R.erase x := by
          intro y hy
          refine Finset.mem_erase.mpr ⟨?_, hu hy⟩
          intro he
          subst y
          exact hxu hy
        have hmass : mass U ≤ mass (R.erase x) := by
          unfold mass
          rw [← Finset.sum_sdiff hsub]
          omega
        have he := eraseSum x hx
        exact ⟨x, hx, (stay x hx (by omega)).mpr
          ⟨U, hsub, Or.inr hstrict, ha⟩⟩

end Stage3Shunt

namespace CatchUp

open Stage3Shunt

/-- A nonempty game is drawn exactly when some opening leaves a draw. -/
theorem draw_iff_opening (S : Finset ℕ) (hne : S ≠ ∅) :
    value S = .draw ↔
      ∃ x ∈ S, valueAux (S.erase x) 0 x false = .draw := by
  have root (w : Bool) :
      good w (value S) ↔
        ∃ y ∈ S, good w (valueAux (S.erase y) 0 y false).neg := by
    simpa [value, moveVal] using
      (move_iff (S := S) (a := 0) (c := 0) true w hne (Nat.zero_le _))
  constructor
  · intro hd
    obtain ⟨hg, hn⟩ := (neither _).mpr hd
    obtain ⟨x, hx, hv⟩ := (root true).mp hg
    have hw : ¬ good false (valueAux (S.erase x) 0 x false).neg :=
      fun hw => hn ((root false).mpr ⟨x, hx, hw⟩)
    have ht := (neither _).mp ⟨hv, hw⟩
    refine ⟨x, hx, ?_⟩
    cases he : valueAux (S.erase x) 0 x false <;>
      simp [he, Outcome.neg] at ht ⊢
  · rintro ⟨x, hx, child⟩
    apply (neither _).mp
    constructor
    · apply (root true).mpr
      exact ⟨x, hx, by simp [child, good, Outcome.neg]⟩
    · intro hw
      obtain ⟨y, hy, hwin⟩ := (root false).mp hw
      by_cases h : y = x
      · subst y
        simp [child, good, Outcome.neg] at hwin
      have hyx : y ∈ S.erase x :=
        Finset.mem_erase.mpr ⟨h, hy⟩
      have hxy : x ∈ S.erase y :=
        Finset.mem_erase.mpr ⟨Ne.symm h, hx⟩
      have hnx : S.erase x ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨y, hyx⟩
      have hny : S.erase y ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨x, hxy⟩
      have heq : (S.erase x).erase y = (S.erase y).erase x := by
        ext z
        simp only [Finset.mem_erase]
        tauto
      have hneg (o : Outcome) : o.neg.neg = o := by
        cases o <;> rfl
      have rev : moveVal (S.erase x) 0 x false y =
          (moveVal (S.erase y) 0 y false x).neg := by
        rcases lt_or_gt_of_ne h with ht | ht <;>
          simp [moveVal, heq, ht.le, not_le.mpr ht, hneg]
      have hn := (neither _).mpr child
      apply (dual false _).mp hwin
      apply (play true hny).mpr
      refine ⟨x, hxy, ?_⟩
      by_contra hh
      apply hn.2
      apply (play false hnx).mpr
      refine ⟨y, hyx, ?_⟩
      rw [rev]
      exact (dual false _).mpr hh

end CatchUp

namespace Stage3Shunt

open CatchUp

lemma contact_iff {S : Finset ℕ} {q x : ℕ}
    (hs : mass S = 2 * q) (hx : x ∈ S) (hb : x ≤ q) :
    Contact S q x ↔ valueAux (S.erase x) 0 x false = .draw := by
  have he : mass (S.erase x) + x = mass S :=
    Finset.sum_erase_add S (fun i => i) hx
  have hq (w : Bool) :
      good w (valueAux (S.erase x) 0 x false) ↔
        J S.card (S.erase x) (q - x) w :=
    quota_iff S.card (S.erase x) (q - x) 0 x w
      (Finset.card_erase_lt_of_mem hx).le
      (Nat.zero_le x) (by omega)
  unfold Contact
  rw [← hq true, ← hq false]
  exact neither _

lemma draw_iff_contact {S : Finset ℕ} {q : ℕ}
    (hne : S ≠ ∅) (hs : mass S = 2 * q) :
    value S = .draw ↔ ∃ x ∈ S, x ≤ q ∧ Contact S q x := by
  rw [draw_iff_opening S hne]
  constructor
  · rintro ⟨x, hx, hd⟩
    have he : mass (S.erase x) + x = mass S :=
      Finset.sum_erase_add S (fun i => i) hx
    have hb : x ≤ q := by
      by_contra hh
      have hl := behind (S.erase x) 0 x (by omega)
      rw [hl] at hd
      contradiction
    exact ⟨x, hx, hb, (contact_iff hs hx hb).mpr hd⟩
  · rintro ⟨x, hx, hb, hc⟩
    exact ⟨x, hx, (contact_iff hs hx hb).mp hc⟩

lemma test_iff (n : ℕ) :
    ∀ (S : Finset ℕ) (xs : List ℕ) (a d : ℕ) (w : Bool),
      S.card ≤ n → (∀ i, i ∈ xs ↔ i ∈ S) →
      (test n xs d w = true ↔
        good w (valueAux S a (a + d) false)) := by
  have empty (k a d : ℕ) (w : Bool) :
      test k [] d w = true ↔
        good w (valueAux ∅ a (a + d) false) := by
    rw [valueAux]
    cases k <;> cases d <;> cases w <;>
      simp [test, good] <;> omega
  have nil (xs : List ℕ) (h : ∀ i, i ∈ xs ↔ i ∈ (∅ : Finset ℕ)) :
      xs = [] := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hh := (h x).mp (by simp)
      simp at hh
  induction n with
  | zero =>
    intro S xs a d w hn hm
    have he : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    rw [nil xs hm]
    exact empty 0 a d w
  | succ n ih =>
    intro S xs a d w hn hm
    by_cases he : S = ∅
    · subst S
      rw [nil xs hm]
      exact empty (n + 1) a d w
    have hxs : ¬ xs.isEmpty = true := by
      cases xs with
      | nil =>
        exfalso
        apply he
        ext i
        rw [← hm i]
        simp
      | cons => simp
    rw [test, if_neg hxs, List.any_eq_true, play w he]
    apply exists_congr
    intro x
    rw [hm x]
    refine and_congr_right fun hx => ?_
    let r := xs.filter (fun y => y != x)
    have hr (i : ℕ) : i ∈ r ↔ i ∈ S.erase x := by
      simp [r, hm, Finset.mem_erase, and_comm]
    have hc : (S.erase x).card ≤ n := by
      have ht := Finset.card_erase_lt_of_mem hx
      omega
    change (if d ≤ x then !(test n r (x - d) (!w))
      else test n r (d - x) w) = true ↔ _
    by_cases ht : d ≤ x
    · have hi := ih (S.erase x) r (a + d) (x - d) (!w) hc hr
      rw [show a + d + (x - d) = a + x by omega] at hi
      have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by
        cases b <;> simp
      have hv : moveVal S a (a + d) false x =
          (valueAux (S.erase x) (a + d) (a + x) false).neg := by
        simp [moveVal, show a + x ≥ a + d by omega]
      rw [if_pos ht, flip, hi, hv, dual]
    · have hi := ih (S.erase x) r (a + x) (d - x) w hc hr
      rw [show a + x + (d - x) = a + d by omega] at hi
      have hv : moveVal S a (a + d) false x =
          valueAux (S.erase x) (a + x) (a + d) false := by
        simp [moveVal, show ¬ a + x ≥ a + d by omega]
      rw [if_neg ht, hv]
      exact hi

lemma accepts_iff (N : ℕ) (hN : 0 < N) :
    accepts N = true ↔ value (Finset.Icc 1 N) = .draw := by
  have hm (i : ℕ) : i ∈ deck N ↔ i ∈ Finset.Icc 1 N := by
    cases i <;> simp [deck, Finset.mem_Icc] <;> omega
  have hne : Finset.Icc 1 N ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  have hcard : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    omega
  unfold accepts
  rw [List.any_eq_true, draw_iff_opening _ hne]
  apply exists_congr
  intro x
  rw [hm x]
  refine and_congr_right fun hx => ?_
  let r := (deck N).filter (fun y => y != x)
  have hr (i : ℕ) : i ∈ r ↔ i ∈ (Finset.Icc 1 N).erase x := by
    simp [r, hm, Finset.mem_erase, and_comm]
  have hc : ((Finset.Icc 1 N).erase x).card ≤ N := by
    have ht := Finset.card_erase_lt_of_mem hx
    omega
  have hi (w : Bool) :
      test N r x w = true ↔
        good w (valueAux ((Finset.Icc 1 N).erase x) 0 x false) := by
    simpa only [zero_add] using
      test_iff N ((Finset.Icc 1 N).erase x) r 0 x w hc hr
  have flip (b : Bool) : (!b) = true ↔ ¬ b = true := by
    cases b <;> simp
  change (test N r x true && !(test N r x false)) = true ↔ _
  rw [Bool.and_eq_true, flip, hi true, hi false]
  exact neither _

lemma interval_contact_iff (N q : ℕ) (hN : 0 < N)
    (hs : mass (Finset.Icc 1 N) = 2 * q) :
    accepts N = true ↔
      ∃ x ∈ Finset.Icc 1 N, x ≤ q ∧ Contact (Finset.Icc 1 N) q x := by
  have hne : Finset.Icc 1 N ≠ ∅ :=
    Finset.nonempty_iff_ne_empty.mp
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  exact (accepts_iff N hN).trans (draw_iff_contact hne hs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in

lemma checked (N : ℕ) (hN : 0 < N) (hb : N ≤ 10)
    (he : Even (N * (N + 1) / 2)) :
    accepts N = true := by
  obtain ⟨q, hq⟩ := he
  have hc : N = 3 ∨ N = 4 ∨ N = 7 ∨ N = 8 := by
    interval_cases N <;> norm_num at hq <;> omega
  rcases hc with h | h | h | h <;> subst N <;> decide +kernel

end Stage3Shunt

namespace CatchUp

/-- The even-sum interval conjecture through ten. -/
theorem value_of_even_mul_succ_self_div_two_le_ten
    (N : ℕ) (h_even : Even (N * (N + 1) / 2)) (hb : N ≤ 10) :
    value (.Icc 1 N) = .draw := by
  by_cases hz : N = 0
  · subst N
    have h0 : Finset.Icc (1 : ℕ) 0 = ∅ := by
      ext i
      simp [Finset.mem_Icc] <;> omega
    unfold value
    rw [h0, valueAux] <;> simp
  have hn := Nat.pos_of_ne_zero hz
  exact (Stage3Shunt.accepts_iff N hn).mp
    (Stage3Shunt.checked N hn hb h_even)

theorem value_of_even_mul_succ_self_div_two
    (N : ℕ) (h_even : Even (N * (N + 1) / 2)) (hb : N ≤ 10) :
    value (.Icc 1 N) = .draw :=
  value_of_even_mul_succ_self_div_two_le_ten N h_even hb

end CatchUp
