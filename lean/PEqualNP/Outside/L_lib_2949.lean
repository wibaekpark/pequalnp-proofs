import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Choose

namespace PEqualNP.Outside.L_lib_2949

theorem change_upper {q m k : Nat} (A : Fin (k+1) → Fin m → Finset (Fin q))
    (hne : ∀ t i, (A t i).Nonempty)
    (hstep : ∀ (t : Fin k) i, A t.castSucc i ⊆ A t.succ i)
    (hchange : ∀ t : Fin k, ∃ S, ¬ (∀ i, ¬ Disjoint (A t.castSucc i) S) ∧
                                    ∀ i, ¬ Disjoint (A t.succ i) S) :
    k ≤ (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j)) := by
  classical
  have hm (i : Fin m) : Monotone (fun t => A t i) :=
    Fin.monotone_iff_le_succ.mpr (fun t => hstep t i)
  choose palette hold hnew using hchange
  have hold' (t : Fin k) : ∃ i, Disjoint (A t.castSucc i) (palette t) := by
    by_contra! h
    exact hold t h
  choose slot hdis using hold'
  let old (t : Fin k) := A t.castSucc (slot t)
  have gone (t : Fin k) (u : Fin (k+1)) (htu : t.succ ≤ u) (i : Fin m) :
      ¬ A u i ⊆ old t := by
    intro h
    exact hnew t i ((hdis t).mono_left ((hm i htu).trans h))
  have neq (t u : Fin k) (htu : t < u) : old t ≠ old u := by
    intro h
    exact gone t u.castSucc (by simpa using htu) (slot u) (by rw [h])
  have inj : Function.Injective old := by
    intro t u he
    rcases lt_trichotomy t u with lt | eq | gt
    · exact False.elim (neq t u lt he)
    · exact eq
    · exact False.elim (neq u t gt he.symm)
  let rank := fun t => (old t).card
  have hr (t : Fin k) : rank t ∈ Finset.Ico 1 q := by
    apply Finset.mem_Ico.mpr
    refine ⟨(hne t.castSucc (slot t)).card_pos, ?_⟩
    have strict : old t ⊂ A t.succ (slot t) := lt_of_le_not_ge (hstep t (slot t)) (gone t t.succ le_rfl _)
    exact lt_of_lt_of_le (Finset.card_lt_card strict) (by simpa using (Finset.card_le_univ (A t.succ (slot t))))
  calc
    k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = ∑ j ∈ Finset.Ico 1 q, (Finset.univ.filter (fun t => rank t = j)).card :=
      Finset.card_eq_sum_card_fiberwise (fun t _ => hr t)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      apply le_min
      · calc
          _ ≤ (Finset.univ : Finset (Fin m)).card := by
            apply Finset.card_le_card_of_injOn slot (fun _ _ => Finset.mem_univ _)
            intro t ht u hu he
            have et : rank t = j := (Finset.mem_filter.mp ht).2
            have eu : rank u = j := (Finset.mem_filter.mp hu).2
            apply inj
            rcases le_total t u with h | h
            · apply Finset.eq_of_subset_of_card_le _ (by change rank u ≤ rank t; omega)
              exact ((hm (slot t) (Fin.castSucc_le_castSucc_iff.mpr h)) : old t ⊆ A u.castSucc (slot t)) |>.trans (by rw [he])
            · symm
              apply Finset.eq_of_subset_of_card_le _ (by change rank t ≤ rank u; omega)
              exact ((hm (slot u) (Fin.castSucc_le_castSucc_iff.mpr h)) : old u ⊆ A t.castSucc (slot u)) |>.trans (by rw [← he])
          _ = m := by simp
      · calc
          _ ≤ ((Finset.univ : Finset (Fin q)).powersetCard j).card := by
            apply Finset.card_le_card_of_injOn old _ (fun _ _ _ _ he => inj he)
            intro t ht
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp ht).2⟩
          _ = q.choose j := by simp

variable {α : Type} [DecidableEq α]

def Active (n : Nat) (c : Finset α) (r : Nat) : Prop :=
  c.card ≤ r ∧ r + c.card ≤ n

def ChainData (u : Finset α) (cs : Finset (Finset α))
    (v : Finset α → Nat → Finset α) (tag : Finset α → Finset α) : Prop :=
  (∀ c ∈ cs, c ⊆ u ∧ 2*c.card ≤ u.card) ∧
  (∀ c ∈ cs, ∀ r, Active u.card c r →
    v c r ⊆ u ∧ (v c r).card = r ∧ tag (v c r) = c) ∧
  (∀ c ∈ cs, ∀ r s, Active u.card c r → Active u.card c s → r ≤ s → v c r ⊆ v c s) ∧
  (∀ t ⊆ u, tag t ∈ cs ∧ Active u.card (tag t) t.card ∧ v (tag t) t.card = t)

set_option maxHeartbeats 1000000 in
theorem symmetric_chains (u : Finset α) :
    ∃ cs v tag, ChainData u cs v tag := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    refine ⟨{∅}, fun _ _ => ∅, fun _ => ∅, ?_⟩
    simp [ChainData, Active]
  | @insert a u ha ih =>
    obtain ⟨cs,v,tag,his,hv,hm,ht⟩ := ih
    let cs' := cs ∪ ((cs.filter fun c => 2*c.card < u.card).image (insert a))
    let v' (c : Finset α) (r : Nat) :=
      if a ∈ c then insert a (v (c.erase a) (r-1))
      else if r+c.card ≤ u.card then v c r else insert a (v c (r-1))
    let tag' (t : Finset α) :=
      if a ∈ t then
        let p := t.erase a
        if p.card+(tag p).card = u.card then tag p else insert a (tag p)
      else tag t
    have fresh {c} (h : c ⊆ u) : a ∉ c := fun hh => ha (h hh)
    have nc {c} (h : c ∈ cs) : a ∉ c := fresh (his c h).1
    have cardU : (insert a u).card = u.card+1 := Finset.card_insert_of_notMem ha
    have memOld {c} (hc : c ∈ cs) : c ∈ cs' := Finset.mem_union_left _ hc
    have memNew {c} (hc : c ∈ cs) (hl : 2*c.card < u.card) : insert a c ∈ cs' :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc,hl⟩))
    have split {c} (hc : c ∈ cs') :
        c ∈ cs ∨ ∃ d ∈ cs, 2*d.card < u.card ∧ c = insert a d := by
      rcases Finset.mem_union.mp hc with h | h
      · exact Or.inl h
      · obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hd,hl⟩ := Finset.mem_filter.mp hd
        exact Or.inr ⟨d,hd,hl,rfl⟩
    have oldVal {c} (hc : c ∈ cs) {r} (hr : r+c.card ≤ u.card) :
        v' c r = v c r := by simp [v',nc hc,hr]
    have topVal {c} (hc : c ∈ cs) {r} (hr : ¬r+c.card ≤ u.card) :
        v' c r = insert a (v c (r-1)) := by simp [v',nc hc,hr]
    have newVal {c} (hc : c ∈ cs) (r : Nat) :
        v' (insert a c) r = insert a (v c (r-1)) := by simp [v',nc hc]
    have oldTag {t} (h : t ⊆ u) : tag' t = tag t := by simp [tag',fresh h]
    have newTag {t} (h : t ⊆ u) :
        tag' (insert a t) =
          (if t.card+(tag t).card = u.card then tag t else insert a (tag t)) := by
      simp [tag',fresh h]
    have liftSub {t : Finset α} (h : t ⊆ u) : t ⊆ insert a u :=
      h.trans (Finset.subset_insert _ _)
    refine ⟨cs',v',tag',?_,?_,?_,?_⟩
    · intro c hc
      rcases split hc with h | ⟨d,hd,hl,rfl⟩
      · exact ⟨liftSub (his c h).1, (his c h).2.trans (by omega)⟩
      · rw [Finset.card_insert_of_notMem (nc hd),cardU]
        exact ⟨Finset.insert_subset_insert _ (his d hd).1,by omega⟩
    · intro c hc r hr
      rcases split hc with h | ⟨d,hd,hl,rfl⟩
      · obtain ⟨lo,hi⟩ := hr
        rw [cardU] at hi
        by_cases htop : r+c.card ≤ u.card
        · obtain ⟨su,sc,st⟩ := hv c h r ⟨lo,htop⟩
          rw [oldVal h htop, oldTag su]
          exact ⟨liftSub su,sc,st⟩
        · have active : Active u.card c (r-1) := by
            have hbound := (his c h).2
            constructor <;> omega
          obtain ⟨su,sc,st⟩ := hv c h (r-1) active
          rw [topVal h htop,Finset.card_insert_of_notMem (fresh su),newTag su,sc,st,ite_eq_left (by omega)]
          exact ⟨Finset.insert_subset_insert _ su,by omega,rfl⟩
      · obtain ⟨lo,hi⟩ := hr
        rw [Finset.card_insert_of_notMem (nc hd)] at lo hi
        rw [cardU] at hi
        have active : Active u.card d (r-1) := by constructor <;> omega
        obtain ⟨su,sc,st⟩ := hv d hd (r-1) active
        rw [newVal hd, Finset.card_insert_of_notMem (fresh su),newTag su,sc,st,ite_eq_right (by omega)]
        exact ⟨Finset.insert_subset_insert _ su,by omega,rfl⟩
    · intro c hc r s hr hs hrs
      rcases split hc with h | ⟨d,hd,hl,rfl⟩
      · obtain ⟨lr,ur⟩ := hr
        obtain ⟨ls,us⟩ := hs
        rw [cardU] at ur us
        have bound := (his c h).2
        by_cases hst : s+c.card ≤ u.card
        · have hrt : r+c.card ≤ u.card := by omega
          rw [oldVal h hrt,oldVal h hst]
          exact hm c h _ _ ⟨lr,hrt⟩ ⟨ls,hst⟩ hrs
        · by_cases hrt : r+c.card ≤ u.card
          · rw [oldVal h hrt, topVal h hst]
            exact (hm c h _ _ ⟨lr,hrt⟩ ⟨by omega,by omega⟩ (by omega)).trans (Finset.subset_insert _ _)
          · have eq : r = s := by omega
            rw [eq]
      · obtain ⟨lr,ur⟩ := hr
        obtain ⟨ls,us⟩ := hs
        rw [Finset.card_insert_of_notMem (nc hd)] at lr ur ls us
        rw [cardU] at ur us
        rw [newVal hd, newVal hd]
        apply Finset.insert_subset_insert
        exact hm d hd _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (by omega)
    · intro t htu
      by_cases hmem : a ∈ t
      · let p := t.erase a
        have freshp : a ∉ p := Finset.notMem_erase _ _
        have hp : p ⊆ u := by
          intro x hx
          exact (Finset.mem_insert.mp (htu (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
        have et : insert a p = t := Finset.insert_erase hmem
        rw [← et,newTag hp,Finset.card_insert_of_notMem freshp]
        obtain ⟨hc,⟨lo,hi⟩,ev⟩ := ht p hp
        by_cases htop : p.card+(tag p).card = u.card
        · rw [ite_eq_left htop,topVal hc (by omega),Nat.add_sub_cancel]
          exact ⟨memOld hc, ⟨by omega, by rw [cardU]; omega⟩,by rw [ev]⟩
        · have hl : 2*(tag p).card < u.card := by omega
          rw [ite_eq_right htop,newVal hc,Nat.add_sub_cancel]
          refine ⟨memNew hc hl,?_,by rw [ev]⟩
          rw [Active,Finset.card_insert_of_notMem (nc hc),cardU]
          omega
      · have hp : t ⊆ u := by
          intro x hx
          rcases Finset.mem_insert.mp (htu hx) with rfl | hu
          · exact False.elim (hmem hx)
          · exact hu
        obtain ⟨hc,⟨lo,hi⟩,ev⟩ := ht t hp
        rw [oldTag hp,oldVal hc hi]
        exact ⟨memOld hc, ⟨lo, by rw [cardU]; omega⟩,ev⟩

set_option maxHeartbeats 800000 in
theorem select_from {q : Nat} (m : Nat) {cs : Finset (Finset (Fin q))}
    {v : Finset (Fin q) → Nat → Finset (Fin q)} {tag : Finset (Fin q) → Finset (Fin q)}
    (h : ChainData Finset.univ cs v tag) :
    ∃ C : Fin m → Finset (Finset (Fin q)),
      (∀ i S, S ∈ C i → S.Nonempty ∧ S ≠ Finset.univ) ∧
      (∀ i, ∀ S ∈ C i, ∀ T ∈ C i, S ⊆ T ∨ T ⊆ S) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∑ i, (C i).card) = ∑ r ∈ Finset.Ico 1 q, min m (q.choose r) := by
  classical
  obtain ⟨_, vals, ordered, total⟩ := h
  have hu : (Finset.univ : Finset (Fin q)).card = q := by simp
  rw [hu] at vals ordered total
  let e : Fin cs.card ≃ cs := (Fintype.equivFinOfCardEq (by simp)).symm
  let f : Fin cs.card → Nat := fun i => (e i).val.card
  let ord : Fin cs.card ≃ cs := (Tuple.sort f).trans e
  let lab : Fin cs.card → Finset (Fin q) := fun i => (ord i).val
  have labmem (i) : lab i ∈ cs := (ord i).property
  have labinj : Function.Injective lab := fun _ _ heq => ord.injective (Subtype.ext heq)
  have labmono : Monotone (fun i => (lab i).card) := Tuple.monotone_sort f
  let units (r : Nat) := Finset.univ.filter (fun i : Fin cs.card => Active q (lab i) r)
  have unitsCard (r : Nat) : (units r).card = q.choose r := by
    calc
      _ = ((Finset.univ : Finset (Fin q)).powersetCard r).card := by
        apply Finset.card_bij (fun i _ => v (lab i) r)
        · intro i hi
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            (vals _ (labmem i) _ (Finset.mem_filter.mp hi).2).2.1⟩
        · intro i hi j hj eq
          apply labinj
          simpa only [(vals _ (labmem i) _ (Finset.mem_filter.mp hi).2).2.2,
            (vals _ (labmem j) _ (Finset.mem_filter.mp hj).2).2.2] using congrArg tag eq
        · intro s hs
          obtain ⟨_,hcard⟩ := Finset.mem_powersetCard.mp hs
          obtain ⟨hc,hact,ev⟩ := total s (Finset.subset_univ _)
          let i := ord.symm ⟨tag s,hc⟩
          have ei : lab i = tag s := congrArg Subtype.val (ord.apply_symm_apply ⟨tag s,hc⟩)
          refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
          · simpa only [ei,← hcard] using hact
          · simpa only [ei,← hcard] using ev
      _ = _ := by simp
  have validIdx (i : Fin cs.card) (r : Nat) : i.val < q.choose r ↔ Active q (lab i) r := by
    rw [← unitsCard r]
    apply Fin.lt_card_filter_univ_iff_apply_of_imp
    intro x y hy h
    have hle := labmono hy
    obtain ⟨l,u⟩ := h
    exact ⟨hle.trans l, (Nat.add_le_add_left hle r).trans u⟩
  have rankBound (r : Nat) : q.choose r ≤ cs.card := by
    rw [← unitsCard]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card (Finset.filter_subset _ (Finset.univ : Finset (Fin cs.card))))
  let line (i : Fin m) : Finset (Fin q) :=
    if h : i.val < cs.card then lab ⟨i.val,h⟩ else ∅
  have lineEq (i : Fin m) (r : Nat) (hi : i.val < q.choose r) :
      line i = lab ⟨i.val,hi.trans_le (rankBound r)⟩ := by
    simp [line, hi.trans_le (rankBound r)]
  have vals' (i : Fin m) (r : Nat) (hi : i.val < q.choose r) :
      line i ∈ cs ∧ Active q (line i) r ∧ (v (line i) r).card = r ∧ tag (v (line i) r) = line i := by
    rw [lineEq i r hi]
    have hv := (validIdx ⟨i.val,hi.trans_le (rankBound r)⟩ r).mp hi
    exact ⟨labmem _, hv, (vals _ (labmem _) _ hv).2⟩
  let rs (i : Fin m) := (Finset.Ico 1 q).filter (fun r => i.val < q.choose r)
  let C (i : Fin m) := (rs i).image (v (line i))
  refine ⟨C,?_,?_,?_,?_⟩
  · intro i S hS
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hin,hi⟩ := Finset.mem_filter.mp hr
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hin
    have hcard := (vals' i r hi).2.2.1
    refine ⟨Finset.card_pos.mp (by omega),?_⟩
    intro he
    rw [he,hu] at hcard
    omega
  · intro i S hS T hT
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hl,ar,_,_⟩ := vals' i r (Finset.mem_filter.mp hr).2
    obtain ⟨_,as_,_,_⟩ := vals' i s (Finset.mem_filter.mp hs).2
    rcases le_total r s with le | le
    · exact Or.inl (ordered _ hl _ _ ar as_ le)
    · exact Or.inr (ordered _ hl _ _ as_ ar le)
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro S hS hT
    obtain ⟨r,hr,er⟩ := Finset.mem_image.mp hS
    obtain ⟨s,hs,es⟩ := Finset.mem_image.mp hT
    have hi := (Finset.mem_filter.mp hr).2
    have hj := (Finset.mem_filter.mp hs).2
    have e' := congrArg tag (er.trans es.symm)
    rw [(vals' i r hi).2.2.2,(vals' j s hj).2.2.2,lineEq i r hi,lineEq j s hj] at e'
    exact ne (Fin.ext (congrArg (fun z : Fin cs.card => z.val) (labinj e')))
  · have ccard (i : Fin m) : (C i).card = (rs i).card := by
      apply Finset.card_image_of_injOn
      intro r hr s hs eq
      have he := congrArg Finset.card eq
      simpa only [(vals' i r (Finset.mem_filter.mp hr).2).2.2.1,
        (vals' i s (Finset.mem_filter.mp hs).2).2.2.1] using he
    simp_rw [ccard]
    calc
      _ = ∑ i : Fin m, ∑ r ∈ Finset.Ico 1 q, if i.val < q.choose r then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        simp [rs,Finset.sum_boole]
      _ = ∑ r ∈ Finset.Ico 1 q, ∑ i : Fin m, if i.val < q.choose r then 1 else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        simp [Finset.sum_boole, Fin.card_filter_val_lt]

open Finset

private theorem family_schedule {q m k : ℕ} (hq : 0 < q)
    (C : Fin m → Finset (Finset (Fin q)))
    (proper : ∀ i e, e ∈ C i → e.Nonempty ∧ e ≠ univ)
    (chain : ∀ i, ∀ e ∈ C i, ∀ d ∈ C i, e ⊆ d ∨ d ⊆ e)
    (disj : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (bound : k ≤ ∑ i, (C i).card) :
    ∃ A : Fin (k+1) → Fin m → Finset (Fin q),
      (∀ i, (A 0 i ∈ C i ∨ A 0 i = univ) ∧ ∀ e ∈ C i, A 0 i ⊆ e) ∧
      (∀ t i, (A t i).Nonempty) ∧ (∀ (t : Fin k) i, A t.castSucc i ⊆ A t.succ i) ∧
      ∀ t : Fin k, ∃ S, (¬∀ i, ¬Disjoint (A t.castSucc i) S) ∧ ∀ i, ¬Disjoint (A t.succ i) S := by
  classical
  have full : (univ : Finset (Fin q)).Nonempty := ⟨⟨0,hq⟩,mem_univ _⟩
  induction k generalizing C with
  | zero =>
    have chooseRow (i : Fin m) : ∃ a : Finset (Fin q), (a ∈ C i ∨ a=univ) ∧ a.Nonempty ∧ ∀ e ∈ C i, a ⊆ e := by
      by_cases h : (C i).Nonempty
      · obtain ⟨a,ha,hm⟩ := (C i).exists_min_image Finset.card h
        refine ⟨a,Or.inl ha,(proper i a ha).1,?_⟩
        intro e he
        rcases chain i a ha e he with h₁|h₂
        · exact h₁
        · exact (Finset.eq_of_subset_of_card_le h₂ (hm e he)).ge
      · exact ⟨univ,Or.inr rfl,full,fun e he => False.elim (h ⟨e,he⟩)⟩
    choose a ha hne hlo using chooseRow
    exact ⟨fun _ => a, fun i => ⟨ha i,hlo i⟩, fun _ => hne, fun t => t.elim0, fun t => t.elim0⟩
  | succ k ih =>
    let F := univ.biUnion C
    have hex : ∃ i, (C i).Nonempty := by
      by_contra! hh
      have hz : ∑ i, (C i).card = 0 := by simp [hh]
      omega
    obtain ⟨i₀,b,hb⟩ := hex
    obtain ⟨D,hm,hmin⟩ := F.exists_min_image Finset.card ⟨b,mem_biUnion.mpr ⟨i₀,mem_univ _,hb⟩⟩
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hm
    have hD := proper z D hz
    have mincard (i) (e) (he : e ∈ C i) : D.card ≤ e.card := hmin e (mem_biUnion.mpr ⟨i,mem_univ _,he⟩)
    let C' := fun i => (C i).erase D
    have eqother (i) (hi : i ≠ z) : C' i = C i :=
      erase_eq_of_notMem (fun hd => Finset.disjoint_left.mp (disj i z hi) hd hz)
    have hk' : k ≤ ∑ i, (C' i).card := by
      have h₁ := sum_erase_add univ (fun i => (C i).card) (mem_univ z)
      have h₂ := sum_erase_add univ (fun i => (C' i).card) (mem_univ z)
      have same : (∑ i ∈ univ.erase z, (C' i).card) = ∑ i ∈ univ.erase z, (C i).card :=
        sum_congr rfl (fun i hi => by rw [eqother i (mem_erase.mp hi).1])
      have hc : (C' z).card = (C z).card-1 := card_erase_of_mem hz
      have hp := card_pos.mpr ⟨D,hz⟩
      omega
    obtain ⟨A,init,ne,inc,step⟩ := ih C'
      (fun i e he => proper i e (mem_erase.mp he).2)
      (fun i e he f hf => chain i e (mem_erase.mp he).2 f (mem_erase.mp hf).2)
      (fun i j hij => (disj i j hij).mono (erase_subset _ _) (erase_subset _ _)) hk'
    let first := Function.update (A 0) z D
    let A' : Fin (k+2) → Fin m → Finset (Fin q) := Fin.cons first A
    have oldle (e) (he : e ∈ C z) : D ⊆ e := by
      rcases chain z D hz e he with h|h
      · exact h
      · exact (Finset.eq_of_subset_of_card_le h (mincard _ _ he)).ge
    have advance (i) : first i ⊆ A 0 i := by
      by_cases h : i=z
      · subst i
        rcases (init z).1 with he|he
        · simpa [first] using oldle _ (mem_erase.mp he).2
        · simp [first,he]
      · simp [first,h]
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = z
      · subst i
        simpa [A',first] using And.intro (Or.inl hz : D ∈ C z ∨ D=univ) oldle
      · simpa [A',first,h,eqother i h] using init i
    · intro t i
      refine Fin.cases ?_ (fun t => ne t i) t
      by_cases h : i=z
      · subst i
        simpa [A',first] using hD.1
      · simpa [A',first,h] using ne 0 i
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · simpa [A'] using advance
      · simpa [A',← Fin.succ_castSucc] using inc t
    · intro t
      refine Fin.cases ?_ (fun t => ?_) t
      · refine ⟨Dᶜ,?_,?_⟩
        · intro h
          apply h z
          apply Finset.disjoint_left.mpr
          intro v hv hc
          exact (Finset.mem_compl.mp hc) (by simpa [A',first] using hv)
        · intro i
          change ¬Disjoint (A 0 i) Dᶜ
          apply Finset.not_disjoint_iff.mpr
          have notSubset : ¬A 0 i ⊆ D := by
            intro hs
            rcases (init i).1 with he|he
            · obtain ⟨neq,hmem⟩ := mem_erase.mp he
              exact neq (eq_of_subset_of_card_le hs (mincard _ _ hmem))
            · exact hD.2 (Finset.Subset.antisymm (subset_univ _) (he ▸ hs))
          obtain ⟨e,ha,hb⟩ := Finset.not_subset.mp notSubset
          exact ⟨e,ha,Finset.mem_compl.mpr hb⟩
      · simpa [A',← Fin.succ_castSucc] using step t

end PEqualNP.Outside.L_lib_2949

theorem PEqualNP.Outside.L_lib_2949 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (q m k : Nat), 0 < q → 0 < m →
  let Q := Fin q
  let H := (Finset.Ico 1 q).sum (fun j => min m (Nat.choose q j))
  let hit := fun (A : Fin m → Finset Q) (S : Finset Q) => ∀ i, ¬ Disjoint (A i) S
  (∃ A : Fin (k+1) → Fin m → Finset Q,
    (∀ t i, (A t i).Nonempty) ∧
    (∀ (t : Fin k) i, A t.castSucc i ⊆ A t.succ i) ∧
    ∀ t : Fin k, ∃ S, ¬ hit (A t.castSucc) S ∧ hit (A t.succ) S) ↔ k ≤ H) := by
  classical
  intro q m k hq _
  dsimp only
  constructor
  · rintro ⟨A,hA,hm,hc⟩
    exact PEqualNP.Outside.L_lib_2949.change_upper A hA hm hc
  · intro hk
    obtain ⟨cs,v,tag,h⟩ := PEqualNP.Outside.L_lib_2949.symmetric_chains
      (Finset.univ : Finset (Fin q))
    obtain ⟨C,hp,hl,hd,hs⟩ := PEqualNP.Outside.L_lib_2949.select_from m h
    obtain ⟨A,_,ha,hm,hc⟩ := PEqualNP.Outside.L_lib_2949.family_schedule hq C hp hl hd
      (by simpa only [hs] using hk)
    exact ⟨A,ha,hm,hc⟩
