import Init

/-
Persistent liminal burning on the hypercube

Theorem linear_capacity states the two optimal strategy bounds. A vertex is a
list of distinct coordinates, with equality of sets expressed by SameV. The
Arsonist may select any revealed unburned vertex. Propagation precedes each
new ignition. See Bonato, Marbach, Marcoux and Mishura, Discrete Mathematics
349 (2026), 115198, Sections 1, 2 and 6.

This file has no project imports. Run with Lean 4.34.1.
-/

namespace LiminalBurning

/-! ## Rules and the two horizons -/

abbrev Vertex := List Nat

def Valid (n : Nat) (x : Vertex) : Prop :=
  x.Nodup ∧ ∀ a ∈ x, a < n

def Miss (x y : Vertex) : Nat := (x.filter fun a => a ∉ y).length

def Apart (x y : Vertex) : Prop := ∃ a ∈ x, a ∉ y

-- Vertices are lists modulo permutation. In round j, before ignition,
-- this target is outside the ball spreading from round i.
def Far (i j : Nat) (x y : Vertex) : Prop :=
  j + x.length < i + y.length + 2 * Miss x y

def Cleared (i : Nat) (x : Vertex) : Prop := Far 1 i [] x
def SameV (x y : Vertex) : Prop := ∀ a, a ∈ x ↔ a ∈ y
def KChoices (k : Nat) (P : Vertex → Prop) (f : Nat → Vertex) : Prop :=
  (∀ j, j < k → P (f j)) ∧
  ∀ j l, j < k → l < k → j ≠ l → ¬ SameV (f j) (f l)
def ShowK (k : Nat) (P shown : Vertex → Prop) : Prop :=
  (∃ f, KChoices k P f ∧ (∀ x, shown x ↔ ∃ j, j < k ∧ SameV x (f j))) ∨
  ((¬ ∃ f, KChoices k P f) ∧ shown = P)
def Legal (n i : Nat) (free : Nat → Vertex → Prop) (x : Vertex) := Valid n x ∧ free i x
def After (free : Nat → Vertex → Prop) (i : Nat) (x : Vertex) :=
  fun j y => free j y ∧ Far i j x y

-- Survive t rounds starting at round i, after the first burn at the origin.
def Hold (n k : Nat) : Nat → Nat → (Nat → Vertex → Prop) → (Vertex → Prop) → Prop
  | 0, i, free, _ => ∃ x, Legal n (i-1) free x
  | t+1, i, free, seen =>
    ∃ shown, ShowK k (fun x => Legal n i free x ∧ ¬ seen x) shown ∧
      (∃ x, Legal n i free x ∧ (seen x ∨ shown x)) ∧
      ∀ x, Legal n i free x → (seen x ∨ shown x) →
        Hold n k t (i+1) (After free i x) (fun y => seen y ∨ shown y)

-- Position in the translated chart obtained by flipping the chosen coordinates.
def relativeTo (x y : Vertex) : Vertex :=
  (x.filter fun a => a ∉ y) ++ (y.filter fun a => a ∉ x)

def Known (k : Nat) (f : Nat → Vertex) (j : Nat) (x : Vertex) : Prop :=
  ∃ l, l < k ∧ SameV x (relativeTo (f j) (f l))

-- For 1 ≤ k ≤ n the opening necessarily contains k distinct vertices.
-- Lives n k r means the Saboteur can prevent completion by the end of round r.
def Lives (n k r : Nat) : Prop :=
  ∃ f, KChoices k (Valid n) f ∧ ∀ j, j < k → Hold n k (r-1) 2 Cleared (Known k f j)

/-! ## Upper bound. One ghost coordinate makes all eligible ranks uniform. -/

theorem subset_len {x y : Vertex} (h : x.Nodup) (hxy : ∀ a ∈ x, a ∈ y) :
    x.length ≤ y.length := by
  induction x generalizing y with
  | nil => simp
  | cons a x ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp h
    have hay := hxy a (by simp)
    have hp : 0 < y.length := List.length_pos_of_mem hay
    have sub : ∀ b ∈ x, b ∈ y.erase a := by
      intro b hb
      have hne : b ≠ a := by
        intro e
        subst b
        exact ha hb
      exact (List.mem_erase_of_ne hne).mpr (hxy b (List.mem_cons_of_mem _ hb))
    have bound := ih ht sub
    rw [List.length_erase_of_mem hay] at bound
    rw [List.length_cons]
    omega

theorem valid_len {n : Nat} {x : Vertex} (h : Valid n x) : x.length ≤ n := by
  have sub : ∀ a ∈ x, a ∈ List.range n := by
    intro a ha
    exact List.mem_range.mpr (h.2 a ha)
  simpa using subset_len h.1 sub

theorem miss_zero {x y : Vertex} : Miss x y = 0 ↔ ∀ a ∈ x, a ∈ y := by
  simp [Miss, List.filter_eq_nil_iff]

theorem miss_bound {n : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y) :
    Miss x y + y.length ≤ n := by
  let d := x.filter (fun a => a ∉ y)
  have hd : ∀ a ∈ d, a ∈ x ∧ a ∉ y := by
    simp [d]
  have h : Valid n (d ++ y) := by
    constructor
    · refine List.nodup_append.mpr ⟨hx.1.filter _, hy.1, ?_⟩
      intro a ha b hb e
      subst b
      exact (hd a ha).2 hb
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hx.2 a (hd a ha).1
      · exact hy.2 a ha
  simpa [d, Miss] using valid_len h

def liftV (n i : Nat) (x : Vertex) : Vertex :=
  if x.length = i then n :: x else x

def holes (n i : Nat) (x : Vertex) :=
  (List.range (n+1)).filter fun a => a ∉ liftV n i x

theorem holes_mem {n i : Nat} {x : Vertex} {a : Nat} :
    a ∈ holes n i x ↔ a ≤ n ∧ a ∉ liftV n i x := by
  simp [holes, Nat.lt_succ_iff]

theorem lift_ok {n i : Nat} {x : Vertex} (hx : Valid n x)
    (wx : i ≤ x.length) (ux : x.length ≤ i+1) :
    (liftV n i x).Nodup ∧ (liftV n i x).length = i+1 := by
  unfold liftV
  split
  · refine ⟨List.nodup_cons.mpr ⟨?_, hx.1⟩, by rw [List.length_cons]; omega⟩
    intro hn
    exact Nat.lt_irrefl n (hx.2 n hn)
  · exact ⟨hx.1, by omega⟩

theorem lift_real {n i a : Nat} {x : Vertex} (h : a < n) :
    a ∈ liftV n i x ↔ a ∈ x := by
  unfold liftV
  split <;> simp [Nat.ne_of_lt h]

theorem lift_le {n i a : Nat} {x : Vertex} (hx : Valid n x) (ha : a ∈ liftV n i x) :
    a ≤ n := by
  unfold liftV at ha
  split at ha
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (hx.2 a ha)
  · exact Nat.le_of_lt (hx.2 a ha)

theorem holes_ok {n i : Nat} {x : Vertex} (hx : Valid n x)
    (wx : i ≤ x.length) (ux : x.length ≤ i+1) :
    (holes n i x).Nodup ∧ (holes n i x).length = n-i := by
  obtain ⟨hd, hl⟩ := lift_ok hx wx ux
  have hr : Valid (n+1) (List.range (n+1)) :=
    ⟨List.nodup_range, fun _ h => List.mem_range.mp h⟩
  have hv : Valid (n+1) (liftV n i x) :=
    ⟨hd, fun _ ha => Nat.lt_succ_of_le (lift_le hx ha)⟩
  have hu : (holes n i x).length + (liftV n i x).length ≤ n+1 := miss_bound hr hv
  have hsub : ∀ a ∈ List.range (n+1), a ∈ holes n i x ++ liftV n i x := by
    intro a ha
    apply List.mem_append.mpr
    by_cases h : a ∈ liftV n i x
    · exact Or.inr h
    · exact Or.inl (holes_mem.mpr ⟨Nat.le_of_lt_succ (List.mem_range.mp ha), h⟩)
  have hlo := subset_len hr.1 hsub
  rw [List.length_range, List.length_append] at hlo
  exact ⟨hr.1.filter _, by omega⟩

theorem lift_far {n i j : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (wx : i ≤ x.length) (ux : x.length ≤ i+1)
    (wy : j ≤ y.length) (uy : y.length ≤ j+1)
    (hf : Far i j x y) : Apart (liftV n i x) (liftV n j y) := by
  apply Classical.byContradiction
  intro hna
  have sub : ∀ a ∈ liftV n i x, a ∈ liftV n j y := by
    intro a hax
    exact Classical.byContradiction fun hay => hna ⟨a, hax, hay⟩
  have hm : Miss x y = 0 := by
    apply miss_zero.mpr
    intro a hax
    have h := hx.2 a hax
    exact (lift_real h).mp (sub a ((lift_real h).mpr hax))
  unfold Far at hf
  have ex : x.length = i := by omega
  have ey : y.length ≠ j := by omega
  have hny := sub n (by simp [liftV, ex])
  simp [liftV, ey] at hny
  exact Nat.lt_irrefl n (hy.2 n hny)

theorem holes_distinct {n i : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (hd : Apart x y ∨ Apart y x) :
    Apart (holes n i x) (holes n i y) ∨ Apart (holes n i y) (holes n i x) := by
  have rev : ∀ {u v}, Valid n u → Apart u v → Apart (holes n i v) (holes n i u) := by
    intro u v hu huv
    obtain ⟨a, hau, hav⟩ := huv
    have h := hu.2 a hau
    refine ⟨a, holes_mem.mpr ⟨Nat.le_of_lt h, ?_⟩, ?_⟩
    · exact fun hh => hav ((lift_real h).mp hh)
    · exact fun hh => (holes_mem.mp hh).2 ((lift_real h).mpr hau)
  exact hd.elim (fun h => Or.inr (rev hx h)) (fun h => Or.inl (rev hy h))

theorem far_width {i n : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (hf : Far i (n-1) x y) (wy : n-1 ≤ y.length) : x.length ≤ i+1 := by
  have hm := miss_bound hx hy
  unfold Far at hf
  omega

theorem hits_holes {i j n : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (wx : i ≤ x.length) (ux : x.length ≤ i+1) (wy : j ≤ y.length)
    (uy : y.length ≤ j+1) (hf : Far i j x y) :
    ∃ a ∈ liftV n i x, a ∈ holes n j y := by
  obtain ⟨a, ha, hb⟩ := lift_far hx hy wx ux wy uy hf
  exact ⟨a, ha, holes_mem.mpr ⟨lift_le hx ha, hb⟩⟩

def survivor (n : Nat) (y : Vertex) : Nat := (holes n (n-1) y).headD n

theorem single_hole {n : Nat} {y : Vertex} (hn : 1 ≤ n) (hy : Valid n y)
    (wy : n-1 ≤ y.length) : holes n (n-1) y = [survivor n y] := by
  have uy : y.length ≤ n-1+1 := by have := valid_len hy; omega
  have len : (holes n (n-1) y).length = 1 := by
    rw [(holes_ok hy wy uy).2]
    omega
  unfold survivor
  generalize holes n (n-1) y = l at len ⊢
  cases l with
  | nil => simp at len
  | cons a t =>
    simp only [List.length_cons] at len
    have ht : t = [] := List.length_eq_zero_iff.mp (by omega)
    rw [ht]
    rfl

theorem survivor_mem {i n : Nat} {x y : Vertex} (hn : 1 ≤ n)
    (hx : Valid n x) (hy : Valid n y) (wx : i ≤ x.length) (wy : n-1 ≤ y.length)
    (hf : Far i (n-1) x y) : survivor n y ∈ liftV n i x := by
  have uy : y.length ≤ n-1+1 := by have := valid_len hy; omega
  obtain ⟨a, ha, hb⟩ := hits_holes hx hy wx (far_width hx hy hf wy) wy uy hf
  rw [single_hole hn hy wy, List.mem_singleton] at hb
  exact hb ▸ ha

theorem survivor_inj {n : Nat} {x y : Vertex} (hn : 1 ≤ n)
    (hx : Valid n x) (hy : Valid n y) (wx : n-1 ≤ x.length) (wy : n-1 ≤ y.length)
    (hd : Apart x y ∨ Apart y x) : survivor n x ≠ survivor n y := by
  intro e
  have d := holes_distinct (i := n-1) hx hy hd
  rw [single_hole hn hx wx, single_hole hn hy wy, e] at d
  simp [Apart] at d

-- A full list of witnesses leaves no room for another distinct member.
theorem pack_fill {a b : Vertex} {z : Nat}
    (hb : b.Nodup) (he : a.length = b.length)
    (hsub : b ⊆ a) (hz : z ∈ a) : z ∈ b := by
  apply Classical.byContradiction
  intro hn
  have hd := List.nodup_cons.mpr (And.intro hn hb)
  have hle := hd.length_le_of_subset (l₂ := a) (by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hz
    · exact hsub hi)
  rw [List.length_cons] at hle
  omega

theorem pack_three {a : Vertex} {u v t w : Nat} (ha : a.length = 3)
    (huv : u ≠ v) (hu : u ∈ a) (hv : v ∈ a) (ht : t ∈ a)
    (htu : t ≠ u) (htv : t ≠ v) (hw : w ∈ a) :
    w = t ∨ w = u ∨ w = v := by
  have hd : [t,u,v].Nodup := by simp [htu,htv,huv]
  have sub : [t,u,v] ⊆ a := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  simpa using pack_fill hd ha sub hw

theorem two_only (a b : Vertex) (u v w : Nat)
    (ha : a.Nodup ∧ a.length = 3) (hab : Apart a b) (huv : u ≠ v)
    (hu : u ∈ a ∧ u ∈ b) (hv : v ∈ a ∧ v ∈ b) (hw : w ∈ a ∧ w ∈ b) :
    w = u ∨ w = v := by
  obtain ⟨t,ht,htb⟩ := hab
  have htu : t ≠ u := fun e => htb (e.symm ▸ hu.2)
  have htv : t ≠ v := fun e => htb (e.symm ▸ hv.2)
  rcases pack_three ha.2 huv hu.1 hv.1 ht htu htv hw.1 with e|h
  · exact False.elim (htb (e ▸ hw.2))
  · exact h

theorem pack_two {x : Vertex} {t s w : Nat} (hx : x.length = 2)
    (ht : t ∈ x) (hs : s ∈ x) (hne : t ≠ s) (hw : w ∈ x) :
    w = t ∨ w = s := by
  have hd : [t,s].Nodup := by simp [hne]
  have sub : [t,s] ⊆ x := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl <;> assumption
  simpa using pack_fill hd hx sub hw

-- Every safe penultimate offer is the same unordered pair.
theorem packing (a b c x y : Vertex) (u v : Nat)
    (ha : a.Nodup ∧ a.length = 3) (hb : b.Nodup ∧ b.length = 4)
    (_hc : c.Nodup ∧ c.length = 5)
    (hab : Apart a b) (hac : Apart a c) (hbc : Apart b c) (huv : u ≠ v)
    (hu : u ∈ a ∧ u ∈ b ∧ u ∈ c) (hv : v ∈ a ∧ v ∈ b ∧ v ∈ c)
    (hx : x.Nodup ∧ x.length = 2 ∧ u ∉ x ∧ v ∉ x ∧
       (∃ i ∈ x, i ∈ a) ∧ (∃ i ∈ x, i ∈ b) ∧ (∃ i ∈ x, i ∈ c))
    (hy : y.Nodup ∧ y.length = 2 ∧ u ∉ y ∧ v ∉ y ∧
       (∃ i ∈ y, i ∈ a) ∧ (∃ i ∈ y, i ∈ b) ∧ (∃ i ∈ y, i ∈ c))
    (hne : Apart x y ∨ Apart y x) : False := by
  obtain ⟨_,lx,ux,vx,⟨t,tx,ta⟩,⟨s,sx,sb⟩,⟨p,px,pc⟩⟩ := hx
  obtain ⟨_,ly,uy,vy,⟨t',ty,ta'⟩,⟨s',sy,sb'⟩,⟨p',py,pc'⟩⟩ := hy
  have tu : t ≠ u := fun e => ux (e ▸ tx)
  have tv : t ≠ v := fun e => vx (e ▸ tx)
  have tb : t ∉ b := by
    intro h
    exact (two_only a b u v t ha hab huv ⟨hu.1,hu.2.1⟩ ⟨hv.1,hv.2.1⟩ ⟨ta,h⟩).elim tu tv
  have tc : t ∉ c := by
    intro h
    exact (two_only a c u v t ha hac huv ⟨hu.1,hu.2.2⟩ ⟨hv.1,hv.2.2⟩ ⟨ta,h⟩).elim tu tv
  have et : t' = t := by
    rcases pack_three ha.2 huv hu.1 hv.1 ta tu tv ta' with e|e|e
    · exact e
    · exact False.elim (uy (e ▸ ty))
    · exact False.elim (vy (e ▸ ty))
  subst t'
  have ts : t ≠ s := fun e => tb (e.symm ▸ sb)
  have ts' : t ≠ s' := fun e => tb (e.symm ▸ sb')
  have sc : s ∈ c := by
    rcases pack_two lx tx sx ts px with e|e
    · exact False.elim (tc (e ▸ pc))
    · exact e ▸ pc
  have sc' : s' ∈ c := by
    rcases pack_two ly ty sy ts' py with e|e
    · exact False.elim (tc (e ▸ pc'))
    · exact e ▸ pc'
  obtain ⟨r,rb,rc⟩ := hbc
  have ru : r ≠ u := fun e => rc (e.symm ▸ hu.2.2)
  have rv : r ≠ v := fun e => rc (e.symm ▸ hv.2.2)
  have rs : r ≠ s := fun e => rc (e.symm ▸ sc)
  have su : s ≠ u := fun e => ux (e ▸ sx)
  have sv : s ≠ v := fun e => vx (e ▸ sx)
  have hd : [r,s,u,v].Nodup := by simp [ru,rv,rs,su,sv,huv]
  have sub : [r,s,u,v] ⊆ b := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact rb
    · exact sb
    · exact hu.2.1
    · exact hv.2.1
  have es : s' = s := by
    have h := pack_fill hd hb.2 sub sb'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e|e|e|e
    · exact False.elim (rc (e ▸ sc'))
    · exact e
    · exact False.elim (uy (e ▸ sy))
    · exact False.elim (vy (e ▸ sy))
  subst s'
  rcases hne with ⟨i,hi,h⟩|⟨i,hi,h⟩
  · rcases pack_two lx tx sx ts hi with rfl|rfl
    · exact h ty
    · exact h sy
  · rcases pack_two ly ty sy ts hi with rfl|rfl
    · exact h tx
    · exact h sx

def Context (n : Nat) (a b c : Vertex) :=
  Legal n 2 Cleared a ∧ Legal n 3 (After Cleared 2 a) b ∧ Legal n 4 (After (After Cleared 2 a) 3 b) c

def Slot (n : Nat) (a b c : Vertex) (i : Nat) (x : Vertex) :=
  Legal n i (After (After (After Cleared 2 a) 3 b) 4 c) x

theorem split_apart {x y : Vertex} (hd : ¬ SameV x y) :
    Apart x y ∨ Apart y x := by
  apply Classical.byContradiction
  intro h
  apply hd
  intro a
  exact ⟨fun hx => Classical.byContradiction fun hy => h (.inl ⟨a,hx,hy⟩),
         fun hy => Classical.byContradiction fun hx => h (.inr ⟨a,hy,hx⟩)⟩

theorem survivor_same {n : Nat} {x y : Vertex} (hn : 1 ≤ n)
    (hx : Valid n x) (hy : Valid n y) (wx : n-1 ≤ x.length) (wy : n-1 ≤ y.length)
    (e : survivor n x = survivor n y) : SameV x y := by
  exact Classical.byContradiction fun hd => survivor_inj hn hx hy wx wy (split_apart hd) e

theorem source_hits {i j n : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (wx : i ≤ x.length) (ux : x.length ≤ i+1) (wy : j ≤ y.length)
    (uy : y.length ≤ j+1) (hf : Far i j x y) :
    ∃ a ∈ holes n j y, a ∈ liftV n i x := by
  obtain ⟨a, ha, hb⟩ := hits_holes hx hy wx ux wy uy hf
  exact ⟨a, hb, ha⟩

theorem cleared_width {i : Nat} {x : Vertex} (h : Cleared i x) : i ≤ x.length := by
  unfold Cleared Far Miss at h
  simp at h
  omega

theorem fewSlots {n : Nat} (hn : 7 ≤ n) (a b c u v w : Vertex)
    (hCtx : Context n a b c) (hu : Slot n a b c (n-1) u)
    (hv : Slot n a b c (n-1) v) (hw : Slot n a b c (n-1) w)
    (hne : ¬ SameV u v) : SameV w u ∨ SameV w v := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨⟨ha, ca⟩, ⟨hb, cb, fab⟩, _⟩ := hCtx
  obtain ⟨vu, ⟨⟨cu, fau⟩, fbu⟩, _⟩ := hu
  obtain ⟨vv, ⟨⟨cv, fav⟩, fbv⟩, _⟩ := hv
  obtain ⟨vw, ⟨⟨cw, faw⟩, fbw⟩, _⟩ := hw
  have wa := cleared_width ca
  have wb := cleared_width cb
  have wu := cleared_width cu
  have wv := cleared_width cv
  have ww := cleared_width cw
  have ua := far_width ha vu fau wu
  have ub := far_width hb vu fbu wu
  have ne := survivor_inj hn' vu vv wu wv (split_apart hne)
  have result := two_only (liftV n 2 a) (liftV n 3 b) (survivor n u) (survivor n v) (survivor n w)
    (lift_ok ha wa ua) (lift_far ha hb wa ua wb ub fab) ne
    ⟨survivor_mem hn' ha vu wa wu fau, survivor_mem hn' hb vu wb wu fbu⟩
    ⟨survivor_mem hn' ha vv wa wv fav, survivor_mem hn' hb vv wb wv fbv⟩
    ⟨survivor_mem hn' ha vw wa ww faw, survivor_mem hn' hb vw wb ww fbw⟩
  exact result.imp (survivor_same hn' vw vu ww wu) (survivor_same hn' vw vv ww wv)

theorem blockSlots {n : Nat} (hn : 7 ≤ n) (a b c u v x y : Vertex)
    (hCtx : Context n a b c)
    (hu : Slot n a b c (n-1) u) (hv : Slot n a b c (n-1) v)
    (hx : Slot n a b c (n-2) x) (hy : Slot n a b c (n-2) y)
    (huv : ¬ SameV u v) (hxy : ¬ SameV x y)
    (hxu : Far (n-2) (n-1) x u) (hxv : Far (n-2) (n-1) x v)
    (hyu : Far (n-2) (n-1) y u) (hyv : Far (n-2) (n-1) y v) : False := by
  have hn' : 1 ≤ n := by omega
  obtain ⟨⟨ha, ca⟩, ⟨hb, cb, fab⟩, ⟨hc, ⟨cc, fac⟩, fbc⟩⟩ := hCtx
  obtain ⟨vu, ⟨⟨cu, fau⟩, fbu⟩, fcu⟩ := hu
  obtain ⟨vv, ⟨⟨cv, fav⟩, fbv⟩, fcv⟩ := hv
  obtain ⟨vx, ⟨⟨cx, fax⟩, fbx⟩, fcx⟩ := hx
  obtain ⟨vy, ⟨⟨cy, fay⟩, fby⟩, fcy⟩ := hy
  have wa := cleared_width ca
  have wb := cleared_width cb
  have wc := cleared_width cc
  have wu := cleared_width cu
  have wv := cleared_width cv
  have wx := cleared_width cx
  have wy := cleared_width cy
  have ua := far_width ha vu fau wu
  have ub := far_width hb vu fbu wu
  have uc := far_width hc vu fcu wu
  have ux := far_width vx vu hxu wu
  have uy := far_width vy vu hyu wu
  have h2 : n - (n-2) = 2 := by omega
  exact packing (liftV n 2 a) (liftV n 3 b) (liftV n 4 c)
    (holes n (n-2) x) (holes n (n-2) y) (survivor n u) (survivor n v)
    (lift_ok ha wa ua) (lift_ok hb wb ub) (lift_ok hc wc uc)
    (lift_far ha hb wa ua wb ub fab) (lift_far ha hc wa ua wc uc fac)
    (lift_far hb hc wb ub wc uc fbc) (survivor_inj hn' vu vv wu wv (split_apart huv))
    ⟨survivor_mem hn' ha vu wa wu fau, survivor_mem hn' hb vu wb wu fbu,
      survivor_mem hn' hc vu wc wu fcu⟩
    ⟨survivor_mem hn' ha vv wa wv fav, survivor_mem hn' hb vv wb wv fbv,
      survivor_mem hn' hc vv wc wv fcv⟩
    ⟨(holes_ok vx wx ux).1, (holes_ok vx wx ux).2.trans h2,
      fun h => (holes_mem.mp h).2 (survivor_mem hn' vx vu wx wu hxu),
      fun h => (holes_mem.mp h).2 (survivor_mem hn' vx vv wx wv hxv),
      source_hits ha vx wa ua wx ux fax, source_hits hb vx wb ub wx ux fbx,
      source_hits hc vx wc uc wx ux fcx⟩
    ⟨(holes_ok vy wy uy).1, (holes_ok vy wy uy).2.trans h2,
      fun h => (holes_mem.mp h).2 (survivor_mem hn' vy vu wy wu hyu),
      fun h => (holes_mem.mp h).2 (survivor_mem hn' vy vv wy wv hyv),
      source_hits ha vy wa ua wy uy fay, source_hits hb vy wb ub wy uy fby,
      source_hits hc vy wc uc wy uy fcy⟩
    (holes_distinct vx vy (split_apart hxy))

namespace FireUpper

abbrev Shrinks (free : Nat → Vertex → Prop) :=
  ∀ (i j : Nat) (x : Vertex), i ≤ j → free j x → free i x

theorem shrinks_start : Shrinks Cleared := by
  intro i j x hij h
  unfold Cleared Far at *
  omega

theorem shrinks_next {free : Nat → Vertex → Prop} (hf : Shrinks free)
    (t : Nat) (z : Vertex) : Shrinks (After free t z) := by
  intro i j x hij h
  refine ⟨hf i j x hij h.1, ?_⟩
  have hfar := h.2
  unfold Far at *
  omega

theorem take_one {n k t i : Nat} {free : Nat → Vertex → Prop} {seen : Vertex → Prop}
    (h : Hold n k (t+1) i free seen) :
    ∃ x seen', Legal n i free x ∧ Hold n k t (i+1) (After free i x) seen' := by
  rw [Hold] at h
  obtain ⟨shown,_,⟨x,hx,r⟩,play⟩ := h
  exact ⟨x,_,hx,play x hx r⟩

-- Arbitrary play from round five until two rounds remain.
theorem to_last_two {n k : Nat} (t i : Nat) (free : Nat → Vertex → Prop)
    (seen : Vertex → Prop) (hf : Shrinks free) (h : Hold n k (t+2) i free seen) :
    ∃ f s, Shrinks f ∧ (∀ j x, f j x → free j x) ∧ Hold n k 2 (i+t) f s := by
  induction t generalizing i free seen with
  | zero => exact ⟨free,seen,hf,fun _ _ h => h,h⟩
  | succ t ih =>
    obtain ⟨x,s,_,hx⟩ := take_one (t:=t+2) h
    obtain ⟨f,s',hf',sub,hh⟩ := ih _ _ _ (shrinks_next hf i x) hx
    rw [show i + t.succ = (i+1)+t by omega]
    exact ⟨f,s',hf',fun j y h => (sub j y h).1,hh⟩

theorem sep_far {i j : Nat} {x y : Vertex} (hij : i ≤ j) (_hx : x.Nodup)
    (hy : y.Nodup) (h : Far i j x y) : ¬ SameV x y := by
  intro hs
  have sub : y ⊆ x := fun {z} hz => (hs z).mpr hz
  have hlen := hy.length_le_of_subset sub
  have hm : Miss x y = 0 := by
    simp only [Miss, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i hi
    simp [(hs i).mp hi]
  unfold Far at h
  omega

theorem final_pair {n k i : Nat} {free : Nat → Vertex → Prop} {seen : Vertex → Prop}
    (h : Hold n k 1 i free seen) :
    ∃ u v, Legal n i free u ∧ Legal n i free v ∧ ¬ SameV u v := by
  obtain ⟨u,s,hu,h'⟩ := take_one h
  rw [Hold,Nat.add_sub_cancel] at h'
  obtain ⟨v,hv,kf⟩ := h'
  exact ⟨u,v,hu,⟨hv,kf.1⟩,sep_far (Nat.le_refl i) hu.1.1 hv.1 kf.2⟩


theorem right_far {i j : Nat} {x u v : Vertex} (hu : u.Nodup) (_hv : v.Nodup)
    (he : SameV u v) (hf : Far i j x u) : Far i j x v := by
  have sub : u ⊆ v := fun {a} ha => (he a).mp ha
  have len := hu.length_le_of_subset sub
  have hm : Miss x u = Miss x v := by
    have f : (fun a : Nat => decide (a ∉ u)) = (fun a : Nat => decide (a ∉ v)) := by
      funext a
      simp [he a]
    unfold Miss
    rw [f]
  unfold Far at *
  omega

-- If there are fewer than k unrevealed choices, even the first
-- potential survivor was already available in the preceding round.
theorem options {n k i : Nat} {free : Nat → Vertex → Prop} {seen : Vertex → Prop}
    (hk : 2 ≤ k) (hf : Shrinks free) (h : Hold n k 2 i free seen) :
    ∃ x y, Legal n i free x ∧ Legal n i free y ∧ ¬ SameV x y ∧
      (∃ u v, Legal n (i+1) (After free i x) u ∧ Legal n (i+1) (After free i x) v ∧ ¬ SameV u v) ∧
      (∃ u v, Legal n (i+1) (After free i y) u ∧ Legal n (i+1) (After free i y) v ∧ ¬ SameV u v) := by
  rw [Hold] at h
  obtain ⟨shown,hs,⟨x,hx,r⟩,play⟩ := h
  rcases hs with ⟨f,⟨legal,diff⟩,spec⟩|⟨_,rfl⟩
  · have pick : ∀ j, j < k → shown (f j) := by
      intro j hj
      exact (spec _).mpr ⟨j,hj,fun _ => Iff.rfl⟩
    have h0 : 0 < k := by omega
    have h1 : 1 < k := by omega
    have l0 := (legal 0 h0).1
    have l1 := (legal 1 h1).1
    exact ⟨f 0,f 1,l0,l1,diff 0 1 h0 h1 (by decide),
      final_pair (play _ l0 (Or.inr (pick _ h0))),final_pair (play _ l1 (Or.inr (pick _ h1)))⟩
  · have pair := final_pair (play x hx r)
    obtain ⟨y,z,hy,_⟩ := pair
    have ly : Legal n i free y := ⟨hy.1,hf i (i+1) y (by omega) hy.2.1⟩
    have hxy := sep_far (by omega) hx.1.1 hy.1.1 hy.2.2
    refine ⟨x,y,hx,ly,hxy,final_pair (play _ hx r),final_pair (play _ ly ?_)⟩
    by_cases s : seen y
    · exact Or.inl s
    · exact Or.inr ⟨ly,s⟩

end FireUpper

open FireUpper

theorem upper (n k : Nat) (hn : 7 ≤ n) (hk : 2 ≤ k) (seen : Vertex → Prop) :
    ¬ Hold n k (n-2) 2 Cleared seen := by
  intro h
  rw [show n-2 = (n-7+2)+1+1+1 by omega] at h
  obtain ⟨a,s₁,ha,h₁⟩ := take_one h
  obtain ⟨b,s₂,hb,h₂⟩ := take_one h₁
  obtain ⟨c,s₃,hc,h₃⟩ := take_one h₂
  have ctx : Context n a b c := ⟨ha,hb,hc⟩
  have hsh := shrinks_next (shrinks_next (shrinks_next shrinks_start 2 a) 3 b) 4 c
  obtain ⟨f,s,hf,hsub,hh⟩ := to_last_two (n-7) 5 _ s₃ hsh h₃
  rw [show 5+(n-7) = n-2 by omega] at hh
  have pair := options hk hf hh
  rw [show n-2+1 = n-1 by omega] at pair
  obtain ⟨x,y,hx,hy,hxy,⟨u,v,hu,hv,huv⟩,⟨p,q,hp,hq,hpq⟩⟩ := pair
  have sx : Slot n a b c (n-2) x := ⟨hx.1,hsub _ _ hx.2⟩
  have sy : Slot n a b c (n-2) y := ⟨hy.1,hsub _ _ hy.2⟩
  have su : Slot n a b c (n-1) u := ⟨hu.1,hsub _ _ hu.2.1⟩
  have sv : Slot n a b c (n-1) v := ⟨hv.1,hsub _ _ hv.2.1⟩
  have sp : Slot n a b c (n-1) p := ⟨hp.1,hsub _ _ hp.2.1⟩
  have sq : Slot n a b c (n-1) q := ⟨hq.1,hsub _ _ hq.2.1⟩
  have pu := fewSlots hn a b c u v p ctx su sv sp huv
  have qu := fewSlots hn a b c u v q ctx su sv sq huv
  refine blockSlots hn a b c u v x y ctx su sv sx sy huv hxy hu.2.2 hv.2.2 ?_ ?_
  · rcases pu with pu|pv
    · exact right_far hp.1.1 hu.1.1 pu hp.2.2
    rcases qu with qu|qv
    · exact right_far hq.1.1 hu.1.1 qu hq.2.2
    exact False.elim (hpq (fun t => (pv t).trans (qv t).symm))
  · rcases pu with pu|pv
    · rcases qu with qu|qv
      · exact False.elim (hpq (fun t => (pu t).trans (qu t).symm))
      · exact right_far hq.1.1 hv.1.1 qv hq.2.2
    exact right_far hp.1.1 hv.1.1 pv hp.2.2

/-! ## Lower bound. A wide family of fresh choices on the middle ranks. -/

namespace FlameFamily

def outside (n : Nat) (x : Vertex) : Vertex :=
  (List.range n).filter fun a => a ∉ x

theorem mem_outside {a n : Nat} {x : Vertex} :
    a ∈ outside n x ↔ a < n ∧ a ∉ x := by
  simp [outside]

theorem outside_valid {n : Nat} {x : Vertex} (h : Valid n x) :
    Valid n (outside n x) ∧ x.length + (outside n x).length = n := by
  have hd : (outside n x).Nodup :=
    List.Pairwise.filter _ List.nodup_range
  have hun : (x ++ outside n x).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨h.1, hd, ?_⟩
    intro a ha b hb he
    subst b
    exact (mem_outside.mp hb).2 ha
  have up : x ++ outside n x ⊆ List.range n := by
    intro a ha
    apply List.mem_range.mpr
    rcases List.mem_append.mp ha with h'|h'
    · exact h.2 a h'
    · exact (mem_outside.mp h').1
  have down : List.range n ⊆ x ++ outside n x := by
    intro a ha
    apply List.mem_append.mpr
    by_cases hy : a ∈ x
    · exact .inl hy
    · exact .inr (mem_outside.mpr ⟨List.mem_range.mp ha,hy⟩)
  refine ⟨⟨hd,fun _ ha => (mem_outside.mp ha).1⟩,?_⟩
  simpa only [List.length_append, List.length_range] using
    Nat.le_antisymm (hun.length_le_of_subset up) (List.nodup_range.length_le_of_subset down)

theorem outside_apart {x y : Vertex} {n : Nat} (hy : Valid n y) (h : Apart y x) :
    Apart (outside n x) (outside n y) := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact ⟨a,mem_outside.mpr ⟨hy.2 a h₁,h₂⟩,fun h' => (mem_outside.mp h').2 h₁⟩

theorem cross {n : Nat} {x y : Vertex} (hx : 0 ∈ x) (hy : 0 ∈ y) :
    Apart x (outside n y) :=
  ⟨0,hx,fun h' => (mem_outside.mp h').2 hy⟩

end FlameFamily

def Broad (n : Nat) (f : Nat → Nat → Vertex) : Prop :=
  (∀ i j, 3 ≤ i → i ≤ n - 3 → j < n → Valid n (f i j) ∧ (f i j).length = i) ∧
  (∀ i j l, 3 ≤ i → i ≤ n - 3 → j < n → l < n → j ≠ l → Apart (f i j) (f i l)) ∧
  (∀ i r j l, 3 ≤ i → i < r → r ≤ n - 3 → j < n → l < n → Apart (f i j) (f r l)) ∧
  (∀ r l, 3 ≤ r → r ≤ n - 3 → l < n → Apart [0,1] (f r l))

namespace FlameWide

open FlameFamily

-- A unique pair of labels for each (rank, choice) when the rank is 3,
-- and a unique triple at every higher rank. The residue 4 marks rank 3.
def a (j : Nat) := 2 + j/6
def b (n i j : Nat) := 3 + n/6 + 5*(j%6) + (if i = 3 then 4 else i%4)
def c (n i : Nat) := 33 + n/6 + i/4

def band (n i j : Nat) : Vertex :=
  0 :: a j :: b n i j ::
    (if i = 3 then [] else c n i :: List.range' (n/2) (i-4))

theorem lanes {n i j : Nat} (hn : 160 ≤ n) (hi : i ≤ n/2) (hj : j < n) :
    2 ≤ a j ∧ a j ≤ 2+n/6 ∧ 3+n/6 ≤ b n i j ∧ b n i j < 33+n/6 ∧
    33+n/6 ≤ c n i ∧ c n i < n/2 := by
  unfold a b c
  split <;> omega

theorem band_valid {n i j : Nat} (hn : 160 ≤ n)
    (hi : 3 ≤ i) (hi' : i ≤ n/2) (hj : j < n) :
    Valid n (band n i j) ∧ (band n i j).length = i := by
  have bounds := lanes hn hi' hj
  unfold band
  split
  · refine ⟨⟨?_,?_⟩,?_⟩
    · simp [List.nodup_cons]
      omega
    · intro x h
      simp at h
      omega
    · simp only [List.length_cons, List.length_nil]; omega
  · refine ⟨⟨?_,?_⟩,?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.mem_range'_1]
      refine ⟨?_,?_,?_,?_,List.nodup_range' 1⟩ <;> omega
    · intro x h
      simp only [List.mem_cons, List.mem_range'_1] at h
      omega
    · simp only [List.length_cons,List.length_range']
      omega

theorem band_zero (n i j : Nat) : 0 ∈ band n i j := by
  simp [band]

theorem band_one {n i j : Nat} (hn : 160 ≤ n) (hi : i ≤ n/2) (hj : j < n) :
    1 ∉ band n i j := by
  have bounds := lanes hn hi hj
  intro h
  unfold band at h
  split at h <;> simp [List.mem_range'_1] at h <;> omega

theorem band_apart {n i j r l : Nat} (hn : 160 ≤ n)
    (hi : 3 ≤ i) (hi' : i ≤ n/2) (hr : 3 ≤ r) (hr' : r ≤ n/2)
    (hj : j < n) (hl : l < n) (hne : i ≠ r ∨ j ≠ l) :
    Apart (band n i j) (band n r l) := by
  have p := lanes hn hi' hj
  have q := lanes hn hr' hl
  by_cases h₁ : a j = a l
  · by_cases h₂ : b n i j = b n r l
    · have h₃ : i ≠ 3 ∧ c n i ≠ c n r := by
        unfold a at h₁
        unfold b at h₂
        unfold c
        split at h₂ <;> split at h₂ <;> omega
      refine ⟨c n i,by simp [band,h₃.1],?_⟩
      intro h
      unfold band at h
      split at h <;> simp [List.mem_range'_1] at h <;> omega
    · refine ⟨b n i j,by simp [band],?_⟩
      intro h
      unfold band at h
      split at h <;> simp [List.mem_range'_1] at h <;> omega
  · refine ⟨a j,by simp [band],?_⟩
    intro h
    unfold band at h
    split at h <;> simp [List.mem_range'_1] at h <;> omega

def row (n i j : Nat) : Vertex :=
  if i ≤ n/2 then band n i j else outside n (band n (n-i) j)

theorem row_size {n i j : Nat} (hn : 160 ≤ n)
    (hi : 3 ≤ i) (hi' : i ≤ n-3) (hj : j < n) :
    Valid n (row n i j) ∧ (row n i j).length = i := by
  unfold row
  split
  · exact band_valid hn hi (by omega) hj
  · obtain ⟨h,hl⟩ := band_valid (i:=n-i) hn (by omega) (by omega) hj
    obtain ⟨hv,hs⟩ := outside_valid h
    exact ⟨hv,by omega⟩

theorem row_apart {n i j r l : Nat} (hn : 160 ≤ n)
    (hi : 3 ≤ i) (hir : i ≤ r) (hr : r ≤ n-3)
    (hj : j < n) (hl : l < n) (hne : i ≠ r ∨ j ≠ l) :
    Apart (row n i j) (row n r l) := by
  unfold row
  by_cases hu : r ≤ n/2
  · rw [ite_eq_left (show i ≤ n/2 by omega), ite_eq_left hu]
    exact band_apart hn hi (by omega) (by omega) hu hj hl hne
  rw [ite_eq_right hu]
  split
  · exact cross (band_zero ..) (band_zero ..)
  · apply outside_apart (band_valid hn (by omega) (by omega) hl).1
    apply band_apart hn (by omega) (by omega) (by omega) (by omega) hl hj
    omega

end FlameWide

open FlameWide

theorem broad_exists (n : Nat) (hn : 160 ≤ n) : ∃ f, Broad n f := by
  refine ⟨row n, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ hi hi' hj => row_size hn hi hi' hj
  · exact fun _ _ _ hi hi' hj hl he => row_apart hn hi (Nat.le_refl _) hi' hj hl (.inr he)
  · intro i r j l hi hir hr hj hl
    exact row_apart hn hi (by omega) hr hj hl (.inl (by omega))
  · intro r l hr hr' hl
    unfold row
    split
    · exact ⟨1,by simp,band_one hn (by omega) hl⟩
    · exact FlameFamily.cross (by simp) (band_zero ..)

def flipAt (a b x : Nat) : Nat := if x = a then b else if x = b then a else x

theorem flip_self (a b x : Nat) : flipAt a b (flipAt a b x) = x := by
  unfold flipAt
  repeat' first | split | omega

theorem flip_lt {n a b x : Nat} (ha : a < n) (hb : b < n) (hx : x < n) :
    flipAt a b x < n := by
  unfold flipAt
  split
  · exact hb
  split <;> assumption

theorem flip_inj (a b i j : Nat) (h : flipAt a b i = flipAt a b j) : i = j := by
  simpa only [flip_self] using congrArg (flipAt a b) h

theorem map_valid {p : Nat → Nat} {n : Nat} (hp : ∀ i, i < n → p i < n)
    (inj : ∀ i j, p i = p j → i = j) {x : Vertex} (hx : Valid n x) :
    Valid n (x.map p) := by
  refine ⟨List.Pairwise.map p (fun i j h e => h (inj i j e)) hx.1,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact hp i (hx.2 i hi)

theorem map_apart {p : Nat → Nat} (inj : ∀ i j, p i = p j → i = j)
    {x y : Vertex} (hx : Apart x y) : Apart (x.map p) (y.map p) := by
  obtain ⟨a,ha,hb⟩ := hx
  refine ⟨p a,List.mem_map_of_mem ha,?_⟩
  intro h
  obtain ⟨i,hi,e⟩ := List.mem_map.mp h
  exact hb (inj i a e ▸ hi)

-- Relabel a canonical pair by composing two coordinate transpositions.
-- First fix the image of 0. The desired image of 1 is then pulled back
-- through that transposition so that the inner swap fixes 0.
theorem rebase {n : Nat} (hn : 160 ≤ n) {x : Vertex}
    (hx : Valid n x) (hw : x.length = 2) :
    ∃ f : Nat → Nat → Vertex,
    (∀ i j, 3 ≤ i → i ≤ n - 3 → j < n → Valid n (f i j) ∧ (f i j).length = i) ∧
    (∀ i j l, 3 ≤ i → i ≤ n - 3 → j < n → l < n → j ≠ l → Apart (f i j) (f i l)) ∧
    (∀ i r j l, 3 ≤ i → i < r → r ≤ n - 3 → j < n → l < n → Apart (f i j) (f r l)) ∧
    (∀ r l, 3 ≤ r → r ≤ n - 3 → l < n → Apart x (f r l)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b : Nat, x = [a,b] := by
    cases x with
    | nil => simp at hw
    | cons a t =>
      cases t with
      | nil => simp at hw
      | cons b t =>
        have ht : t = [] := by simpa using hw
        exact ⟨a,b,by rw [ht]⟩
  have ha := hx.2 a (by simp)
  have hb := hx.2 b (by simp)
  have hab : a ≠ b := by simpa using hx.1
  have h₀ : 0 < n := by omega
  have h₁ : 1 < n := by omega
  let t := flipAt 0 a b
  have ht : t < n := flip_lt h₀ ha hb
  have ht' : 0 ≠ t := by
    intro eq
    have E := congrArg (flipAt 0 a) eq
    rw [show t = flipAt 0 a b from rfl, flip_self] at E
    exact hab (by simpa [flipAt] using E)
  let p := fun i => flipAt 0 a (flipAt 1 t i)
  have hp : ∀ i, i < n → p i < n :=
    fun _ hi => flip_lt h₀ ha (flip_lt h₁ ht hi)
  have inj : ∀ i j, p i = p j → i = j :=
    fun i j h => flip_inj 1 t i j (flip_inj 0 a _ _ h)
  have p₀ : p 0 = a := by simp [p,flipAt,ht']
  have p₁ : p 1 = b := by
    change flipAt 0 a (flipAt 1 t 1) = b
    rw [show flipAt 1 t 1 = t by simp [flipAt]]
    exact flip_self 0 a b
  obtain ⟨g,hg,hm,hr,hq⟩ := broad_exists n hn
  refine ⟨fun i j => (g i j).map p,?_,?_,?_,?_⟩
  · intro i j hi hi' hj
    obtain ⟨h,e⟩ := hg i j hi hi' hj
    exact ⟨map_valid hp inj h, by rw [List.length_map,e]⟩
  · intro i j l hi hi' hj hl hne
    exact map_apart inj (hm i j l hi hi' hj hl hne)
  · intro i r j l hi hir hr' hj hl
    exact map_apart inj (hr i r j l hi hir hr' hj hl)
  · intro r l h h' hl
    simpa only [List.map_cons,List.map_nil,p₀,p₁] using map_apart inj (hq r l h h' hl)

/-! ## The opening, final offers and induction over all replies -/

-- A menu of n pairs avoiding coordinate 0. The first n-2 form a star.
def sparePair (n l : Nat) : Vertex :=
  if l < n-2 then [1,l+2] else [2,l+5-n]

theorem spare_ok {n l : Nat} (hn : 160 ≤ n) (hl : l < n) :
    Valid n (sparePair n l) ∧ (sparePair n l).length = 2 ∧ 0 ∉ sparePair n l := by
  unfold sparePair
  split <;> simp [Valid, List.nodup_cons] <;> omega

theorem spare_apart {n l r : Nat} (hn : 160 ≤ n) (_hl : l < n) (_hr : r < n) (h : l ≠ r) :
    Apart (sparePair n l) (sparePair n r) := by
  unfold sparePair
  split <;> split <;> simp [Apart] <;> omega

-- The k-1 other first-round vertices translate to pairs containing j.
theorem opening_known {n k j : Nat} {x : Vertex}
    (hx : Valid n x) (h : Known k (fun i => [i]) j x) :
    x.length = 0 ∨ (x.length = 2 ∧ j ∈ x) := by
  obtain ⟨l, _, e⟩ := h
  by_cases he : j = l
  · subst l
    have eq : relativeTo [j] [j] = [] := by simp [relativeTo]
    rw [eq] at e
    have hl : x.length ≤ ([] : Vertex).length :=
      hx.1.length_le_of_subset (fun a h => (e a).mp h)
    exact Or.inl (Nat.eq_zero_of_le_zero hl)
  · have eq : relativeTo [j] [l] = [j,l] := by simp [relativeTo,he,Ne.symm he]
    rw [eq] at e
    have nd : [j,l].Nodup := by simp [he]
    have hi : x.length ≤ [j,l].length :=
      hx.1.length_le_of_subset (fun a h => (e a).mp h)
    have lo : [j,l].length ≤ x.length :=
      nd.length_le_of_subset (fun a h => (e a).mpr h)
    exact Or.inr ⟨Nat.le_antisymm hi lo, (e j).mpr (by simp)⟩

theorem opening {n k j : Nat} (hn : 160 ≤ n) (_hk : 2 ≤ k) (hkn : k ≤ n) (hj : j < k) :
    ∃ f : Nat → Vertex,
      (∀ l, l < k → Valid n (f l) ∧ (f l).length = 2 ∧ ¬ Known k (fun i => [i]) j (f l)) ∧
      (∀ l r, l < k → r < k → l ≠ r → Apart (f l) (f r)) ∧
      (∀ x, Valid n x → Known k (fun i => [i]) j x → x.length = 0 ∨ x.length = 2) := by
  let p := flipAt 0 j
  have hp : ∀ i, i < n → p i < n :=
    fun _ hi => flip_lt (by omega) (by omega) hi
  have inj : ∀ a b, p a = p b → a = b := flip_inj 0 j
  have p0 : p 0 = j := by simp [p,flipAt]
  refine ⟨fun l => (sparePair n l).map p,?_,?_,?_⟩
  · intro l hl
    obtain ⟨hx, hw, h0⟩ := spare_ok (l:=l) hn (by omega)
    have hv := map_valid hp inj hx
    have h2 : ((sparePair n l).map p).length = 2 := by rw [List.length_map, hw]
    refine ⟨hv, h2, ?_⟩
    intro known
    rcases opening_known hv known with he | ⟨_, hm⟩
    · omega
    · obtain ⟨a,ha,eq⟩ := List.mem_map.mp hm
      exact h0 (inj a 0 (eq.trans p0.symm) ▸ ha)
  · intro l r hl hr hne
    exact map_apart inj (spare_apart hn (by omega) (by omega) hne)
  · intro x vx known
    exact (opening_known vx known).imp_right And.left

theorem eq_weight {n : Nat} {x y : Vertex} (hx : Valid n x) (hy : Valid n y)
    (h : SameV x y) : x.length = y.length :=
  Nat.le_antisymm (hx.1.length_le_of_subset fun {a} ha => (h a).mp ha)
    (hy.1.length_le_of_subset fun {a} ha => (h a).mpr ha)

theorem apart_pos {x y : Vertex} (h : Apart x y) : 0 < Miss x y := by
  obtain ⟨a, hx, hy⟩ := h
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hx, by simpa using hy⟩ :
    a ∈ x.filter (fun z => z ∉ y))

theorem apart_diff {x y : Vertex} (h : Apart x y) : ¬ SameV x y := by
  obtain ⟨a,h₁,h₂⟩ := h
  exact fun e => h₂ ((e a).mp h₁)

theorem reveal_full {n k i t : Nat} {free : Nat → Vertex → Prop} {seen : Vertex → Prop}
    (hk : 0 < k) (f : Nat → Vertex)
    (legal : ∀ j, j < k → Legal n i free (f j) ∧ ¬ seen (f j))
    (diff : ∀ j l, j < k → l < k → j ≠ l → Apart (f j) (f l))
    (play : ∀ x, Legal n i free x → (seen x ∨ ∃ j, j < k ∧ SameV x (f j)) →
      Hold n k t (i+1) (After free i x) (fun y => seen y ∨ ∃ j, j < k ∧ SameV y (f j))) :
    Hold n k (t+1) i free seen := by
  rw [Hold]
  refine ⟨fun y => ∃ j, j < k ∧ SameV y (f j), .inl ⟨f, ⟨legal, ?_⟩, fun _ => Iff.rfl⟩,
    ⟨f 0, (legal 0 hk).1, .inr ⟨0,hk,fun _ => Iff.rfl⟩⟩, play⟩
  exact fun j l hj hl hne => apart_diff (diff j l hj hl hne)

theorem cleared_rank (i : Nat) (x : Vertex) : Cleared i x ↔ i ≤ x.length := by
  simp [Cleared, Far, Miss]
  omega

open FlameFamily

-- Reveal all but one coordinate in each fresh option. The top vertex
-- survives this round, including when an old choice is played instead.
theorem last_round {n k : Nat} {free : Nat → Vertex → Prop} {seen : Vertex → Prop}
    (hn : 6 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (early : ∀ y, Valid n y → seen y → y.length < n-2)
    (fresh : ∀ y, Valid n y → n-1 ≤ y.length → free (n-2) y) :
    Hold n k 1 (n-2) free seen := by
  let f := fun j : Nat => outside n [j]
  have spec : ∀ j, j < k → Valid n (f j) ∧ (f j).length = n-1 := by
    intro j hj
    have h : Valid n [j] := by
      simp [Valid]
      omega
    obtain ⟨hv,hl⟩ := outside_valid h
    refine ⟨hv,?_⟩
    change 1 + (f j).length = n at hl
    omega
  have opts : KChoices k (fun x => Legal n (n-2) free x ∧ ¬ seen x) f := by
    constructor
    · intro j hj
      obtain ⟨hv,hl⟩ := spec j hj
      refine ⟨⟨hv,fresh _ hv (by omega)⟩,?_⟩
      intro hs
      have := early _ hv hs
      omega
    · intro j l hj hl hne h
      have hjl : j ∈ f l := mem_outside.mpr ⟨by omega,by simp [hne]⟩
      exact (mem_outside.mp ((h j).mpr hjl)).2 (by simp)
  let shown := fun x => ∃ j, j < k ∧ SameV x (f j)
  rw [Hold]
  have h0 : 0 < k := by omega
  refine ⟨shown,Or.inl ⟨f,opts,fun _ => Iff.rfl⟩,
    ⟨f 0,(opts.1 0 h0).1,Or.inr ⟨0,h0,fun _ => Iff.rfl⟩⟩,?_⟩
  intro x hx hx'
  have short : x.length < n := by
    rcases hx' with hseen|⟨j,hj,hs⟩
    · have := early x hx.1 hseen
      omega
    · have sub : x ⊆ f j := fun {a} ha => (hs a).mp ha
      have bound := hx.1.1.length_le_of_subset sub
      rw [(spec j hj).2] at bound
      omega
  have top : Valid n (List.range n) := ⟨List.nodup_range, fun _ h => List.mem_range.mp h⟩
  rw [Hold,Nat.add_sub_cancel]
  refine ⟨List.range n,top,fresh _ top (by simp),?_⟩
  unfold Far
  rw [List.length_range]
  omega

theorem rolling {n k : Nat} (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (f : Nat → Nat → Vertex)
    (rank : ∀ i j, 3 ≤ i → i ≤ n-3 → j < n → Valid n (f i j) ∧ (f i j).length = i)
    (diff : ∀ i j l, 3 ≤ i → i ≤ n-3 → j < n → l < n → j ≠ l → Apart (f i j) (f i l))
    (anti : ∀ i r j l, 3 ≤ i → i < r → r ≤ n-3 → j < n → l < n → Apart (f i j) (f r l))
    (t i : Nat) (hi : 3 ≤ i) (stop : i + t = n-2)
    (free : Nat → Vertex → Prop) (seen : Vertex → Prop)
    (origin : ∀ r y, free r y → r ≤ y.length)
    (old : ∀ y, Valid n y → seen y → y.length < i)
    (openRows : ∀ r l, i ≤ r → r ≤ n-3 → l < k → free r (f r l))
    (high : ∀ y, Valid n y → n-1 ≤ y.length → free (n-2) y) :
    Hold n k (t+1) i free seen := by
  induction t generalizing i free seen with
  | zero =>
    simp only [Nat.add_zero] at stop
    subst i
    exact last_round (by omega) hk hkn old high
  | succ t ih =>
    have ri : ∀ j, j < k → Valid n (f i j) ∧ (f i j).length = i :=
      fun j hj => rank i j hi (by omega) (by omega)
    apply reveal_full (by omega) (f i)
    · intro j hj
      obtain ⟨v,w⟩ := ri j hj
      refine ⟨⟨v,openRows i j (by omega) (by omega) hj⟩,fun h => ?_⟩
      have := old _ v h
      omega
    · intro j l hj hl hne
      exact diff i j l hi (by omega) (by omega) (by omega) hne
    · intro x hx pick
      obtain ⟨vx, fx⟩ := hx
      obtain ⟨j,hj,e⟩ : ∃ j, j < k ∧ SameV x (f i j) := by
        rcases pick with h|h
        · have := old x vx h
          have := origin i x fx
          omega
        · exact h
      have wx : x.length = i := (eq_weight vx (ri j hj).1 e).trans (ri j hj).2
      apply ih (i+1) (by omega) (by omega)
      · exact fun r y h => origin r y h.1
      · intro y vy seenY
        rcases seenY with h | ⟨l,hl,he⟩
        · have := old y vy h; omega
        · rw [eq_weight vy (ri l hl).1 he,(ri l hl).2]
          omega
      · intro r l hr hr' hl
        refine ⟨openRows r l (by omega) hr' hl, ?_⟩
        obtain ⟨a,ha,ha'⟩ := anti i r j l hi (by omega) hr' (by omega) (by omega)
        have hm : 0 < Miss x (f r l) := apart_pos ⟨a,(e a).mpr ha,ha'⟩
        have w := (rank r l (by omega) hr' (by omega)).2
        unfold Far
        omega
      · intro y vy wy
        exact ⟨high y vy wy, by unfold Far; omega⟩

theorem from_pair {n k : Nat} (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n)
    (x : Vertex) (vx : Valid n x) (wx : x.length = 2) (seen : Vertex → Prop)
    (early : ∀ y, Valid n y → seen y → y.length ≤ 2) :
    Hold n k (n-4) 3 (After Cleared 2 x) seen := by
  obtain ⟨f,rank,diff,anti,hx⟩ := rebase hn vx wx
  rw [show n-4 = n-5+1 by omega]
  apply rolling hn hk hkn f rank diff anti (n-5) 3 (by omega) (by omega)
  · exact fun r y h => (cleared_rank r y).mp h.1
  · exact fun y vy hy => by have := early y vy hy; omega
  · intro r l hr hr' hl
    have w := (rank r l hr hr' (by omega)).2
    have hm := apart_pos (hx r l hr hr' (by omega))
    exact ⟨(cleared_rank _ _).mpr (by omega),by unfold Far; omega⟩
  · intro y _ wy
    exact ⟨(cleared_rank _ _).mpr (by omega),by unfold Far; omega⟩

/-! ## Exact time -/

theorem delayThrough (n k : Nat) (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Lives n k (n-2) := by
  refine ⟨fun i => [i], ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    simp [Valid]
    omega
  · intro i l _ _ hil e
    exact hil (by simpa using (e i).mp (by simp))
  · intro j hj
    obtain ⟨f, offers, diff, old⟩ := opening hn hk hkn hj
    have size : ∀ x, Valid n x → (Known k (fun i => [i]) j x ∨
        ∃ l, l < k ∧ SameV x (f l)) → x.length = 0 ∨ x.length = 2 := by
      rintro x vx (h|⟨l,hl,e⟩)
      · exact old x vx h
      obtain ⟨v,w,_⟩ := offers l hl
      exact .inr ((eq_weight vx v e).trans w)
    rw [show n-2-1 = n-4+1 by omega]
    apply reveal_full (by omega) f _ diff
    · intro x hx he
      have lo := (cleared_rank 2 x).mp hx.2
      have wx := size x hx.1 he
      apply from_pair hn hk hkn x hx.1 (by omega)
      intro y vy hy
      have := size y vy hy
      omega
    · intro l hl
      obtain ⟨v,w,new⟩ := offers l hl
      exact ⟨⟨v,(cleared_rank _ _).mpr (by omega)⟩,new⟩

theorem noDelay (n k : Nat) (hn : 160 ≤ n) (hk : 2 ≤ k) (_hkn : k ≤ n) :
    ¬ Lives n k (n-1) := by
  rintro ⟨f, _, play⟩
  have stop := play 0 (by omega)
  rw [show n-1-1 = n-2 by omega] at stop
  exact upper n k (by omega) hk _ stop

theorem linear_capacity (n k : Nat) (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Lives n k (n-2) ∧ ¬ Lives n k (n-1) :=
  ⟨delayThrough n k hn hk hkn, noDelay n k hn hk hkn⟩

#print axioms linear_capacity

end LiminalBurning
