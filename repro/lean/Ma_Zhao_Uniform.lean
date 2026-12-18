module

public import Init

/-!
# Strict lower bound for Turán densities of complete 3-uniform hypergraphs

Finite formulation of Theorem 1.1 of Jie Ma and Ziyuan Zhao, arXiv:2612.29241v1.
For each k at least 5, one rational density strictly greater than 1 - 4/(k-1)^2
is attainable as a lower bound for every n by a hypergraph with no k-clique.
The comparison uses natural numbers and positive denominators.
-/

@[expose] public section

namespace MZ

/-- An index triple. Only strictly increasing indices represent a three-element subset. -/
abbrev Triple := Nat × Nat × Nat

/-- The edge indicator on increasing triples. Values on other inputs play no role. -/
abbrev Graph := Nat → Nat → Nat → Bool

/-- Enumerate each three-element subset of the first n natural numbers once, in increasing order. -/
def triples (n : Nat) : List Triple :=
  (List.range n).flatMap fun i =>
  (List.range n).flatMap fun j =>
  ((List.range n).filter fun l => i < j && j < l).map fun l => (i,j,l)

/-- The number of three-element subsets selected by the indicator. -/
def edges (n : Nat) (g : Graph) : Nat := (triples n).countP (fun t => g t.1 t.2.1 t.2.2)

/-- Every increasing list of k vertices below n contains a missing triple. -/
def Free (n k : Nat) (g : Graph) : Prop :=
  ∀ v : Nat → Nat, (∀ i, i < k → v i < n) →
    (∀ i j, i < j → j < k → v i < v j) →
    ∃ i j l : Nat, i < j ∧ j < l ∧ l < k ∧ g (v i) (v j) (v l) = false

/-- A single rational bound a/b above the conjectured density works for every order n. -/
def StrictDensity (k : Nat) : Prop :=
  ∃ a b : Nat, 0 < b ∧ ((k-1)^2-4) * b < (k-1)^2 * a ∧
    ∀ n : Nat, ∃ g : Graph, Free n k g ∧ a * (triples n).length ≤ b * edges n g

end MZ

/-! ## Weighted color models -/
namespace MZ
abbrev Law := List (Nat × Nat)
def avg (d : Law) (f : Nat → Nat) : Nat := (d.map (fun e => e.2 * f e.1)).sum
def mass (d : Law) := avg d (fun _ => 1)
abbrev Rule := Nat → Nat → Nat → Nat → Nat → Nat → Bool
def score (d c : Law) (e : Rule) : Nat :=
  avg d fun x => avg d fun y => avg d fun z =>
  avg c fun xy => avg c fun xz => avg c fun yz => if e x y z xy xz yz then 1 else 0
def Safe (k : Nat) (e : Rule) : Prop :=
  ∀ (x : Nat → Nat) (p : Nat → Nat → Nat),
    ∃ i j l : Nat, i < j ∧ j < l ∧ l < k ∧
      e (x i) (x j) (x l) (p i j) (p i l) (p j l) = false
def Wins (k : Nat) (d c : Law) (e : Rule) : Prop :=
  ((k-1)^2-4) * (mass d)^3 * (mass c)^3 < (k-1)^2 * score d c e
def Model (k : Nat) : Prop :=
  ∃ (d c : Law) (e : Rule), 0 < mass d ∧ 0 < mass c ∧ Safe k e ∧ Wins k d c e
end MZ

/-! ## The two finite templates -/
namespace MZ
/- The Ma–Zhao classes in order are X1,X2,X3,Y1,P,Q,S,U2,V2,Z2,U3,V3,Z3,B,D,E.
   Coin values 0,1,2,3 stand for four intervals of a common draw. -/
abbrev V := BitVec 4
abbrev Coin := BitVec 2
def isC (x : V) := x == 0 || x == 3 || x == 4
def isX (x : V) : Bool := x < 3
def redOrd (x y : V) (p : Coin) : Bool :=
  if x == 0 then (y ≤ 3 || y == 9 || y == 12)
  else if x == 1 then (y == 2 || y == 1 || (4 ≤ y && y ≤ 8) || y == 12)
  else if x == 2 then (y == 2 || (4 ≤ y && y ≤ 6) || (9 ≤ y && y ≤ 11))
  else if x == 3 then (y == 3 || (y == 5 && p < 2))
  else if x == 4 then y != 4
  else if x == 5 then (y != 6 || p == 0)
  else if x == 6 then true
  else if x == 7 then (y == 8 || (y == 9 && p < 3) || y == 12)
  else if x == 8 then (y == 9 || y == 12)
  else if x == 9 then (y == 10 || y == 11)
  else if x == 10 then (y == 11 || (y == 12 && p < 3))
  else if x == 11 then y == 12
  else false
def red (x y : V) (p : Coin) : Bool :=
  if x ≤ y then redOrd x y p else redOrd y x p
def e5 (x y z : V) (a b c : Coin) : Bool :=
  (x < 13 && y < 13 && z < 13) &&
   ((red x y a != red x z b) || (red x y a != red y z c) ||
    (isX x && isX y && isX z && x != y && x != z && y != z))
def arrow (x y z : V) (a : Coin) : Bool :=
  if x < 13 && y < 13 then
    (isC x == isC y) && (if red x y a == isC x then z == 13 else z == 14)
  else x == y && ((x == 13 && (z == 13 || isC z)) ||
    (x == 14 && (z == 14 || z == 15)) ||
    (x == 15 && (z == 15 || (z < 13 && !isC z))))
def e6 (x y z : V) (a b c : Coin) : Bool :=
  if x < 13 && y < 13 && z < 13 then e5 x y z a b c
  else !(arrow x y z a || arrow x z y b || arrow y z x c)
def five : Rule := fun x y z a b c => e5 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y)
  (BitVec.ofNat 4 z) (BitVec.ofNat 2 a) (BitVec.ofNat 2 b) (BitVec.ofNat 2 c)
def six : Rule := fun x y z a b c => e6 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y)
  (BitVec.ofNat 4 z) (BitVec.ofNat 2 a) (BitVec.ofNat 2 b) (BitVec.ofNat 2 c)
def d5 : Law := [(0,3),(1,3),(2,3),(3,49999921),(4,76),(5,152),(6,49999684),
                  (7,15),(8,29),(9,35),(10,15),(11,29),(12,35)]
def d6 : Law := d5 ++ [(13,50000000),(14,50000000),(15,50000000)]
def coins : Law := [(0,499992950),(1,3890),(2,99999368),(3,399997472)]
end MZ

/-! ## Exclusion of cliques in all outcomes -/
namespace MZ
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

/- Search sorted vertex labels in [b,16). The endpoints 0 and 3 realize all possible
   red values of a pair. We branch only when those values differ. -/
private def chooseV (b : Nat) (f : V → Bool) : Bool :=
  (List.range' b (16 - b)).any fun i => f (BitVec.ofNat 4 i)

private def chooseC (x y : V) (f : Coin → Bool) : Bool :=
  f 0 || (red x y 0 != red x y 3 && f 3)

private theorem redFlip (x y : V) (c : Coin) : red x y c = red y x c := by
  unfold red
  split <;> split
  · have : x = y := BitVec.le_antisymm (by assumption) (by assumption)
    rw [this]
  · rfl
  · rfl
  · rcases BitVec.le_total x y with h|h <;> contradiction

private theorem arrowFlip (x y z : V) (c : Coin) : arrow x y z c = arrow y x z c := by
  unfold arrow
  rw [Bool.and_comm (decide (y < 13)), redFlip y x c]
  split
  · by_cases h : isC x = isC y
    · rw [h]
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  · by_cases h : x = y
    · rw [h]
    · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]

private theorem first5 (x y z : V) (a b c : Coin) :
    e5 x y z a b c = e5 y x z a c b := by
  unfold e5
  rw [redFlip y x, bne_comm (a := y) (b := x)]
  ac_rfl

private theorem last5 (x y z : V) (a b c : Coin) :
    e5 x y z a b c = e5 x z y b a c := by
  have h : ∀ i j k : Bool, ((i != j) || (i != k)) = ((j != i) || (j != k)) := by decide
  unfold e5
  rw [redFlip z y, bne_comm (a := z) (b := y), h]
  ac_rfl

private theorem first6 (x y z : V) (a b c : Coin) :
    e6 x y z a b c = e6 y x z a c b := by
  unfold e6
  rw [first5 x y, arrowFlip x y]
  ac_rfl

private theorem last6 (x y z : V) (a b c : Coin) :
    e6 x y z a b c = e6 x z y b a c := by
  unfold e6
  rw [last5 x y, arrowFlip z y]
  ac_rfl

/- Sort the indices rather than the labels, to keep repeated labels on distinct vertices. -/
private theorem sortSlots (t : Nat → Nat) (k : Nat) :
    ∃ v : Nat → Nat, (∀ i, i < k → v i < k) ∧
      (∀ i j, i < j → j < k → v i ≠ v j ∧ t (v i) ≤ t (v j)) := by
  let le := fun i j => decide (t i ≤ t j)
  let s := (List.range k).mergeSort le
  have perm : s.Perm (List.range k) := List.mergeSort_perm _ _
  have len : s.length = k := by rw [perm.length_eq, List.length_range]
  have nod : s.Pairwise (· ≠ ·) := perm.nodup_iff.mpr List.nodup_range
  have ord : s.Pairwise (fun i j => le i j = true) :=
    List.pairwise_mergeSort
      (by intro a b c; simp only [le, decide_eq_true_eq]; omega)
      (by intro a b; simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) _
  refine ⟨fun i => s.getD i 0, ?_, ?_⟩
  · intro i hi
    have h : i < s.length := by omega
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      using List.mem_range.mp (perm.mem_iff.mp (List.getElem_mem h))
  · intro i j hij hj
    have h : i < s.length := by omega
    have g : j < s.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, List.getElem?_eq_getElem g, Option.getD_some]
    exact ⟨List.pairwise_iff_getElem.mp nod i j h g hij,
      of_decide_eq_true (List.pairwise_iff_getElem.mp ord i j h g hij)⟩

private abbrev LabelRule := V → V → V → Coin → Coin → Coin → Bool

/- Transfer a sorted search to arbitrary assignments. Reading each coin on the increasing
   pair of original indices makes it symmetric even for an arbitrary input function p. -/
private theorem ordered {k : Nat} {e : LabelRule}
    (swap12 : ∀ x y z a b c, e x y z a b c = e y x z a c b)
    (swap23 : ∀ x y z a b c, e x y z a b c = e x z y b a c)
    (hno : ∀ (x : Nat → V) (p : Nat → Nat → Coin),
      (∀ i j, i < j → j < k → (x i).toNat ≤ (x j).toNat) →
      (∀ i j l, i < j → j < l → l < k →
         e (x i) (x j) (x l) (p i j) (p i l) (p j l) = true) → False) :
    Safe k (fun x y z a b c => e (BitVec.ofNat 4 x) (BitVec.ofNat 4 y)
      (BitVec.ofNat 4 z) (BitVec.ofNat 2 a) (BitVec.ofNat 2 b) (BitVec.ofNat 2 c)) := by
  intro x p
  apply Classical.byContradiction
  intro hbad
  let t i := BitVec.ofNat 4 (x i)
  let q i j := BitVec.ofNat 2 (p (min i j) (max i j))
  have qsym (i j : Nat) : q i j = q j i := by
    unfold q
    rw [Nat.min_comm, Nat.max_comm]
  let F i j l := e (t i) (t j) (t l) (q i j) (q i l) (q j l)
  have direct (i j l) (hij : i < j) (hjl : j < l) (hl : l < k) : F i j l = true := by
    cases hf : F i j l with
    | true => rfl
    | false =>
      apply False.elim
      apply hbad
      refine ⟨i,j,l,hij,hjl,hl,?_⟩
      have hil := Nat.lt_trans hij hjl
      simpa only [F, t, q, Nat.min_eq_left (Nat.le_of_lt hij), Nat.max_eq_right (Nat.le_of_lt hij),
        Nat.min_eq_left (Nat.le_of_lt hil), Nat.max_eq_right (Nat.le_of_lt hil),
        Nat.min_eq_left (Nat.le_of_lt hjl), Nat.max_eq_right (Nat.le_of_lt hjl)] using hf
  have sy (i j l) : F i j l = F j i l := by
    unfold F
    rw [swap12, qsym i j]
  have sz (i j l) : F i j l = F i l j := by
    unfold F
    rw [swap23, qsym j l]
  obtain ⟨v,memv,ord⟩ := sortSlots (fun i => (t i).toNat) k
  apply hno (fun i => t (v i)) (fun i j => q (v i) (v j))
  · exact fun i j hij hj => (ord i j hij hj).2
  intro i j l hij hjl hl
  have hj := Nat.lt_trans hjl hl
  have hi := Nat.lt_trans hij hj
  have gi := memv i hi
  have gj := memv j hj
  have gl := memv l hl
  have a := (ord i j hij hj).1
  have b := (ord i l (Nat.lt_trans hij hjl) hl).1
  have c := (ord j l hjl hl).1
  change F (v i) (v j) (v l) = true
  rcases Nat.lt_or_gt_of_ne a with a|a
  · rcases Nat.lt_or_gt_of_ne c with c|c
    · exact direct _ _ _ a c gl
    rw [sz]
    rcases Nat.lt_or_gt_of_ne b with b|b
    · exact direct _ _ _ b c gj
    · rw [sy]
      exact direct _ _ _ b a gj
  · rw [sy]
    rcases Nat.lt_or_gt_of_ne b with b|b
    · exact direct _ _ _ a b gl
    rw [sz]
    rcases Nat.lt_or_gt_of_ne c with c|c
    · exact direct _ _ _ c b gi
    · rw [sy]
      exact direct _ _ _ c a gi

private theorem takeV {b : Nat} {f : V → Bool} (x : V) (hb : b ≤ x.toNat)
    (h : f x = true) : chooseV b f = true := by
  apply List.any_eq_true.mpr
  refine ⟨x.toNat, List.mem_range'.mpr ?_, ?_⟩
  · have hlt : x.toNat < 16 := x.isLt
    exact ⟨x.toNat - b, by omega, by omega⟩
  · simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

private def canon (x y : V) (a : Coin) : Coin :=
  if red x y a == red x y 0 then 0 else 3

private theorem canon_red : ∀ (x y : V) (a : Coin),
    red x y (canon x y a) = red x y a := by decide +kernel

private theorem takeC {x y : V} {f : Coin → Bool} (a : Coin)
    (h : f (canon x y a) = true) : chooseC x y f = true := by
  unfold chooseC
  apply Bool.or_eq_true_iff.mpr
  have hc := canon_red x y a
  unfold canon at h hc
  split at h <;> rename_i hab
  · exact Or.inl h
  · rw [ite_eq_right hab] at hc
    right
    refine Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ?_, h⟩
    intro h0
    exact hab (beq_iff_eq.mpr (hc.symm.trans h0.symm))

/- Each new vertex gets one coin for each earlier vertex. A failed triple prunes the
   branch as soon as all of its vertices and coins are known. Each search is reduced
   by the kernel. The proofs of safe5 and safe6 show that a clique would make the
   corresponding search return true. -/
private def seek5 : Bool :=
  chooseV 0 fun x0 =>
  chooseV x0.toNat fun x1 =>
  chooseC x0 x1 fun c01 =>
  chooseV x1.toNat fun x2 =>
  chooseC x0 x2 fun c02 =>
  chooseC x1 x2 fun c12 =>
  e5 x0 x1 x2 c01 c02 c12 &&
  chooseV x2.toNat fun x3 =>
  chooseC x0 x3 fun c03 =>
  chooseC x1 x3 fun c13 =>
  chooseC x2 x3 fun c23 =>
  e5 x0 x1 x3 c01 c03 c13 &&
  e5 x0 x2 x3 c02 c03 c23 &&
  e5 x1 x2 x3 c12 c13 c23 &&
  chooseV x3.toNat fun x4 =>
  chooseC x0 x4 fun c04 =>
  chooseC x1 x4 fun c14 =>
  chooseC x2 x4 fun c24 =>
  chooseC x3 x4 fun c34 =>
  e5 x0 x1 x4 c01 c04 c14 &&
  e5 x0 x2 x4 c02 c04 c24 &&
  e5 x0 x3 x4 c03 c04 c34 &&
  e5 x1 x2 x4 c12 c14 c24 &&
  e5 x1 x3 x4 c13 c14 c34 &&
  e5 x2 x3 x4 c23 c24 c34

private theorem empty5 : seek5 = false := by decide +kernel

theorem safe5 : Safe 5 five := by
  apply ordered first5 last5
  intro x p ord yes
  have edge (i j l : Nat) (h : i < j ∧ j < l ∧ l < 5) :
      e5 (x i) (x j) (x l) (canon (x i) (x j) (p i j))
        (canon (x i) (x l) (p i l)) (canon (x j) (x l) (p j l)) = true := by
    simpa only [e5, canon_red] using yes i j l h.1 h.2.1 h.2.2
  suffices h : seek5 = true from Bool.noConfusion (empty5.symm.trans h)
  unfold seek5
  apply takeV (x 0) (Nat.zero_le _)
  apply takeV (x 1) (ord 0 1 (by decide) (by decide))
  apply takeC (p 0 1)
  apply takeV (x 2) (ord 1 2 (by decide) (by decide))
  apply takeC (p 0 2)
  apply takeC (p 1 2)
  simp only [Bool.and_eq_true_iff]
  refine ⟨edge 0 1 2 (by decide), ?_⟩
  apply takeV (x 3) (ord 2 3 (by decide) (by decide))
  apply takeC (p 0 3)
  apply takeC (p 1 3)
  apply takeC (p 2 3)
  simp only [Bool.and_eq_true_iff]
  refine ⟨?_, ?_⟩
  · repeat' first | apply And.intro | exact edge _ _ _ (by decide)
  apply takeV (x 4) (ord 3 4 (by decide) (by decide))
  apply takeC (p 0 4)
  apply takeC (p 1 4)
  apply takeC (p 2 4)
  apply takeC (p 3 4)
  simp only [Bool.and_eq_true_iff]
  repeat' first | apply And.intro | exact edge _ _ _ (by decide)

private def seek6 : Bool :=
  chooseV 0 fun x0 =>
  chooseV x0.toNat fun x1 =>
  chooseC x0 x1 fun c01 =>
  chooseV x1.toNat fun x2 =>
  chooseC x0 x2 fun c02 =>
  chooseC x1 x2 fun c12 =>
  e6 x0 x1 x2 c01 c02 c12 &&
  chooseV x2.toNat fun x3 =>
  chooseC x0 x3 fun c03 =>
  chooseC x1 x3 fun c13 =>
  chooseC x2 x3 fun c23 =>
  e6 x0 x1 x3 c01 c03 c13 &&
  e6 x0 x2 x3 c02 c03 c23 &&
  e6 x1 x2 x3 c12 c13 c23 &&
  chooseV x3.toNat fun x4 =>
  chooseC x0 x4 fun c04 =>
  chooseC x1 x4 fun c14 =>
  chooseC x2 x4 fun c24 =>
  chooseC x3 x4 fun c34 =>
  e6 x0 x1 x4 c01 c04 c14 &&
  e6 x0 x2 x4 c02 c04 c24 &&
  e6 x0 x3 x4 c03 c04 c34 &&
  e6 x1 x2 x4 c12 c14 c24 &&
  e6 x1 x3 x4 c13 c14 c34 &&
  e6 x2 x3 x4 c23 c24 c34 &&
  chooseV x4.toNat fun x5 =>
  chooseC x0 x5 fun c05 =>
  chooseC x1 x5 fun c15 =>
  chooseC x2 x5 fun c25 =>
  chooseC x3 x5 fun c35 =>
  chooseC x4 x5 fun c45 =>
  e6 x0 x1 x5 c01 c05 c15 &&
  e6 x0 x2 x5 c02 c05 c25 &&
  e6 x0 x3 x5 c03 c05 c35 &&
  e6 x0 x4 x5 c04 c05 c45 &&
  e6 x1 x2 x5 c12 c15 c25 &&
  e6 x1 x3 x5 c13 c15 c35 &&
  e6 x1 x4 x5 c14 c15 c45 &&
  e6 x2 x3 x5 c23 c25 c35 &&
  e6 x2 x4 x5 c24 c25 c45 &&
  e6 x3 x4 x5 c34 c35 c45

private theorem empty6 : seek6 = false := by decide +kernel

theorem safe6 : Safe 6 six := by
  apply ordered first6 last6
  intro x p ord yes
  have edge (i j l : Nat) (h : i < j ∧ j < l ∧ l < 6) :
      e6 (x i) (x j) (x l) (canon (x i) (x j) (p i j))
        (canon (x i) (x l) (p i l)) (canon (x j) (x l) (p j l)) = true := by
    simpa only [e6, arrow, e5, canon_red] using yes i j l h.1 h.2.1 h.2.2
  suffices h : seek6 = true from Bool.noConfusion (empty6.symm.trans h)
  unfold seek6
  apply takeV (x 0) (Nat.zero_le _)
  apply takeV (x 1) (ord 0 1 (by decide) (by decide))
  apply takeC (p 0 1)
  apply takeV (x 2) (ord 1 2 (by decide) (by decide))
  apply takeC (p 0 2)
  apply takeC (p 1 2)
  simp only [Bool.and_eq_true_iff]
  refine ⟨edge 0 1 2 (by decide), ?_⟩
  apply takeV (x 3) (ord 2 3 (by decide) (by decide))
  apply takeC (p 0 3)
  apply takeC (p 1 3)
  apply takeC (p 2 3)
  simp only [Bool.and_eq_true_iff]
  refine ⟨?_, ?_⟩
  · repeat' first | apply And.intro | exact edge _ _ _ (by decide)
  apply takeV (x 4) (ord 3 4 (by decide) (by decide))
  apply takeC (p 0 4)
  apply takeC (p 1 4)
  apply takeC (p 2 4)
  apply takeC (p 3 4)
  simp only [Bool.and_eq_true_iff]
  refine ⟨?_, ?_⟩
  · repeat' first | apply And.intro | exact edge _ _ _ (by decide)
  apply takeV (x 5) (ord 4 5 (by decide) (by decide))
  apply takeC (p 0 5)
  apply takeC (p 1 5)
  apply takeC (p 2 5)
  apply takeC (p 3 5)
  apply takeC (p 4 5)
  simp only [Bool.and_eq_true_iff]
  repeat' first | apply And.intro | exact edge _ _ _ (by decide)

end MZ

/-! ## Exact densities -/

/- Conditional on the three vertex classes, coin draws are independent.
   Factor the weights for three red, three blue, and no-arrow events.
   The remaining sums over vertex classes are checked by the kernel. -/
namespace MZ
namespace Scores
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The functions pr and pr3 compute unnormalized masses of events. -/
def bit (p : Bool) : Nat := if p then 1 else 0
def pr (p : Nat → Bool) := avg coins fun i => bit (p i)
abbrev P := Nat → Nat → Nat → Bool
def pr3 (e : P) := avg coins fun a => avg coins fun b => avg coins fun c => bit (e a b c)

theorem avgCons (x w : Nat) (d : Law) (f : Nat → Nat) :
    avg ((x,w)::d) f = w * f x + avg d f := rfl

theorem scanMul (d : Law) (x : Nat) (f : Nat → Nat) :
    avg d (fun i => x * f i) = x * avg d f := by
  induction d with
  | nil => exact (Nat.mul_zero x).symm
  | cons a xs ih =>
    obtain ⟨y,w⟩ := a
    rw [avgCons, avgCons, ih, Nat.mul_add, Nat.mul_left_comm w x]

theorem scanConst (d : Law) (x : Nat) :
    avg d (fun _ => x) = x * mass d := by
  simpa only [mass,Nat.mul_one] using scanMul d x (fun _ => 1)

theorem scanAdd (d : Law) (f g : Nat → Nat) :
    avg d (fun i => f i + g i) = avg d f + avg d g := by
  induction d with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨y,w⟩ := a
    rw [avgCons, avgCons, avgCons, ih, Nat.mul_add]
    omega

theorem pr3Const (v : Bool) : pr3 (fun _ _ _ => v) = bit v * (mass coins)^3 := by
  unfold pr3
  rw [scanConst,scanConst,scanConst]
  ac_rfl

theorem pr3And (f g h : Nat → Bool) :
  pr3 (fun i j k => f i && g j && h k) = pr f * pr g * pr h := by
  have decomp (a b c : Bool) : bit (a && b && c) = bit a * bit b * bit c := by
    cases a <;> cases b <;> cases c <;> rfl
  unfold pr3
  simp only [decomp,scanMul]
  have scanRight (u : Nat → Nat) (v : Nat) :
      avg coins (fun i => u i * v) = avg coins u * v := by
    rw [Nat.mul_comm _ v, ← scanMul]
    simp only [Nat.mul_comm v]
  simp only [scanRight,scanMul,pr]

/-- The two monochromatic outcomes are disjoint. -/
def nonmono (f g h : Nat → Bool) : Nat :=
  (mass coins)^3 - (pr f * pr g * pr h +
    pr (fun i => !f i) * pr (fun j => !g j) * pr (fun k => !h k))

theorem pr3Mixed (f g h : Nat → Bool) :
    pr3 (fun i j k => f i != g j || f i != h k) = nonmono f g h := by
  let mixed := fun i j k => f i != g j || f i != h k
  let allOne := fun i j k => f i && g j && h k
  let allZero := fun i j k => !f i && !g j && !h k
  have bb (a b c : Bool) :
      bit (a != b || a != c) + (bit (a && b && c) + bit (!a && !b && !c)) = 1 := by
    cases a <;> cases b <;> cases c <;> rfl
  have eq : pr3 mixed + (pr3 allOne + pr3 allZero) = pr3 (fun _ _ _ => true) := by
    unfold pr3 mixed allOne allZero
    simp only [← scanAdd, bb]
    rfl
  rw [pr3Const] at eq
  change _ = 1 * _ at eq
  rw [Nat.one_mul] at eq
  unfold allOne allZero at eq
  rw [pr3And, pr3And (fun i => !f i) (fun j => !g j) (fun k => !h k)] at eq
  unfold nonmono
  exact Nat.eq_sub_of_add_eq eq

def redCoin (x y : V) (a : Nat) := red x y (BitVec.ofNat 2 a)
def total5 (x y z : V) : Nat :=
  if x < 13 && y < 13 && z < 13 then
    if isX x && isX y && isX z && x != y && x != z && y != z then (mass coins)^3
    else nonmono (redCoin x y) (redCoin x z) (redCoin y z)
  else 0

theorem tab5 (x y z : V) :
    pr3 (fun i j k => e5 x y z (BitVec.ofNat 2 i) (BitVec.ofNat 2 j) (BitVec.ofNat 2 k)) =
      total5 x y z := by
  unfold e5 total5
  split
  · rename_i h
    split
    · rename_i t
      simp only [h,t,Bool.or_true,Bool.and_true,pr3Const]
      rfl
    · rename_i t
      simp only [h,Bool.eq_false_iff.mpr t,Bool.or_false,Bool.true_and]
      exact pr3Mixed (redCoin x y) (redCoin x z) (redCoin y z)
  · rename_i h
    simp only [Bool.eq_false_iff.mpr h,Bool.false_and,pr3Const]
    rfl

def noArrow (x y z : V) (a : Nat) := !(arrow x y z (BitVec.ofNat 2 a))
def total6 (x y z : V) : Nat :=
  if x < 13 && y < 13 && z < 13 then total5 x y z
  else pr (noArrow x y z) * pr (noArrow x z y) * pr (noArrow y z x)

theorem tab6 (x y z : V) :
    pr3 (fun i j k => e6 x y z (BitVec.ofNat 2 i) (BitVec.ofNat 2 j) (BitVec.ofNat 2 k)) =
      total6 x y z := by
  unfold e6 total6
  split
  · exact tab5 x y z
  · simp only [Bool.not_or]
    exact pr3And (noArrow x y z) (noArrow x z y) (noArrow y z x)

/-- Sum the last two class draws, keeping the first class fixed. -/
def row (d : Law) (f : V → V → V → Nat) (x : Nat) :=
  avg d fun y => avg d fun z =>
    f (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) (BitVec.ofNat 4 z)

theorem expand5 : score d5 coins five = avg d5 (row d5 total5) := by
  change (avg d5 fun x => avg d5 fun y => avg d5 fun z => pr3 (five x y z)) = _
  have eq (x y z : Nat) :
      pr3 (five x y z) = total5 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) (BitVec.ofNat 4 z) :=
    tab5 _ _ _
  simp only [eq]
  rfl

theorem expand6 : score d6 coins six = avg d6 (row d6 total6) := by
  change (avg d6 fun x => avg d6 fun y => avg d6 fun z => pr3 (six x y z)) = _
  have eq (x y z : Nat) :
      pr3 (six x y z) = total6 (BitVec.ofNat 4 x) (BitVec.ofNat 4 y) (BitVec.ofNat 4 z) :=
    tab6 _ _ _
  simp only [eq]
  rfl

theorem count5 : score d5 coins five =
    749985780089870210673133555785601742120322984960000 := by
  rw [expand5]
  decide +kernel

theorem count6 : score d6 coins six =
    13124751151572728686778029555785601742120322984960000 := by
  rw [expand6]
  decide +kernel

end Scores

theorem win5 : Wins 5 d5 coins five := by
  unfold Wins
  rw [Scores.count5]
  decide +kernel

theorem win6 : Wins 6 d6 coins six := by
  unfold Wins
  rw [Scores.count6]
  decide +kernel

end MZ

/-! ## Realizing the weighted average -/

/- Finite product averaging for the six-variable model.

Use one occurrence of the six keys per triple, retaining the first draw at
each key. Repetitions therefore cause no consistency issue. Exchanging two
distinct neighboring keys preserves the weighted sum by commutation, and
exchanging equal keys leaves the list unchanged. This lets us move any one
triple to the front and evaluate its exact marginal. -/
namespace MZ
namespace Averaging

theorem avg_nil (f : Nat → Nat) : avg [] f = 0 := rfl

theorem avg_cons (x w : Nat) (d : Law) (f : Nat → Nat) :
    avg ((x,w)::d) f = w * f x + avg d f := by
  simp [avg]

theorem avg_mul (d : Law) (a : Nat) (f : Nat → Nat) :
    avg d (fun x => a * f x) = a * avg d f := by
  induction d with
  | nil => simp [avg_nil]
  | cons t d ih =>
    obtain ⟨x,w⟩ := t
    rw [avg_cons, avg_cons, ih, Nat.mul_add, Nat.mul_left_comm w a]

theorem avg_const (d : Law) (a : Nat) :
    avg d (fun _ => a) = a * mass d := by
  simpa only [Nat.mul_one,mass] using avg_mul d a (fun _ => 1)

theorem avg_add (d : Law) (f g : Nat → Nat) :
    avg d (fun x => f x + g x) = avg d f + avg d g := by
  induction d with
  | nil => rfl
  | cons t d ih =>
    obtain ⟨x,w⟩ := t
    rw [avg_cons, avg_cons, avg_cons, ih, Nat.mul_add]
    omega

theorem avg_le (d : Law) {f g : Nat → Nat} (h : ∀ x, f x ≤ g x) :
    avg d f ≤ avg d g := by
  induction d with
  | nil => exact Nat.le_refl _
  | cons t d ih =>
    obtain ⟨x,w⟩ := t
    rw [avg_cons, avg_cons]
    exact Nat.add_le_add (Nat.mul_le_mul_left w (h x)) ih

theorem exchange (d c : Law) (h : Nat → Nat → Nat) :
    avg d (fun x => avg c (h x)) = avg c (fun y => avg d (fun x => h x y)) := by
  induction d with
  | nil => simp only [avg_nil, avg_const, Nat.zero_mul]
  | cons t d ih =>
    obtain ⟨x,w⟩ := t
    simp only [avg_cons, avg_add, avg_mul, ih]

abbrev Key := Nat × Nat
abbrev Env := Key → Nat

def put (s : Env) (p : Key) (x : Nat) : Env :=
  fun i => if i = p then x else s i

theorem commute (s : Env) (p q : Key) (x y : Nat) (h : p ≠ q) :
    put (put s q y) p x = put (put s p x) q y := by
  funext i
  by_cases a : i = p
  · subst i
    simp [put,h]
  · simp [put,a]

def integrate (law : Key → Law) : List Key → (Env → Nat) → Nat
  | [], f => f (fun _ => 0)
  | p::ps, f => avg (law p) fun x => integrate law ps fun s => f (put s p x)

def volume (law : Key → Law) (ps : List Key) : Nat :=
  integrate law ps (fun _ => 1)

variable {law : Key → Law} {ps qs : List Key}

theorem invariant (L : Key → Law) (h : ps.Perm qs) (f : Env → Nat) :
    integrate L ps f = integrate L qs f := by
  induction h generalizing f with
  | nil => rfl
  | cons p perm ih => simp only [integrate, ih]
  | swap p q rest =>
    by_cases eq : p = q
    · subst q
      rfl
    · simp only [integrate]
      rw [exchange]
      simp only [commute _ p q _ _ eq]
  | trans _ _ ih jh => exact (ih f).trans (jh f)

theorem add (L : Key → Law) (ps : List Key) (f g : Env → Nat) :
    integrate L ps (fun s => f s + g s) = integrate L ps f + integrate L ps g := by
  induction ps generalizing f g with
  | nil => rfl
  | cons p ps ih =>
    simp only [integrate, ih, avg_add]

theorem mono (L : Key → Law) (ps : List Key)
    {f g : Env → Nat} (h : ∀ s, f s ≤ g s) :
    integrate L ps f ≤ integrate L ps g := by
  induction ps generalizing f g with
  | nil => exact h _
  | cons p ps ih =>
    rw [integrate,integrate]
    exact avg_le _ (fun x => ih (fun s => h (put s p x)))

theorem const (L : Key → Law) (ps : List Key) (a : Nat) :
    integrate L ps (fun _ => a) = volume L ps * a := by
  induction ps with
  | nil => simp [volume,integrate]
  | cons p ps ih =>
    have v : volume L (p :: ps) = volume L ps * mass (L p) := by
      unfold volume
      rw [integrate,avg_const]
    rw [v,integrate]
    simp only [ih,avg_const]
    ac_rfl

theorem volume_pos (L : Key → Law) (h : ∀ p, 0 < mass (L p)) (ps : List Key) :
    0 < volume L ps := by
  induction ps with
  | nil => exact Nat.zero_lt_succ _
  | cons p ps ih =>
    unfold volume
    rw [integrate,avg_const]
    exact Nat.mul_pos ih (h p)

/-- Some outcome attains at least the weighted average. -/
theorem at_least (L : Key → Law) (h : ∀ p, 0 < mass (L p)) (ps : List Key)
    (f : Env → Nat) : ∃ s, integrate L ps f ≤ volume L ps * f s := by
  have pos := volume_pos L h ps
  apply Classical.byContradiction
  intro no
  have all (s : Env) : volume L ps * f s < integrate L ps f :=
    Nat.lt_of_not_ge (fun le => no ⟨s,le⟩)
  have hmul (a : Nat) (F : Env → Nat) :
      integrate L ps (fun s => a * F s) = a * integrate L ps F := by
    clear all pos no
    induction ps generalizing F with
    | nil => rfl
    | cons p ps ih => simp only [integrate,ih,avg_mul]
  have bound := mono L ps (f:=fun s => volume L ps * f s + 1)
      (g:=fun _ => integrate L ps f) (fun s => all s)
  rw [add,hmul,const,const,Nat.mul_one] at bound
  omega

def labels (d c : Law) (p : Key) : Law :=
  if p.1 = p.2 then d else c

def graph (e : Rule) (s : Env) (i j l : Nat) : Bool :=
  e (s (i,i)) (s (j,j)) (s (l,l)) (s (i,j)) (s (i,l)) (s (j,l))

def indic (e : Rule) (t : Triple) (s : Env) : Nat :=
  if graph e s t.1 t.2.1 t.2.2 then 1 else 0

def keys (t : Triple) : List Key :=
  let (i,j,l) := t
  [(i,i), (j,j), (l,l), (i,j), (i,l), (j,l)]

theorem labels_diag (d c : Law) (i : Nat) : labels d c (i,i) = d := by
  simp [labels]

theorem labels_off (d c : Law) {i j : Nat} (h : i < j) :
    labels d c (i,j) = c := by
  simp [labels,Nat.ne_of_lt h]

theorem volume_cons (L : Key → Law) (p : Key) (ps : List Key) :
    volume L (p::ps) = volume L ps * mass (L p) := by
  unfold volume
  rw [integrate, avg_const]

theorem volume_perm (L : Key → Law) (h : ps.Perm qs) :
    volume L ps = volume L qs := invariant L h _

theorem vol6 (d c : Law) {i j l : Nat} (hij : i < j) (hjl : j < l)
    (rest : List Key) :
    volume (labels d c) (keys (i,j,l) ++ rest) =
      volume (labels d c) rest * (mass d ^ 3 * mass c ^ 3) := by
  simp only [keys, List.cons_append, List.nil_append, volume_cons, labels_diag,
    labels_off d c hij, labels_off d c hjl, labels_off d c (Nat.lt_trans hij hjl),
    Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  ac_rfl

theorem eval_puts (e : Rule) {i j l : Nat} (hij : i < j) (hjl : j < l)
    (s : Env) (x y z xy xz yz : Nat) :
    indic e (i,j,l) (put (put (put (put (put (put s (j,l) yz)
        (i,l) xz) (i,j) xy) (l,l) z) (j,j) y) (i,i) x) =
      (if e x y z xy xz yz then 1 else 0) := by
  have hil := Nat.lt_trans hij hjl
  simp [indic, graph, put, Nat.ne_of_lt hij, Nat.ne_of_lt hjl, Nat.ne_of_lt hil,
    Nat.ne_of_gt hij, Nat.ne_of_gt hjl, Nat.ne_of_gt hil]

theorem eval6 (d c : Law) (e : Rule) {i j l : Nat} (hij : i < j) (hjl : j < l)
    (rest : List Key) :
    integrate (labels d c) (keys (i,j,l) ++ rest) (indic e (i,j,l)) =
      volume (labels d c) rest * score d c e := by
  simp only [keys, List.cons_append, List.nil_append, integrate, labels_diag,
    labels_off d c hij, labels_off d c hjl, labels_off d c (Nat.lt_trans hij hjl),
    eval_puts e hij hjl, const, avg_mul, score]

/-- Each ordered triple has the same exact marginal, even when other triples
share some or all of its keys. -/
theorem marginal (d c : Law) (e : Rule) {ts : List Triple} {i j l : Nat}
    (mem : (i,j,l) ∈ ts) (hij : i < j) (hjl : j < l) :
    integrate (labels d c) (ts.flatMap keys) (indic e (i,j,l)) *
      (mass d ^ 3 * mass c ^ 3) =
    volume (labels d c) (ts.flatMap keys) * score d c e := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp mem
  have p : (a ++ (i,j,l) :: b).Perm ((i,j,l) :: (a ++ b)) := List.perm_middle
  have q := p.flatMap_right keys
  rw [invariant _ q, volume_perm _ q, List.flatMap_cons, eval6 d c e hij hjl,
    vol6 d c hij hjl]
  ac_rfl

theorem ordered {n : Nat} {t : Triple} (h : t ∈ triples n) :
    t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hj
  simpa using (List.mem_filter.mp hl).2

def tally (e : Rule) (ts : List Triple) (s : Env) : Nat :=
  ts.countP (fun t => graph e s t.1 t.2.1 t.2.2)

theorem tally_cons (e : Rule) (t : Triple) (ts : List Triple) :
    tally e (t::ts) = fun s => tally e ts s + indic e t s := by
  funext s
  exact List.countP_cons

/-- The weighted count of all accepted triples. -/
theorem expected (d c : Law) (e : Rule) (n : Nat)
    (zs : List Triple) (sub : ∀ t, t ∈ zs → t ∈ triples n) :
    integrate (labels d c) ((triples n).flatMap keys) (tally e zs) *
      (mass d ^ 3 * mass c ^ 3) =
    volume (labels d c) ((triples n).flatMap keys) * (score d c e * zs.length) := by
  induction zs with
  | nil =>
    have empty : tally e [] = fun _ => 0 := rfl
    rw [empty, const]
    simp
  | cons t zs ih =>
    have mem := sub t List.mem_cons_self
    obtain ⟨hij,hjl⟩ := ordered mem
    have single := marginal d c e (i:=t.1) (j:=t.2.1) (l:=t.2.2) mem hij hjl
    rw [tally_cons, add, Nat.add_mul,
      ih (fun z hz => sub z (List.mem_cons_of_mem t hz)), single,
      List.length_cons, Nat.mul_succ, Nat.mul_add]

theorem graph_free {k : Nat} {e : Rule} (h : Safe k e) (n : Nat) (s : Env) :
    Free n k (graph e s) := by
  intro v _ _
  exact h (fun i => s (v i,v i)) (fun i j => s (v i,v j))

end Averaging
open Averaging

/-- Realize the model's score-to-mass ratio simultaneously as a lower bound
for the attainable density at every order, using a separate graph per order. -/
theorem realize {k : Nat} (m : Model k) : StrictDensity k := by
  obtain ⟨d,c,e,hd,hc,safe,win⟩ := m
  refine ⟨score d c e, mass d ^ 3 * mass c ^ 3,
    Nat.mul_pos (Nat.pow_pos hd) (Nat.pow_pos hc), ?_, ?_⟩
  · simpa only [Wins, Nat.mul_assoc] using win
  intro n
  let ps := (triples n).flatMap keys
  have pos (p : Key) : 0 < mass (labels d c p) := by
    unfold labels
    split
    · exact hd
    · exact hc
  obtain ⟨s,hs⟩ := at_least (labels d c) pos ps (tally e (triples n))
  refine ⟨graph e s, graph_free safe n s, ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (volume_pos (labels d c) pos ps)
  have exactSum := expected d c e n (triples n) (fun _ h => h)
  calc
    _ = integrate (labels d c) ps (tally e (triples n)) *
        (mass d ^ 3 * mass c ^ 3) := exactSum.symm
    _ ≤ volume (labels d c) ps * tally e (triples n) s *
        (mass d ^ 3 * mass c ^ 3) := Nat.mul_le_mul_right _ hs
    _ = _ := by
      change _ = volume (labels d c) ps *
        ((mass d ^ 3 * mass c ^ 3) * tally e (triples n) s)
      ac_rfl

end MZ

/-! ## Adding an independent class -/
namespace MZ
namespace Extension

/-- New label zero gets its own part. All triples crossing the two parts
    are present. The positive part uses the old vertex labels, shifted by one. -/
def enlarge (e : Rule) : Rule := fun x y z i j l =>
  match x,y,z with
  | 0,0,0 => false
  | a+1,b+1,c+1 => e a b c i j l
  | _,_,_ => true

def skip (a i : Nat) := if i < a then i else i+1

theorem skip_mono (a : Nat) {i j : Nat} (h : i < j) : skip a i < skip a j := by
  unfold skip
  split <;> split <;> omega
theorem skip_bound (a i : Nat) : skip a i ≤ i+1 := by
  unfold skip
  split <;> omega
theorem skip_ne (a i : Nat) : skip a i ≠ a := by
  unfold skip
  split <;> omega
theorem skip_inj {a i j : Nat} (ne : i ≠ j) : skip a i ≠ skip a j := by
  unfold skip
  split <;> split <;> omega

theorem ordered {x : Nat → Nat} {n i j l : Nat}
    (hi : i < n) (hj : j < n) (hl : l < n)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l)
    (zi : x i = 0) (zj : x j = 0) (zl : x l = 0) :
    ∃ a b c : Nat, a < b ∧ b < c ∧ c < n ∧ x a = 0 ∧ x b = 0 ∧ x c = 0 := by
  by_cases h : i < j
  · by_cases w : j < l
    · exact ⟨i,j,l,h,w,hl,zi,zj,zl⟩
    by_cases s : i < l
    · exact ⟨i,l,j,s,by omega,hj,zi,zl,zj⟩
    exact ⟨l,i,j,by omega,h,hj,zl,zi,zj⟩
  by_cases w : i < l
  · exact ⟨j,i,l,by omega,w,hl,zj,zi,zl⟩
  by_cases s : j < l
  · exact ⟨j,l,i,s,by omega,hi,zj,zl,zi⟩
  exact ⟨l,j,i,by omega,by omega,hi,zl,zj,zi⟩

theorem safe {k : Nat} {e : Rule} (h : Safe k e) : Safe (k+2) (enlarge e) := by
  intro x p
  suffices (∃ i j l : Nat, i < j ∧ j < l ∧ l < k+2 ∧ x i = 0 ∧ x j = 0 ∧ x l = 0) ∨
      (∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧
        (∀ i, i < k → f i < k+2) ∧ (∀ i, i < k → x (f i) ≠ 0)) by
    rcases this with ⟨i,j,l,ij,jl,lk,zi,zj,zl⟩|⟨f,hf,lt,nz⟩
    · exact ⟨i,j,l,ij,jl,lk,by rw [zi,zj,zl]; rfl⟩
    obtain ⟨i,j,l,ij,jl,lk,he⟩ :=
      h (fun u => x (f u) - 1) (fun u v => p (f u) (f v))
    refine ⟨f i,f j,f l,hf _ _ ij,hf _ _ jl,lt _ lk,?_⟩
    have eq (u : Nat) (hu : u < k) : x (f u) = (x (f u)-1)+1 := by
      have := nz u hu; omega
    have h0 : ∀ a b c i j l, enlarge e (a+1) (b+1) (c+1) i j l = e a b c i j l :=
      fun _ _ _ _ _ _ => rfl
    rw [eq i (by omega),eq j (by omega),eq l lk,h0]
    exact he
  by_cases first : ∃ i : Nat, i < k+2 ∧ x i = 0
  · obtain ⟨a,ak,za⟩ := first
    by_cases second : ∃ j : Nat, j < k+1 ∧ x (skip a j) = 0
    · obtain ⟨b,bk,zb⟩ := second
      by_cases third : ∃ l : Nat, l < k ∧ x (skip a (skip b l)) = 0
      · obtain ⟨c,ck,zc⟩ := third
        have ba := skip_bound a b
        have cb := skip_bound b c
        have ca := skip_bound a (skip b c)
        exact .inl (ordered ak (by omega) (by omega)
          (Ne.symm (skip_ne a b)) (Ne.symm (skip_ne a (skip b c)))
          (skip_inj (Ne.symm (skip_ne b c))) za zb zc)
      refine .inr ⟨fun i => skip a (skip b i),fun _ _ u => skip_mono a (skip_mono b u),
        ?_,fun i h' z => third ⟨i,h',z⟩⟩
      intro i ii
      have u := skip_bound b i
      have v := skip_bound a (skip b i)
      dsimp only; omega
    refine .inr ⟨skip a,fun _ _ u => skip_mono a u,?_,fun i h' z => second ⟨i,by omega,z⟩⟩
    intro i ii
    have := skip_bound a i
    omega
  exact .inr ⟨fun i => i,fun _ _ u => u,fun i ii => by dsimp only; omega,
    fun i _ z => first ⟨i,by omega,z⟩⟩

/-- Add a part of mass 2·mass(d), giving each old label a factor a. -/
def scale (a : Nat) (d : Law) : Law :=
  d.map (fun s => (s.1+1,a*s.2))

def grow (a : Nat) (d : Law) : Law := (0, 2*mass d) :: scale a d

theorem avg_cons (x y : Nat) (d : Law) (f : Nat → Nat) :
    avg ((x,y)::d) f = y*f x + avg d f := by
  simp [avg]
theorem avg_const (d : Law) (b : Nat) :
    avg d (fun _ => b) = mass d * b := by
  unfold mass
  induction d with
  | nil => simp [avg]
  | cons h d ih =>
    rcases h with ⟨x,y⟩
    rw [avg_cons,avg_cons,ih,Nat.add_mul,Nat.mul_one]

theorem avg_mul (d : Law) (a : Nat) (f : Nat → Nat) :
    avg d (fun x => a * f x) = a * avg d f := by
  induction d with
  | nil => simp [avg]
  | cons h d ih =>
    rcases h with ⟨x,y⟩
    rw [avg_cons,avg_cons,ih,Nat.mul_add,Nat.mul_left_comm y a]

theorem avg_sum (d : Law) (f g : Nat → Nat) :
    avg d (fun x => f x + g x) = avg d f + avg d g := by
  induction d with
  | nil => simp [avg]
  | cons h d ih =>
    rcases h with ⟨x,y⟩
    rw [avg_cons,avg_cons,avg_cons,ih,Nat.mul_add]
    omega

theorem avg_scale (a : Nat) (d : Law) (f : Nat → Nat) :
    avg (scale a d) f = a * avg d (fun x => f (x+1)) := by
  induction d with
  | nil => simp [scale,avg]
  | cons h d ih =>
    rcases h with ⟨x,y⟩
    change avg ((x+1,a*y)::scale a d) f = _
    rw [avg_cons,avg_cons,ih,Nat.mul_add,Nat.mul_assoc]

theorem avg_grow (a : Nat) (d : Law) (f : Nat → Nat) :
    avg (grow a d) f = 2*mass d * f 0 + a * avg d (fun x => f (x+1)) := by
  rw [grow,avg_cons,avg_scale]

theorem mass_grow (a : Nat) (d : Law) :
    mass (grow a d) = (a+2)*mass d := by
  change avg (grow a d) (fun _ => 1) = _
  rw [avg_grow,avg_const,Nat.mul_one,Nat.mul_one,Nat.add_mul,Nat.add_comm]

def miss (d c : Law) (e : Rule) : Nat :=
  avg d fun x => avg d fun y => avg d fun z =>
  avg c fun xy => avg c fun xz => avg c fun yz => if e x y z xy xz yz then 0 else 1

theorem total (d c : Law) (e : Rule) :
    score d c e + miss d c e = mass d ^ 3 * mass c ^ 3 := by
  unfold score miss
  simp only [← avg_sum]
  have hit (b : Bool) : (if b then (1:Nat) else 0) + (if b then 0 else 1) = 1 := by
    cases b <;> rfl
  simp only [hit,avg_const,Nat.mul_one,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

theorem miss_grow (a : Nat) (d c : Law) (e : Rule) :
    miss (grow a d) c (enlarge e) =
      8*(mass d ^ 3 * mass c ^ 3) + a^3 * miss d c e := by
  unfold miss
  simp only [avg_grow,enlarge,Bool.false_eq_true,↓reduceIte,avg_const,Nat.mul_zero,
    Nat.mul_one,Nat.zero_add,Nat.add_zero,avg_mul]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rfl

theorem wins_iff {k : Nat} (h : 5 ≤ k) (d c : Law) (e : Rule) :
    Wins k d c e ↔ (k-1)^2 * miss d c e < 4 * (mass d ^ 3 * mass c ^ 3) := by
  have le : 4 ≤ (k-1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega : 2 ≤ k-1) (by omega : 2 ≤ k-1)
  unfold Wins
  rw [Nat.mul_assoc (((k-1)^2)-4) (mass d ^3) (mass c ^3), ← total d c e]
  have add := congrArg (fun x : Nat => x * (score d c e + miss d c e)) (Nat.sub_add_cancel le)
  rw [Nat.add_mul,Nat.mul_add ((k-1)^2)] at add
  omega

theorem propagate {a D w : Nat} (p : 0 < a) (u : a^2*w < 4*D) :
    (a+2)^2 * (8*D + a^3*w) < 4 * ((a+2)^3*D) := by
  have u1 := Nat.mul_lt_mul_of_pos_left u p
  have u2 : 8*D + a^3*w < 4*(a+2)*D := by
    rw [Nat.mul_left_comm a 4 D] at u1
    rw [Nat.mul_add 4 a 2, Nat.add_mul, Nat.pow_succ a 2,
      Nat.mul_comm (a^2) a, Nat.mul_assoc a (a^2) w, Nat.mul_assoc 4 a D]
    omega
  have u3 := Nat.mul_lt_mul_of_pos_left u2 (Nat.pow_pos (by omega : 0<a+2) (n:=2))
  rw [show 4*((a+2)^3*D) = (a+2)^2*(4*(a+2)*D) from by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]]
  exact u3

end Extension

/-- Extending a winning model from k to k+2, with a new independent class
    of probability 2/(k+1) and all mixed triples present. -/
theorem extend {k : Nat} (h : 5 ≤ k) (m : Model k) : Model (k+2) := by
  obtain ⟨d,c,e,dp,cp,s,w⟩ := m
  refine ⟨Extension.grow (k-1) d,c,Extension.enlarge e,?_,cp,Extension.safe s,?_⟩
  · rw [Extension.mass_grow]
    exact Nat.mul_pos (by omega) dp
  · apply (Extension.wins_iff (k:=k+2) (by omega) _ _ _).mpr
    rw [Extension.miss_grow, Extension.mass_grow, show k+2-1 = k-1+2 from by omega]
    rw [Nat.mul_pow,Nat.mul_assoc ((k-1+2)^3)]
    exact Extension.propagate (by omega : 0 < k-1) ((Extension.wins_iff h _ _ _).mp w)

end MZ

/-! ## The lower bound for every k at least five -/
namespace MZ
theorem allModels (k : Nat) (hk : 5 ≤ k) : Model k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h5 : k = 5
    · subst k
      exact ⟨d5,coins,five,by decide,by decide,safe5,win5⟩
    by_cases h6 : k = 6
    · subst k
      exact ⟨d6,coins,six,by decide,by decide,safe6,win6⟩
    have h : 5 ≤ k-2 := by omega
    have w := extend h (ih (k-2) (by omega) h)
    rwa [Nat.sub_add_cancel (by omega : 2 ≤ k)] at w

/-- Ma and Zhao's lower bound in the uniform finite formulation. -/
theorem ma_zhao (k : Nat) (hk : 5 ≤ k) : StrictDensity k :=
  realize (allModels k hk)
end MZ


/- The normalized density gain of a winning model of order r+1 is
     4 - r² · miss / volume.
   Join two models by giving their vertex classes total probabilities
   r/(r+s) and s/(r+s), and accepting every mixed triple. The resulting
   gain is the weighted mean of the two input gains. All comparisons below
   use natural numbers after clearing positive denominators. -/
namespace MZ
namespace Join
open Extension

def Run (P : Nat → Prop) (r n : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i j, i < j → j < r → f i < f j) ∧
    ∀ i, i < r → f i < n ∧ P (f i)

theorem widen {r n : Nat} {P : Nat → Prop} (h : Run P r n) : Run P r (n+1) := by
  obtain ⟨f,hf,p⟩ := h
  exact ⟨f,hf,fun i hi => ⟨Nat.lt_succ_of_lt (p i hi).1,(p i hi).2⟩⟩

theorem append {r n : Nat} {P : Nat → Prop} (h : Run P r n) (u : P n) :
    Run P (r+1) (n+1) := by
  obtain ⟨f,hf,p⟩ := h
  refine ⟨fun i => if i < r then f i else n, ?_,?_⟩
  · intro i j ij jr
    dsimp only
    rw [ite_eq_left (by omega : i < r)]
    split
    · exact hf _ _ ij (by omega)
    exact (p i (by omega)).1
  intro i hi
  dsimp only
  split
  · exact ⟨Nat.lt_succ_of_lt (p i (by omega)).1,(p i (by omega)).2⟩
  exact ⟨Nat.lt_succ_self _,u⟩

theorem one {n : Nat} {P : Nat → Prop} (h : ∃ i, i < n ∧ P i) : Run P 1 n := by
  obtain ⟨i,p⟩ := h
  exact ⟨fun _ => i,fun i j ij jr => by omega,fun _ _ => p⟩

theorem pigeon (P : Nat → Prop) (r s : Nat) :
    Run P (r+1) (r+s+1) ∨ Run (fun i => ¬ P i) (s+1) (r+s+1) := by
  induction r generalizing s with
  | zero =>
    by_cases h : ∃ i, i < s+1 ∧ P i
    · rw [Nat.zero_add s]
      exact .inl (one h)
    exact .inr ⟨id,fun _ _ ij _ => ij,fun i hi => ⟨by simp [hi],fun u => h ⟨i,hi,u⟩⟩⟩
  | succ r ih =>
    induction s with
    | zero =>
      by_cases h : ∃ i, i < r+1+1 ∧ ¬ P i
      · exact .inr (one h)
      exact .inl ⟨id,fun _ _ ij _ => ij,fun i hi => ⟨hi,Classical.byContradiction fun u => h ⟨i,hi,u⟩⟩⟩
    | succ s jh =>
      by_cases h : P (r+1+(s+1))
      · have t := ih (s+1)
        rw [show r+(s+1)+1 = r+1+(s+1) from by omega] at t
        exact t.imp (fun q => append q h) widen
      exact jh.imp widen (fun q => append q h)

def blend (e g : Rule) : Rule := fun x y z a b c =>
  if x%2 = 0 ∧ y%2 = 0 ∧ z%2 = 0 then e (x/2) (y/2) (z/2) a b c
  else if x%2 ≠ 0 ∧ y%2 ≠ 0 ∧ z%2 ≠ 0 then g (x/2) (y/2) (z/2) a b c
  else true

theorem safe {r s : Nat} {e g : Rule} (u : Safe (r+1) e) (v : Safe (s+1) g) :
    Safe (r+s+1) (blend e g) := by
  intro x p
  rcases pigeon (fun i => x i % 2 = 0) r s with ⟨f,hf,pf⟩|⟨f,hf,pf⟩
  · obtain ⟨i,j,l,ij,jl,lk,h⟩ := u (fun i => x (f i) / 2) (fun i j => p (f i) (f j))
    refine ⟨f i,f j,f l,hf _ _ ij (by omega),hf _ _ jl lk,(pf _ lk).1,?_⟩
    unfold blend
    rw [ite_eq_left ⟨(pf i (by omega)).2,(pf j (by omega)).2,(pf l lk).2⟩]
    exact h
  obtain ⟨i,j,l,ij,jl,lk,h⟩ := v (fun i => x (f i) / 2) (fun i j => p (f i) (f j))
  refine ⟨f i,f j,f l,hf _ _ ij (by omega),hf _ _ jl lk,(pf _ lk).1,?_⟩
  unfold blend
  rw [ite_eq_right (fun eq => (pf l lk).2 eq.2.2)]
  rw [ite_eq_left ⟨(pf i (by omega)).2,(pf j (by omega)).2,(pf l lk).2⟩]
  exact h

def mix (r s : Nat) (d t : Law) : Law :=
  d.map (fun z => (2*z.1,(r*mass t)*z.2)) ++
  t.map (fun z => (2*z.1+1,(s*mass d)*z.2))

theorem avg_map (a : Nat) (d : Law) (F f : Nat → Nat) :
    avg (d.map (fun z => (F z.1,a*z.2))) f = a * avg d (fun x => f (F x)) := by
  induction d with
  | nil => simp [avg]
  | cons z d ih =>
    obtain ⟨x,y⟩ := z
    rw [List.map_cons,avg_cons,avg_cons,ih,Nat.mul_add,Nat.mul_assoc]

theorem avg_mix (r s : Nat) (d t : Law) (f : Nat → Nat) :
    avg (mix r s d t) f =
      r*mass t * avg d (fun x => f (2*x)) + s*mass d * avg t (fun x => f (2*x+1)) := by
  have cat (D T : Law) : avg (D ++ T) f = avg D f + avg T f := by
    simp only [avg,List.map_append,List.sum_append]
  rw [mix,cat,avg_map (r*mass t) d (fun x => 2*x),avg_map (s*mass d) t (fun x => 2*x+1)]

theorem mass_mix (r s : Nat) (d t : Law) :
    mass (mix r s d t) = (r+s)*(mass d*mass t) := by
  change avg _ (fun _ => 1) = _
  rw [avg_mix,avg_const,avg_const,Nat.mul_one,Nat.mul_one,Nat.add_mul]
  ac_rfl

theorem miss_mix (r s : Nat) (d t c : Law) (e g : Rule) :
    miss (mix r s d t) c (blend e g) =
      (r*mass t)^3 * miss d c e + (s*mass d)^3 * miss t c g := by
  have even (x : Nat) : 2*x % 2 = 0 := by omega
  have odd (x : Nat) : (2*x+1) % 2 = 1 := by omega
  have ev (x : Nat) : 2*x / 2 = x := by omega
  have od (x : Nat) : (2*x+1) / 2 = x := by omega
  unfold miss
  simp only [avg_mix,blend,even,odd,ev,od,Nat.one_ne_zero,not_true_eq_false,
    not_false_eq_true,ne_eq,and_false,and_true,↓reduceIte,
    avg_const,Nat.mul_zero,Nat.zero_add,Nat.add_zero,avg_mul]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc]

def Margin (r U : Nat) (c : Law) : Prop :=
  ∃ d e, 0 < mass d ∧ Safe (r+1) e ∧
    U*r^2 * miss d c e + mass d^3*mass c^3 ≤ 4*U*(mass d^3*mass c^3)

theorem linear {r s U D T C w z : Nat}
    (a : U*r^2*w + D^3*C^3 ≤ 4*U*(D^3*C^3))
    (b : U*s^2*z + T^3*C^3 ≤ 4*U*(T^3*C^3)) :
    U*(r+s)^2*((r*T)^3*w + (s*D)^3*z) + ((r+s)*(D*T))^3*C^3 ≤
      4*U*(((r+s)*(D*T))^3*C^3) := by
  let A := (r+s)^2*r*T^3
  let B := (r+s)^2*s*D^3
  have v : ((r+s)*(D*T))^3*C^3 = A*(D^3*C^3) + B*(T^3*C^3) := by
    rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_succ (r+s) 2, Nat.mul_add ((r+s)^2) r s,
      Nat.add_mul,Nat.add_mul]
    unfold A B
    ac_rfl
  rw [v,Nat.mul_add (U*(r+s)^2),Nat.mul_add (4*U)]
  have h := Nat.add_le_add (Nat.mul_le_mul_left A a) (Nat.mul_le_mul_left B b)
  rw [Nat.mul_add A,Nat.mul_add B] at h
  rw [Nat.mul_pow r, Nat.mul_pow s, Nat.pow_succ r 2, Nat.pow_succ s 2]
  have h1 : U*(r+s)^2*(r^2*r*T^3*w) = A*(U*r^2*w) := by unfold A; ac_rfl
  have h2 : U*(r+s)^2*(s^2*s*D^3*z) = B*(U*s^2*z) := by unfold B; ac_rfl
  rw [h1,h2,Nat.mul_left_comm (4*U) A,Nat.mul_left_comm (4*U) B]
  rw [Nat.add_right_comm (A*(U*r^2*w)) (B*(U*s^2*z)) (_+_)]
  omega

theorem add {r s U : Nat} {c : Law} (p : 0 < r) (a : Margin r U c) (b : Margin s U c) :
    Margin (r+s) U c := by
  obtain ⟨d,e,dp,de,x⟩ := a
  obtain ⟨t,g,tp,tg,y⟩ := b
  refine ⟨mix r s d t,blend e g,?_,safe de tg,?_⟩
  · rw [mass_mix]
    exact Nat.mul_pos (by omega) (Nat.mul_pos dp tp)
  rw [mass_mix,miss_mix]
  exact linear x y

def Seed (r : Nat) (c : Law) : Prop :=
  ∃ d e, 0 < mass d ∧ Safe (r+1) e ∧ Wins (r+1) d c e

theorem seed_extend {r : Nat} {c : Law} (h : 4 ≤ r) (a : Seed r c) :
    Seed (r+2) c := by
  obtain ⟨d,e,dp,de,w⟩ := a
  refine ⟨grow r d,enlarge e,?_,Extension.safe de,?_⟩
  · rw [mass_grow]
    exact Nat.mul_pos (by omega) dp
  apply (wins_iff (k:=r+2+1) (by omega) _ _ _).mpr
  rw [miss_grow,mass_grow,Nat.mul_pow,Nat.mul_assoc ((r+2)^3)]
  exact propagate (by omega : 0 < r) ((wins_iff (k:=r+1) (by omega) _ _ _).mp w)

theorem bound {r : Nat} {c : Law} (h : 4 ≤ r) (a : Seed r c) :
    ∃ N : Nat, ∀ U : Nat, N ≤ U → Margin r U c := by
  obtain ⟨d,e,dp,de,w⟩ := a
  refine ⟨mass d^3 * mass c^3,fun U le => ⟨d,e,dp,de,?_⟩⟩
  have w' : r^2*miss d c e + 1 ≤ 4*(mass d^3 * mass c^3) :=
    (wins_iff (k:=r+1) (by omega) _ _ _).mp w
  have t := Nat.mul_le_mul_left U w'
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc U (r^2),Nat.mul_left_comm U 4] at t
  rw [Nat.mul_assoc 4 U]
  exact Nat.le_trans (Nat.add_le_add_left le _) t

theorem all {U : Nat} {c : Law} (h4 : Margin 4 U c) (h5 : Margin 5 U c)
    (h6 : Margin 6 U c) (h7 : Margin 7 U c) : ∀ r : Nat, 4 ≤ r → Margin r U c := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr
    by_cases h8 : 8 ≤ r
    · have step := add (by decide : 0 < 4) h4 (ih (r-4) (by omega) (by omega))
      rw [show 4+(r-4) = r from by omega] at step
      exact step
    have opt : r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases opt with rfl|rfl|rfl|rfl
    · exact h4
    · exact h5
    · exact h6
    exact h7

theorem uniform {c : Law} (f : Seed 4 c) (g : Seed 5 c) :
    ∃ U : Nat, 0 < U ∧ ∀ r : Nat, 4 ≤ r → Margin r U c := by
  obtain ⟨a,ha⟩ := bound (by decide) f
  obtain ⟨b,hb⟩ := bound (by decide) g
  obtain ⟨l,hl⟩ := bound (by decide) (seed_extend (by decide) f)
  obtain ⟨m,hm⟩ := bound (by decide) (seed_extend (by decide) g)
  let U := a+b+l+m+1
  have h4 := ha U (by unfold U; omega)
  have h5 := hb U (by unfold U; omega)
  have h6 := hl U (by unfold U; omega)
  have h7 := hm U (by unfold U; omega)
  exact ⟨U,by unfold U; omega,all h4 h5 h6 h7⟩

theorem slope {r U W S V : Nat} (h : 4 ≤ r) (total : S + W = V)
    (p : U*r^2*W + V ≤ 4*U*V) : (U*r^2 - 4*U + 1)*V ≤ U*r^2*S := by
  have le : 4*U ≤ U*r^2 := by
    rw [Nat.mul_comm 4 U, Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega : 2 ≤ r) (by omega : 2 ≤ r))
  have e := congrArg (fun a => a*V) (Nat.sub_add_cancel le)
  rw [Nat.add_mul] at e
  have q := congrArg (fun a => U*r^2*a) total
  rw [Nat.mul_add] at q
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem attain {d c : Law} {e : Rule} {k : Nat} (dp : 0 < mass d) (cp : 0 < mass c)
    (s : Safe k e) (n : Nat) :
    ∃ g : Graph, Free n k g ∧
      score d c e * (triples n).length ≤ (mass d^3*mass c^3) * edges n g := by
  let ps := (triples n).flatMap Averaging.keys
  have pos (p : Averaging.Key) : 0 < mass (Averaging.labels d c p) := by
    unfold Averaging.labels
    split
    · exact dp
    · exact cp
  obtain ⟨z,hz⟩ := Averaging.at_least (Averaging.labels d c) pos ps
    (Averaging.tally e (triples n))
  refine ⟨Averaging.graph e z,Averaging.graph_free s n z,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Averaging.volume_pos (Averaging.labels d c) pos ps)
  rw [show Averaging.volume (Averaging.labels d c) ps *
      (score d c e * (triples n).length) =
        Averaging.integrate (Averaging.labels d c) ps (Averaging.tally e (triples n)) *
          (mass d^3 * mass c^3) from (Averaging.expected d c e n (triples n) (fun _ h => h)).symm]
  refine Nat.le_trans (Nat.mul_le_mul_right _ hz) ?_
  change _ ≤ Averaging.volume (Averaging.labels d c) ps *
    ((mass d ^ 3 * mass c ^ 3) * Averaging.tally e (triples n) z)
  exact Nat.le_of_eq (by ac_rfl)

end Join

/-- One denominator U works simultaneously for all clique orders k ≥ 5
and all graph orders n. The density is at least 1 - (4 - 1/U)/(k - 1)^2
whenever there is a triple. -/
def UniformDensity (U : Nat) : Prop :=
  ∀ k : Nat, 5 ≤ k → ∀ n : Nat, ∃ g : Graph, Free n k g ∧
    (U*(k-1)^2 - 4*U + 1)*(triples n).length ≤ U*(k-1)^2 * edges n g

theorem uniform_of_margins {U : Nat} {c : Law} (cp : 0 < mass c)
    (m : ∀ r : Nat, 4 ≤ r → Join.Margin r U c) : UniformDensity U := by
  intro k hk n
  obtain ⟨d,e,dp,s,h⟩ := m (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at s
  obtain ⟨g,free,w⟩ := Join.attain dp cp s n
  refine ⟨g,free,?_⟩
  have t := Join.slope (r:=k-1) (by omega) (Extension.total d c e) h
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos dp (n:=3)) (Nat.pow_pos cp (n:=3)))
  calc
    _ = (U*(k-1)^2 - 4*U + 1) * (mass d^3 * mass c^3) * (triples n).length := by ac_rfl
    _ ≤ U*(k-1)^2 * score d c e * (triples n).length := Nat.mul_le_mul_right _ t
    _ = U*(k-1)^2 * (score d c e * (triples n).length) := by ac_rfl
    _ ≤ U*(k-1)^2 * ((mass d^3 * mass c^3) * edges n g) := Nat.mul_le_mul_left _ w
    _ = _ := by ac_rfl

/-- Any two winning seeds with the same coin law give a uniform improvement. -/
theorem uniform_from_wins {d t c : Law} {e g : Rule}
    (dp : 0 < mass d) (tp : 0 < mass t) (cp : 0 < mass c)
    (es : Safe 5 e) (gs : Safe 6 g)
    (ew : Wins 5 d c e) (gw : Wins 6 t c g) :
    ∃ U : Nat, 0 < U ∧ UniformDensity U := by
  obtain ⟨U,p,h⟩ := Join.uniform (c:=c) ⟨d,e,dp,es,ew⟩ ⟨t,g,tp,gs,gw⟩
  exact ⟨U,p,uniform_of_margins cp h⟩


namespace Join
open Extension

theorem miss_eq (d c : Law) (e : Rule) :
    miss d c e = mass d^3 * mass c^3 - score d c e := by
  rw [← total, Nat.add_sub_cancel_left]

/-- The same numerical margin is valid for all four starting values. -/
theorem explicit_margins : ∀ r : Nat, 4 ≤ r → Margin r (8*10^21) coins := by
  apply all
  · refine ⟨d5,five,by decide,safe5,?_⟩
    rw [miss_eq, Scores.count5]
    decide +kernel
  · refine ⟨d6,six,by decide,safe6,?_⟩
    rw [miss_eq, Scores.count6]
    decide +kernel
  · refine ⟨grow 4 d5,enlarge five,?_,Extension.safe safe5,?_⟩
    · rw [mass_grow]
      decide +kernel
    rw [mass_grow, miss_grow, miss_eq, Scores.count5]
    decide +kernel
  · refine ⟨grow 5 d6,enlarge six,?_,Extension.safe safe6,?_⟩
    · rw [mass_grow]
      decide +kernel
    rw [mass_grow, miss_grow, miss_eq, Scores.count6]
    decide +kernel

end Join

/-- For each k ≥ 5 and each n there is a K_k-free 3-graph with at least
(1 - (4 - 1/(8·10²¹))/(k-1)²) times the number of possible triples. -/
theorem uniform_explicit : UniformDensity (8*10^21) :=
  uniform_of_margins (by decide : 0 < mass coins) Join.explicit_margins


end MZ

namespace MZ
private theorem allT (x : List Nat) : x.filter (fun _ => true) = x := by induction x <;> simp_all
private theorem allF (x : List Nat) : x.filter (fun _ => false) = [] := by induction x <;> simp_all
def pairs (n : Nat) : Nat :=
  ((List.range n).map (fun i => ((List.range n).filter (fun j => i < j)).length)).sum

theorem psucc (n : Nat) : pairs (n+1) = n + pairs n := by
  simp [allT,pairs,List.range_succ_eq_map,List.filter_map,Function.comp_def]

theorem tsucc (n : Nat) : (triples (n+1)).length = pairs n + (triples n).length := by
  simp [allF,triples,pairs,List.length_flatMap,List.range_succ_eq_map,List.filter_map,Function.comp_def]

theorem pair_count (n : Nat) : 2 * pairs n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psucc, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.succ_sub_one]
      grind

theorem triple_count (n : Nat) : 6 * (triples n).length = n * (n-1) * (n-2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tsucc,Nat.mul_add,ih,show 6*pairs n = 3*(2*pairs n) by omega,pair_count]
    match n with
    | 0 => rfl
    | 1 => rfl
    | m+2 =>
      simp only [Nat.succ_sub_one,Nat.add_sub_cancel]
      grind

/-- Uniform finite lower bound with the explicit number of possible triples. -/
theorem ma_zhao_explicit (k n : Nat) (hk : 5 ≤ k) :
    ∃ g : Graph, Free n k g ∧
      (8*10^21*(k-1)^2 - 4*(8*10^21) + 1) * (n*(n-1)*(n-2)) ≤
      6 * (8*10^21*(k-1)^2) * edges n g := by
  obtain ⟨g,free,h⟩ := uniform_explicit k hk n
  refine ⟨g,free,?_⟩
  rw [← triple_count]
  calc
    _ = 6*((8*10^21*(k-1)^2 - 4*(8*10^21) + 1) * (triples n).length) := Nat.mul_left_comm _ _ _
    _ ≤ _ := by rw [Nat.mul_assoc 6 (8*10^21*(k-1)^2)]; exact Nat.mul_le_mul_left _ h
end MZ

#print axioms MZ.ma_zhao
#print axioms MZ.uniform_explicit
#print axioms MZ.triple_count
#print axioms MZ.ma_zhao_explicit
