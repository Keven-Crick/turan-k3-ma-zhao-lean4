module
public import Init
public section

/-!
# A uniform improvement over Turán's proposed density for complete 3-graphs

Based on Ma and Zhao, arXiv:2612.29241v1. The palette is theirs. The weights,
integer counting argument, conditional expectation construction and recurrence
are specified in this file. The final theorem only uses natural numbers, lists
and a symmetric Boolean function. No analysis and no asymptotic error terms.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000
namespace MZ


/- Finite obstruction by recursive restriction -/

abbrev Rule (A : Type) := A → A → A → Bool → Bool → Bool → Bool
abbrev Link (A : Type) := A → A → Bool → Bool
def extend {A : Type} (p : A → Nat) (l : List A) (r : Link A) (x : A) :=
  l.flatMap fun y => [false,true].filterMap fun b =>
    if p x ≤ p y ∧ r x y b then some (y,b) else none

def shrink {A : Type} (r : Link A) (e : Rule A) (x : A) : Link (A × Bool) :=
  fun y z b => r y.1 z.1 b && !e x y.1 z.1 y.2 z.2 b

def liftE {A : Type} (e : Rule A) : Rule (A × Bool) := fun x y z => e x.1 y.1 z.1

def block : Nat → {A : Type} → (A → Nat) → List A → Link A → Rule A → Bool
  | 0, _, _, _, _, _ => false
  | 1, _, _, l, _, _ => l.isEmpty
  | n+2, _, p, l, r, e =>
    l.all fun x => block (n+1) (fun y => p y.1) (extend p l r x) (shrink r e x) (liftE e)

def avoids {A : Type} (e : Rule A) (f : Nat → A) (g : Nat → Nat → Bool) (l : List Nat) :=
  ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, i ≠ j → i ≠ k → j ≠ k →
    e (f i) (f j) (f k) (g i j) (g i k) (g j k) = false

theorem bounded {n : Nat} {A : Type} {p : A → Nat} {l : List A} {r : Link A} {e : Rule A}
    (test : block n p l r e = true)
    (f : Nat → A) (g : Nat → Nat → Bool) (s : List Nat)
    (hl : ∀ i ∈ s, f i ∈ l)
    (hr : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r (f i) (f j) (g i j))
    (hs : s.Pairwise fun i j => p (f i) ≤ p (f j))
    (hd : s.Nodup) (ha : avoids e f g s) : s.length < n := by
  induction n generalizing A s with
  | zero => simp [block] at test
  | succ n ih =>
    cases s with
    | nil => simp
    | cons i s =>
      have hi := hl i (by simp)
      cases n with
      | zero => simp [block] at test; subst l; simp at hi
      | succ n =>
        rw [block, List.all_eq_true] at test
        obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
        obtain ⟨hs1, hs2⟩ := List.pairwise_cons.mp hs
        have ins : ∀ j ∈ s, j ∈ i :: s := by intro j hj; exact List.mem_cons_of_mem _ hj
        have ne : ∀ j ∈ s, i ≠ j := by intro j hj he; subst j; contradiction
        rw [List.length_cons, Nat.succ_lt_succ_iff]
        apply ih (test _ hi) (fun j => (f j, g i j)) s _ _ hs2 hd
        · intro a ha' b hb c hc
          exact ha a (ins a ha') b (ins b hb) c (ins c hc)
        · intro j hj
          simp only [extend, List.mem_flatMap, List.mem_filterMap]
          exact ⟨f j, hl j (ins j hj), g i j, by cases g i j <;> simp,
            ite_eq_left ⟨hs1 j hj, hr i (by simp) j (ins j hj) (ne j hj)⟩⟩
        · intro a h1 b h2 hab
          exact Bool.and_eq_true_iff.mpr ⟨hr a (ins a h1) b (ins b h2) hab,
            by simpa using (ha i (by simp) a (ins a h1) b (ins b h2) (ne a h1) (ne b h2) hab)⟩

/- The Ma–Zhao palette -/

-- Types 0..12 live in V. Added types 13,14,15 are B,D,E.
def inC (x : Nat) := x == 0 || x == 3 || x == 4

-- true means a missing triple.
def miss : Rule Nat := fun x y z a b c =>
  if x < 13 && y < 13 && z < 13 then
    (a == b && b == c) && !(x < 3 && y < 3 && z < 3 && x != y && y != z && x != z)
  else
    let arrow := fun (i j k : Nat) (red : Bool) =>
      if i < 13 && j < 13 then
        inC i == inC j && (if inC i == red then k == 13 else k == 14)
      else
        i == j && (i == k || (i == 13 && inC k) || (i == 14 && k == 15) ||
          (i == 15 && k < 13 && !inC k))
    arrow x y z a || arrow x z y b || arrow y z x c

def kind (x y : Nat) := (3191570117910312437602838796073022944639317401371996018583523045763425658026278179240954449859656307741811092804841439143216110541649656592896344170040478437343249807732184960276103753 >>> (3*(16*x+y))) % 8
def possible : Link Nat := fun x y b =>
  if x < 13 && y < 13 then kind x y ≥ 2 || (kind x y == 1) == b else !b

theorem test5 : block 5 id (List.range 13) possible miss = true := by decide +kernel
theorem test6 : block 6 id (List.range 16) possible miss = true := by decide +kernel

/- Integer conditional expectations -/

section

abbrev Dist (A : Type) := List (A × Nat)

def av {A : Type} (d : Dist A) (h : A → Nat) : Nat :=
  match d with
  | [] => 0
  | (a,w) :: s => w * h a + av s h

def mass {A : Type} (d : Dist A) := av d fun _ => 1

variable {A B X T : Type}

theorem av_add (d : Dist A) (f h : A → Nat) :
    (av d fun a => f a + h a) = av d f + av d h := by
  induction d with
  | nil => rfl
  | cons a l ih => simp only [av,ih,Nat.mul_add]; omega

theorem av_mul (d : Dist A) (c : Nat) (f : A → Nat) :
    (av d fun a => c * f a) = c * av d f := by
  induction d with
  | nil => simp [av]
  | cons a l ih => simp only [av,ih]; grind

theorem av_const (d : Dist A) (c : Nat) : (av d fun _ => c) = mass d * c := by
  induction d with
  | nil => simp [mass,av]
  | cons a l ih => unfold mass at *; simp only [av,ih]; grind

theorem flip (d : Dist A) (u : Dist B) (h : A → B → Nat) :
    (av d fun a => av u (h a)) = av u fun b => av d fun a => h a b := by
  induction d with
  | nil => simp [av,av_const]
  | cons a l ih => simp only [av,ih,av_add,av_mul]

theorem chooseLow (d : Dist A) (pos : mass d > 0) (h : A → Nat) (k : Nat)
    (he : av d h ≤ mass d * k) : ∃ a w, (a,w) ∈ d ∧ 0 < w ∧ h a ≤ k := by
  apply Classical.byContradiction
  intro no
  have low : mass d * (k+1) ≤ av d h := by
    clear pos he
    induction d with
    | nil => simp [mass,av]
    | cons p l ih =>
      obtain ⟨a,w⟩ := p
      have hl := ih (fun ⟨x,b,hx,hb,hc⟩ => no ⟨x,b,List.mem_cons_of_mem _ hx,hb,hc⟩)
      have hw : w * (k+1) ≤ w * h a := by
        by_cases h0 : w = 0
        · simp [h0]
        · apply Nat.mul_le_mul_left
          exact Nat.lt_of_not_ge (fun ha => no ⟨a,w,by simp,by omega,ha⟩)
      simp only [mass,av,Nat.mul_one,Nat.add_mul] at *
      exact Nat.add_le_add hw hl
  rw [Nat.mul_succ] at low
  omega

abbrev Tri (A : Type) := A × A × A
def distinct (x : Tri X) := x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2
def total (l : List T) (h : T → Nat) := (l.map h).sum

theorem av_total (d : Dist A) (l : List T) (h : A → T → Nat) :
    (av d fun a => total l (h a)) = total l fun t => av d fun a => h a t := by
  induction l with
  | nil => simp [total,av_const]
  | cons t l ih => simp only [total,List.map_cons,List.sum_cons,av_add] at *; rw [ih]

theorem total_const (l : List T) (c : Nat) : (total l fun _ => c) = l.length * c := by
  induction l <;> simp_all [total,Nat.succ_mul,Nat.add_comm]

theorem total_mul (l : List T) (c : Nat) (h : T → Nat) :
    (total l fun t => c * h t) = c * total l h := by
  induction l <;> simp_all [total,Nat.mul_add]

theorem total_congr {l : List T} {f g : T → Nat} (he : ∀ t ∈ l, f t = g t) :
    total l f = total l g := congrArg List.sum (List.map_congr_left he)

def cube (d : X → Dist A) (v : Tri X) (h : A → A → A → Nat) :=
  av (d v.1) fun a => av (d v.2.1) fun b => av (d v.2.2) (h a b)

variable [DecidableEq X]

def pin (d : X → Dist A) (m : Nat) (x : X) (a : A) (y : X) : Dist A :=
  if y = x then [(a,m)] else d y

theorem av_pin (d : X → Dist A) (m : Nat) (x : X) (v : Tri X) (h : A → A → A → Nat)
    (hm : mass (d x) = m) (hv : distinct v) :
    (av (d x) fun a => cube (pin d m x a) v h) = m * cube d v h := by
  obtain ⟨i,j,k⟩ := v
  change i ≠ j ∧ i ≠ k ∧ j ≠ k at hv
  by_cases hi : i = x
  · subst i
    simp only [cube,pin,ite_true,ite_eq_right hv.1.symm,ite_eq_right hv.2.1.symm,av,Nat.add_zero,av_mul]
  by_cases hj : j = x
  · subst j
    simp only [cube,pin,ite_true,ite_eq_right hi,ite_eq_right hv.2.2.symm,av,Nat.add_zero,av_mul]
    rw [flip]
  by_cases hk : k = x
  · subst k
    simp only [cube,pin,ite_true,ite_eq_right hi,ite_eq_right hj,av,Nat.add_zero,av_mul]
    rw [flip]
    congr 1
    apply congrArg (av (d i))
    funext a
    rw [flip]
  simp only [cube,pin,ite_eq_right hi,ite_eq_right hj,ite_eq_right hk,av_const,hm]

def freeze (d : X → Dist A) (m : Nat) (l : List X) (f : X → A) (x : X) :=
  if x ∈ l then [(f x,m)] else d x

def score (l : List T) (v : T → Tri X) (h : T → A → A → A → Nat) (d : X → Dist A) :=
  total l fun t => cube d (v t) (h t)

theorem roundAux (d : X → Dist A) (m : Nat) (mp : m > 0)
    (hm : ∀ x, mass (d x) = m)
    (l : List T) (v : T → Tri X) (h : T → A → A → A → Nat)
    (hv : ∀ t ∈ l, distinct (v t)) (s : List X) :
    ∃ f : X → A, (∀ x, ∃ w, (f x,w) ∈ d x ∧ 0 < w) ∧
      score l v h (freeze d m s f) ≤ score l v h d := by
  induction s with
  | nil =>
    have ex (x : X) := chooseLow (d x) (by rw [hm]; exact mp) (fun _ => 0) 0
      (by simp [av_const])
    let f := fun x => Classical.choose (ex x)
    refine ⟨f, ?_, ?_⟩
    · intro x
      obtain ⟨w,hw,hp,_⟩ := Classical.choose_spec (ex x)
      exact ⟨w,hw,hp⟩
    · exact Nat.le_refl _
  | cons x s ih =>
    obtain ⟨f,hf,hcost⟩ := ih
    by_cases hx : x ∈ s
    · refine ⟨f,hf,?_⟩
      have eq : freeze d m (x::s) f = freeze d m s f := by
        funext y
        simp only [freeze,List.mem_cons]
        by_cases hy : y = x
        · subst y; simp [hx]
        · simp [hy]
      rw [eq]; exact hcost
    let u := freeze d m s f
    have xu : u x = d x := by simp [u,freeze,hx]
    have mu : mass (u x) = m := by rw [xu,hm]
    have step : (av (u x) fun a => score l v h (pin u m x a)) ≤
        mass (u x) * score l v h u := by
      unfold score
      rw [av_total,mu,← total_mul]
      exact Nat.le_of_eq (total_congr (fun t ht => av_pin u m x _ _ mu (hv t ht)))
    obtain ⟨a,w,ha,hp,hh⟩ := chooseLow (u x) (by omega) _ _ step
    rw [xu] at ha
    let g := fun y => if y = x then a else f y
    refine ⟨g, ?_, ?_⟩
    · intro y
      by_cases hy : y = x
      · subst y; exact ⟨w,by simpa [g] using ha,hp⟩
      · simpa [g,hy] using hf y
    · have eq : freeze d m (x::s) g = pin u m x a := by
        funext y
        by_cases hy : y = x <;> simp [u,pin,freeze,g,hy]
      rw [eq]; exact Nat.le_trans hh hcost

theorem rounding (d : X → Dist A) (m : Nat) (mp : m > 0)
    (hm : ∀ x, mass (d x) = m)
    (l : List T) (v : T → Tri X) (h : T → A → A → A → Nat)
    (hv : ∀ t ∈ l, distinct (v t)) :
    ∃ f : X → A, (∀ x, ∃ w, (f x,w) ∈ d x ∧ 0 < w) ∧
      m^3 * (total l fun t => h t (f (v t).1) (f (v t).2.1) (f (v t).2.2)) ≤
        score l v h d := by
  let s := l.flatMap fun t => [(v t).1,(v t).2.1,(v t).2.2]
  obtain ⟨f,hf,hc⟩ := roundAux d m mp hm l v h hv s
  refine ⟨f,hf,Nat.le_trans (Nat.le_of_eq ?_) hc⟩
  rw [← total_mul]
  apply total_congr
  intro t ht
  have inc (z : X) (hz : z ∈ [(v t).1,(v t).2.1,(v t).2.2]) : z ∈ s :=
    List.mem_flatMap.mpr ⟨t,ht,hz⟩
  simp only [cube,freeze,ite_eq_left (inc (v t).1 (by simp)),ite_eq_left (inc (v t).2.1 (by simp)),
    ite_eq_left (inc (v t).2.2 (by simp)),av,Nat.add_zero]
  grind

end

/- Combining graphs on disjoint parts -/

-- H records the triples omitted from the desired graph.
abbrev Graph := Nat → Nat → Nat → Bool
def symm (H : Graph) := ∀ i j k, H i j k = H j i k ∧ H i j k = H i k j
def clearSet (H : Graph) (s : List Nat) :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k → H i j k = false
def cap (H : Graph) (r : Nat) := ∀ s : List Nat, s.Nodup → clearSet H s → s.length ≤ r

def count (l : List (Tri Nat)) (H : Graph) :=
  total l fun t => (H t.1 t.2.1 t.2.2).toNat

def D : Nat := 1000000000000000000

def Good (r budget : Nat) := ∀ l : List (Tri Nat), (∀ t ∈ l, distinct t) →
    ∃ H, symm H ∧ cap H r ∧ D * r^3 * count l H ≤ budget * l.length

def combine (F G : Graph) (f : Nat → Bool) : Graph := fun i j k =>
  if f i && f j && f k then F i j k
  else if !f i && !f j && !f k then G i j k else false

theorem filter_sum (s : List Nat) (f : Nat → Bool) :
    s.length = (s.filter f).length + (s.filter fun i => !f i).length := by
  induction s with
  | nil => rfl
  | cons i s ih => cases hi : f i <;> simp only [List.filter_cons,hi,Bool.not_true,
      Bool.not_false,ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> omega

theorem joinGood {r s a b : Nat} (pr : 0 < r) (A : Good r a) (B : Good s b) :
    Good (r+s) (a+b) := by
  intro l hl
  obtain ⟨F,sF,cF,hF⟩ := A l hl
  obtain ⟨G,sG,cG,hG⟩ := B l hl
  let d : Nat → Dist Bool := fun _ => [(true,r),(false,s)]
  let h := fun (t : Tri Nat) (i j k : Bool) =>
    if i && j && k then (F t.1 t.2.1 t.2.2).toNat
    else if !i && !j && !k then (G t.1 t.2.1 t.2.2).toNat else 0
  obtain ⟨f,_,hf⟩ := rounding d (r+s) (by omega) (by simp [d,mass,av]) l id h hl
  refine ⟨combine F G f, ?_, ?_, ?_⟩
  · intro i j k
    obtain ⟨h1,h2⟩ := sF i j k
    obtain ⟨h3,h4⟩ := sG i j k
    cases hi : f i <;> cases hj : f j <;> cases hk : f k <;>
      simp [combine,hi,hj,hk,← h1,← h2,← h3,← h4]
  · intro v hn hc
    have p : (v.filter f).length ≤ r := by
      apply cF _ (List.Nodup.sublist List.filter_sublist hn)
      intro i hi j hj k hk
      simp only [List.mem_filter] at hi hj hk
      simpa [combine,hi.2,hj.2,hk.2] using hc i hi.1 j hj.1 k hk.1
    have q : (v.filter fun x => !f x).length ≤ s := by
      apply cG _ (List.Nodup.sublist List.filter_sublist hn)
      intro i hi j hj k hk
      simp [List.mem_filter] at hi hj hk
      simpa [combine,hi.2,hj.2,hk.2] using hc i hi.1 j hj.1 k hk.1
    rw [filter_sum v f]
    exact Nat.add_le_add p q
  · have hh : score l id h d = r^3 * count l F + s^3 * count l G := by
      unfold score count
      clear hf hF hG hl
      induction l with
      | nil => simp [total]
      | cons t l ih =>
        simp only [total,List.map_cons,List.sum_cons] at *
        rw [ih]
        simp [cube,h,d,av]
        grind
    rw [hh] at hf
    have eq : count l (combine F G f) =
        total l (fun t => h t (f t.1) (f t.2.1) (f t.2.2)) := by
      apply total_congr
      intro t _
      simp only [combine,h]
      split
      · rfl
      · split <;> rfl
    rw [eq,Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left D hf)
    rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc,Nat.add_mul]
    exact Nat.add_le_add hF hG

theorem goodTwo : Good 2 (8*D) := by
  intro l hl
  refine ⟨fun _ _ _ => true,by simp [symm],?_,?_⟩
  · rintro (_|⟨i,(_|⟨j,(_|⟨k,l⟩)⟩)⟩) hn hc
    · decide
    · simp
    · simp
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    have := hc i (by simp) j (by simp) k (by simp) hn.1.1 hn.1.2.1 hn.2.1.1
    contradiction
  · simp only [count,Bool.toNat_true,total_const,Nat.mul_one]
    exact Nat.le_refl _

/- A rational choice of weights -/

def weights : Dist Nat :=
  [(0,107585),(1,277044),(2,277044),(3,49997161301),(4,2731114),(5,2731354),
   (6,49991127618),(7,687545),(8,885230),(9,1220695),(10,687545),(11,885230),(12,1220695)]

def plus3 : Dist Nat := weights ++ [(13,50000000000),(14,50000000000),(15,50000000000)]
def M : Nat := 10000000

def tint (x y : Nat) : Dist Bool :=
  let t := if x < 13 && y < 13 then kind (min x y) (max x y) else 0
  if t == 1 then [(true,M)]
  else if t == 2 then [(true,9998247),(false,1753)]
  else if t == 4 then [(true,8354400),(false,1645600)]
  else [(false,M)]

theorem tint_comm (x y : Nat) : tint x y = tint y x := by
  unfold tint
  rw [Bool.and_comm,Nat.min_comm x y,Nat.max_comm x y]

theorem tint_mass (x y : Nat) : mass (tint x y) = M := by
  unfold tint
  dsimp only
  repeat' first | rfl | split

theorem tint_valid : (List.range 16).all (fun i => (List.range 16).all fun j =>
    (tint i j).all fun p => possible i j p.1) = true := by decide +kernel

def localCost (x y z : Nat) :=
  av (tint x y) fun a => av (tint x z) fun b => av (tint y z) fun c => (miss x y z a b c).toNat

def volume (d : Dist Nat) :=
  av d fun x => av d fun y => av d fun z => localCost x y z

theorem vol5 : volume weights =
    249999999999999994268508692389041795524005984900000000 := by decide +kernel
theorem vol6 : volume plus3 =
    2499999999999999994268508692389041795524005984900000000 := by decide +kernel

/- The two base cases and induction -/

def arr (i j k : Nat) (red : Bool) :=
  if i < 13 && j < 13 then
    inC i == inC j && (if inC i == red then k == 13 else k == 14)
  else
    i == j && (i == k || (i == 13 && inC k) || (i == 14 && k == 15) ||
      (i == 15 && k < 13 && !inC k))

theorem arr_swap (i j k : Nat) (r : Bool) : arr i j k r = arr j i k r := by
  unfold arr
  by_cases h : i = j
  · subst j; rfl
  rw [Bool.and_comm (decide (j < 13)) (decide (i < 13))]
  have e : (i == j) = false := by simp [h]
  have ee : (j == i) = false := by simp [Ne.symm h]
  cases hi : inC i <;> cases hj : inC j <;> simp [e,ee]

def special (x y z : Nat) := x < 3 && y < 3 && z < 3 && x != y && y != z && x != z
def mono (a b c : Bool) := a == b && b == c
theorem miss_def (x y z : Nat) (a b c : Bool) : miss x y z a b c =
    if x < 13 && y < 13 && z < 13 then mono a b c && !(special x y z)
    else arr x y z a || arr x z y b || arr y z x c := by rfl

theorem swapRule (x y z : Nat) (a b c : Bool) :
    miss x y z a b c = miss y x z a c b ∧ miss x y z a b c = miss x z y b a c := by
  have m : mono a b c = mono a c b ∧ mono a b c = mono b a c := by
    cases a <;> cases b <;> cases c <;> decide
  have sp : special x y z = special y x z ∧ special x y z = special x z y := by
    unfold special
    grind
  simp only [miss_def,arr_swap y x z a,arr_swap z y x c,← m.1,← m.2,← sp.1,← sp.2,
    Bool.or_assoc,Bool.or_comm,Bool.or_left_comm,Bool.and_assoc,Bool.and_comm,Bool.and_left_comm,and_self]
def key (i j : Nat) := (min i j,max i j)
theorem key_symm (i j : Nat) : key i j = key j i := by
  simp only [key,Nat.min_comm i j,Nat.max_comm i j]

def keys (t : Tri Nat) :=
  (key t.1 t.2.1,key t.1 t.2.2,key t.2.1 t.2.2)
theorem keys_ok (t : Tri Nat) (h : distinct t) : distinct (keys t) := by
  obtain ⟨i,j,k⟩ := t
  simp only [distinct,key,keys,ne_eq,Prod.mk.injEq] at *
  omega

def makeH (f : Nat → Nat) (g : Nat × Nat → Bool) : Graph :=
  fun i j k => miss (f i) (f j) (f k) (g (key i j)) (g (key i k)) (g (key j k))

theorem make_symm (f : Nat → Nat) (g : Nat × Nat → Bool) : symm (makeH f g) := by
  intro i j k
  unfold makeH
  rw [key_symm j i,key_symm k j]
  exact swapRule ..

def colors (f : Nat → Nat) (p : Nat × Nat) := tint (f p.1) (f p.2)

theorem at_key (f : Nat → Nat) (i j : Nat) : colors f (key i j) = tint (f i) (f j) := by
  by_cases h : i ≤ j
  · simp [colors,key,Nat.min_eq_left h,Nat.max_eq_right h]
  · have q : j ≤ i := by omega
    simp [colors,key,Nat.min_eq_right q,Nat.max_eq_left q,tint_comm (f j) (f i)]

theorem make_cap {f : Nat → Nat} {g : Nat × Nat → Bool} {r size : Nat}
    (hs : size ≤ 16) (test : block (r+1) id (List.range size) possible miss = true)
    (hf : ∀ i, f i ∈ List.range size)
    (hg : ∀ p, ∃ w, (g p,w) ∈ colors f p ∧ 0 < w) : cap (makeH f g) r := by
  intro l hn he
  let cmp := fun i j => decide (f i ≤ f j)
  have perm := List.mergeSort_perm l cmp
  have sorted : (l.mergeSort cmp).Pairwise fun i j => f i ≤ f j := by
    have tr : ∀ i j k, cmp i j → cmp j k → cmp i k := by
      simp [cmp]; intros; omega
    have tot : ∀ i j, (cmp i j || cmp j i) = true := by
      simp [cmp]; intros; omega
    exact (List.pairwise_mergeSort tr tot l).imp (fun h => of_decide_eq_true h)
  have ht (i : Nat) : f i ∈ List.range 16 := List.mem_range.mpr
    (Nat.lt_of_lt_of_le (List.mem_range.mp (hf i)) hs)
  rw [← perm.length_eq]
  apply Nat.le_of_lt_succ
  apply bounded test f (fun i j => g (key i j)) _ (fun i _ => hf i) _ sorted (perm.symm.nodup hn)
  · intro i hi j hj k hk
    exact he i (perm.mem_iff.mp hi) j (perm.mem_iff.mp hj) k (perm.mem_iff.mp hk)
  · intro i _ j _ _
    obtain ⟨w,hw,_⟩ := hg (key i j)
    rw [at_key] at hw
    have tv := List.all_eq_true.mp (List.all_eq_true.mp tint_valid _ (ht i)) _ (ht j)
    exact List.all_eq_true.mp tv _ hw

theorem rawBase {r size : Nat} {d : Dist Nat} (hs : size ≤ 16)
    (test : block (r+1) id (List.range size) possible miss = true)
    (hm : mass d > 0) (hd : d.all (fun p => p.1 < size) = true)
    (l : List (Tri Nat)) (hl : ∀ t ∈ l, distinct t) :
    ∃ H, symm H ∧ cap H r ∧
      (mass d)^3 * (M^3 * count l H) ≤ l.length * volume d := by
  obtain ⟨f,hf,cf⟩ := rounding (fun _ => d) (mass d) hm (fun _ => rfl)
    l id (fun _ => localCost) hl
  have hr (i : Nat) : f i ∈ List.range size := by
    obtain ⟨w,hw,_⟩ := hf i
    exact List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hd _ hw))
  let h := fun (t : Tri Nat) (a b c : Bool) => (miss (f t.1) (f t.2.1) (f t.2.2) a b c).toNat
  obtain ⟨g,hg,cg⟩ := rounding (colors f) M (by decide) (fun _ => tint_mass ..)
    l keys h (fun t ht => keys_ok t (hl t ht))
  refine ⟨makeH f g,make_symm f g,make_cap hs test hr hg,?_⟩
  have pc : M^3 * count l (makeH f g) ≤ total l
      (fun t => localCost (f t.1) (f t.2.1) (f t.2.2)) := by
    apply Nat.le_trans cg
    apply Nat.le_of_eq
    apply total_congr
    intro t _
    simp only [cube,keys,at_key,localCost,h]
  have vc : (mass d)^3 * (M^3 * count l (makeH f g)) ≤ l.length * volume d := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ pc)
    apply Nat.le_trans cf
    rw [← total_const]
    exact Nat.le_refl _
  exact vc

theorem base {r size b : Nat} {d : Dist Nat} (hs : size ≤ 16)
    (test : block (r+1) id (List.range size) possible miss = true)
    (hm : mass d > 0) (hd : d.all (fun p => p.1 < size) = true)
    (budget : D * r^3 * volume d ≤ b * ((mass d)^3 * M^3)) : Good r b := by
  intro l hl
  obtain ⟨H,hS,hC,vc⟩ := rawBase hs test hm hd l hl
  refine ⟨H,hS,hC,?_⟩
  have pos : 0 < (mass d)^3 * M^3 := Nat.mul_pos (Nat.pow_pos hm) (by decide)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    _ = D * r^3 * ((mass d)^3 * (M^3 * count l H)) := by ac_rfl
    _ ≤ D * r^3 * (l.length * volume d) := Nat.mul_le_mul_left _ vc
    _ = D * r^3 * volume d * l.length := by ac_rfl
    _ ≤ (b * ((mass d)^3 * M^3)) * l.length := Nat.mul_le_mul_right _ budget
    _ = _ := by ac_rfl

theorem g4 : Good 4 (16*D - 366) := by
  apply base (d := weights) (size := 13) (by decide) test5 (by decide) (by decide)
  rw [vol5]
  decide +kernel

theorem g5 : Good 5 (20*D - 45) := by
  apply base (d := plus3) (size := 16) (by decide) test6 (by decide) (by decide)
  rw [vol6]
  decide +kernel

theorem relax {r a b : Nat} (h : Good r a) (le : a ≤ b) : Good r b := by
  intro l hl
  obtain ⟨H,s,c,k⟩ := h l hl
  exact ⟨H,s,c,Nat.le_trans k (Nat.mul_le_mul_right _ le)⟩

def rate : Nat := 4*D - 6

theorem allGood (r : Nat) (hr : 4 ≤ r) : Good r (rate*r) := by
  by_cases h : r < 8
  · match r with
    | 4 => exact relax g4 (by decide)
    | 5 => exact relax g5 (by decide)
    | 6 => exact relax (joinGood (by decide) g4 goodTwo) (by decide)
    | 7 => exact relax (joinGood (by decide) g5 goodTwo) (by decide)
    | 0 | 1 | 2 | 3 | _+8 => omega
  · have ih := allGood (r-4) (by omega)
    have hj := joinGood (by decide) g4 ih
    rw [show 4 + (r-4) = r by omega] at hj
    apply relax hj
    rw [Nat.mul_sub]
    unfold rate D
    omega
termination_by r

/- Counting ordered distinct triples -/

def triples (n : Nat) : List (Tri Nat) :=
  (List.range n).flatMap fun i =>
    let t := (List.range n).filter (fun j => !(j == i))
    t.flatMap fun j => (t.filter (fun k => !(k == j))).map fun k => (i,j,k)

theorem legal {n : Nat} {t : Tri Nat} (ht : t ∈ triples n) :
    distinct t ∧ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n := by
  obtain ⟨i,j,k⟩ := t
  simp [triples,distinct] at *
  grind

theorem remove_one {l : List Nat} {i : Nat} (hl : l.Nodup) (hi : i ∈ l) :
    (l.filter fun x => !(x == i)).length = l.length - 1 := by
  have e : (l.filter fun x => x == i).length = 1 := by
    rw [← List.countP_eq_length_filter,← List.count_eq_countP,hl.count,ite_eq_left hi]
  have f := filter_sum l (fun x => x == i)
  omega

theorem triples_card (n : Nat) : (triples n).length = n * (n-1) * (n-2) := by
  rw [triples,List.length_flatMap,Nat.mul_assoc]
  have rhs : n * ((n-1)*(n-2)) = total (List.range n) (fun _ => (n-1)*(n-2)) := by
    rw [total_const,List.length_range]
  rw [rhs]
  apply total_congr
  intro i hi
  let t := (List.range n).filter fun j => !(j == i)
  have ht : t.length = n-1 := by
    rw [show t.length = _ from remove_one List.nodup_range hi, List.length_range]
  have hd : t.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have rt : (n-1)*(n-2) = total t (fun _ => n-2) := by rw [total_const,ht]
  rw [List.length_flatMap,rt]
  apply total_congr
  intro j hj
  rw [List.length_map,remove_one hd hj,ht]
  omega

def present (n : Nat) (H : Graph) : Graph := fun i j k =>
  decide (i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k) && !H i j k

theorem complement (n : Nat) (H : Graph) :
    count (triples n) H +
    ((triples n).filter fun t => present n H t.1 t.2.1 t.2.2).length =
    (triples n).length := by
  suffices hh : ∀ l : List (Tri Nat), (∀ t ∈ l, t ∈ triples n) →
      count l H + (l.filter fun t => present n H t.1 t.2.1 t.2.2).length = l.length from
    hh _ (fun _ h => h)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons t l ih =>
    intro h
    have h' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨⟨a,b,c⟩,i,j,k⟩ := legal (h t (by simp))
    simp only [count,total] at *
    cases hs : H t.1 t.2.1 t.2.2 <;>
      simp [present,hs,i,j,k,a,b,c] at h' ⊢ <;> omega

end MZ

open MZ

theorem MZ.asEdges (k n m u : Nat) (hk : 5 ≤ k) (H : Graph)
    (hS : symm H) (hC : cap H (k-1))
    (small : m * count (triples n) H ≤ u * (triples n).length) :
    ∃ E : Nat → Nat → Nat → Bool,
      (∀ i j z, E i j z = E j i z ∧ E i j z = E i z j) ∧
      (∀ i j z, E i j z = true → i < n ∧ j < n ∧ z < n ∧ i ≠ j ∧ i ≠ z ∧ j ≠ z) ∧
      (∀ s : List Nat, s.Nodup → (∀ i ∈ s, i < n) → s.length = k →
        ∃ i ∈ s, ∃ j ∈ s, ∃ z ∈ s, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ E i j z = false) ∧
      (let ordered := (List.range n).flatMap fun i =>
          let t := (List.range n).filter (fun j => !(j == i))
          t.flatMap fun j => (t.filter (fun z => !(z == j))).map fun z => (i,j,z)
       let e := (ordered.filter fun t => E t.1 t.2.1 t.2.2).length
       let N := n * (n-1) * (n-2)
       m * N ≤ m * e + u * N) := by
  let r := k-1
  refine ⟨present n H,?_,?_,?_,?_⟩
  · intro i j z
    obtain ⟨h1,h2⟩ := hS i j z
    unfold present
    rw [← h1,← h2]
    constructor <;> apply congrArg (fun b => b && !H i j z) <;> grind
  · intro i j z he
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
  · intro s hd _hs eq
    apply Classical.byContradiction
    intro no
    have hlen : s.length ≤ r := by
      apply hC s hd
      intro i hi j hj z hz a b c
      cases hh : H i j z with
      | false => rfl
      | true => exact False.elim (no ⟨i,hi,j,hj,z,hz,a,b,c,by simp [present,hh]⟩)
    unfold r at hlen; omega
  · change m * (n*(n-1)*(n-2)) ≤ m * ((triples n).filter fun t =>
      present n H t.1 t.2.1 t.2.2).length + u * (n*(n-1)*(n-2))
    rw [← triples_card]
    conv => lhs; rw [← complement n H]
    rw [Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add (Nat.le_refl _) small

/-- A finite quantitative form of the Ma–Zhao disproof, with a uniform improvement.
    Each unordered edge occurs in six orders. The two transpositions generate S₃.
    All vertices are natural numbers below n. -/
theorem turan_triples (k n : Nat) (hk : 5 ≤ k) :
    ∃ E : Nat → Nat → Nat → Bool,
      (∀ i j z, E i j z = E j i z ∧ E i j z = E i z j) ∧
      (∀ i j z, E i j z = true → i < n ∧ j < n ∧ z < n ∧ i ≠ j ∧ i ≠ z ∧ j ≠ z) ∧
      (∀ s : List Nat, s.Nodup → (∀ i ∈ s, i < n) → s.length = k →
        ∃ i ∈ s, ∃ j ∈ s, ∃ z ∈ s, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ E i j z = false) ∧
      (let ordered := (List.range n).flatMap fun i =>
          let t := (List.range n).filter (fun j => !(j == i))
          t.flatMap fun j => (t.filter (fun z => !(z == j))).map fun z => (i,j,z)
       let e := (ordered.filter fun t => E t.1 t.2.1 t.2.2).length
       let N := n * (n-1) * (n-2)
       let m := 1000000000000000000 * (k-1)^2
       m * N ≤ m * e + 3999999999999999994 * N) := by
  let r := k-1
  have hr : 4 ≤ r := by unfold r; omega
  obtain ⟨H,hS,hC,hB⟩ := allGood r hr (triples n) (fun _ ht => (legal ht).1)
  let m := D*r^2
  have small : m * count (triples n) H ≤ rate * (triples n).length := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
    unfold m
    rw [show r * (D*r^2 * count (triples n) H) = D * r^3 * count (triples n) H by rw [Nat.pow_succ r 2]; ac_rfl,
        ← Nat.mul_assoc, Nat.mul_comm r rate]
    exact hB
  exact MZ.asEdges k n m rate hk H hS hC small

/-- The sharper rational bound from the 13-type construction for k = 5. -/
theorem turan_five (n : Nat) :
    ∃ E : Nat → Nat → Nat → Bool,
      (∀ i j z, E i j z = E j i z ∧ E i j z = E i z j) ∧
      (∀ i j z, E i j z = true → i < n ∧ j < n ∧ z < n ∧ i ≠ j ∧ i ≠ z ∧ j ≠ z) ∧
      (∀ s : List Nat, s.Nodup → (∀ i ∈ s, i < n) → s.length = 5 →
        ∃ i ∈ s, ∃ j ∈ s, ∃ z ∈ s, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ E i j z = false) ∧
      (let ordered := (List.range n).flatMap fun i =>
          let t := (List.range n).filter (fun j => !(j == i))
          t.flatMap fun j => (t.filter (fun z => !(z == j))).map fun z => (i,j,z)
       let e := (ordered.filter fun t => E t.1 t.2.1 t.2.2).length
       let N := n * (n-1) * (n-2)
       7500000000000000057314913076109582044759940151 * N ≤ 10000000000000000000000000000000000000000000000 * e) := by
  obtain ⟨H,hs,hc,hb⟩ := rawBase (size := 13) (d := weights) (r := 4)
    (by decide) test5 (by decide) (by decide) (triples n) (fun _ ht => (legal ht).1)
  have hh : 10000000000000000000000000000000000000000000000 * count (triples n) H ≤
      2499999999999999942685086923890417955240059849 * (triples n).length := by
    rw [vol5,Nat.mul_comm (triples n).length,← Nat.mul_assoc,
      show mass weights = 100000000000 by decide] at hb
    unfold M at hb
    omega
  obtain ⟨E,h1,h2,h3,h4⟩ := MZ.asEdges 5 n _ _ (by decide) H hs hc hh
  refine ⟨E,h1,h2,h3,?_⟩
  dsimp only at h4 ⊢
  omega

/-- The sharper rational bound from the 16-type construction for k = 6. -/
theorem turan_six (n : Nat) :
    ∃ E : Nat → Nat → Nat → Bool,
      (∀ i j z, E i j z = E j i z ∧ E i j z = E i z j) ∧
      (∀ i j z, E i j z = true → i < n ∧ j < n ∧ z < n ∧ i ≠ j ∧ i ≠ z ∧ j ≠ z) ∧
      (∀ s : List Nat, s.Nodup → (∀ i ∈ s, i < n) → s.length = 6 →
        ∃ i ∈ s, ∃ j ∈ s, ∃ z ∈ s, i ≠ j ∧ i ≠ z ∧ j ≠ z ∧ E i j z = false) ∧
      (let ordered := (List.range n).flatMap fun i =>
          let t := (List.range n).filter (fun j => !(j == i))
          t.flatMap fun j => (t.filter (fun z => !(z == j))).map fun z => (i,j,z)
       let e := (ordered.filter fun t => E t.1 t.2.1 t.2.2).length
       let N := n * (n-1) * (n-2)
       131250000000000000057314913076109582044759940151 * N ≤ 156250000000000000000000000000000000000000000000 * e) := by
  obtain ⟨H,hs,hc,hb⟩ := rawBase (size := 16) (d := plus3) (r := 5)
    (by decide) test6 (by decide) (by decide) (triples n) (fun _ ht => (legal ht).1)
  have hh : 156250000000000000000000000000000000000000000000 * count (triples n) H ≤
      24999999999999999942685086923890417955240059849 * (triples n).length := by
    rw [vol6,Nat.mul_comm (triples n).length,← Nat.mul_assoc,
      show mass plus3 = 250000000000 by decide] at hb
    unfold M at hb
    omega
  obtain ⟨E,h1,h2,h3,h4⟩ := MZ.asEdges 6 n _ _ (by decide) H hs hc hh
  refine ⟨E,h1,h2,h3,?_⟩
  dsimp only at h4 ⊢
  omega

#print axioms turan_triples
#print axioms turan_five
#print axioms turan_six
#print axioms MZ.asEdges
#print axioms MZ.allGood
#print axioms MZ.test5
#print axioms MZ.test6
