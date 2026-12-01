import Mathlib

namespace PEqualNP.Outside.L_meta_6500

namespace Radius6500
open SimpleGraph SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

def Branches (G : SimpleGraph V) (r : V) :=
  Σ' (first : Fin 3 → V) (second : Fin 3 → Bool → V) (third : Fin 3 → Bool → Bool → V),
    (∀ i, G.Adj r (first i)) ∧
    (∀ i j, G.Adj (first i) (second i j)) ∧
    (∀ i j k, G.Adj (second i j) (third i j k)) ∧
    (∀ i j, second i j ≠ r) ∧
    (∀ i j k, third i j k ≠ first i) ∧
    (Function.Injective first) ∧
    (∀ i, Function.Injective (second i)) ∧
    (∀ i j, Function.Injective (third i j)) ∧
    (∀ v, G.Adj r v → ∃ i, first i = v) ∧
    (∀ i v, G.Adj (first i) v → v = r ∨ ∃ j, second i j = v) ∧
    (∀ i j v, G.Adj (second i j) v → v = first i ∨ ∃ k, third i j k = v)

def Branches.first {r : V} (b : Branches G r) : Fin 3 → V := b.1
def Branches.second {r : V} (b : Branches G r) : Fin 3 → Bool → V := b.2.1
def Branches.third {r : V} (b : Branches G r) : Fin 3 → Bool → Bool → V := b.2.2.1
lemma Branches.a1 {r : V} (b : Branches G r) : ∀ i, G.Adj r ((Branches.first b) i) := b.2.2.2.1
lemma Branches.a2 {r : V} (b : Branches G r) : ∀ i j, G.Adj ((Branches.first b) i) ((Branches.second b) i j) := b.2.2.2.2.1
lemma Branches.a3 {r : V} (b : Branches G r) : ∀ i j k, G.Adj ((Branches.second b) i j) ((Branches.third b) i j k) := b.2.2.2.2.2.1
lemma Branches.nb2 {r : V} (b : Branches G r) : ∀ i j, (Branches.second b) i j ≠ r := b.2.2.2.2.2.2.1
lemma Branches.nb3 {r : V} (b : Branches G r) : ∀ i j k, (Branches.third b) i j k ≠ (Branches.first b) i := b.2.2.2.2.2.2.2.1
lemma Branches.inj1 {r : V} (b : Branches G r) : Function.Injective (Branches.first b) := b.2.2.2.2.2.2.2.2.1
lemma Branches.inj2 {r : V} (b : Branches G r) : ∀ i, Function.Injective ((Branches.second b) i) := b.2.2.2.2.2.2.2.2.2.1
lemma Branches.inj3 {r : V} (b : Branches G r) : ∀ i j, Function.Injective ((Branches.third b) i j) := b.2.2.2.2.2.2.2.2.2.2.1
lemma Branches.cover1 {r : V} (b : Branches G r) : ∀ v, G.Adj r v → ∃ i, (Branches.first b) i = v := b.2.2.2.2.2.2.2.2.2.2.2.1
lemma Branches.cover2 {r : V} (b : Branches G r) : ∀ i v, G.Adj ((Branches.first b) i) v → v = r ∨ ∃ j, (Branches.second b) i j = v := b.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma Branches.cover3 {r : V} (b : Branches G r) : ∀ i j v, G.Adj ((Branches.second b) i j) v → v = (Branches.first b) i ∨ ∃ k, (Branches.third b) i j k = v := b.2.2.2.2.2.2.2.2.2.2.2.2.2

abbrev Slot := Unit ⊕ Fin 3 ⊕ (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)

def Slot.root : Slot := .inl ()
def Slot.one (i : Fin 3) : Slot := .inr (.inl i)
def Slot.two (i : Fin 3) (j : Bool) : Slot := .inr (.inr (.inl (i,j)))
def Slot.three (i : Fin 3) (j k : Bool) : Slot := .inr (.inr (.inr (i,j,k)))

def Slot.elimFour {motive : Slot → Sort*}
    (root : motive Slot.root)
    (one : ∀ i, motive (Slot.one i))
    (two : ∀ i j, motive (Slot.two i j))
    (three : ∀ i j k, motive (Slot.three i j k)) (x : Slot) : motive x := by
  rcases x with ⟨⟩ | i | ⟨i,j⟩ | ⟨i,j,k⟩
  · exact root
  · exact one i
  · exact two i j
  · exact three i j k

variable {r : V} (b : Branches G r)
def vertex : Slot → V
  | .inl () => r
  | .inr (.inl i) => b.first i
  | .inr (.inr (.inl (i,j))) => b.second i j
  | .inr (.inr (.inr (i,j,k))) => b.third i j k

def route : (x : Slot) → G.Walk r (vertex b x)
  | .inl () => .nil
  | .inr (.inl i) => .cons (b.a1 i) .nil
  | .inr (.inr (.inl (i,j))) => .cons (b.a1 i) (.cons (b.a2 i j) .nil)
  | .inr (.inr (.inr (i,j,k))) => .cons (b.a1 i) (.cons (b.a2 i j) (.cons (b.a3 i j k) .nil))

variable (hg : ∀ w (c : G.Walk w w), c.IsCycle → 7 ≤ c.length)

include hg

theorem short_unique {x y : V} (p q : G.Walk x y) (hp : p.IsPath) (hq : q.IsPath)
    (hlen : p.length + q.length ≤ 6) : p = q := by
  by_contra h
  obtain ⟨w, _, _, c, hc, hle⟩ := hp.exists_isCycle_length_le_add_of_ne hq h
  have := hg w c hc
  omega

theorem third_ne_root (i : Fin 3) (j k : Bool) : b.third i j k ≠ r := by
  intro hh
  have back : G.Adj r (b.second i j) := by simpa [hh] using (b.a3 i j k).symm
  let p : G.Walk r (b.second i j) := .cons (b.a1 i) (.cons (b.a2 i j) .nil)
  let q : G.Walk r (b.second i j) := .cons back .nil
  have hp : p.IsPath := by
    simp [p, cons_isPath_iff, (b.a1 i).ne, (b.a2 i j).ne, Ne.symm (b.nb2 i j)]
  have hq : q.IsPath := by simp [q, cons_isPath_iff, back.ne]
  have eq := short_unique hg p q hp hq (by change 2+1 ≤ 6; decide)
  have := congrArg Walk.length eq
  simp [p,q] at this

theorem route_path (x : Slot) : (route b x).IsPath := by
  cases x using Slot.elimFour with
  | root => exact .nil
  | one i => simp [Slot.one, route, vertex, cons_isPath_iff, (b.a1 i).ne]
  | two i j => simp [Slot.two, route, vertex, cons_isPath_iff, (b.a1 i).ne, (b.a2 i j).ne, Ne.symm (b.nb2 i j)]
  | three i j k =>
    simp [Slot.three, route, vertex, cons_isPath_iff, (b.a1 i).ne, (b.a2 i j).ne, (b.a3 i j k).ne,
      Ne.symm (b.nb2 i j), Ne.symm (b.nb3 i j k), Ne.symm (third_ne_root b hg i j k)]

omit hg in
theorem route_short (x : Slot) : (route b x).length ≤ 3 := by cases x using Slot.elimFour <;> first | exact Nat.le_refl 3 | exact (by decide : 2 ≤ 3) | exact (by decide : 1 ≤ 3) | exact Nat.zero_le _

theorem support_eq {x y : V} (p : G.Walk r x) (q : G.Walk r y) (h : x = y)
    (hp : p.IsPath) (hq : q.IsPath) (lp : p.length ≤ 3) (lq : q.length ≤ 3) :
    p.support = q.support := by
  subst y
  exact congrArg Walk.support (short_unique hg p q hp hq (by omega))

theorem vertex_injective : Function.Injective (vertex b) := by
  intro x y h
  have he := support_eq hg (route b x) (route b y) h
    (route_path b hg x) (route_path b hg y) (route_short b x) (route_short b y)
  cases x using Slot.elimFour <;> cases y using Slot.elimFour <;> simp [Slot.root, Slot.one, Slot.two, Slot.three, route, vertex] at he ⊢
  · exact b.inj1 he
  · obtain ⟨hi,hj⟩ := he
    obtain rfl := b.inj1 hi
    exact ⟨rfl, b.inj2 _ hj⟩
  · obtain ⟨hi,hj,hk⟩ := he
    obtain rfl := b.inj1 hi
    obtain rfl := b.inj2 _ hj
    exact ⟨rfl,rfl,b.inj3 _ _ hk⟩

section Construction
variable [Fintype V]
open Function

noncomputable def branchSystem (r : V) (S : Finset V) (hr : r ∈ S)
    (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S)
    (deg : ∀ x ∈ S, (G.neighborSet x).ncard = 3) : Branches G r := by
  classical
  let neighbors (x : V) := G.neighborFinset x
  have cardN (x : V) (hx : x ∈ S) : (neighbors x).card = 3 := by
    simpa [neighbors, SimpleGraph.neighborFinset_def, Set.ncard_eq_toFinset_card'] using deg x hx
  let e1 : Fin 3 ≃ ↥(neighbors r) := Fintype.equivOfCardEq (by simp [cardN r hr])
  let a (i : Fin 3) : V := (e1 i).val
  have ha (i) : G.Adj r (a i) := (G.mem_neighborFinset r _).1 (e1 i).property
  have ea (x p : V) (hx : x ∈ S) (hp : G.Adj x p) :
      Nonempty (Bool ≃ ↥((neighbors x).erase p)) := by
    apply Nonempty.intro
    apply Fintype.equivOfCardEq
    rw [Fintype.card_bool, Fintype.card_coe, Finset.card_erase_of_mem ((G.mem_neighborFinset x p).2 hp), cardN x hx]
  let e2 (i : Fin 3) := (ea (a i) r (closed r hr _ (ha i)) (ha i).symm).some
  let b (i : Fin 3) (j : Bool) : V := (e2 i j).val
  have hb (i j) : G.Adj (a i) (b i j) := (G.mem_neighborFinset _ _).1 (Finset.mem_erase.mp (e2 i j).property).2
  let e3 (i : Fin 3) (j : Bool) := (ea (b i j) (a i) (closed _ (closed r hr _ (ha i)) _ (hb i j)) (hb i j).symm).some
  let c (i : Fin 3) (j k : Bool) : V := (e3 i j k).val
  refine ⟨a, b, c, ha, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    exact (G.mem_neighborFinset _ _).1 (Finset.mem_erase.mp (e3 i j k).property).2
  · exact fun i j => (Finset.mem_erase.mp (e2 i j).property).1
  · exact fun i j k => (Finset.mem_erase.mp (e3 i j k).property).1
  · exact Subtype.val_injective.comp e1.injective
  · exact fun i => Subtype.val_injective.comp (e2 i).injective
  · exact fun i j => Subtype.val_injective.comp (e3 i j).injective
  · intro v hv
    let t : ↥(neighbors r) := ⟨v, (G.mem_neighborFinset _ _).2 hv⟩
    exact ⟨e1.symm t, congrArg Subtype.val (e1.apply_symm_apply t)⟩
  · intro i v hv
    by_cases he : v = r
    · exact Or.inl he
    · let t : ↥((neighbors (a i)).erase r) := ⟨v, Finset.mem_erase.mpr ⟨he, (G.mem_neighborFinset _ _).2 hv⟩⟩
      exact Or.inr ⟨(e2 i).symm t, congrArg Subtype.val ((e2 i).apply_symm_apply t)⟩
  · intro i j v hv
    by_cases he : v = a i
    · exact Or.inl he
    · let t : ↥((neighbors (b i j)).erase (a i)) := ⟨v, Finset.mem_erase.mpr ⟨he, (G.mem_neighborFinset _ _).2 hv⟩⟩
      exact Or.inr ⟨(e3 i j).symm t, congrArg Subtype.val ((e3 i j).apply_symm_apply t)⟩

end Construction

end Radius6500

namespace Local6500

variable {V : Type*} (G : SimpleGraph V) (color : V → ℕ)

def First (v : V) : Prop := ∀ w, G.Adj v w → color v < color w

def Selected (v : V) : Prop :=
  ∀ u, G.Adj v u → color u ≤ color v →
    ∃ w, G.Adj u w ∧ color w < color u ∧ First G color w

theorem blocked {v w : V} (h : Selected G color v) (hv : G.Adj v w)
    (hle : color w ≤ color v) (hs : First G color w) : False := by
  obtain ⟨x, hwx, hx, _⟩ := h w hv hle
  exact (hs x hwx).not_gt hx

theorem independent {v u : V} (hv : Selected G color v) (hu : Selected G color u) :
    ¬ G.Adj v u := by
  intro h
  rcases le_total (color u) (color v) with hle|hle
  · obtain ⟨w, huw, hw, hs⟩ := hv u h hle
    exact blocked G color hu huw hw.le hs
  · obtain ⟨w, hvw, hw, hs⟩ := hu v h.symm hle
    exact blocked G color hv hvw hw.le hs

theorem averaging {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    (X : Finset β) (S : α → Finset β) (hsub : ∀ a, S a ⊆ X)
    (p q : ℕ)
    (hfreq : ∀ v ∈ X, p * Fintype.card α ≤ q * (Finset.univ.filter (fun a => v ∈ S a)).card) :
    ∃ a, p * X.card ≤ q * (S a).card := by
  classical
  have count : (∑ v ∈ X, (Finset.univ.filter (fun a => v ∈ S a)).card) =
      ∑ a : α, (S a).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hv => ⟨hsub a hv, hv⟩⟩
  have hsum := Finset.sum_le_sum hfreq
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, count] at hsum
  by_contra! none
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset α))
        Finset.univ_nonempty (fun a _ => none a)
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  norm_cast at hsum hlt
  have := lt_of_le_of_lt hsum hlt
  simp only [Nat.mul_comm, Nat.mul_left_comm, lt_self_iff_false] at this

def accumulate (K : ℕ) (a : ℕ) : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (success, failed, total) =>
    let failed' := failed + (K^3 - success)^2
    (success + (K-1-a)^2, failed', total + (K^7-failed')^3)

def treeCount (K : ℕ) : ℕ :=
  ((List.range K).foldl (fun state a => accumulate K a state) (0,0,0)).2.2

set_option maxRecDepth 8000 in
theorem numerical : 5 * 512^22 < 14 * treeCount 512 := by decide +kernel

end Local6500

namespace Local6500

def grand (K c : ℕ) : ℕ := ∑ i ∈ Finset.range c, (K-1-i)^2
def failed (K a : ℕ) : ℕ := ∑ c ∈ Finset.range a, (K^3 - grand K c)^2
def branch (K a : ℕ) : ℕ := K^7 - failed K (a+1)

theorem partialCount (K n : ℕ) :
    (List.range n).foldl (fun state a => accumulate K a state) (0,0,0) =
      (grand K n, failed K n, ∑ a ∈ Finset.range n, (branch K a)^3) := by
  induction n with
  | zero => simp [grand, failed]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [accumulate, grand, failed, branch, Finset.sum_range_succ]

theorem treeCount_eq (K : ℕ) :
    treeCount K = ∑ a ∈ Finset.range K, (branch K a)^3 := by
  unfold treeCount
  rw [partialCount]

abbrev Tips (K : ℕ) := Fin K × (Bool → Fin K)
abbrev Branches (K : ℕ) := Fin K × (Bool → Tips K)
abbrev Whole (K : ℕ) := Fin K × (Fin 3 → Branches K)

def Early {K : ℕ} (c : Fin K) (t : Tips K) : Prop :=
  t.1 < c ∧ ∀ b, t.1 < t.2 b

def Good {K : ℕ} (a : Fin K) (t : Branches K) : Prop :=
  a < t.1 ∨ ∃ b, Early t.1 (t.2 b)

def Accepted {K : ℕ} (w : Whole K) : Prop := ∀ i, Good w.1 (w.2 i)

noncomputable def N {α : Type*} (p : α → Prop) : ℕ := Nat.card {a // p a}

theorem N_prod {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    N (fun z : α × β => p z.1 z.2) = ∑ a : α, N (p a) := by
  classical
  simp only [N, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype p)]
  simp

theorem N_all {α β : Type*} [Fintype α] [Fintype β] (p : β → Prop) :
    N (fun f : α → β => ∀ i, p (f i)) = N p ^ Fintype.card α := by
  classical
  simp only [N, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun (_ : α) x => p x))]
  simp

theorem N_compl {α : Type*} [Fintype α] (p : α → Prop) :
    N (fun a => ¬p a) = Fintype.card α - N p := by
  classical
  simpa only [N, Nat.card_eq_fintype_card] using Fintype.card_subtype_compl p

theorem N_eq {α : Type*} [Fintype α] {p q : α → Prop} (h : ∀ a, p a ↔ q a) :
    N p = N q := by rw [show p = q from funext (fun a => propext (h a))]

theorem N_test {α : Type*} [Fintype α] (t : Prop) [Decidable t] (p : α → Prop) :
    N (fun a => t ∧ p a) = if t then N p else 0 := by
  classical
  by_cases h : t <;> simp [h, N, Nat.card_eq_fintype_card]

theorem N_gt {K : ℕ} (a : Fin K) : N (fun c : Fin K => a < c) = K-1-a := by
  classical
  simp only [N, Nat.card_eq_fintype_card]
  rw [Fintype.card_of_subtype (Finset.Ioi a) (by simp)]
  exact Fin.card_Ioi a

theorem restrict_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℕ) :
    (∑ i : Fin n, if (i : ℕ) < k then f i else 0) = ∑ i ∈ Finset.range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem tips_count {K : ℕ} (c : Fin K) : N (Early c) = grand K c := by
  classical
  unfold Early
  rw [N_prod (fun (i : Fin K) (t : Bool → Fin K) => i < c ∧ ∀ b : Bool, i < t b)]
  calc
    _ = ∑ i : Fin K, if (i : ℕ) < c then (K-1-i)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [N_test, N_all, N_gt]
      simp
    _ = _ := by simpa only [grand] using restrict_range c.isLt.le (fun i => (K-1-i)^2)

end Local6500

namespace Local6500
theorem bad_count {K : ℕ} (a : Fin K) :
    N (fun s : Branches K => ¬ Good a s) = failed K (a+1) := by
  classical
  have h : ∀ s : Branches K, (¬Good a s) ↔ s.1.val < a.val+1 ∧ ∀ i, ¬Early s.1 (s.2 i) := by
    intro s
    simp only [Good, not_or, not_exists]
    rw [show (¬ a < s.1) ↔ s.1.val < a.val+1 by change (¬ a.val < s.1.val) ↔ _; omega]
  rw [N_eq h, N_prod (fun (c : Fin K) (t : Bool → Tips K) => c.val < a.val+1 ∧ ∀ i, ¬Early c (t i))]
  calc
    _ = ∑ c : Fin K, if (c : ℕ) < a.val+1 then (K^3-grand K c)^2 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [N_test, N_all (α := Bool) (fun t : Tips K => ¬ Early c t), N_compl, tips_count]
      simp [Tips, pow_succ, mul_assoc]
    _ = _ := by simpa only [failed] using restrict_range a.isLt (fun c => (K^3-grand K c)^2)
theorem branch_count {K : ℕ} (a : Fin K) : N (Good a) = branch K a := by
  classical
  have h := N_compl (fun s : Branches K => ¬Good a s)
  simp only [not_not] at h
  rw [h, bad_count]
  have hc : Fintype.card (Branches K) = K^7 := by
    simp only [Branches, Tips, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [hc]
  rfl
theorem accepted_count (K : ℕ) : N (@Accepted K) = treeCount K := by
  classical
  unfold Accepted
  rw [N_prod (fun (a : Fin K) (t : Fin 3 → Branches K) => ∀ i, Good a (t i)), treeCount_eq]
  simp_rw [N_all (α := Fin 3) (Good _), branch_count, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun a => (branch K a)^3) K
end Local6500

namespace Local6500

noncomputable def colorFiberEquiv {V I K : Type*} (e : I ↪ V) (a : I → K) :
    {f : V → K // f ∘ e = a} ≃ ({v : V // v ∉ Set.range e} → K) := by
  classical
  let p (v : V) : Prop := v ∈ Set.range e
  let extend (g : {v : V // v ∉ Set.range e} → K) (v : V) : K :=
    if h : p v then a h.choose else g ⟨v,h⟩
  have hext (g) (i : I) : extend g (e i) = a i := by
    have h : p (e i) := ⟨i,rfl⟩
    simp only [extend,dite_eq_left h]
    exact congrArg a (e.injective h.choose_spec)
  refine ⟨fun f v => f.val v.val,fun g => ⟨extend g,funext (hext g)⟩,?_,?_⟩
  · intro f
    apply Subtype.ext
    funext v
    by_cases h : p v
    · simp only [extend,dite_eq_left h]
      exact (congrFun f.property h.choose).symm.trans (congrArg f.val h.choose_spec)
    · simp [extend,h]
  · intro g
    funext v
    have hv : ¬ p v.val := v.property
    simp only [extend,dite_eq_right hv]

noncomputable def eventFiberEquiv {V I K : Type*} (e : I ↪ V) (P : (I → K) → Prop) :
    {f : V → K // P (f ∘ e)} ≃ ({a : I → K // P a} × ({v : V // v ∉ Set.range e} → K)) where
  toFun f := (⟨f.val ∘ e,f.property⟩,fun v => f.val v.val)
  invFun ag := ⟨((colorFiberEquiv e ag.1.val).symm ag.2).val,by
    rw [((colorFiberEquiv e ag.1.val).symm ag.2).property]; exact ag.1.property⟩
  left_inv f := by
    apply Subtype.ext
    let original : {x : V → K // x ∘ e = f.val ∘ e} := ⟨f.val,rfl⟩
    exact congrArg (fun (z : {x : V → K // x ∘ e = f.val ∘ e}) => z.val)
      ((colorFiberEquiv e (f.val ∘ e)).symm_apply_apply original)
  right_inv ag := by
    apply Prod.ext
    · apply Subtype.ext
      exact ((colorFiberEquiv e ag.1.val).symm ag.2).property
    · exact (colorFiberEquiv e ag.1.val).apply_symm_apply ag.2

theorem card_color_event {V I K : Type*} [Fintype V] [Fintype I] [Fintype K]
    (e : I ↪ V) (P : (I → K) → Prop) :
    Nat.card {f : V → K // P (f ∘ e)} =
    Nat.card {a : I → K // P a} * Fintype.card K ^ (Fintype.card V - Fintype.card I) := by
  classical
  let er : I ≃ Set.range e := Equiv.ofInjective e e.injective
  have h := Nat.card_congr (eventFiberEquiv e P)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_subtype_compl,
    ← Fintype.card_congr er] using h

end Local6500

namespace Local6500

def slotColors (K : Type*) :
    (Radius6500.Slot → K) ≃ (K × (Fin 3 → K × (Bool → K × (Bool → K)))) where
  toFun f := (f Radius6500.Slot.root,fun i => (f (Radius6500.Slot.one i),fun j => (f (Radius6500.Slot.two i j),fun k => f (Radius6500.Slot.three i j k))))
  invFun a
    | .inl () => a.1
    | .inr (.inl i) => (a.2 i).1
    | .inr (.inr (.inl (i,j))) => ((a.2 i).2 j).1
    | .inr (.inr (.inr (i,j,k))) => ((a.2 i).2 j).2 k
  left_inv f := by funext s; cases s using Radius6500.Slot.elimFour <;> rfl
  right_inv a := rfl

theorem slot_card : Fintype.card Radius6500.Slot = 22 := by decide +kernel

theorem card_slot_event {V K : Type*} [Fintype V] [Fintype K]
    (e : Radius6500.Slot ↪ V) (P : (K × (Fin 3 → K × (Bool → K × (Bool → K)))) → Prop) :
    Nat.card {f : V → K // P (slotColors K (f ∘ e))} =
    Nat.card {a // P a} * Fintype.card K ^ (Fintype.card V - 22) := by
  have h := card_color_event e (fun s => P (slotColors K s))
  rw [slot_card] at h
  calc
    _ = Nat.card {a : Radius6500.Slot → K // P (slotColors K a)} *
          Fintype.card K ^ (Fintype.card V - 22) := h
    _ = _ := by
      congr 1
      exact Nat.card_congr (Equiv.subtypeEquiv (slotColors K) (by intro x; rfl))

end Local6500

namespace Radius6500

def SlotEvent {K : ℕ} (c : Slot → Fin K) : Prop := ∀ i : Fin 3,
  c Radius6500.Slot.root < c (Radius6500.Slot.one i) ∨ ∃ j : Bool,
    c (Radius6500.Slot.two i j) < c (Radius6500.Slot.one i) ∧ ∀ k : Bool, c (Radius6500.Slot.two i j) < c (Radius6500.Slot.three i j k)

theorem event_selected {K : ℕ} {V : Type*} {G : SimpleGraph V} {r : V}
    (b : Branches G r) (color : V → Fin K)
    (h : SlotEvent (fun x => color (vertex b x))) :
    Local6500.Selected G (fun v => (color v).val) r := by
  intro u hu hle
  obtain ⟨i,rfl⟩ := b.cover1 u hu
  rcases h i with up | ⟨j, low, leaves⟩
  · exact False.elim (Nat.not_lt_of_ge hle up)
  · refine ⟨b.second i j, b.a2 i j, low, ?_⟩
    intro x hx
    rcases b.cover3 i j x hx with hx | ⟨k, rfl⟩
    · subst x
      exact low
    · exact leaves k

end Radius6500

namespace Local6500

theorem cubicIndependent (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (closed : ∀ x ∈ S, ∀ y : Fin n, G.Adj x y → y ∈ S)
    (deg : ∀ x ∈ S, (G.neighborSet x).ncard = 3)
    (hg : ∀ x (w : G.Walk x x), w.IsCycle → 7 ≤ w.length) :
    ∃ T ⊆ S, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) ∧ 5 * S.card ≤ 14 * T.card := by
  classical
  let choices (f : Fin n → Fin 512) : Finset (Fin n) :=
    S.filter (Selected G (fun v => (f v).val))
  have subset (f : Fin n → Fin 512) : choices f ⊆ S := Finset.filter_subset _ _
  have freq (r : Fin n) (hr : r ∈ S) :
      5 * Fintype.card (Fin n → Fin 512) ≤
        14 * (Finset.univ.filter (fun f => r ∈ choices f)).card := by
    let b := Radius6500.branchSystem r S hr closed deg
    let e : Radius6500.Slot ↪ Fin n := ⟨Radius6500.vertex b, Radius6500.vertex_injective b hg⟩
    let E (f : Fin n → Fin 512) : Prop := Accepted (slotColors (Fin 512) (f ∘ e))
    have he (f : Fin n → Fin 512) (h : E f) : r ∈ choices f :=
      Finset.mem_filter.mpr ⟨hr, Radius6500.event_selected b f h⟩
    have hc : (Finset.univ.filter E).card = treeCount 512 * 512 ^ (n - 22) := by
      have h := card_slot_event e (@Accepted 512)
      change Nat.card {f // E f} = N (@Accepted 512) * Fintype.card (Fin 512) ^
          (Fintype.card (Fin n) - 22) at h
      rw [accepted_count, Fintype.card_fin, Fintype.card_fin] at h
      rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter E) (by simp)] at h
      exact h
    have h22 : 22 ≤ n := by
      simpa only [slot_card, Fintype.card_fin] using Fintype.card_le_of_injective _ e.injective
    have width : 22 + (n - 22) = n := by omega
    have contains : (Finset.univ.filter E).card ≤
        (Finset.univ.filter (fun f => r ∈ choices f)).card :=
      Finset.card_le_card (fun f hf => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, he f (Finset.mem_filter.mp hf).2⟩)
    calc
      5 * Fintype.card (Fin n → Fin 512) = (5 * 512 ^ 22) * 512 ^ (n - 22) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.mul_assoc, ← pow_add, width]
      _ ≤ (14 * treeCount 512) * 512 ^ (n - 22) := Nat.mul_le_mul_right _ numerical.le
      _ = 14 * (Finset.univ.filter E).card := by rw [hc, Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ contains
  obtain ⟨f, hf⟩ := averaging S choices subset 5 14 freq
  refine ⟨choices f,subset f,?_,hf⟩
  intro x hx y hy
  exact independent G _ (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

end Local6500

end PEqualNP.Outside.L_meta_6500

theorem PEqualNP.Outside.L_meta_6500 : ∀ (x1 : ℕ) (x2 : SimpleGraph (Fin x1)) (x3 : Finset (Fin x1)), (∀ x4 ∈ x3, ∀ (x6 : Fin x1), x2.Adj x4 x6 → x6 ∈ x3) → (∀ x5 ∈ x3, (x2.neighborSet x5).ncard = (3 : ℕ)) → (∀ (x6 : Fin x1) (x7 : x2.Walk x6 x6), x7.IsCycle → (7 : ℕ) ≤ x7.length) → ∃ x7 ⊆ x3, (∀ x8 ∈ x7, ∀ x10 ∈ x7, ¬x2.Adj x8 x10) ∧ (5 : ℕ) * x3.card ≤ (14 : ℕ) * x7.card :=
  PEqualNP.Outside.L_meta_6500.Local6500.cubicIndependent
