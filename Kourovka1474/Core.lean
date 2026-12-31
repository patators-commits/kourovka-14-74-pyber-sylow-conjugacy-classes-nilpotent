module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace Kourovka.«14.74»

private theorem ccSurj (G : Type*) [Group G] :
    Function.Surjective (ConjClasses.mk : G → ConjClasses G) := by
  intro c
  exact Quotient.exists_rep c

private theorem ccEq {G : Type*} [Group G] (x y : G) :
    ConjClasses.mk x = ConjClasses.mk y ↔ ∃ g : G, g * x = y * g := by
  have h : ConjClasses.mk x = ConjClasses.mk y ↔ IsConj x y :=
    ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩
  rw [h]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨↑u, hu⟩
  · rintro ⟨g, hg⟩
    exact ⟨⟨g, g⁻¹, mul_inv_cancel g, inv_mul_cancel g⟩, hg⟩

private theorem ccVia {G B : Type*} [Group G] (f : G → B)
    (hs : Function.Surjective f)
    (hf : ∀ x y, f x = f y ↔ ConjClasses.mk x = ConjClasses.mk y) :
    Nat.card (ConjClasses G) = Nat.card B := by
  classical
  choose s h using ccSurj G
  refine Nat.card_congr (Equiv.ofBijective (fun c => f (s c)) ?_)
  constructor
  · intro x y e
    simpa only [h] using (hf (s x) (s y)).mp e
  · intro b
    obtain ⟨x, rfl⟩ := hs b
    exact ⟨ConjClasses.mk x, (hf _ _).mpr (h _)⟩

private theorem ccIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Nat.card (ConjClasses G) = Nat.card (ConjClasses H) := by
  refine ccVia (fun x : G => ConjClasses.mk (e x))
    ((ccSurj H).comp e.surjective) ?_
  intro x y
  rw [ccEq, ccEq]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨w, rfl⟩ := e.surjective z
    exact ⟨w, e.injective (by simpa only [map_mul] using hz)⟩
  · rintro ⟨z, hz⟩
    exact ⟨e z, by simpa only [map_mul] using congrArg e hz⟩

private theorem ccPi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Group (A i)] [∀ i, Finite (A i)] :
    Nat.card (ConjClasses ((i : ι) → A i)) =
      ∏ i, Nat.card (ConjClasses (A i)) := by
  classical
  letI (i : ι) : Fintype (ConjClasses (A i)) := Fintype.ofFinite _
  have hc : Nat.card ((i : ι) → ConjClasses (A i)) =
      ∏ i, Nat.card (ConjClasses (A i)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_pi]
  rw [← hc]
  refine ccVia (fun x : (i : ι) → A i => fun i => ConjClasses.mk (x i)) ?_ ?_
  · intro b
    choose a ha using fun i => ccSurj (A i) (b i)
    exact ⟨a, funext ha⟩
  · intro x y
    rw [funext_iff, ccEq x y]
    simp only [ccEq]
    constructor
    · intro h
      choose z hz using h
      exact ⟨z, funext hz⟩
    · rintro ⟨z, hz⟩ i
      exact ⟨z i, congrFun hz i⟩

private theorem sylowIso {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (S T : Sylow p G) :
    Nonempty (S ≃* T) := by
  first
  | exact ⟨Sylow.equiv S T⟩
  | obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S T
    exact ⟨(MulAut.conj g).subgroupMap (S : Subgroup G)⟩

/-- Invariance of the Sylow conjugacy-class product under choice of Sylow subgroups. -/
theorem prod_sylow_conjClasses_eq {G : Type*} [Group G] [Finite G]
    (P Q : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    (∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p))) =
      ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (Q p)) := by
  refine Finset.prod_congr rfl ?_
  intro p _
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  obtain ⟨e⟩ := sylowIso (P p) (Q p)
  exact ccIso e

/-- Exact multiplicativity of conjugacy-class numbers across finite direct products. -/
theorem card_conjClasses_prod (G H : Type*) [Group G] [Group H] [Finite G] [Finite H] :
    Nat.card (ConjClasses (G × H)) =
      Nat.card (ConjClasses G) * Nat.card (ConjClasses H) := by
  rw [← Nat.card_prod]
  refine ccVia (fun x : G × H => (ConjClasses.mk x.1, ConjClasses.mk x.2)) ?_ ?_
  · rintro ⟨a, b⟩
    obtain ⟨x, rfl⟩ := ccSurj G a
    obtain ⟨y, rfl⟩ := ccSurj H b
    exact ⟨(x, y), rfl⟩
  · intro x y
    simp only [Prod.mk.injEq, ccEq]
    constructor
    · rintro ⟨⟨g, hg⟩, ⟨h, hh⟩⟩
      exact ⟨(g, h), Prod.ext hg hh⟩
    · rintro ⟨z, hz⟩
      exact ⟨⟨z.1, congrArg Prod.fst hz⟩, ⟨z.2, congrArg Prod.snd hz⟩⟩

/-- Quotient monotonicity of conjugacy-class numbers. -/
theorem card_conjClasses_quotient_le (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] :
    Nat.card (ConjClasses (G ⧸ N)) ≤ Nat.card (ConjClasses G) := by
  classical
  choose s hs using ccSurj G
  let f := QuotientGroup.mk' N
  refine Nat.card_le_card_of_surjective (fun c => ConjClasses.mk (f (s c))) ?_
  intro d
  obtain ⟨y, rfl⟩ := ccSurj (G ⧸ N) d
  obtain ⟨x, rfl⟩ : ∃ x : G, f x = y := QuotientGroup.mk_surjective y
  refine ⟨ConjClasses.mk x, (ccEq _ _).mpr ?_⟩
  obtain ⟨g, hg⟩ := (ccEq _ _).mp (hs (ConjClasses.mk x))
  exact ⟨f g, by simpa only [map_mul] using congrArg f hg⟩

/-- Class-equation abelian rigidity: `k(G) = |G|` iff `G` is commutative. -/
theorem card_conjClasses_eq_card_iff_comm (G : Type*) [Group G] [Finite G] :
    Nat.card (ConjClasses G) = Nat.card G ↔ ∀ x y : G, x * y = y * x := by
  classical
  constructor
  · intro h x y
    letI := Fintype.ofFinite G
    letI := Fintype.ofFinite (ConjClasses G)
    simp only [Nat.card_eq_fintype_card] at h
    let e := Fintype.equivOfCardEq h
    have hi : Function.Injective (e ∘ (ConjClasses.mk : G → ConjClasses G)) :=
      Finite.injective_iff_surjective.mpr (e.surjective.comp (ccSurj G))
    exact hi (congrArg e ((ccEq _ _).mpr ⟨y, (mul_assoc y x y).symm⟩))
  · intro h
    refine ccVia (id : G → G) Function.surjective_id ?_
    intro x y
    rw [ccEq]
    constructor
    · intro e
      exact ⟨1, by simpa using e⟩
    · rintro ⟨g, hg⟩
      exact mul_right_cancel ((h x g).trans hg)

open Group in
private theorem sylowSplit (G : Type) [Group G] [Finite G]
    (hG : Group.IsNilpotent G)
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    ∃ Q : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
      Nonempty (((p : (Nat.card G).primeFactors) → Q p) ≃* G) := by
  classical
  letI := Fintype.ofFinite G
  letI (p : (Nat.card G).primeFactors) : Fact (Nat.Prime (p : ℕ)) :=
    ⟨(Nat.mem_primeFactors.mp p.property).1⟩
  have t := isNilpotent_of_finite_tfae (G := G)
  try simp only [← Nat.card_eq_fintype_card] at t
  have hn := (t.out 1 4).mp hG
  obtain ⟨e⟩ := (t.out 1 5).mp hG
  have hu (p : (Nat.card G).primeFactors) (S : Sylow (p : ℕ) G) :
      S = P p := by
    have hN : (P p : Subgroup G).Normal := by
      first
      | exact hn (p : ℕ) (P p)
      | exact hn (p : ℕ) (Fact.out : Nat.Prime (p : ℕ)) (P p)
      | exact @hn (p : ℕ) (inferInstance : Fact (Nat.Prime (p : ℕ))) (P p)
      | exact hn p (P p)
      | exact hn (P p)
      | exact hn (p : ℕ) p.property (P p)
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G (P p) S
    have hm :
        (P p : Subgroup G).map (MulAut.conj g).toMonoidHom =
          (P p : Subgroup G) := by
      apply SetLike.ext
      intro x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hN.conj_mem y hy g
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, ?_⟩
        · have h1 := hN.conj_mem x hx g⁻¹
          rw [inv_inv] at h1
          exact h1
        · change g * (g⁻¹ * x * g) * g⁻¹ = x
          simp [mul_assoc]
    first
    | exact SetLike.ext fun x => SetLike.ext_iff.mp hm x
    | apply Sylow.ext
      exact hm
    | apply Sylow.ext
      intro x
      exact SetLike.ext_iff.mp hm x
    | apply SetLike.ext
      intro x
      change g⁻¹ * x * g ∈ (P p : Subgroup G) ↔ x ∈ (P p : Subgroup G)
      constructor
      · intro hx
        have h1 := hN.conj_mem (g⁻¹ * x * g) hx g
        simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at h1
        exact h1
      · intro hx
        have h1 := hN.conj_mem x hx g⁻¹
        rw [inv_inv] at h1
        exact h1
  let ev :
      ((p : (Nat.card G).primeFactors) → (S : Sylow (p : ℕ) G) → ↥S) →*
        ((p : (Nat.card G).primeFactors) → ↥(P p)) :=
    { toFun := fun f p => f p (P p)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective ev := by
    intro f k h
    funext p S
    obtain rfl := hu p S
    exact congrFun h p
  have hs : Function.Surjective ev := by
    intro f
    let k : (p : (Nat.card G).primeFactors) →
        (S : Sylow (p : ℕ) G) → ↥S :=
      fun p S => (hu p S).symm ▸ f p
    exact ⟨k, by funext p; rfl⟩
  exact ⟨P, ⟨(MulEquiv.ofBijective ev ⟨hi, hs⟩).symm.trans e⟩⟩

/-- Exact Sylow conjugacy-class multiplicativity for all finite nilpotent groups. -/
theorem kourovka_14_74.variants.nilpotent_eq (G : Type) [Group G] [Finite G]
    (hG : Group.IsNilpotent G)
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    Nat.card (ConjClasses G) =
      ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := by
  obtain ⟨Q, ⟨e⟩⟩ := sylowSplit G hG P
  exact (ccIso e).symm.trans
    ((ccPi (fun p => ↥(Q p))).trans (prod_sylow_conjClasses_eq Q P))

/-- Pyber's inequality for all finite `p`-groups. -/
theorem kourovka_14_74.variants.isPGroup (p : ℕ) (hp : p.Prime)
    (G : Type) [Group G] [Finite G] (hG : IsPGroup p G)
    (P : (q : (Nat.card G).primeFactors) → Sylow (q : ℕ) G) :
    Nat.card (ConjClasses G) ≤
      ∏ q : (Nat.card G).primeFactors, Nat.card (ConjClasses (P q)) := by
  letI : Fact p.Prime := ⟨hp⟩
  refine (kourovka_14_74.variants.nilpotent_eq G ?_ P).le
  exact hG.isNilpotent

/-- Exact Sylow conjugacy-class multiplicativity for all finite abelian groups. -/
theorem kourovka_14_74.variants.abelian_eq (G : Type) [CommGroup G] [Finite G]
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    Nat.card (ConjClasses G) =
      ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := by
  refine kourovka_14_74.variants.nilpotent_eq G ?_ P
  infer_instance

end Kourovka.«14.74»
