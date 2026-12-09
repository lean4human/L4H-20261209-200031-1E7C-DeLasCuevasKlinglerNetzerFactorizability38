import Mathlib

open scoped BigOperators

/- These definitions follow the TrureTuring formalization at 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5.
   See D5/S3/Quantum/TensorNetworks/NonFactorizableDoubledTriangle.lean. -/

/-- The divisibility condition and the source's standing singleton assumption. -/
def DeLasCuevasQuestion38.WeightedSimplicialComplex {n : ℕ} (ω : Finset (Fin (n + 1)) → ℕ) : Prop :=
  (∀ S T, S ⊆ T → ω S ∣ ω T) ∧ ∀ i, ω {i} ≠ 0

/-- Each facet has exactly its weight many distinct copies. -/
def DeLasCuevasQuestion38.Multifacet {n : ℕ} (ω : Finset (Fin (n + 1)) → ℕ) :=
  Σ F : {S // Maximal (fun T => ω T ≠ 0) S}, Fin (ω F.val)

/-- The collapse map forgets the copy index. -/
def DeLasCuevasQuestion38.collapse {n : ℕ} {ω : Finset (Fin (n + 1)) → ℕ}
    (x : DeLasCuevasQuestion38.Multifacet ω) : Finset (Fin (n + 1)) := x.1.val

/-- The local multifacets at a vertex. -/
def DeLasCuevasQuestion38.Incident {n : ℕ} (ω : Finset (Fin (n + 1)) → ℕ) (i : Fin (n + 1)) :=
  {x : DeLasCuevasQuestion38.Multifacet ω // i ∈ DeLasCuevasQuestion38.collapse x}

/-- Both invariance of weights and linearity of collapse are required. -/
def DeLasCuevasQuestion38.Compatible {n : ℕ} (ω : Finset (Fin (n + 1)) → ℕ) (G : Type) [Group G]
    (A : MulAction G (Fin (n + 1))) (B : MulAction G (DeLasCuevasQuestion38.Multifacet ω)) : Prop :=
  letI := A
  letI := B
  (∀ (g : G) (S : Finset (Fin (n + 1))), ω (S.image (g • ·)) = ω S) ∧
    ∀ (g : G) (x : DeLasCuevasQuestion38.Multifacet ω), DeLasCuevasQuestion38.collapse (g • x) = (DeLasCuevasQuestion38.collapse x).image (g • ·)

/-- Collapse linearity makes inverse pullback well defined on local labelings. -/
def DeLasCuevasQuestion38.transport {n : ℕ} {ω : Finset (Fin (n + 1)) → ℕ} {G : Type} [Group G]
    {A : MulAction G (Fin (n + 1))} {B : MulAction G (DeLasCuevasQuestion38.Multifacet ω)}
    (h : DeLasCuevasQuestion38.Compatible ω G A B) {ι : Type} (g : G) (i : Fin (n + 1))
    (β : DeLasCuevasQuestion38.Incident ω i → ι) : DeLasCuevasQuestion38.Incident ω (A.smul g i) → ι :=
  letI := A
  letI := B
  fun x => β ⟨g⁻¹ • x.val, by
    rw [h.2]
    exact Finset.mem_image.mpr ⟨g • i, x.property, inv_smul_smul g i⟩⟩

/-- The source's cardinality, with an independently chosen stabilizer at each vertex. -/
noncomputable def DeLasCuevasQuestion38.K {n : ℕ} {ω : Finset (Fin (n + 1)) → ℕ} (G : Type) [Group G]
    (A : MulAction G (Fin (n + 1))) (B : MulAction G (DeLasCuevasQuestion38.Multifacet ω))
    {ι : Type} (α : DeLasCuevasQuestion38.Multifacet ω → ι) : ℕ :=
  Nat.card {γ : DeLasCuevasQuestion38.Multifacet ω → ι //
    ∀ i, ∃ g : G, A.smul g i = i ∧
      Subtype.restrict (fun x => i ∈ DeLasCuevasQuestion38.collapse x) (fun x => γ (B.smul g⁻¹ x)) =
      Subtype.restrict (fun x => i ∈ DeLasCuevasQuestion38.collapse x) α}

/-- Finite index sets are represented by `Fin m`, including the empty index set. -/
def DeLasCuevasQuestion38.Factorizable {n : ℕ} (ω : Finset (Fin (n + 1)) → ℕ) (G : Type) [Group G]
    [Fintype G] (A : MulAction G (Fin (n + 1))) (B : MulAction G (DeLasCuevasQuestion38.Multifacet ω))
    (h : DeLasCuevasQuestion38.Compatible ω G A B) : Prop :=
  ∀ m : ℕ, ∃ C : (i : Fin (n + 1)) → (DeLasCuevasQuestion38.Incident ω i → Fin m) → ℝ,
    (∀ i β, 0 < C i β) ∧
    (∀ g i β, C (A.smul g i) (DeLasCuevasQuestion38.transport h g i β) = C i β) ∧
    ∀ α, ∏ i, C i (Subtype.restrict (fun x => i ∈ DeLasCuevasQuestion38.collapse x) α) = (DeLasCuevasQuestion38.K G A B α : ℝ)⁻¹

/-- The universal assertion whose negation answers the source's question. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (ω : Finset (Fin (n + 1)) → ℕ), DeLasCuevasQuestion38.WeightedSimplicialComplex ω →
    ∀ (G : Type) [Group G] [Fintype G]
      (A : MulAction G (Fin (n + 1))) (B : MulAction G (DeLasCuevasQuestion38.Multifacet ω))
      (h : DeLasCuevasQuestion38.Compatible ω G A B),
      DeLasCuevasQuestion38.Factorizable ω G A B h
