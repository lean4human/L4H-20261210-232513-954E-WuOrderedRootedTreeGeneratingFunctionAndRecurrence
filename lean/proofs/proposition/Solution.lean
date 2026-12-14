-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.OrderedTrees.A358588

/-!
Uses D5.S3.Combinatorics.OrderedTrees.A358588.result at Trureturing revision
5f1bb01d92f79c036c93b564d2a7931573620ef4. The forest maps preserve the order
of children and identify the counting sets in the two tree types.
-/

open D5.S3.Combinatorics.OrderedTrees.LeafPruning

private def toPublicationForest : Forest → A358588Forest
  | .nil => .nil
  | .cons (.node children) siblings =>
      .cons (toPublicationForest children) (toPublicationForest siblings)

private def fromPublicationForest : A358588Forest → Forest
  | .nil => .nil
  | .cons children siblings =>
      .cons (.node (fromPublicationForest children)) (fromPublicationForest siblings)

private theorem upstreamForestRoundTrip : ∀ f : Forest,
    fromPublicationForest (toPublicationForest f) = f
  | .nil => by simp only [toPublicationForest, fromPublicationForest]
  | .cons (.node children) siblings => by
      simp only [toPublicationForest, fromPublicationForest,
        upstreamForestRoundTrip children, upstreamForestRoundTrip siblings]
termination_by f => sizeOf f

private theorem publicationForestRoundTrip (f : A358588Forest) :
    toPublicationForest (fromPublicationForest f) = f := by
  induction f with
  | nil => simp only [fromPublicationForest, toPublicationForest]
  | cons children siblings hChildren hSiblings =>
      simp only [fromPublicationForest, toPublicationForest, hChildren, hSiblings]

private def publicationTreeEquiv : D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree ≃ A358588Tree where
  toFun
    | .node children => .node (toPublicationForest children)
  invFun
    | .node children => .node (fromPublicationForest children)
  left_inv := by
    intro t
    cases t with
    | node children =>
        change D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node (fromPublicationForest (toPublicationForest children)) =
          D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node children
        rw [upstreamForestRoundTrip]
  right_inv := by
    intro t
    cases t with
    | node children =>
        change A358588Tree.node (toPublicationForest (fromPublicationForest children)) =
          A358588Tree.node children
        rw [publicationForestRoundTrip]

private theorem decodedRootInternal (children : A358588Forest) :
    (D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node (fromPublicationForest children)).internal =
      (fromPublicationForest children).forest_internal + children.rootInternal := by
  cases children <;>
    simp only [fromPublicationForest, D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.internal, Forest.forest_internal,
      A358588Forest.rootInternal, Nat.zero_add]

private theorem decodedForestStats (f : A358588Forest) :
    (fromPublicationForest f).forest_vertices = f.vertices ∧
    (fromPublicationForest f).forest_height = f.height ∧
    (fromPublicationForest f).forest_internal = f.internal := by
  induction f with
  | nil =>
      simp only [fromPublicationForest, Forest.forest_vertices, A358588Forest.vertices,
        Forest.forest_height, A358588Forest.height, Forest.forest_internal,
        A358588Forest.internal, eq_self, and_self]
  | cons children siblings hChildren hSiblings =>
      obtain ⟨hcv, hch, hci⟩ := hChildren
      obtain ⟨hsv, hsh, hsi⟩ := hSiblings
      simp only [fromPublicationForest, Forest.forest_vertices, D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.vertices,
        A358588Forest.vertices, Forest.forest_height, D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.height, A358588Forest.height,
        Forest.forest_internal, decodedRootInternal, A358588Forest.internal,
        hcv, hch, hci, hsv, hsh, hsi, eq_self, and_self]

private theorem decodedTreeStats (t : A358588Tree) :
    (publicationTreeEquiv.symm t).vertices = t.vertices ∧
    (publicationTreeEquiv.symm t).height = t.height ∧
    (publicationTreeEquiv.symm t).internal = t.internal := by
  cases t with
  | node children =>
      obtain ⟨hv, hh, hi⟩ := decodedForestStats children
      change (D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node (fromPublicationForest children)).vertices =
          (A358588Tree.node children).vertices ∧
        (D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node (fromPublicationForest children)).height =
          (A358588Tree.node children).height ∧
        (D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.node (fromPublicationForest children)).internal =
          (A358588Tree.node children).internal
      simp only [D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.vertices, A358588Tree.vertices, D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree.height, A358588Tree.height,
        decodedRootInternal, A358588Tree.internal, hv, hh, hi, eq_self, and_self]

private theorem publicationCountSpec (n : ℕ) :
    (a358588Trees n).Finite ∧ count n = a358588Count n := by
  have membership (t : A358588Tree) :
      publicationTreeEquiv.symm t ∈ {u : D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree | u.vertices = n ∧ u.height = u.internal} ↔
        t ∈ a358588Trees n := by
    obtain ⟨hSize, hHeight, hInternal⟩ := decodedTreeStats t
    change (publicationTreeEquiv.symm t).vertices = n ∧
      (publicationTreeEquiv.symm t).height = (publicationTreeEquiv.symm t).internal ↔
      t.vertices = n ∧ t.height = t.internal
    rw [hSize, hHeight, hInternal]
  have hImage :
      publicationTreeEquiv '' {u : D5.S3.Combinatorics.OrderedTrees.LeafPruning.Tree | u.vertices = n ∧ u.height = u.internal} = a358588Trees n := by
    ext t
    constructor
    · rintro ⟨u, hu, rfl⟩
      apply (membership (publicationTreeEquiv u)).mp
      simpa only [Equiv.symm_apply_apply] using hu
    · intro ht
      exact ⟨publicationTreeEquiv.symm t, (membership t).mpr ht,
        publicationTreeEquiv.apply_symm_apply t⟩
  have hUpstream := (D5.S3.Combinatorics.OrderedTrees.A358588.result n).1
  refine ⟨?_, ?_⟩
  · rw [← hImage]
    exact hUpstream.1.image publicationTreeEquiv
  · unfold a358588Count
    rw [← hImage, Set.ncard_image_of_injective _ publicationTreeEquiv.injective]
    exact hUpstream.2

theorem wishpool_solution : wishpool_target_prop := by
  have counts : ∀ n : ℕ, count n = a358588Count n := fun n => (publicationCountSpec n).2
  have resultAtZero := D5.S3.Combinatorics.OrderedTrees.A358588.result 0
  unfold wishpool_target_prop
  refine ⟨fun n => (publicationCountSpec n).1, ?_, ?_, ?_, ?_⟩
  · simpa only [counts] using resultAtZero.2.1
  · simpa only [counts] using resultAtZero.2.2.1
  · simpa only [counts] using resultAtZero.2.2.2.1
  · intro n hn
    simpa only [counts] using (D5.S3.Combinatorics.OrderedTrees.A358588.result n).2.2.2.2 hn
