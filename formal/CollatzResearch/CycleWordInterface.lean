import CollatzResearch.Cycle

/-!
# Interface between odd-only boundary words and shortcut cycles

This file records the exact interface needed after the reverse odd-word
construction.  A closed odd word supplies odd boundary values and the
affine run equations.  A `ShortcutCycle` additionally supplies a complete
one-step orbit and pairwise distinctness of *all* shortcut states.  The
theorems below formalize the implication from the latter certificate to
pairwise distinct odd boundary values.

The reverse construction alone does not construct the `boundary` embedding
or its `pairwise` field.  Thus this file deliberately exposes that remaining
obligation instead of treating a repeated word such as `[2,2]` as a new
cycle.
-/

namespace CollatzInterface

open CollatzResearch

/-- A selected set of odd boundaries inside a genuine shortcut cycle.

`gap` is the number of shortcut steps from one selected odd boundary to the
next selected boundary.  The run equation is included explicitly so this
interface can be connected to the odd-only affine word without making a
hidden valuation assumption.
-/
structure OddBoundaryData {L : Nat} (c : ShortcutCycle L) (k : Nat) where
  hk : 0 < k
  boundary : Fin k → Fin L
  boundary_injective : ∀ ⦃i j : Fin k⦄, boundary i = boundary j → i = j
  b : Fin k → Nat
  boundary_value : ∀ i, c.x (boundary i) = b i
  odd : ∀ i, b i % 2 = 1
  gap : Fin k → Nat
  gap_pos : ∀ i, 0 < gap i
  next_boundary : ∀ i,
    cycAdd c.hL (boundary i) (gap i) =
      boundary ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩
  run_formula : ∀ i,
    b ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩ * 2 ^ gap i =
      3 * b i + 1

theorem boundary_ne_of_ne {L k : Nat} {c : ShortcutCycle L}
    (d : OddBoundaryData c k) {i j : Fin k} (hij : i ≠ j) :
    d.boundary i ≠ d.boundary j := by
  intro h
  exact hij (d.boundary_injective h)

/-- Pairwise distinct states of the full shortcut cycle descend to the odd
boundary values. -/
theorem odd_boundary_pairwise {L k : Nat} {c : ShortcutCycle L}
    (d : OddBoundaryData c k) :
    ∀ i j : Fin k, i ≠ j → d.b i ≠ d.b j := by
  intro i j hij hbij
  apply c.pairwise (d.boundary i) (d.boundary j)
    (boundary_ne_of_ne d hij)
  rw [d.boundary_value i, d.boundary_value j, hbij]

/-- The selected boundary values are all positive whenever the underlying
shortcut cycle has length at least two. -/
theorem odd_boundary_pos {L k : Nat} {c : ShortcutCycle L}
    (d : OddBoundaryData c k) (hL : 1 < L) :
    ∀ i, 0 < d.b i := by
  intro i
  rw [← d.boundary_value i]
  exact c.all_pos hL (d.boundary i)

/-- A complete expansion certificate can be repackaged as the repository's
`ShortcutCycle` structure.  This is intentionally a small constructor: the
hard part is proving `stepSucc` and `pairwise` for the expansion. -/
structure FullExpansion (L : Nat) where
  hL : 0 < L
  state : Fin L → Nat
  stepSucc : ∀ i : Fin L, step (state i) = state (cycNext hL i)
  pairwise : ∀ i j : Fin L, i ≠ j → state i ≠ state j

def FullExpansion.toShortcutCycle (e : FullExpansion L) : ShortcutCycle L where
  hL := e.hL
  x := e.state
  stepSucc := e.stepSucc
  pairwise := e.pairwise

theorem FullExpansion.toShortcutCycle_state (e : FullExpansion L)
    (i : Fin L) : e.toShortcutCycle.x i = e.state i := rfl

/-! A minimal-period certificate is exactly the pairwise field of the
full expansion.  The next theorem gives the contradiction used by finite
replays of repeated odd words. -/

theorem repeated_boundary_values_forbid_expansion
    {L k : Nat} {c : ShortcutCycle L} (d : OddBoundaryData c k)
    {i j : Fin k} (hij : i ≠ j) (hvalue : d.b i = d.b j) : False := by
  exact (odd_boundary_pairwise d i j hij) hvalue

end CollatzInterface
