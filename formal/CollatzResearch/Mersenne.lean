import CollatzResearch.Basic
import CollatzResearch.Syracuse

/-!
# 有限个梅森数的 shortcut 轨道

`step` 是 shortcut：偶数取 `n / 2`，奇数取 `(3 * n + 1) / 2`。

`mersenne_iter` 是 `syracuse_iter` 在 `q = 1` 的直接特例。
`m = 0` 时两边都是 `0`；正的梅森数从 `m ≥ 1` 开始。

本文件后半的计算只覆盖 `1 ≤ m ≤ mersenneBound` 这有限个梅森数 `2^m - 1`。
它不是全部梅森数的定理，也不是全部正整数上的 Collatz 定理。
`EventualDescent` 仍未证明。
-/

namespace CollatzResearch

/-- `syracuse_iter` 取 `q = 1`。
`m = 0` 时 `2^0 * 1 - 1 = 0`，两边都是 `0`。
`m ≥ 1` 时，这是梅森数 `2^m - 1` 的前 `m` 个 shortcut 步。 -/
theorem mersenne_iter (m : Nat) :
    iter step m (2 ^ m * 1 - 1) = 3 ^ m * 1 - 1 :=
  syracuse_iter m 1 (by decide)

/-- 燃料有界的 shortcut 到达检验。
`mersenneCollatzFuel fuel n = true` 表示某个 `k ≤ fuel` 满足 `iter step k n = 1`。
燃料耗尽仍未到 `1` 时结果为 `false`。这只检查传入的那一个起点。 -/
def mersenneCollatzFuel : Nat → Nat → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else mersenneCollatzFuel fuel (step n)

theorem reachesOne_of_mersenneCollatzFuel (fuel n : Nat) (h : mersenneCollatzFuel fuel n = true) :
    ReachesOne n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 1 := of_decide_eq_true (by simpa [mersenneCollatzFuel] using h)
    exact ⟨0, by simp [iter, hn]⟩
  | succ fuel ih =>
    by_cases hn : n = 1
    · exact ⟨0, by simp [iter, hn]⟩
    · have hrec : mersenneCollatzFuel fuel (step n) = true := by
        simpa [mersenneCollatzFuel, hn] using h
      obtain ⟨k, hk⟩ := ih (step n) hrec
      exact ⟨k + 1, by simpa [iter] using hk⟩

/-!
只取 `m = 1, …, 20`。`mersenneFuel = 200` 盖住这些 `2^m - 1` 的 shortcut 轨道，
包括 `2^20 - 1`。下面两个定理因此只谈到这有限个梅森数，不是全部正整数。
-/

def mersenneBound : Nat := 20

def mersenneFuel : Nat := 200

/-- 一次 `native_decide` 判定全部 `1 ≤ m ≤ mersenneBound`。
这是有限计算，信任 Lean 编译器，不是 Collatz 猜想的证明。 -/
theorem mersenne_collatzFuel :
    ∀ m : Nat, m ≤ mersenneBound → 1 ≤ m →
      mersenneCollatzFuel mersenneFuel (2 ^ m - 1) = true := by
  native_decide

/-- `1 ≤ m ≤ mersenneBound` 时，梅森数 `2^m - 1` 在 shortcut 下到达 `1`。

只覆盖有限个梅森数，不是全部正整数。 -/
theorem mersenne_reachesOne (m : Nat) (h1 : 1 ≤ m) (hM : m ≤ mersenneBound) :
    ReachesOne (2 ^ m - 1) :=
  reachesOne_of_mersenneCollatzFuel mersenneFuel (2 ^ m - 1) (mersenne_collatzFuel m hM h1)

end CollatzResearch
