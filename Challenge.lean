module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Ring

/-!
# Common divisors of three deleted repunits

We bound the common divisor using the row and column widths and their spacings.
The mathematical background and scope are described in README.md.
-/

@[expose] public section

namespace NearRepunit

def R (b n : ℕ) : ℕ := ∑ i ∈ Finset.range n, b ^ i

variable {b d e u v w M n k : ℕ}

theorem three_deletions_bound {g L W : ℕ}
    (hb : 1 < b) (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hl : 0 < L) (hlW : L ≤ W) (gd : g ∣ d) (ge : g ∣ e)
    (lu : L ∣ u) (lv : L ∣ v) (lw : L ∣ w)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (j0 : k+u < n) (j1 : k+v < n+d) (j2 : k+w < n+d+e)
    (f0 : M ∣ R b n - b^(k+u)) (f1 : M ∣ R b (n+d) - b^(k+v))
    (f2 : M ∣ R b (n+d+e) - b^(k+w)) :
    M.lcm (R b g * (b^L-1)) ≤ R b (d+e) * (b^W-1) := by
  sorry

theorem one_column (hk : 0 < k)
    (j : k < n) (f0 : M ∣ R b n - b^k) (f1 : M ∣ R b (n+d) - b^k)
    (f2 : M ∣ R b (n+d+e) - b^k) : M ∣ R b d ∧ M ∣ R b e := by
  sorry

theorem common_divisor_bound {W : ℕ}
    (hb : 1 < b) (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hm : 0 < M) (hW : 0 < W)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (j0 : k+u < n) (j1 : k+v < n+d) (j2 : k+w < n+d+e)
    (f0 : M ∣ R b n - b^(k+u)) (f1 : M ∣ R b (n+d) - b^(k+v))
    (f2 : M ∣ R b (n+d+e) - b^(k+w)) :
    M ≤ R b (d+e) * (b^W-1) := by
  sorry

theorem rectangle_card {H W A : ℕ} (s : Finset (ℕ × ℕ))
    (hb : 1 < b) (hk : 0 < k) (hH : 0 < H) (hW : 0 < W)
    (hm : R b H * (b^W-1) < M)
    (hrow : ∀ p ∈ s, A ≤ p.1 ∧ p.1 ≤ A + H)
    (hit : ∀ p ∈ s, p.2 ≤ W ∧ k+p.2 < p.1 ∧ M ∣ R b p.1 - b^(k+p.2)) :
    s.card ≤ 2 := by
  sorry

end NearRepunit
