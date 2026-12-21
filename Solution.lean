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

private lemma R_add (b d e : ℕ) : R b (d + e) = R b d + b^d * R b e := by
  simp [R, Finset.sum_range_add, pow_add, Finset.mul_sum]

private lemma R_succ (b d : ℕ) : R b (d + 1) = b * R b d + 1 :=
  geom_sum_succ

private lemma R_pos (b : ℕ) (hd : 0 < d) : 0 < R b d :=
  match d, hd with
  | n + 1, _ => (R_succ b n).symm ▸ Nat.succ_pos _

private lemma R_coprime (b : ℕ) (hd : 0 < d) : b.Coprime (R b d) :=
  match d, hd with
  | n + 1, _ => (R_succ b n).symm ▸ (Nat.coprime_mul_left_add_right b 1 _).mpr (Nat.coprime_one_right b)

private lemma least_power {D A B x y : ℕ} (hb : 1 < b)
    (hD : b.Coprime D) (hA : b.Coprime A) (hxy : x < y)
    (h : D * b^v = A * b^x + B * b^y) : v = x :=
  have dv : b^x ∣ D * b^v :=
    h.symm ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (pow_dvd_pow b hxy.le) B)
  have hx : x ≤ v :=
    (Nat.pow_dvd_pow_iff_le_right hb).mp ((hD.pow_left x).dvd_of_dvd_mul_left dv)
  have hv : ¬ x < v := fun hlt =>
    have dl : b^(x+1) ∣ A * b^x + B * b^y :=
      h ▸ dvd_mul_of_dvd_right (pow_dvd_pow b hlt) D
    have da : b^(x+1) ∣ A * b^x :=
      (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (pow_dvd_pow b hxy) B)).mpr dl
    Nat.not_succ_le_self x ((Nat.pow_dvd_pow_iff_le_right hb).mp
      ((hA.pow_left _).dvd_of_dvd_mul_left da))
  Nat.le_antisymm (Nat.le_of_not_gt hv) hx

private lemma weighted_power (hb : 1 < b) (hd : 0 < d) (he : 0 < e)
    (h : R b (d+e) * b^v = R b e * b^(d+u) + R b d * b^w) :
    v = d + u ∨ v = w :=
  have hc := R_coprime b (Nat.add_pos_left hd e)
  match lt_trichotomy (d+u) w with
  | .inl lt => .inl (least_power hb hc (R_coprime b he) lt h)
  | .inr (.inr gt) =>
    .inr (least_power hb hc (R_coprime b hd) gt (h.trans (Nat.add_comm _ _)))
  | .inr (.inl eq) =>
    have hh : R b (d+e) * b^v = (R b e + R b d) * b^w :=
      h.trans ((congrArg (fun j => R b e * b^j + R b d * b^w) eq).trans
        (Nat.add_mul _ _ _).symm)
    have dv : b^w ∣ R b (d+e) * b^v := hh.symm ▸ dvd_mul_left _ _
    have le : w ≤ v :=
      (Nat.pow_dvd_pow_iff_le_right hb).mp ((hc.pow_left w).dvd_of_dvd_mul_left dv)
    have lt : R b e + R b d < R b (d+e) :=
      calc
        _ < b^d * R b e + R b d := Nat.add_lt_add_right
          (lt_mul_of_one_lt_left (R_pos b he) (one_lt_pow₀ hb hd.ne')) _
        _ = _ := (Nat.add_comm _ _).trans (R_add b d e).symm
    False.elim ((Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_right lt
      (Nat.pow_pos (Nat.zero_lt_of_lt hb)) |>.trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb) le)))) hh.symm)

private lemma three_rows (b n d e : ℕ) :
    R b (d+e) * R b (n+d) =
      R b e * b^d * R b n + R b d * R b (n+d+e) := by
  rw [Nat.add_assoc n, R_add b n (d+e), R_add b n d, R_add b d e]
  ring

private lemma combine (hc : M.Coprime b)
    (h0 : R b n ≡ b^(k+u) [MOD M]) (h1 : R b (n+d) ≡ b^(k+v) [MOD M])
    (h2 : R b (n+d+e) ≡ b^(k+w) [MOD M]) :
    R b (d+e) * b^v ≡ R b e * b^(d+u) + R b d * b^w [MOD M] :=
  Nat.ModEq.cancel_left_of_coprime (hc.pow_right k) <|
    calc
      b^k * (R b (d+e) * b^v) = R b (d+e) * b^(k+v) :=
        (mul_left_comm _ _ _).trans (congrArg _ (pow_add b k v).symm)
      _ ≡ R b (d+e) * R b (n+d) [MOD M] := h1.symm.mul_left _
      _ = _ := three_rows b n d e
      _ ≡ R b e * b^d * b^(k+u) + R b d * b^(k+w) [MOD M] :=
        (h0.mul_left _).add (h2.mul_left _)
      _ = b^k * (R b e * b^(d+u) + R b d * b^w) := by
        simp only [pow_add]
        ring

private lemma diagonal (h0 : R b n ≡ b^(k+u) [MOD M])
    (h1 : R b (n+d) ≡ b^(k+v) [MOD M]) (hv : v = d+u) : M ∣ R b d :=
  Nat.add_modEq_right_iff.mp <|
    calc
      R b d + b^d * R b n = R b (n+d) :=
        (R_add b d n).symm.trans (congrArg _ (Nat.add_comm _ _))
      _ ≡ b^(k+v) [MOD M] := h1
      _ = b^d * b^(k+u) := by rw [hv, Nat.add_left_comm k, pow_add]
      _ ≡ b^d * R b n [MOD M] := h0.symm.mul_left _

private lemma column (hc : M.Coprime b) (h1 : R b n ≡ b^(k+v) [MOD M])
    (h2 : R b (n+e) ≡ b^(k+w) [MOD M]) (hw : v = w) : M ∣ R b e :=
  (hc.pow_right n).dvd_of_dvd_mul_left <| Nat.add_modEq_left_iff.mp <|
    calc
      R b n + b^n * R b e = R b (n+e) := (R_add b n e).symm
      _ ≡ b^(k+w) [MOD M] := h2
      _ = b^(k+v) := congrArg (fun i => b^(k+i)) hw.symm
      _ ≡ R b n [MOD M] := h1.symm

private lemma narrow {x y A B : ℕ} (h : x ≡ y [MOD M])
    (hx : A ≤ x) (hy : A ≤ y) (ux : x ≤ A*B) (uy : y ≤ A*B)
    (hm : A*(B-1) < M) : x = y :=
  have lt : A * B < A + M := by
    have := Nat.mul_sub A B 1
    omega
  Nat.le_antisymm (h.le_of_lt_add (by omega)) (h.symm.le_of_lt_add (by omega))

private lemma affine_bounds {B : ℕ}
    (hu : 1 ≤ b^u) (hw : 1 ≤ b^w) (huB : b^u ≤ B) (hwB : b^w ≤ B) :
    R b (d+e) ≤ R b e * b^(d+u) + R b d * b^w ∧
      R b e * b^(d+u) + R b d * b^w ≤ R b (d+e) * B :=
  have fac : R b (d+e) = R b e * b^d + R b d :=
    (R_add b d e).trans ((Nat.add_comm _ _).trans
      (congrArg (· + R b d) (Nat.mul_comm _ _)))
  have mid : R b e * b^(d+u) + R b d * b^w =
      R b e * b^d * b^u + R b d * b^w := by rw [pow_add, Nat.mul_assoc]
  ⟨calc
      _ = R b e * b^d * 1 + R b d * 1 := by simp [fac]
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ hw)
      _ = _ := mid.symm,
    calc
      _ = _ := mid
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ huB) (Nat.mul_le_mul_left _ hwB)
      _ = _ := (Nat.add_mul _ _ _).symm.trans (congrArg (· * B) fac.symm)⟩

private lemma weighted_cases (hb : 1 < b) (hd : 0 < d) (he : 0 < e)
    (h : R b (d+e) * b^v = R b e * b^(d+u) + R b d * b^w) :
    (v = d+u ∧ w = e+v) ∨ (v = w ∧ u = v) :=
  match weighted_power hb hd he h with
  | .inl hv =>
    have hh : R b e * b^(d+u) + R b d * b^w =
        R b e * b^(d+u) + R b d * b^(e+v) :=
      calc
        _ = _ := h.symm
        _ = _ := by
          rw [Nat.add_comm d e, R_add, Nat.add_mul, pow_add b e v, hv]
          ring
    .inl ⟨hv, (Nat.pow_right_injective hb) <|
      Nat.eq_of_mul_eq_mul_left (R_pos b hd) (Nat.add_left_cancel hh)⟩
  | .inr hv =>
    have hh : R b e * b^(d+u) + R b d * b^w =
        R b e * b^(d+v) + R b d * b^w :=
      calc
        _ = _ := h.symm
        _ = _ := by
          rw [R_add, Nat.add_mul, pow_add b d v, hv]
          ring
    .inr ⟨hv, Nat.add_left_cancel <| Nat.pow_right_injective hb <|
      Nat.eq_of_mul_eq_mul_left (R_pos b he) (Nat.add_right_cancel hh)⟩

private lemma modulus_coprime (hn : 0 < n) (hk : 0 < k)
    (h0 : R b n ≡ b^(k+u) [MOD M]) : M.Coprime b :=
  have dj : M.gcd b ∣ b^(k+u) :=
    (Nat.gcd_dvd_right _ _).trans (dvd_pow_self b (Nat.add_pos_left hk _).ne')
  have dr : M.gcd b ∣ R b n := (h0.dvd_iff (Nat.gcd_dvd_left _ _)).mpr dj
  (Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right M b) (R_coprime b hn)).eq_one_of_dvd dr

/-- A modulus beyond the row and column width bound forces one of two periodic
configurations. The three row indices are n, n+d, n+d+e. The deletion
indices all lie in [k,k+W]. The modulus may be composite. -/
private lemma lift_rigidity {W N : ℕ}
    (hb : 1 < b) (hn : 0 < n) (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (h0 : R b n ≡ b^(k+u) [MOD M]) (h1 : R b (n+d) ≡ b^(k+v) [MOD M])
    (h2 : R b (n+d+e) ≡ b^(k+w) [MOD M])
    (ha : R b (d+e) * b^v ≡ R b e * b^(d+u) + R b d * b^w [MOD N])
    (hm : R b (d+e) * (b^W - 1) < N) :
    M ∣ R b d ∧ M ∣ R b e ∧ ((v = d+u ∧ w = e+v) ∨ (v = w ∧ u = v)) :=
  have hc := modulus_coprime hn hk h0
  have bp := Nat.zero_lt_of_lt hb
  have hbound := affine_bounds (d := d) (e := e)
    (Nat.pow_pos (n := u) bp) (Nat.pow_pos (n := w) bp)
    (Nat.pow_le_pow_right bp hu) (Nat.pow_le_pow_right bp hw)
  have hx : R b (d+e) ≤ R b (d+e) * b^v := Nat.le_mul_of_pos_right _ (Nat.pow_pos bp)
  have H := narrow ha hx hbound.1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right bp hv)) hbound.2 hm
  match weighted_cases hb hd he H with
  | .inl z => ⟨diagonal h0 h1 z.1, diagonal h1 h2 z.2, .inl z⟩
  | .inr z => ⟨column hc h0 h1 z.2, column hc h1 h2 z.1, .inr z⟩

private lemma R_divides {a j : ℕ} (b : ℕ) (h : a ∣ j) : R b a ∣ R b j :=
  match h with
  | ⟨m, hm⟩ =>
    have hmul : ∀ i : ℕ, R b a ∣ R b (a*i) := fun i =>
      Nat.rec (motive := fun r => R b a ∣ R b (a*r))
        (by simp [R])
        (fun t ih => by
          rw [Nat.mul_succ, R_add]
          exact dvd_add ih (dvd_mul_left _ _)) i
    hm.symm ▸ hmul m

private lemma scaled_row {G L a i : ℕ} (hb : 1 < b) (ha : G ∣ R b a)
    (hi : L ∣ i) : R b a * b^i ≡ R b a [MOD G * (b^L-1)] :=
  have hdiv : b^L - 1 ∣ b^i - 1 :=
    calc
      _ = R b L * (b-1) := (geom_sum_mul_of_one_le hb.le L).symm
      _ ∣ R b i * (b-1) := Nat.mul_dvd_mul (R_divides b hi) (dvd_refl _)
      _ = _ := geom_sum_mul_of_one_le hb.le i
  have hpow : 1 ≡ b^i [MOD b^L-1] :=
    (Nat.modEq_iff_dvd' (Nat.pow_pos (Nat.zero_lt_of_lt hb))).mpr hdiv
  have hmul := Nat.ModEq.of_dvd (Nat.mul_dvd_mul ha (dvd_refl (b^L-1)))
    (hpow.symm.mul_left' (R b a))
  by simpa only [Nat.mul_one] using hmul

private lemma extra_factor {g L : ℕ}
    (hb : 1 < b) (gd : g ∣ d) (ge : g ∣ e) (lu : L ∣ u) (lv : L ∣ v) (lw : L ∣ w) :
    R b (d+e) * b^v ≡ R b e * b^(d+u) + R b d * b^w [MOD R b g * (b^L-1)] :=
  calc
    _ ≡ R b (d+e) [MOD R b g * (b^L-1)] :=
      scaled_row hb (R_divides b (dvd_add gd ge)) lv
    _ = b^d * R b e + R b d := (R_add b d e).trans (Nat.add_comm _ _)
    _ ≡ b^d * (R b e * b^u) + R b d * b^w [MOD R b g * (b^L-1)] :=
      ((scaled_row hb (R_divides b ge) lu).symm.mul_left _).add
        (scaled_row hb (R_divides b gd) lw).symm
    _ = _ := by rw [pow_add, mul_left_comm (b^d)]

private lemma delete_mod {j : ℕ} (hj : j < n) (h : M ∣ R b n - b^j) :
    R b n ≡ b^j [MOD M] :=
  have hi : R b (j+1) = b^j + R b j := geom_sum_succ'
  have hle : b^j ≤ R b n :=
    calc
      _ ≤ b^j + R b j := Nat.le_add_right _ _
      _ = _ := hi.symm
      _ ≤ R b (j+1) + b^(j+1) * R b (n-(j+1)) := Nat.le_add_right _ _
      _ = R b n := (R_add b _ _).symm.trans (congrArg _ (Nat.add_sub_of_le hj))
  ((Nat.modEq_iff_dvd' hle).mpr h).symm

private lemma width_bound {g L W : ℕ}
    (hb : 1 < b) (hd : 0 < d) (hl : 0 < L) (hlW : L ≤ W)
    (gd : g ∣ d) (h : M ∣ R b d) :
    M.lcm (R b g * (b^L-1)) ≤ R b (d+e) * (b^W-1) :=
  have dl : Nat.lcm M (R b g * (b^L-1)) ∣ R b d * (b^L-1) :=
    Nat.lcm_dvd (dvd_mul_of_dvd_left h _) (Nat.mul_dvd_mul (R_divides b gd) (dvd_refl _))
  have hp : 0 < R b d * (b^L-1) :=
    Nat.mul_pos (R_pos b hd) (Nat.sub_pos_of_lt (one_lt_pow₀ hb hl.ne'))
  have hu : R b d ≤ R b (d+e) := (R_add b d e).symm ▸ Nat.le_add_right _ _
  (Nat.le_of_dvd hp dl).trans (Nat.mul_le_mul hu
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb) hlW) _))

/-- Three deleted repunits in distinct rows and a window of positive width.
The lcm accounts for the spacings of both row and column indices. -/
theorem three_deletions_bound {g L W : ℕ}
    (hb : 1 < b) (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hl : 0 < L) (hlW : L ≤ W) (gd : g ∣ d) (ge : g ∣ e)
    (lu : L ∣ u) (lv : L ∣ v) (lw : L ∣ w)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (j0 : k+u < n) (j1 : k+v < n+d) (j2 : k+w < n+d+e)
    (f0 : M ∣ R b n - b^(k+u)) (f1 : M ∣ R b (n+d) - b^(k+v))
    (f2 : M ∣ R b (n+d+e) - b^(k+w)) :
    M.lcm (R b g * (b^L-1)) ≤ R b (d+e) * (b^W-1) :=
  have h0 := delete_mod j0 f0
  have h1 := delete_mod j1 f1
  have h2 := delete_mod j2 f2
  have hn := Nat.zero_lt_of_lt j0
  have hc := modulus_coprime hn hk h0
  have ha := Nat.mod_lcm (combine hc h0 h1 h2) (extra_factor hb gd ge lu lv lw)
  le_of_not_gt fun hgt =>
    have hz := lift_rigidity hb hn hk hd he hu hv hw h0 h1 h2 ha hgt
    Nat.not_lt_of_le (width_bound hb hd hl hlW gd hz.1) hgt

/-- The zero-width case has a periodic obstruction in both row gaps. -/
theorem one_column (hk : 0 < k)
    (j : k < n) (f0 : M ∣ R b n - b^k) (f1 : M ∣ R b (n+d) - b^k)
    (f2 : M ∣ R b (n+d+e) - b^k) : M ∣ R b d ∧ M ∣ R b e :=
  have h0 := delete_mod j f0
  have h1 := delete_mod (j.trans_le (Nat.le_add_right _ d)) f1
  have h2 := delete_mod ((j.trans_le (Nat.le_add_right _ d)).trans_le
    (Nat.le_add_right _ e)) f2
  have hc := modulus_coprime (u := 0) (Nat.zero_lt_of_lt j) hk h0
  ⟨column (k := k) (v := 0) (w := 0) hc h0 h1 rfl,
    column (k := k) (v := 0) (w := 0) hc h1 h2 rfl⟩

/-- No congruence on the deletion offsets is needed for this version. -/
theorem common_divisor_bound {W : ℕ}
    (hb : 1 < b) (hk : 0 < k) (hd : 0 < d) (he : 0 < e)
    (hm : 0 < M) (hW : 0 < W)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (j0 : k+u < n) (j1 : k+v < n+d) (j2 : k+w < n+d+e)
    (f0 : M ∣ R b n - b^(k+u)) (f1 : M ∣ R b (n+d) - b^(k+v))
    (f2 : M ∣ R b (n+d+e) - b^(k+w)) :
    M ≤ R b (d+e) * (b^W-1) :=
  have ht := three_deletions_bound hb hk hd he (Nat.zero_lt_one) hW
    (one_dvd d) (one_dvd e) (one_dvd u) (one_dvd v) (one_dvd w)
    hu hv hw j0 j1 j2 f0 f1 f2
  have hp : 0 < R b 1 * (b^1-1) :=
    Nat.mul_pos (R_pos b Nat.zero_lt_one) (Nat.sub_pos_of_lt
      (one_lt_pow₀ hb Nat.one_ne_zero))
  (Nat.le_of_dvd (Nat.lcm_pos hm hp) (Nat.dvd_lcm_left _ _)).trans ht

private lemma same_row {H W : ℕ} (hb : 1 < b) (hk : 0 < k) (hH : 0 < H)
    (j : k+u < n) (j' : k+v < n)
    (f : M ∣ R b n - b^(k+u)) (f' : M ∣ R b n - b^(k+v))
    (huv : u < v) (hv : v ≤ W) (hm : R b H * (b^W-1) < M) : False :=
  have h := delete_mod j f
  have hc := modulus_coprime (Nat.zero_lt_of_lt j) hk h
  have hpow : b^k * b^u ≡ b^k * b^v [MOD M] :=
    calc
      _ = _ := (pow_add b k u).symm
      _ ≡ _ [MOD M] := h.symm.trans (delete_mod j' f')
      _ = _ := pow_add b k v
  have he := Nat.ModEq.cancel_left_of_coprime (hc.pow_right k) hpow
  have hl := he.add_le_of_lt (Nat.pow_lt_pow_right hb huv)
  have bp := Nat.zero_lt_of_lt hb
  have hp : 0 < b^u := Nat.pow_pos bp
  have hu := Nat.pow_le_pow_right bp hv
  have hM := (Nat.le_mul_of_pos_left (b^W-1) (R_pos b hH)).trans_lt hm
  by omega

private lemma R_mono {a z : ℕ} (b : ℕ) (h : a ≤ z) : R b a ≤ R b z :=
  calc
    _ ≤ R b a + b^a * R b (z-a) := Nat.le_add_right _ _
    _ = _ := (R_add b a _).symm.trans (congrArg _ (Nat.add_sub_of_le h))

private lemma increasing_rows {H W x y z : ℕ}
    (hb : 1 < b) (hk : 0 < k) (hW : 0 < W)
    (hu : u ≤ W) (hv : v ≤ W) (hw : w ≤ W)
    (j0 : k+u < x) (j1 : k+v < y) (j2 : k+w < z)
    (f0 : M ∣ R b x - b^(k+u)) (f1 : M ∣ R b y - b^(k+v))
    (f2 : M ∣ R b z - b^(k+w)) (xy : x < y) (yz : y < z)
    (hspan : z ≤ x + H) (hm : R b H * (b^W-1) < M) : False := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le xy.le
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le yz.le
  exact (Nat.not_le_of_lt hm)
    ((common_divisor_bound hb hk (d := d) (e := e) (by omega) (by omega)
      (Nat.zero_lt_of_lt hm) hW hu hv hw j0 j1 j2 f0 f1 f2).trans
        (Nat.mul_le_mul_right _ (R_mono b (by omega))))

private lemma distinct_rows {H W : ℕ} {p q : ℕ × ℕ}
    (hb : 1 < b) (hk : 0 < k) (hH : 0 < H)
    (hp : p.2 ≤ W ∧ k+p.2 < p.1 ∧ M ∣ R b p.1 - b^(k+p.2))
    (hq : q.2 ≤ W ∧ k+q.2 < q.1 ∧ M ∣ R b q.1 - b^(k+q.2))
    (hne : p ≠ q) (hm : R b H * (b^W-1) < M) : p.1 ≠ q.1 :=
  fun he =>
    have hqj : k+q.2 < p.1 := he.symm ▸ hq.2.1
    have hqf : M ∣ R b p.1 - b^(k+q.2) := he.symm ▸ hq.2.2
    match lt_trichotomy p.2 q.2 with
    | .inl h => same_row hb hk hH hp.2.1 hqj hp.2.2 hqf h hq.1 hm
    | .inr (.inl h) => hne (Prod.ext he h)
    | .inr (.inr h) => same_row hb hk hH hqj hp.2.1 hqf hp.2.2 h hp.1 hm

private lemma ordered_card {s : Finset (ℕ × ℕ)}
    (hinj : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.1 ≠ y.1)
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x.1 < y.1 → y.1 < z.1 → False) :
    s.card ≤ 2 :=
  le_of_not_gt fun hc =>
    match Finset.two_lt_card_iff.mp hc with
    | ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ =>
      have xy := lt_or_gt_of_ne (hinj x hx y hy hxy)
      have xz := lt_or_gt_of_ne (hinj x hx z hz hxz)
      have yz := lt_or_gt_of_ne (hinj y hy z hz hyz)
      xy.elim
        (fun a => yz.elim (h x hx y hy z hz a)
          (fun c => xz.elim (fun b => h x hx z hz y hy b c) (fun b => h z hz x hx y hy b a)))
        (fun a => xz.elim (h y hy x hx z hz a)
          (fun b => yz.elim (fun c => h y hy z hz x hx c b) (fun c => h z hz y hy x hx c a)))

/-- A rectangle of rows and deletion offsets has at most two hits.
An element (r,t) means the deletion at absolute index k+t in row r. -/
theorem rectangle_card {H W A : ℕ} (s : Finset (ℕ × ℕ))
    (hb : 1 < b) (hk : 0 < k) (hH : 0 < H) (hW : 0 < W)
    (hm : R b H * (b^W-1) < M)
    (hrow : ∀ p ∈ s, A ≤ p.1 ∧ p.1 ≤ A + H)
    (hit : ∀ p ∈ s, p.2 ≤ W ∧ k+p.2 < p.1 ∧ M ∣ R b p.1 - b^(k+p.2)) :
    s.card ≤ 2 :=
  ordered_card
    (fun x hx y hy hne => distinct_rows hb hk hH (hit x hx) (hit y hy) hne hm)
    (fun x hx y hy z hz xy yz =>
      have fx := hit x hx
      have fy := hit y hy
      have fz := hit z hz
      have hspan := (hrow z hz).2.trans (Nat.add_le_add_right (hrow x hx).1 H)
      increasing_rows hb hk hW fx.1 fy.1 fz.1 fx.2.1 fy.2.1 fz.2.1
        fx.2.2 fy.2.2 fz.2.2 xy yz hspan hm)

end NearRepunit
