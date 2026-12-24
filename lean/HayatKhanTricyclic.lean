import Init
set_option autoImplicit false

/-! Basic finite sum over `0, ..., m-1` -/
def sumR : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumR m f + f m

@[simp] theorem sumR_zero (f : Nat → Int) : sumR 0 f = 0 := rfl
@[simp] theorem sumR_succ (m : Nat) (f : Nat → Int) : sumR (m+1) f = sumR m f + f m := rfl

theorem sumR_congr {m : Nat} {f g : Nat → Int} (h : ∀ i, i < m → f i = g i) :
    sumR m f = sumR m g := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [sumR_succ, sumR_succ]
      have h1 : sumR k f = sumR k g := ih (fun i hi => h i (by omega))
      rw [h1, h k (by omega)]

theorem sumR_add (m : Nat) (f g : Nat → Int) :
    sumR m (fun i => f i + g i) = sumR m f + sumR m g := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumR_succ, sumR_succ, ih, sumR_succ]; grind

theorem sumR_sub (m : Nat) (f g : Nat → Int) :
    sumR m (fun i => f i - g i) = sumR m f - sumR m g := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumR_succ, sumR_succ, ih, sumR_succ]; grind

theorem sumR_mul_left (m : Nat) (c : Int) (f : Nat → Int) :
    sumR m (fun i => c * f i) = c * sumR m f := by
  induction m with
  | zero => simp [sumR]
  | succ k ih => rw [sumR_succ, sumR_succ, ih]; grind

theorem sumR_neg (m : Nat) (f : Nat → Int) :
    sumR m (fun i => - f i) = - sumR m f := by
  induction m with
  | zero => rfl
  | succ k ih => rw [sumR_succ, sumR_succ, ih]; grind

theorem sumR_const (m : Nat) (c : Int) : sumR m (fun _ => c) = (m : Int) * c := by
  induction m with
  | zero => simp [sumR]
  | succ k ih => rw [sumR_succ, ih]; simp; grind

/-! Power sums -/
def A (m : Nat) : Int := sumR m (fun j => (j : Int))
def B (m : Nat) : Int := sumR m (fun j => (j : Int)^2)

theorem A_succ (m : Nat) : A (m+1) = A m + (m : Int) := rfl
theorem B_succ (m : Nat) : B (m+1) = B m + (m : Int)^2 := rfl

theorem A_spec (m : Nat) : 2 * A m = (m : Int) * ((m : Int) - 1) := by
  induction m with
  | zero => simp [A, sumR]
  | succ k ih =>
      rw [A_succ]
      grind

theorem B_spec (m : Nat) : 6 * B m = (m : Int) * ((m : Int) - 1) * (2 * (m : Int) - 1) := by
  induction m with
  | zero => simp [B, sumR]
  | succ k ih =>
      rw [B_succ]
      grind

theorem sumR_lin (m : Nat) (c : Int) :
    sumR m (fun j => 2 * (j : Int) - c) = 2 * A m - (m : Int) * c := by
  induction m with
  | zero => simp [A, sumR]
  | succ k ih =>
      rw [sumR_succ, ih, A_succ]
      grind

theorem sumR_sq (m : Nat) (c : Int) :
    sumR m (fun j => (2 * (j : Int) - c)^2) =
      4 * B m - 4 * c * A m + (m : Int) * c^2 := by
  induction m with
  | zero => simp [A, B, sumR]
  | succ k ih =>
      rw [sumR_succ, ih, B_succ, A_succ]
      grind

theorem sumR_i_lin (m : Nat) (c : Int) :
    sumR m (fun i => (i : Int) * (2 * (i : Int) - c)) =
      2 * B m - c * A m := by
  induction m with
  | zero => simp [A, B, sumR]
  | succ k ih =>
      rw [sumR_succ, ih, B_succ, A_succ]
      grind

/-! Exact first Rayleigh summation identity -/
def S1 (m : Nat) : Int := sumR m (fun j => (2 * (j : Int) - ((m : Int) - 1))^2)

theorem rayleigh_S1 (m : Nat) : 3 * S1 m = (m : Int) * ((m : Int)^2 - 1) := by
  unfold S1
  rw [sumR_sq]
  have hA := A_spec m
  have hB := B_spec m
  grind

example : S1 2 = 2 := by unfold S1; decide
example : S1 5 = 40 := by unfold S1; decide
example : 3 * S1 10 = 990 := by decide

/-! Exact identity relating K -/
theorem K_identity (n mu nu : Int) :
    n + 2 * (mu + nu) + 2 * mu * nu = n - 2 + 2 * (mu + 1) * (nu + 1) := by grind

/-! Exact second Rayleigh summation identity -/
def Wx (m : Nat) (c : Int) : Int :=
  sumR m (fun i => ((m : Int) - (i : Int)) * (2 * (i : Int) - c))

theorem sumR_affine (m : Nat) (a b : Int) (f : Nat → Int) :
    sumR m (fun i => (a * (i : Int) + b) * f i) =
      a * sumR m (fun i => (i : Int) * f i) + b * sumR m f := by
  induction m with
  | zero => simp [sumR]
  | succ k ih =>
      rw [sumR_succ, sumR_succ, sumR_succ, ih]
      grind

theorem Wx_decomp (m : Nat) (c : Int) :
    Wx m c = (m : Int) * sumR m (fun i => (2 * (i : Int) - c))
      - sumR m (fun i => (i : Int) * (2 * (i : Int) - c)) := by
  unfold Wx
  have h := sumR_affine m (-1) (m : Int) (fun i => (2 * (i : Int) - c))
  have h' : sumR m (fun i => ((-1) * (i : Int) + (m : Int)) * (2 * (i : Int) - c)) =
            sumR m (fun i => ((m : Int) - (i : Int)) * (2 * (i : Int) - c)) := by
    apply sumR_congr
    intro i _
    grind
  rw [h'] at h
  rw [h, sumR_lin, sumR_i_lin]
  grind

theorem Wx_spec (m : Nat) (c : Int) :
    6 * Wx m c = (m : Int) * (2 * (m : Int)^2 - 2 - 3 * c * ((m : Int) + 1)) := by
  rw [Wx_decomp, sumR_lin, sumR_i_lin]
  have hA := A_spec m
  have hB := B_spec m
  grind

def U (m : Nat) (c : Int) : Int :=
  sumR m (fun j => sumR j (fun i =>
    ((j - i : Nat) : Int) * (2 * (i : Int) - c) * (2 * (j : Int) - c)))

theorem U_succ (m : Nat) (c : Int) :
    U (m + 1) c = U m c + (2 * (m : Int) - c) * Wx m c := by
  unfold U
  rw [sumR_succ]
  have hinner : sumR m (fun i =>
      ((m - i : Nat) : Int) * (2 * (i : Int) - c) * (2 * (m : Int) - c)) =
      (2 * (m : Int) - c) * Wx m c := by
    unfold Wx
    rw [← sumR_mul_left]
    apply sumR_congr
    intro i hi
    have hcast : ((m - i : Nat) : Int) = (m : Int) - (i : Int) := by omega
    rw [hcast]
    grind
  rw [hinner]

theorem U_spec (m : Nat) (c : Int) :
    30 * U m c = (m : Int) * ((m : Int) - 1) * ((m : Int) + 1) *
      (5 * c^2 - 10 * c * (m : Int) + 10 * c + 4 * (m : Int)^2 - 10 * (m : Int) + 4) := by
  induction m with
  | zero => simp [U, sumR]
  | succ k ih =>
      rw [U_succ]
      have hW := Wx_spec k c
      have hstep : 30 * (U k c + (2 * (k : Int) - c) * Wx k c) =
          30 * U k c + 5 * (k : Int) * (2 * (k : Int) - c) *
            (2 * (k : Int)^2 - 2 - 3 * c * ((k : Int) + 1)) := by
        grind
      rw [hstep, ih]
      grind

def absIdx (i j : Nat) : Int :=
  if i ≤ j then ((j - i : Nat) : Int) else ((i - j : Nat) : Int)

theorem absIdx_self (i : Nat) : absIdx i i = 0 := by
  unfold absIdx
  simp

theorem absIdx_symm (i j : Nat) : absIdx i j = absIdx j i := by
  unfold absIdx
  by_cases h : i ≤ j <;> by_cases h' : j ≤ i <;> simp [h, h'] <;> omega

theorem absIdx_of_le {i j : Nat} (h : i ≤ j) : absIdx i j = ((j - i : Nat) : Int) := by
  unfold absIdx
  simp [h]

def TabsF (m : Nat) (f : Nat → Int) : Int :=
  sumR m (fun i => sumR m (fun j => absIdx i j * f i * f j))

def UF (m : Nat) (f : Nat → Int) : Int :=
  sumR m (fun j => sumR j (fun i => ((j - i : Nat) : Int) * f i * f j))

theorem TabsF_succ (m : Nat) (f : Nat → Int) :
    TabsF (m + 1) f = TabsF m f +
      2 * sumR m (fun j => absIdx m j * f m * f j) := by
  unfold TabsF
  rw [sumR_succ]
  -- expand inner sums for i < m
  have hrow : sumR m (fun i => sumR (m + 1) (fun j => absIdx i j * f i * f j)) =
      sumR m (fun i => sumR m (fun j => absIdx i j * f i * f j) +
        absIdx i m * f i * f m) := by
    apply sumR_congr
    intro i _
    rw [sumR_succ]
  rw [hrow, sumR_add]
  have hlast : sumR (m + 1) (fun j => absIdx m j * f m * f j) =
      sumR m (fun j => absIdx m j * f m * f j) + absIdx m m * f m * f m := by
    rw [sumR_succ]
  rw [hlast, absIdx_self]
  have hsymm : sumR m (fun i => absIdx i m * f i * f m) =
      sumR m (fun j => absIdx m j * f m * f j) := by
    apply sumR_congr
    intro i _
    rw [absIdx_symm]
    grind
  rw [hsymm]
  grind

theorem UF_succ (m : Nat) (f : Nat → Int) :
    UF (m + 1) f = UF m f +
      f m * sumR m (fun i => ((m - i : Nat) : Int) * f i) := by
  unfold UF
  rw [sumR_succ]
  have hinner : sumR m (fun i => ((m - i : Nat) : Int) * f i * f m) =
      f m * sumR m (fun i => ((m - i : Nat) : Int) * f i) := by
    rw [← sumR_mul_left]
    apply sumR_congr
    intro i _
    grind
  rw [hinner]

theorem TabsF_eq_two_UF (m : Nat) (f : Nat → Int) : TabsF m f = 2 * UF m f := by
  induction m with
  | zero => simp [TabsF, UF, sumR]
  | succ k ih =>
      rw [TabsF_succ, UF_succ, ih]
      have hb : sumR k (fun j => absIdx k j * f k * f j) =
          f k * sumR k (fun i => ((k - i : Nat) : Int) * f i) := by
        rw [← sumR_mul_left]
        apply sumR_congr
        intro j hj
        have hjk : j ≤ k := by omega
        rw [absIdx_symm k j, absIdx_of_le hjk]
        grind
      rw [hb]
      grind

def Tabs (m : Nat) (c : Int) : Int :=
  TabsF m (fun i => 2 * (i : Int) - c)

def Uf (m : Nat) (c : Int) : Int :=
  UF m (fun i => 2 * (i : Int) - c)

theorem Uf_eq_U (m : Nat) (c : Int) : Uf m c = U m c := by
  unfold Uf UF U
  apply sumR_congr
  intro j _
  apply sumR_congr
  intro i _
  grind

theorem Tabs_eq_two_U (m : Nat) (c : Int) : Tabs m c = 2 * U m c := by
  unfold Tabs
  rw [TabsF_eq_two_UF]
  change 2 * Uf m c = 2 * U m c
  rw [Uf_eq_U]

theorem rayleigh_S2 (m : Nat) :
    15 * Tabs m ((m : Int) - 1) = - ((m : Int) * ((m : Int)^2 - 1) * ((m : Int)^2 + 1)) := by
  unfold Tabs
  rw [TabsF_eq_two_UF]
  -- UF m f with f = 2i - (m-1)
  have hU : UF m (fun i => 2 * (i : Int) - ((m : Int) - 1)) = U m ((m : Int) - 1) := by
    unfold UF U
    apply sumR_congr
    intro j _
    apply sumR_congr
    intro i _
    grind
  rw [hU]
  have h := U_spec m ((m : Int) - 1)
  rw [show 15 * (2 * U m ((m : Int) - 1)) = 30 * U m ((m : Int) - 1) by grind, h]
  grind

/-! Diameter cutoffs -/
theorem cutoff_mu_ge_one (D : Nat) :
    4 * (D * D + 2 * D + 2) - 10 ≤ 5 * (4 * D + 3) → D ≤ 4 := by
  intro h
  by_cases hc : D ≤ 4
  · exact hc
  · have hd : 5 ≤ D := by omega
    have hsq : 5 * D ≤ D * D := Nat.mul_le_mul_right D hd
    omega

theorem cutoff_zero_le_mu_lt_one (D : Nat) :
    2 * (D * D + 2 * D + 2) ≤ 5 * (4 * D + 3) → D ≤ 8 := by
  intro h
  by_cases hc : D ≤ 8
  · exact hc
  · have hd : 9 ≤ D := by omega
    have hsq : 9 * D ≤ D * D := Nat.mul_le_mul_right D hd
    omega

theorem cutoff_mu_neg (D : Nat) :
    D * D + 2 * D + 2 ≤ 10 * D → D ≤ 7 := by
  intro h
  by_cases hc : D ≤ 7
  · exact hc
  · have hd : 8 ≤ D := by omega
    have hsq : 8 * D ≤ D * D := Nat.mul_le_mul_right D hd
    omega

/-! Complete bipartite and regular complete multipartite tricyclic cores -/
theorem complete_bipartite_tricyclic (a b : Nat) (h : (a - 1) * (b - 1) = 3) :
    (a = 2 ∧ b = 4) ∨ (a = 4 ∧ b = 2) := by
  have ha0 : a - 1 ≠ 0 := by intro hh; rw [hh, Nat.zero_mul] at h; omega
  have hb0 : b - 1 ≠ 0 := by intro hh; rw [hh, Nat.mul_zero] at h; omega
  have ha1 : 1 ≤ a - 1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero ha0)
  have hb1 : 1 ≤ b - 1 := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hb0)
  have hab : a - 1 ≤ 3 := by
    by_cases h4 : 4 ≤ a - 1
    · have hle : 4 * (b - 1) ≤ (a - 1) * (b - 1) :=
        Nat.mul_le_mul h4 (Nat.le_refl _)
      have hpos : 4 ≤ 4 * (b - 1) := by
        have := Nat.mul_le_mul_left 4 hb1
        omega
      omega
    · omega
  have hbb : b - 1 ≤ 3 := by
    by_cases h4 : 4 ≤ b - 1
    · have hle : (a - 1) * 4 ≤ (a - 1) * (b - 1) :=
        Nat.mul_le_mul (Nat.le_refl _) h4
      have hpos : 4 ≤ (a - 1) * 4 := by
        have := Nat.mul_le_mul_right 4 ha1
        omega
      omega
    · omega
  have ha_cases : a = 2 ∨ a = 3 ∨ a = 4 := by omega
  rcases ha_cases with rfl | rfl | rfl
  · left; constructor; rfl; simp at h; omega
  · omega
  · right; constructor; rfl; simp at h; omega

theorem regular_complete_multipartite_tricyclic (k a : Int)
    (hk : 2 ≤ k) (ha : 1 ≤ a) (h : k * ((k - 1) * a^2 - 2 * a) = 4) :
    k = 4 ∧ a = 1 := by
  have hale2 : a ≤ 2 := by
    by_cases h3 : 3 ≤ a
    · have hsq : 3 * a ≤ a^2 := by
        have hh : 0 ≤ a * (a - 3) := Int.mul_nonneg (by omega) (by omega)
        grind
      have hk1 : 1 ≤ k - 1 := by omega
      have hnn : 0 ≤ a^2 := by
        have : 0 ≤ a * a := Int.mul_nonneg (by omega) (by omega)
        grind
      have hmul : a^2 ≤ (k - 1) * a^2 := by
        have := Int.mul_le_mul_of_nonneg_right hk1 hnn
        grind
      have hge : 3 ≤ (k - 1) * a^2 - 2 * a := by omega
      have hk3 : 6 ≤ k * 3 := by
        have := Int.mul_le_mul_of_nonneg_right hk (by omega : (0 : Int) ≤ 3)
        grind
      have hmon : k * 3 ≤ k * ((k - 1) * a^2 - 2 * a) :=
        Int.mul_le_mul_of_nonneg_left hge (by omega)
      omega
    · omega
  have hcases_a : a = 1 ∨ a = 2 := by omega
  rcases hcases_a with ha1 | ha2
  · subst ha1
    have hk_eq : k * (k - 3) = 4 := by grind
    have hk5 : k ≤ 5 := by
      by_cases hk6 : 6 ≤ k
      · have hnn : 0 ≤ k - 3 := by omega
        have hmul : 6 * (k - 3) ≤ k * (k - 3) := by
          have := Int.mul_le_mul_of_nonneg_right hk6 hnn
          grind
        have hge : 18 ≤ 6 * (k - 3) := by
          have := Int.mul_le_mul_of_nonneg_left (by omega : (3 : Int) ≤ k - 3)
            (by omega : (0 : Int) ≤ 6)
          grind
        omega
      · omega
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl <;> omega
  · subst ha2
    have hk_eq2 : k * ((k - 1) * 4 - 4) = 4 := by grind
    have hk3 : 3 ≤ k := by
      have hk2 : k = 2 ∨ 3 ≤ k := by omega
      rcases hk2 with rfl | hk
      · omega
      · exact hk
    have hk8 : 4 ≤ (k - 1) * 4 - 4 := by omega
    have hprod : 12 ≤ k * ((k - 1) * 4 - 4) := by
      have h1 : 3 * 4 ≤ k * 4 := by
        have := Int.mul_le_mul_of_nonneg_right hk3 (by omega : (0 : Int) ≤ 4)
        grind
      have h2 : k * 4 ≤ k * ((k - 1) * 4 - 4) :=
        Int.mul_le_mul_of_nonneg_left hk8 (by omega)
      omega
    omega

/-! Exact distance-matrix annihilation certificates -/
def sumFin (n : Nat) (f : Fin n → Int) : Int :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

def matAdd {n : Nat} (M N : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => M i j + N i j

def matScale {n : Nat} (c : Int) (M : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => c * M i j

def matMul {n : Nat} (M N : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => sumFin n (fun k => M i k * N k j)

def matId (n : Nat) : Fin n → Fin n → Int :=
  fun i j => if i = j then 1 else 0

def zeroMat (n : Nat) : Fin n → Fin n → Int :=
  fun _ _ => 0

def D24 : Fin 6 → Fin 6 → Int :=
  fun i j => if i = j then 0 else if (i.val < 2) = (j.val < 2) then 2 else 1

def D4 : Fin 4 → Fin 4 → Int :=
  fun i j => if i = j then 0 else 1

theorem k24_annihilator_pointwise (i j : Fin 6) :
    matMul (matAdd D24 (matScale 2 (matId 6)))
      (matAdd (matAdd (matMul D24 D24) (matScale (-8) D24)) (matScale 4 (matId 6))) i j = 0 := by
  revert i j
  decide

theorem k4_annihilator_pointwise (i j : Fin 4) :
    matMul (matAdd D4 (matScale (-3) (matId 4))) (matAdd D4 (matId 4)) i j = 0 := by
  revert i j
  decide

theorem k24_annihilator :
    matMul (matAdd D24 (matScale 2 (matId 6)))
      (matAdd (matAdd (matMul D24 D24) (matScale (-8) D24)) (matScale 4 (matId 6))) =
      zeroMat 6 := by
  funext i j
  exact k24_annihilator_pointwise i j

theorem k4_annihilator :
    matMul (matAdd D4 (matScale (-3) (matId 4))) (matAdd D4 (matId 4)) = zeroMat 4 := by
  funext i j
  exact k4_annihilator_pointwise i j

/-! Anti-vacuity: concrete inhabiting example and numerical sanity checks -/
structure TricyclicSpec where
  n : Nat
  m : Nat
  tricyclic : m = n + 2

def k24Spec : TricyclicSpec := ⟨6, 8, by decide⟩

example : k24Spec.n = 6 ∧ k24Spec.m = 8 := by decide
example : D24 0 0 = 0 ∧ D24 0 1 = 2 ∧ D24 0 2 = 1 ∧ D24 2 3 = 2 := by decide
example : D4 0 0 = 0 ∧ D4 0 1 = 1 := by decide
example : Tabs 3 2 = -16 := by decide
example : 15 * Tabs 3 2 = -240 := by decide
example : 30 * U 5 4 = 5 * 4 * 6 * (5 * 16 - 10 * 4 * 5 + 10 * 4 + 4 * 25 - 10 * 5 + 4) := by decide
