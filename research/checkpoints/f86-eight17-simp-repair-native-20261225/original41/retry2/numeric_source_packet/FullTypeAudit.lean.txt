import P196.Actual196NongrowthAdjacency.TenNineNumericalControl

open DecimalDigits Lychrel196
open P196.Actual196NongrowthAdjacency.TenNineNumericalControl
set_option autoImplicit false
set_option Elab.async false

example :
    number 0 = 49549860340090 ∧
    number 3 = 1069280788171970 ∧
    number 10 = 99990001210009999 ∧
    (∀ i : Fin 11, Canonical (number i.val) (digit i.val) (width i.val)) ∧
    (∀ i : Fin 10, step (number i.val) = number (i.val + 1)) ∧
    (∀ i : Fin 10, carry (paired i.val) (width i.val) = growth i.val) ∧
    (∀ i : Fin 10, width (i.val + 1) = width i.val + growth i.val) ∧
    (∀ i : Fin 11, number i.val % 11 = 0 ∧ number i.val % 3 ≠ 0) ∧
    (∀ i : Fin 10, ¬ Palindrome (number i.val)) ∧
    [paired 0 0, paired 0 1, paired 0 2, paired 0 3, paired 0 4, paired 0 5] = [4, 18, 5, 4, 13, 11] ∧
    [paired 1 0, paired 1 1, paired 1 2, paired 1 3, paired 1 4, paired 1 5] = [9, 16, 11, 9, 7, 3] ∧
    [paired 2 0, paired 2 1, paired 2 2, paired 2 3, paired 2 4, paired 2 5] = [10, 6, 9, 1, 17, 10] ∧
    [paired 3 0, paired 3 1, paired 3 2, paired 3 3, paired 3 4, paired 3 5, paired 3 6, paired 3 7] = [1, 7, 15, 10, 9, 9, 8, 15] ∧
    [paired 6 0, paired 6 1, paired 6 2, paired 6 3, paired 6 4, paired 6 5, paired 6 6] = [11, 2, 7, 9, 9, 9, 14] ∧
    orbit 49549860340090 3 = 1069280788171970 ∧
    orbit 1069280788171970 7 = 99990001210009999 ∧
    Palindrome (orbit 1069280788171970 7) :=
  P196.Actual196NongrowthAdjacency.TenNineNumericalControl.full_numeric_control

#print axioms P196.Actual196NongrowthAdjacency.TenNineNumericalControl.full_numeric_control
