import P196.NeutralNineForwardSearch.HeldQ0.Residue

namespace NeutralNineForwardSearch.HeldQ0.Offset0
set_option autoImplicit false
set_option Elab.async false

def pre : List (List Nat) := [[17]]
def post : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17],[0,1,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18],[4,5,13,14,18],[14],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]
def box : List (List Nat) := [[17],[3,4,5,6,7,8,12,13,14,15],[0,1,2,3,4,5,6,7,10,11,12,13,14,15,16,17],[0,1,3,4,5,6,7,8,9,10,11,13,14,15,16,17,18],[4,5,13,14,18],[14],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

def part3 : List (List Nat) := pre ++ [3]::post
def part4 : List (List Nat) := pre ++ [4]::post
def part5 : List (List Nat) := pre ++ [5]::post
def part6 : List (List Nat) := pre ++ [6]::post
def part7 : List (List Nat) := pre ++ [7]::post
def part8 : List (List Nat) := pre ++ [8]::post
def part12 : List (List Nat) := pre ++ [12]::post
def part13 : List (List Nat) := pre ++ [13]::post
def part14 : List (List Nat) := pre ++ [14]::post
def part15 : List (List Nat) := pre ++ [15]::post

end NeutralNineForwardSearch.HeldQ0.Offset0
