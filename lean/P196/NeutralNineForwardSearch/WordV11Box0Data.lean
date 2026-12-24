import P196.NeutralNineForwardSearch.Box

namespace NeutralNineForwardSearch.WordV11Box0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def pre : List (List Nat) := [[8],[17],[10]]
def post : List (List Nat) := [[12],[7,8,9,10,11,12,13,14,15,16,17,18],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

def part00 : List (List Nat) := pre ++ [6,7]::post

def part01 : List (List Nat) := pre ++ [8,9]::post

def part02 : List (List Nat) := pre ++ [10,11]::post

def part03 : List (List Nat) := pre ++ [12,13]::post

def part04 : List (List Nat) := pre ++ [14,15]::post

def part05 : List (List Nat) := pre ++ [16,17]::post

end NeutralNineForwardSearch.WordV11Box0
