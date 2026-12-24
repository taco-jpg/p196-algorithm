import P196.NeutralNineForwardSearch.Box

namespace NeutralNineForwardSearch.WordV10Box0
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def pre : List (List Nat) := [[8],[5],[13]]
def post : List (List Nat) := [[1],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17],[12],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

def part00 : List (List Nat) := pre ++ [0,1,2]::post

def part01 : List (List Nat) := pre ++ [3,4,5]::post

def part02 : List (List Nat) := pre ++ [6,7,8]::post

def part03 : List (List Nat) := pre ++ [9,10,11]::post

def part04 : List (List Nat) := pre ++ [12,13,14]::post

end NeutralNineForwardSearch.WordV10Box0
