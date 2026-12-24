import P196.NeutralNineForwardSearch.Box

namespace NeutralNineForwardSearch.WordV11Box2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def pre : List (List Nat) := [[17],[13],[7]]
def post : List (List Nat) := [[13],[0,1,2,3,4,5,6,7,8,9,10,11],[6],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9],[9]]

def part00 : List (List Nat) := pre ++ [7,8]::post

def part01 : List (List Nat) := pre ++ [9,10]::post

def part02 : List (List Nat) := pre ++ [11,12]::post

def part03 : List (List Nat) := pre ++ [13,14]::post

def part04 : List (List Nat) := pre ++ [15,16]::post

def part05 : List (List Nat) := pre ++ [17,18]::post

end NeutralNineForwardSearch.WordV11Box2
