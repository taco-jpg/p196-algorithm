import PenultGraph

def main : IO Unit :=
  IO.println ((List.range 12).map (W20ScalarT240.penultDomain 4))
