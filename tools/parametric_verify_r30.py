#!/usr/bin/env python3
"""Compatibility command for the canonical two-band decimal return checker (R30)."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'calculation'/'certificates'/'affine-runs'/'two-band-return-checker'))
from parametric import main
if __name__=='__main__':main()
