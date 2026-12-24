#!/usr/bin/env python3
"""Reproduce the two controls in a fresh disposable copy; no constructor search."""
from pathlib import Path
import argparse, shutil, subprocess
parser=argparse.ArgumentParser()
parser.add_argument("--out",required=True)
args=parser.parse_args()
source=Path(__file__).resolve().parent
destination=Path(args.out).resolve()
if destination.exists():
    raise SystemExit("Destination must not exist.")
destination.mkdir(parents=True)
shutil.copytree(source/"inputs",destination/"inputs")
for p in (destination/"inputs").iterdir():
    p.chmod(0o444)
names=["audit.js","residue_support.js","control.js","joint44_support.js",
       "joint44_control.js","export_joint44_certificate.js"]
for name in names:
    shutil.copy2(source/name,destination/name)
node=shutil.which("node")
if node is None:
    raise SystemExit("Node.js is required.")
for name in ["control.js","joint44_control.js","export_joint44_certificate.js"]:
    subprocess.run([node,str(destination/name)],cwd=destination,check=True)
