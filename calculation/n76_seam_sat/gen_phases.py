#!/usr/bin/env python3
"""Generate phases.h (per-phase tables of the cell-level model) from cellspec.phase_tables.
Usage: python3 gen_phases.py > phases.h"""
from cellspec import phase_tables

def one(lst, default=0):
    return lst[0] if lst else default

print("// auto-generated phase tables for N76 seam dynamics")
print("struct Ph{int m,g,lin,hin,LH[2],HR[2],HL[2],okHi,okLo,tL,tR;};")
print("static const Ph PH[76]={")
for t in range(76):
    P = phase_tables(t)
    mask = lambda ok: sum(1 << x for x in ok)
    tL = one(P['tL'], -1) if P['m'] == 1 else -1
    tR = one(P['tR'], -1) if P['m'] == 0 else -1
    print("{%d,%d,%d,%d,{%d,%d},{%d,%d},{%d,%d},%d,%d,%d,%d}," % (
        P['m'], P['g'], P['lin'], P['hin'],
        one(P['LH'][0]), one(P['LH'][1]), one(P['HR'][0]), one(P['HR'][1]),
        one(P['HL'][0]), one(P['HL'][1]), mask(P['okHi']), mask(P['okLo']), tL, tR))
print("};")
