#!/usr/bin/env python3
"""Small operational comparison of ground versus explicit-nullary queries.

This script is a solver-export diagnostic, not an exclusion calculation.
"""
import json
from pathlib import Path
import sys
import time
import z3
from column_pdr import encode,answer_script


def run(style):
    fp,target,out=encode(8,'01000101',20,no_query_transforms=True)
    query=target
    if style=='nullary':
        bad=z3.Function('Goal',z3.BoolSort());fp.register_relation(bad)
        fp.rule(bad(),target);query=bad()
    out['style']=style;out['scope']='solver export diagnostic only'
    start=time.monotonic()
    try:out['status']=str(fp.query(query))
    except z3.Z3Exception as exc:
        out['status']='unknown';out['exception']=str(exc)
    out['seconds']=time.monotonic()-start
    try:
        answer=fp.get_answer()
        path=Path('diagnostic_'+style+'.answer.smt2')
        path.write_text(answer_script(answer));out['answer_file']=str(path)
    except z3.Z3Exception as exc:out['answer_error']=str(exc)
    try:
        cover=fp.get_cover_delta(-1,target.decl())
        Path('diagnostic_'+style+'.cover.sexpr').write_text(cover.sexpr()+'\n')
        out['cover_chars']=len(cover.sexpr())
    except z3.Z3Exception as exc:out['cover_error']=str(exc)
    Path('diagnostic_'+style+'.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k in ('status','seconds','style','cover_chars')}
                     | {'exception_prefix':out.get('exception','')[:120]}),flush=True)


if __name__=='__main__':run(sys.argv[1])
