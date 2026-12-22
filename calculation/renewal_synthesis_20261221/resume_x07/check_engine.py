"""Independent controls for the CNF implementation, including a known cycle."""
import json,time
from pathlib import Path
from pairword_cnf import Circuit,PairwordEngine,verify_candidate_path


def pin(word,value):
    return [x if (value>>i)&1 else -x for i,x in enumerate(word)]


def local_controls(base):
    c=Circuit();e=PairwordEngine(c,base)
    p=e.coefficient();cin=c.new();d,cout=e.column(p,cin)
    count=0
    for a in range(2*base-1):
        for carry in (0,1):
            assumptions=pin(p,a)+[cin if carry else -cin]
            assert c.solver.solve(assumptions=assumptions)
            model={abs(x):x>0 for x in c.solver.get_model()}
            actual=(c.eval_word(d,model),int(model[abs(cout)]==(cout>0)))
            expected=((a+carry)%base,(a+carry)//base)
            assert actual==expected,(base,a,carry,actual,expected)
            for bit in d+(cout,):
                flipped=-bit if model[abs(bit)]==(bit>0) else bit
                assert not c.solver.solve(assumptions=assumptions+[flipped])
            count+=1
    c.close()
    c=Circuit();e=PairwordEngine(c,base)
    a=e.digit();b=e.digit();s=c.add(a,b);comp=e.complement(a)
    for x in range(base):
        for y in range(base):
            assert c.solver.solve(assumptions=pin(a,x)+pin(b,y))
            model={abs(z):z>0 for z in c.solver.get_model()}
            assert c.eval_word(s,model)==x+y
            assert c.eval_word(comp,model)==base-1-x
    c.close()
    return {'base':base,'normalization_cases':count,'adder_cases':base*base,
            'unique_normalization_outputs_checked':True,'status':'passed'}


def binary_positive_control():
    c=Circuit();e=PairwordEngine(c,2)
    dv=lambda x:c.const(x,1)
    records=[]
    for r in (1,2,5):
        b=list(map(dv,[1,1]+[0]*r+[1,0]))
        bt=list(map(dv,[1,1]+[0]*(r+1)+[1,0]))
        source=e.template_pairword(b);target=e.template_pairword(bt)
        rows=e.path(source,target,[1,0,1,0]);records.append((r,source,target,rows))
    out=c.solve(5);assert out['status']=='sat',out
    model=out.pop('_model')
    checked=[]
    for r,src,dst,rows in records:
        result=verify_candidate_path(e,c,src,dst,rows,model)
        checked.append({'r':r,'source':result['numbers'][0],
                        'target':result['numbers'][-1],'steps':4})
    c.close()
    out.update({'base':2,'control':'existing x_r=11 0^r 10; complementary double; four-step growth',
                'source':'p196-algorithm/reports/REPORT_202.md Section 5',
                'checked':checked,'new_decimal_result':False})
    return out


if __name__=='__main__':
    start=time.monotonic()
    out={'local_controls':[local_controls(2),local_controls(10)],
         'binary_positive_control':binary_positive_control(),
         'seconds':time.monotonic()-start}
    Path('engine_controls.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out),flush=True)
