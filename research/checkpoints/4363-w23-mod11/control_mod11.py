"""Independent finite arithmetic/constant/alias controls, without SAT search.
Only unit consequences of small circuits are used; the oracle is integer arithmetic.
"""
from pathlib import Path
from itertools import product
import hashlib, json, time
from mod11_supplement import StreamBits, projection11, plus11, minus11, row_charge11, odd_width_charges
HERE=Path(__file__).resolve().parent
COUNTS={}
TOTAL={"cases":0,"consistent":0,"contradiction":0}

def add_literal(a,lit,value):
    v=abs(lit); actual=bool(value) if lit>0 else not bool(value)
    if v in a and a[v]!=actual:return False
    a[v]=actual; return True

def put_value(a,bits,value):
    if value<0 or value>=1<<len(bits):return False
    return all(add_literal(a,lit,(value>>i)&1) for i,lit in enumerate(bits))

def unit_only(clauses,initial):
    a=dict(initial)
    while True:
        changed=False
        for clause in clauses:
            unknown=[];satisfied=False
            for lit in clause:
                if abs(lit) not in a:unknown.append(lit)
                elif a[abs(lit)]==(lit>0):
                    satisfied=True;break
            if satisfied:continue
            if not unknown:return False,a
            if len(unknown)==1:
                lit=unknown[0];assert abs(lit) not in a
                a[abs(lit)]=lit>0;changed=True
        if not changed:
            assert all(any(abs(lit) in a and a[abs(lit)]==(lit>0) for lit in c)
                       for c in clauses),"unresolved control"
            return True,a

def control(label,b,bindings,expected,context):
    a={1:True}
    consistent=all(put_value(a,bits,value) for bits,value in bindings)
    observed=False if not consistent else unit_only(b.clauses,a)[0]
    assert observed==expected,(label,context,observed,expected)
    COUNTS[label]=COUNTS.get(label,0)+1;TOTAL["cases"]+=1
    TOTAL["consistent" if observed else "contradiction"]+=1

def fresh(b,width=5):return [b.fresh() for _ in range(width)]

def ordinary(kind,f,values,widths):
    b=StreamBits();inputs=[fresh(b,w) for w in widths]
    result=f(b,*inputs);output=fresh(b);b.eqbits(result,output)
    oracle={"projection":lambda x:x%11,"plus":lambda x,y:(x+y)%11,
            "minus":lambda x,y:(x-y)%11,
            "subtract":lambda x:x-11 if x>=11 else x}[kind]
    targets=range(32) if kind=="subtract" else range(11)
    for xs in product(*values):
        answer=oracle(*xs)
        for target in targets:
            control(kind,b,list(zip(inputs,xs))+[(output,target)],target==answer,(xs,target,widths))

def run():
    started=time.monotonic()
    ordinary("projection",projection11,[range(19)],[5])
    ordinary("plus",plus11,[range(11),range(11)],[5,5])
    ordinary("minus",minus11,[range(11),range(11)],[5,5])
    ordinary("subtract",lambda b,x:b.subtract_if_ge(x,11),[range(32)],[5])
    for width in range(1,5):
        ordinary("projection",projection11,[range(min(19,1<<width))],[width])
    b=StreamBits();x=fresh(b);z=b.ge_const(x,11)
    for value in range(32):
        for bit in range(2):
            control("ge11",b,[(x,value),([z],bit)],bit==(value>=11),(value,bit))
    for value in range(19):
        b=StreamBits();output=fresh(b)
        b.eqbits(projection11(b,b.const(value,max(1,value.bit_length()))),output)
        for target in range(11):
            control("constant_projection",b,[(output,target)],target==value%11,(value,target))
    for name,formula,oracle in [
        ("same_plus",plus11,lambda x:2*x%11),
        ("same_minus",minus11,lambda x:0)]:
        b=StreamBits();x=fresh(b);output=fresh(b);b.eqbits(formula(b,x,x),output)
        for value in range(11):
            for target in range(11):
                control(name,b,[(x,value),(output,target)],target==oracle(value),(value,target))
    for name,formula,oracle in [
        ("complement_plus",plus11,lambda x,y:(x+y)%11),
        ("complement_minus",minus11,lambda x,y:(x-y)%11)]:
        b=StreamBits();x=fresh(b,3);y=[-v for v in x];output=fresh(b)
        b.eqbits(formula(b,x,y),output)
        for value in range(8):
            other=7-value
            for target in range(11):
                control(name,b,[(x,value),(output,target)],target==oracle(value,other),(value,other,target))
    for name,formula,oracle in [
        ("mixed_alias_plus",plus11,lambda x,y:(x+y)%11),
        ("mixed_alias_minus",minus11,lambda x,y:(x-y)%11)]:
        b=StreamBits();v=b.fresh();x=[v,-v,-1,-1,-1];y=[-v,v,-1,-1,-1];output=fresh(b)
        b.eqbits(formula(b,x,y),output)
        for bit in range(2):
            a=1 if bit else 2;c=2 if bit else 1
            for target in range(11):
                control(name,b,[([v],bit),(output,target)],target==oracle(a,c),(a,c,target))
    b=StreamBits();rows=[fresh(b) for _ in range(3)];output=fresh(b)
    b.eqbits(row_charge11(b,rows),output)
    for xs in product([0,1,9,10,11,18],repeat=3):
        answer=(xs[0]-xs[1]+xs[2])%11
        for target in range(11):
            control("three_cell_orientation",b,list(zip(rows,xs))+[(output,target)],target==answer,(xs,target))
    charges=odd_width_charges()
    for phase,wanted in enumerate(charges):
        values=[(phase+3*j*j+5*j)%19 for j in range(23)]
        answer=sum(x if j%2==0 else -x for j,x in enumerate(values))%11
        b=StreamBits();result=row_charge11(b,[b.const(x,5) for x in values])
        output=fresh(b);b.eqbits(result,output)
        for target in range(11):
            control("constant_width23",b,[(output,target)],target==answer,(phase,target))
        witness=[wanted]+[0]*22;b=StreamBits()
        b.eqbits(row_charge11(b,[b.const(x,5) for x in witness]),b.const(wanted,5))
        control("literal_phase_target",b,[],True,(phase,wanted))
    receipt={
        "status":"PASS_SMALL_EXHAUSTIVE_INTEGER_ARITHMETIC_AND_ALIAS_CONTROLS",
        "method":"fixed-input unit propagation only; no search or P196 solver",
        "controls":COUNTS,"totals":TOTAL,"seconds":time.monotonic()-started,
        "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "adapter_sha256":hashlib.sha256((HERE/"mod11_supplement.py").read_bytes()).hexdigest(),
        "table_entries":len(charges),
        "scope":"Computational circuit controls, not a new Lean theorem or encoder correctness proof."}
    (HERE/"controls.json").write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)
if __name__=="__main__":run()
