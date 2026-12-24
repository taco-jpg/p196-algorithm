"""Finite no-search controls for the whole-row quotient circuit."""
from pathlib import Path
import hashlib,json,time
from control_mod11 import unit_only,put_value
from quotient_supplement import StreamBits,add10,eleven_times6,quotient_equation,row_quotient,odd_width_charges
HERE=Path(__file__).resolve().parent
COUNTS={};TOTAL={"cases":0,"consistent":0,"contradiction":0}
def fresh(b,width):return [b.fresh() for _ in range(width)]
def check(label,b,bindings,expected,context):
    a={1:True};compatible=all(put_value(a,bits,v) for bits,v in bindings)
    observed=False if not compatible else unit_only(b.clauses,a)[0]
    assert observed==expected,(label,context,observed,expected)
    COUNTS[label]=COUNTS.get(label,0)+1;TOTAL["cases"]+=1
    TOTAL["consistent" if observed else "contradiction"]+=1
def value(bits,a):return sum(1<<i for i,lit in enumerate(bits) if a[abs(lit)]==(lit>0))
def observe(label,b,bindings,output,expected,context):
    a={1:True};assert all(put_value(a,bits,v) for bits,v in bindings)
    ok,a=unit_only(b.clauses,a);assert ok
    assert value(output,a)==expected,(label,context,value(output,a),expected)
    COUNTS[label]=COUNTS.get(label,0)+1;TOTAL["cases"]+=1;TOTAL["consistent"]+=1
def run():
    started=time.monotonic()
    b=StreamBits();k=fresh(b,6);result=eleven_times6(b,k)
    for n in range(64):observe("all_six_bit_quotients_times11",b,[(k,n)],result,11*n,n)
    b=StreamBits();x=fresh(b,5);y=fresh(b,5);result=add10(b,x,y)
    for a in range(32):
        for c in range(32):observe("add10_two_five_bit_inputs",b,[(x,a),(y,c)],result,a+c,(a,c))
    boundaries=[0,1,10,11,31,198,216,414,693,901,1023]
    for a in boundaries:
        for c in boundaries:
            b=StreamBits();result=add10(b,b.const(a,10),b.const(c,10))
            check("overflow_guard_boundaries",b,[],a+c<1024,(a,c))
            if a+c<1024:assert sum(1<<i for i,z in enumerate(result) if z==1)==a+c
    pairs=[(0,0),(0,198),(216,0),(216,198),(1,0),(0,1),(10,11),
           (11,10),(198,198),(198,197),(215,0),(216,197),(18,18),(198,0)]
    for q in range(11):
        b=StreamBits();E=fresh(b,8);O=fresh(b,8);k=fresh(b,6)
        quotient_equation(b,E,O,k,q)
        for e,o in pairs:
            for n in range(64):
                check("bounded_equation_all_k_q",b,[(E,e),(O,o),(k,n)],
                      e+198==o+11*n+q,(e,o,n,q))
    for bad in [-1,11]:
        try:
            b=StreamBits();quotient_equation(b,b.const(0,10),b.const(0,10),b.const(0,6),bad)
        except AssertionError:pass
        else:raise AssertionError(("invalid q accepted",bad))
    for j in range(23):
        for x in [1,11,18]:
            answer=(x if j%2==0 else -x)%11
            E=x if j%2==0 else 0;O=x if j%2 else 0
            n=(E+198-O-answer)//11
            b=StreamBits();v=fresh(b,5)
            row=[b.const(0,5) for _ in range(23)];row[j]=v
            k=row_quotient(b,row,answer)
            check("spatial_impulse_orientation",b,[(v,x),(k,n)],True,(j,x,n))
            check("spatial_impulse_wrong_k",b,[(v,x),(k,n^1)],False,(j,x,n^1))
    charges=odd_width_charges()
    for phase,q in enumerate(charges):
        xs=[(phase+3*j*j+5*j)%19 for j in range(22)]
        prefix=sum(x if j%2==0 else -x for j,x in enumerate(xs))
        xs.append((q-prefix)%11)
        E=sum(xs[::2]);O=sum(xs[1::2])
        assert (E-O)%11==q and 0<=E<=216 and 0<=O<=198
        n=(E+198-O-q)//11;assert 0<=n<=37
        b=StreamBits();k=row_quotient(b,[b.const(x,5) for x in xs],q)
        check("full240_literal_phase_targets",b,[(k,n)],True,(phase,n,q))
        for bit in range(6):
            check("full240_wrong_quotient_bits",b,[(k,n^(1<<bit))],False,(phase,n,bit))
    for bit in range(2):
        E=12*(1 if bit else 2);O=11*(2 if bit else 1)
        q=(E-O)%11;n=(E+198-O-q)//11
        b=StreamBits();v=b.fresh()
        row=[[v,-v] if j%2==0 else [-v,v] for j in range(23)]
        k=row_quotient(b,row,q)
        check("whole_row_signed_literal_aliases",b,[([v],bit),(k,n)],True,(bit,n))
        check("whole_row_alias_wrong_k",b,[([v],bit),(k,n^1)],False,(bit,n^1))
    result={"status":"PASS_QUOTIENT_ALTERNATIVE_FINITE_INTEGER_AND_ALIAS_CONTROLS",
        "method":"fixed-input unit propagation only, no SAT search",
        "controls":COUNTS,"totals":TOTAL,"seconds":time.monotonic()-started,
        "source_sha256":hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "adapter_sha256":hashlib.sha256((HERE/"quotient_supplement.py").read_bytes()).hexdigest(),
        "existing_control_helper_sha256":hashlib.sha256((HERE/"control_mod11.py").read_bytes()).hexdigest(),
        "phase_count":240,"overflow_guard_boundary_cases":len(boundaries)**2,
        "scope":"Software controls only; root owns Lean bounded-quotient equivalence."}
    (HERE/"quotient-controls.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result),flush=True)
if __name__=="__main__":run()
