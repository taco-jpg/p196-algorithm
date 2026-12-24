"""Unverified concrete controls recovered from the bounded nine-row diagnostic.

No search is restarted. Only existing reached terminal records and saved
transitions are used. Decimal arithmetic is checked independently of the
transducer transcription. No actual196 membership is claimed.
"""
from pathlib import Path
import json

here=Path(__file__).resolve().parent
folder=here/'delta_one_nine_prefix_generator'
graph=json.loads((folder/'graph.json').read_text())
transitions=json.loads((folder/'transitions.json').read_text())
terminals=json.loads((folder/'terminals.json').read_text())
key=lambda x:json.dumps(x,separators=(',',':'))
parent={key(graph[0]):None}
for source,a,y,target in transitions:
    parent.setdefault(key(target),(key(source),a,y))
def reverse(n):return int(str(n)[::-1])
def digit_sum_row(n):
    ds=list(map(int,str(n)[::-1]))
    return [a+b for a,b in zip(ds,ds[::-1])]
controls=[]
for states,g,tail,center in terminals:
    cursor=key([states,g]);columns=[]
    while parent[cursor] is not None:
        cursor,a,y=parent[cursor];columns.append(a)
    columns.reverse();k=len(columns)
    digits=[0]*(2*k)
    for i,c in enumerate(columns):
        digits[i]=max(c-9,0)
        digits[2*k-1-i]=c-digits[i]
    assert digits[-1]>0
    n=sum(a*10**i for i,a in enumerate(digits))
    orbit=[n]
    for _ in range(10):orbit.append(orbit[-1]+reverse(orbit[-1]))
    lengths=list(map(lambda x:len(str(x)),orbit))
    carries=[b-a for a,b in zip(lengths,lengths[1:])]
    qfinal=digit_sum_row(orbit[9]);m=k-3
    target=[11,11]+[0]*m+[11,11]
    actual_prefix=columns[:3]
    record={'seed':str(n),'m':m,'k':k,'source_half':columns,
      'source_prefix_is_one_of_exact_two':actual_prefix in [[10,3,9],[10,12,18]],
      'orbit':[str(x) for x in orbit],'lengths':lengths,'carries':carries,
      'final_q':qfinal,'final_B_prefix':qfinal[:m+4]==target,
      'final_center_zero':qfinal[m+4]==0,
      'palindrome_after_final':str(orbit[10])==str(orbit[10])[::-1],
      'earlier_palindrome_times':[i for i,x in enumerate(orbit[:10]) if str(x)==str(x)[::-1]]}
    assert carries[:9]==[1,0,0,0,1,1,0,0,0]
    assert record['final_B_prefix'] and record['final_center_zero'] and record['palindrome_after_final']
    controls.append(record)
report={'status':'UNVERIFIED_CONCRETE_ARITHMETIC_CONTROLS','source_graph_complete':False,
        'actual196_membership_claimed':False,'controls':controls}
(here/'delta_one_nine_control_recovery.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
