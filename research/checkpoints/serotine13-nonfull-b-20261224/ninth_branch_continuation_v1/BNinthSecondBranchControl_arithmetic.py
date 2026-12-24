"""Recover one EXISTING exact second-branch terminal path, then check arithmetic.

No graph search or transition generation occurs. The first-parent mechanism
is reused from delta_one_nine_control_recovery.py on the saved exact branch
files. This receipt is numerical evidence, not Lean or kernel verification.
"""
from pathlib import Path
import datetime,hashlib,json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
folder=HERE/'delta_one_nine_second_branch'
inputs=[folder/name for name in ['graph.json','transitions.json','terminals.json','report.json']]
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
graph=json.loads(inputs[0].read_text())
transitions=json.loads(inputs[1].read_text())
terminals=json.loads(inputs[2].read_text())
key=lambda x:json.dumps(x,separators=(',',':'))
parent={key(graph[0]):None}
for index,(source,a,y,target) in enumerate(transitions):
    parent.setdefault(key(target),(key(source),a,y,index))
terminal_index=0
states,g,tail,centre=terminals[terminal_index]
cursor=key([states,g]);path=[]
while parent[cursor] is not None:
    previous,a,y,index=parent[cursor]
    source,aa,yy,target=transitions[index]
    assert a==aa and y==yy and key(source)==previous and key(target)==cursor
    path.append({'saved_edge_index':index,'source':source,'input':a,'output':y,'target':target})
    cursor=previous
path.reverse()
half=[edge['input'] for edge in path]
k=len(half);m=k-3
digits=[0]*(2*k)
for i,a in enumerate(half):
    digits[i]=max(a-9,0)
    digits[2*k-1-i]=a-digits[i]
seed=sum(a*10**i for i,a in enumerate(digits))
assert seed==9991995599996000070931 and m==8

def reverse(n):return int(str(n)[::-1])
def ds(n):return list(map(int,str(n)[::-1]))
def qs(n):
    d=ds(n)
    return [x+y for x,y in zip(d,reversed(d))]
def carries(q):
    c=[0]
    for a in q:c.append((a+c[-1])//10)
    return c

values=[seed]
for _ in range(10):values.append(values[-1]+reverse(values[-1]))
rows=[qs(n) for n in values]
carry_rows=[carries(q) for q in rows]
clock=[c[-1] for c in carry_rows[:10]]
widths=[len(str(n)) for n in values]
for j in range(10):
    out=[(a+carry_rows[j][i])%10 for i,a in enumerate(rows[j])]
    if carry_rows[j][-1]:out.append(carry_rows[j][-1])
    assert out==ds(values[j+1])
    assert [x+y for x,y in zip(out,reversed(out))]==rows[j+1]
assert rows[0]==half+half[::-1]
assert rows[0][:3]==[10,12,18]
assert widths==[22,23,23,23,23,24,25,25,25,25,26]
assert clock==[1,0,0,0,1,1,0,0,0,1]
palindrome_times=[i for i,n in enumerate(values) if n==reverse(n)]
assert palindrome_times==[10]
old_path=HERE/'BNineClockControl_arithmetic.json'
old=json.loads(old_path.read_text())
assert rows[0][3:19]==old['coefficient_rows'][0][3:19]
assert rows[1]==old['coefficient_rows'][1]
assert list(map(str,values[2:]))==old['values'][2:]
assert all(n%11==0 for n in values)
assert [n%9 for n in values]==old['shifted_orbit196_mod9']
target=[11,11]+[0]*m+[11,11]
assert rows[9]==target+[0]+target
assert values[9]==(66*10**(m+2)+55)*(10**(m+5)+1)
assert values[10]==121*(10**(m+2)+1)*(10**(m+5)+1)
ninth_path=HERE/'delta_one_ninth_prefix_diagnostic.json'
ninth=json.loads(ninth_path.read_text())
first_guard=next(item for query in ninth['queries'] for item in query['old_guard']
                 if item['word']==[10,12,18])
assert first_guard['lookup']==0
guards=[first_guard]+old['all_original_W3_source_guards'][1:]
assert all(g['word']==rows[i][:3] and g['lookup']==0 for i,g in enumerate(guards))
source=ROOT/'lean/P196Research13/BNinthSecondBranchControl.lean'
record={
    'status':'ARITHMETIC_CONTROL_AND_SAVED_PATH_NOT_LEAN_VERIFICATION',
    'created_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'saved_graph_complete':False,'saved_terminal_index':terminal_index,
    'saved_inputs':[{'path':str(p),'sha256':sha(p)} for p in inputs],
    'reused_recovery_mechanism':{'path':str(HERE/'delta_one_nine_control_recovery.py'),
                               'sha256':sha(HERE/'delta_one_nine_control_recovery.py')},
    'saved_path':path,'saved_terminal':terminals[terminal_index],
    'source_half':half,'m':m,'seed':str(seed),'values':list(map(str,values)),
    'widths':widths,'clock':clock,'coefficient_rows':rows,'carry_traces':carry_rows,
    'all_ten_full_successor_columns_match':True,'palindrome_indices_through10':palindrome_times,
    'comparison_control':{'path':str(old_path),'sha256':sha(old_path),'seed':old['seed']},
    'both_initial_coefficient_words':[old['coefficient_rows'][0],rows[0]],
    'same_original_middle_indices':[3,18],
    'both_first_image_coefficient_words':[old['coefficient_rows'][1],rows[1]],
    'both_first_image_numbers':[old['values'][1],str(values[1])],
    'same_numeric_iterates_from_index':2,'common_second_iterate':str(values[2]),
    'mod11':[n%11 for n in values],'mod9':[n%9 for n in values],
    'shifted_orbit196_mod9':old['shifted_orbit196_mod9'],
    'all_source_guards':guards,'new_first_guard_source':{'path':str(ninth_path),'sha256':sha(ninth_path)},
    'exact_family_parameter':m,'current_family_value':str(values[9]),
    'following_family_value':str(values[10]),
    'lean_counterpart':{'path':str(source),'sha256':sha(source)},
    'native_processes_started':0,'new_graph_search_or_transition_generation':False,
    'actual196_membership_claimed':False,'P196_resolution_claimed':False,
    'scope':'Concrete second-branch control and coalescence; no universal restriction on all second-branch histories.'}
out=HERE/'BNinthSecondBranchControl_arithmetic.json'
out.write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'receipt':str(out),'sha256':sha(out),'source_sha256':sha(source),
                  'saved_path_length':len(path),'seed':str(seed),'m':m,
                  'first_image_numbers':record['both_first_image_numbers'],
                  'common_second_iterate':str(values[2]),
                  'all_full_joins':True,'first_palindrome_step':10},indent=2))
