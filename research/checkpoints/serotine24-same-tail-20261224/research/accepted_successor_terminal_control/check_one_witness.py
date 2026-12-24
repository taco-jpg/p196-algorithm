#!/usr/bin/env python3
"""Evaluate one stronger hand-derived candidate with an actually accepted successor; no search."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT=Path('/workspace/scratch/ee28969dc423')
HERE=ROOT/'completewidth/accepted_successor_terminal_control'
SRC=ROOT/'object_overlay'
TABLE=SRC/'P196/N76WidthFourExclusion/WidthFourFrames.lean'
text=TABLE.read_text().split('def frames : List Frame := [',1)[1].split('\n]\n',1)[0]
frames=[]
for row in re.findall(r'\{([^{}]+)\}',text)[:2]:
    frame={}
    for key,value in re.findall(r'(\w+) := (\[[^\]]*\]|true|false|\d+)',row):
        frame[key]=True if value=='true' else False if value=='false' else ast.literal_eval(value)
    assert len(frame)==15
    frames.append(frame)

def normalize(xs,carry):
    digits=[]
    for value in xs:
        digits.append((value+carry)%10)
        carry=(value+carry)//10
    return digits,carry

def evaluate(phase,collar,next_collar,P,Q):
    f=dict(frames[phase])
    high_a=normalize(collar[::-1],[0,1][phase])[0][0]
    f.update(lowIn=[1,0][phase],highLeft0=[high_a]*len(f['highLeft0']),
             highLeft1=[high_a]*len(f['highLeft0']),prefix0=True,prefix1=True,
             targetLeft=[next_collar[-1]]*len(f['targetLeft']))
    X,Y=collar+P,next_collar+Q
    ld,lo=normalize(X,f['lowIn']);rev_hd,hi=normalize(X[::-1],f['highIn']);hd=rev_hd[::-1]
    L=f['lowHead0'] if lo==0 else f['lowHead1']
    H=f['highLeft0'] if hi==0 else f['highLeft1']
    R=f['highRight0'] if lo==0 else f['highRight1']
    prefix=[a+b for a,b in zip(ld,H+hd)]
    raw=[a+b for a,b in zip(ld+L,H+hd+R)]
    target=f['targetLeft']+Y+f['targetRight']
    guards=[f['prefix0'] if hi==0 else f['prefix1'],f['suffix0'] if lo==0 else f['suffix1']]
    step=prefix==(f['targetLeft']+Y)[:len(X)]
    assert len(P)==len(Q)==2 and max(X)<=18 and max(Y)<=18
    assert all(guards) and step and raw[:len(X)]==target[:len(X)]
    return {'phase':phase,'source_free':P,'target_free':Q,'source_row':X,'target_row':Y,
            'actual_frame':f,'actual_high_in':f['highIn'],'low_digits':ld,
            'reverse_normalized_in_forward_order':hd,'low_exit':lo,'high_exit':hi,
            'genuine_guards':guards,'original_step':step,'raw_window':raw,
            'complete_target':target,'raw_terminal':raw[-1],'required_terminal':target[-1],
            'terminal_defect':raw[-1]-target[-1]}

even=[0,16,5,8,3,11,14,9]
odd=[10,7,12,13,11,5,7,4]
first=evaluate(0,even,odd,[0,0],[10,0])
second=evaluate(1,odd,even,[10,0],[0,1])
assert first['target_row']==second['source_row']
assert first['raw_window']==odd+[10,0,1] and second['raw_window']==even+[0,1,10]
assert (first['raw_terminal'],first['required_terminal'])==(1,5)
assert (second['raw_terminal'],second['required_terminal'])==(10,10)
assert second['raw_window']==second['complete_target']
result={'status':'ONE_WITNESS_COMPUTATIONAL_CHECK_PASS_NOT_LEAN_VERIFIED',
 'witness_width':2,'full_row_width':10,'clock_indices':[0,1,2],
 'edges':[first,second],'same_actual_middle_row':True,'bounded_all_three_rows':True,'second_edge_original_accept':True,
 'tested_candidate_count':1,'evaluated_edge_count':2,'enumeration_or_census':False,
 'prior_controls_rerun':False,'native_processes_launched':0,
 'scope':'Finite0-to1-to2 path only. The second edge satisfies original Accept; the first does not. No304*k closing edge is asserted.',
 'prior_review':['global_terminal_control/checkpoint.json',
    'Crop159Coherence.second_after_crop_ge_two already assumes original Accept edges.',
    'TwoColumnCycles contains necessary-prefix witnesses only.'],
 'source_pins':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in
    [TABLE,SRC/'P196/NeutralNineCap/EightBulkPrefixLift.lean',
     SRC/'P196/NeutralNineCap/EightBulkRotation.lean',Path(__file__)]}}
out=HERE/'witness.json';out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':result['status'],'free_rows':[[0,0],[10,0],[0,1]],
 'first_terminal':[1,5],'second_terminal':[10,10],'evaluated_edges':2,
 'native_processes':0,'result':str(out)}))
