#!/usr/bin/env python3
"""Source/API/full-audit checks; direct equations for supplied rows only."""
import argparse,json,re
from pathlib import Path
from data_parser import pin,decls,binders,expand
from build_source import MODULE,PARENT,THREE,NOTEN,PUBLIC,COPIES,OPENS,alpha_definitions

FIVE=[[10,1,4,9,1,1,1],[11,2,5,10,0,0,0],
      [11,2,5,11,0,0,1],[11,3,7,14,1,0,0]]
SIX=[[15,11,4,9,1,1,0],[15,11,4,10,1,1,1]]
THREE_ROWS=[[4,9,9,9,1,1,0],[6,12,4,9,0,0,0],[7,14,9,9,0,1,0],
            [6,12,4,10,0,0,1],[6,12,5,11,0,1,0],[6,13,6,14,1,0,1]]

def check(root):
    read=lambda n:(root/n).read_text()
    checks=[]
    def require(name,condition,evidence=None):
      row={'name':name,'passed':bool(condition)}
      if evidence is not None:row['evidence']=evidence
      checks.append(row)
      if not condition:raise AssertionError(name)
    source=read('OneLowTwoBackOddTerminalDepartures.lean.txt')
    audit=read('ImportedAudit.lean.txt');ds=decls(source)
    endpoints=json.loads(read('ENDPOINTS.json'));construction=json.loads(read('CONSTRUCTION.json'))
    parent=read('context/Parent.lean.txt');pd=decls(parent)
    packet=json.loads(read('context/ParentPacket.json'))
    require('Exact complete immediate parent packet',pin(read('context/ParentPacket.json'))=={
      'bytes':984913,'sha256':'78fd25b16828a0dd99455884e63ad7735bececc12a44ed54fce60d72848452c6',
      'git_blob':'a3a5b9daddba5ae5edded3bdf30fdf74c90f3a1b'})
    require('Exact full parent source body',parent==packet['files']['OneLowTwoBackOddOneTenCorridor.lean.txt']['content'])
    require('Exact parent construction body',read('context/ParentConstruction.json')==packet['files']['CONSTRUCTION.json']['content'])
    require('Exact parent endpoint metadata',read('context/ParentEndpoints.json')==packet['files']['ENDPOINTS.json']['content'])
    require('Exact Foundation source body',read('context/Foundation.lean.txt')==packet['files']['context/Foundation.lean.txt']['content'])
    tri=read('context/ThreeAdvance.lean.txt');td=decls(tri)
    require('Exact ThreeAdvance V2 source',pin(tri)=={
      'bytes':28702,'sha256':'5ee857eac4f50364847a25f5fb3b3afd7f267f969577cf0c1946ef275168cf6b',
      'git_blob':'7454228a4fe62dd4cc2e0972b9db756c9bd6ce51'})
    noten=read('context/NoTen.lean.txt');nd=decls(noten)
    require('Exact NoTen source',pin(noten)=={
      'bytes':9724,'sha256':'7f0c931eba1d358784b64334ff3593b0d73a03bfb1ecf9629272e925aafde7f8',
      'git_blob':'74bc1e13caf566eae80cecdfab4faecaa3c32dd4'})
    accepted=json.loads(read('context/NoTenAccepted.json'))
    require('NoTen source matches saved genuine Root module record',accepted['module_record']['source']==pin(noten))
    require('NoTen saved admission locator is explicit',accepted['root_admission']['git_blob']=='de813416985271898a8afbdcb2b8436ff9d997bf')
    require('Exactly three literal imports',re.findall(r'^import (\S+)$',source,re.M)==[PARENT,THREE,NOTEN])
    require('No trust escape',not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide)\b',source))
    require('Supported contradiction API', 'by_contra' not in source and 'Classical.byContradiction' in source)
    require('Unchanged proof limits',all(x in source for x in [
      'set_option autoImplicit false','set_option Elab.async false',
      'set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']))
    require('Exactly full4 public endpoints',[n for n,d in ds.items() if d['kind']=='theorem' and not d['text'].startswith('private')]==PUBLIC)
    require('Exact full argument counts',[len(binders(ds[n]['header'])[0]) for n in PUBLIC]==[15,16,20,29])
    require('Exact current source pin',endpoints['source']==pin(source))
    require('Exact current audit pin',endpoints['audit']==pin(audit))
    require('Source reconstructs from all exact fragments',source==construction['header']+
      '\n'.join(read(n) for n in construction['parts'])+'\nend '+MODULE+'\n')
    for n,p in construction['part_pins'].items():require('Exact source part '+n,pin(read(n))==p)
    copied=json.loads(read('COPIED_HELPERS.json'))
    require('Fifteen literal helper copies',len(copied['bodies'])==15)
    for path,names in COPIES.items():
      original=read(path);parsed=decls(original)
      for n in names:
        require('Literal private body '+n,ds[n]['text']==parsed[n]['text']==copied['bodies'][n])
        require('Exact helper source pin '+n,copied['origins'][n]=={'path':path,'source':pin(original)})
    scan=json.loads(read('SUPPLIER_SCAN.json'))
    require('Bounded supplier inventory preserved',scan['unique_sources']==93 and scan['headers']==176)
    broad=json.loads(read('UPPER_NINE_SUPPLIER_SCAN.json'))
    require('Broader search records the actual lower14 supplier',any(x['name']=='actual_one_low_two_reflected_carries_lower_fourteen' for x in broad['matches']))
    require('Superseded draft is explicitly pre-freeze',json.loads(read('history/SUPPLIER_REUSE_CORRECTION.json'))['source_native']==0)
    require('No duplicate upper9 physical theorem remains','actual_upper_nine_one_low_two_back_impossible' not in ds)
    supplier=td['actual_low_zero_zero_one_back_zero_one_zero']
    require('ThreeAdvance supplier has exact fifteen arguments',len(binders(supplier['header'])[0])==15)
    require('ThreeAdvance supplier is actually public',not supplier['text'].startswith('private'))
    low14=nd['actual_one_low_two_reflected_carries_lower_fourteen']
    require('NoTen supplier has exact nine arguments',len(binders(low14['header'])[0])==9)
    require('NoTen supplier is public without T-low premise',not low14['text'].startswith('private') and '(hTL' not in low14['header'])
    require('NoTen returns actual lower14',binders(low14['header'])[2].strip()=='14≤u i')
    transport=ds[PUBLIC[2]]['text'];header=ds[PUBLIC[2]]['header']
    require('Exactly one old public point application','OneLowTwoBackThreeAdvance.actual_low_zero_zero_one_back_zero_one_zero' in transport)
    require('Historical ThreeAdvance24 consumer is not substituted','physical_three_advance' not in source)
    require('Actual lower14 supplier used once',transport.count('ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen')==1)
    require('Old scalar lower14 is not copied or reproved','one_low_two_backs_lower_fourteen' not in ds)
    equations=[]
    for name,rows,lows,backs in [('OddFiveTerminalRows',FIVE,[0,1,0],[1,0,0]),
                               ('OddSixTerminalRows',SIX,[0,1,1],[1,1,0])]:
      declared=[list(map(int,m)) for m in re.findall(
        r'x=(\d+) ∧ t=(\d+) ∧ r=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)',ds[name]['body'])]
      require('Exact supplied rows '+name,declared==rows,rows)
      for i,(x,t,r,q,eta,theta,phi) in enumerate(rows):
        direct={'U reflected':(x+eta)//10==backs[0],
          'T reflected':(t+theta)//10==backs[1],
          'R reflected':(r+phi)//10==backs[2],
          'T emission':t==(x+lows[0])%10+(x+eta)%10,
          'R emission':r==(t+lows[1])%10+(t+theta)%10,
          'Q emission':q==(r+lows[2])%10+(r+phi)%10,
          'U outgoing':(x+lows[0])//10 in [0,1],
          'T outgoing':(t+lows[1])//10 in [0,1],
          'R outgoing':(r+lows[2])//10 in [0,1]}
        for n,ok in direct.items():require(name+' row'+str(i+1)+' '+n,ok)
        equations.append({'family':name,'row':i+1,'values':[x,t,r,q,eta,theta,phi],
          'checks':direct,'next_low':[(x+lows[0])//10,(t+lows[1])//10,(r+lows[2])//10],
          'next_back':[eta,theta,phi]})
    exact_three=[list(map(int,m)) for m in re.findall(
      r'x=(\d+) ∧ y=(\d+) ∧ z=(\d+) ∧ q=(\d+) ∧ eta=(\d+) ∧ theta=(\d+) ∧ phi=(\d+)',td['ThreeNextRows']['body'])]
    require('Reused six-row cover remains exact',exact_three==THREE_ROWS)
    for index,row in enumerate(THREE_ROWS):
      x,t,r,q,eta,theta,phi=row
      require('Reused row'+str(index+1)+' exact three reflected equations',
        [(x+eta)//10,(t+theta)//10,(r+phi)//10]==[0,1,0])
      require('Reused row'+str(index+1)+' exact three emission equations',
        [x%10+(x+eta)%10,t%10+(t+theta)%10,(r+1)%10+(r+phi)%10]==[t,r,q])
      require('Reused row'+str(index+1)+' matched base3 offset lies1..8',1<=x-3<=8)
    for n,rl,tb in [(PUBLIC[0],0,0),(PUBLIC[1],1,1)]:
      h=ds[n]['header'];body=ds[n]['text']
      for cut in ['(hUL : carry u j=0)','(hUB : carry u (L-j)=1)',
        '(hTL : carry (nextColumns u L) j=1)',f'(hTB : carry (nextColumns u L) (L-j)={tb})',
        f'(hRL : carry (nextColumns (nextColumns u L) L) j={rl})',
        '(hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)']:
        require(n+' actual cut '+cut,cut in h)
      require(n+' actual cover is explicit','(hCover : let Q :=' in h)
      require(n+' no free scalar carry arguments',not set(binders(h)[0])&{'eta','theta','phi','alpha','beta'})
      require(n+' actual admissibility transport',body.count('NormalizationBridge.admissible_next')==2)
      require(n+' typed nextWidth proofs',body.count('exact if_pos (show carry')==2)
      require(n+' same actual three reflected equations',all('back_equation '+q+' L j' in body for q in ['u','T','R']))
      require(n+' same actual three emission equations',all('folded_emission_no_overflow '+q+' L j' in body for q in ['u','T','R']))
    require('U5 point has no public coefficient bound','(hUpper' not in ds[PUBLIC[0]]['header'])
    require('U6 point names the necessary upper15 explicitly','(hUpper : u j≤15)' in ds[PUBLIC[1]]['header'])
    require('U5 proof splits only supplied Q alternatives','rcases hCover with h9 | h10 | h11 | h14' in ds['five_terminal_scalar']['text'])
    require('U6 proof derives all values before the final phi split',all(x in ds['six_terminal_scalar']['text'] for x in [
      'have hr : r=4','have ht : t=11','have hx : x=15','by_cases hp : phi=0']))
    require('U6 actual upper15 is derived by previous-E growth','five_previous_upper (u j) (output e j)' in transport)
    require('Generic consumer adds no future room/cover/upper assumption',not any(x in binders(header)[0] for x in ['hUpper','hRoom','hNextCover','hNextRoom']))
    require('Both next positions use the same selected cover','same_selected_cover Q p j selected hStart hjLe hPrefixAt hExitAt' in transport)
    require('Successor room/rank derives from current strictness','successor_room p selected E hStrict hSelected' in transport)
    require('All current strict rows derive from exact incoming parent','strict_departure_rows (u p)' in transport and 'hRowsAt hQP hNotNine' in transport)
    require('U4 matched ancestor uses base3 only','matched_incoming e u E L j 3 (u j-3)' in transport)
    require('U5 matched ancestor uses base4 only','matched_incoming e u E L j 4 (u j-4)' in transport)
    require('U6 mismatch does not invoke an offset10 matched helper',transport.count('matched_incoming e u E L j')==2)
    require('Actual E mismatch uses column/reflected equations','five_fifteen_mismatch (e j)' in transport and 'hGrowth hColumn hBackEquation' in transport)
    require('Exact E mismatch six facts are retained',all(x in ds['OddSixTerminalExit']['body'] for x in [
      'e p=5 ∧ carry e (E-p)=0 ∧ carry e j=0',
      'e j=9 ∧ output e j=9 ∧ carry e (E-j)=1',
      'carry e (E-(j+1))=1 ∧ carry e (j+1)=0']))
    require('Mismatch successor room derives only in strict branch',all(x in transport for x in [
      'have hBefore := strict_of_le_ne j selected hjLe hNotEqual',
      'have hkLe : k≤selected := Nat.succ_le_of_lt hBefore',
      'have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelected']))
    contradiction=transport[transport.index('have hEqual : j=selected := by'):transport.index('have hAtExit : Q j=10',transport.index('have hEqual : j=selected := by'))]
    require('No future Q-cover is used for the U6 contradiction','hPrefixAt k' not in contradiction and 'same_selected_cover' not in contradiction)
    require('Actual mismatched growth derives next upper9','mismatch_nine_upper (u k)' in contradiction)
    require('Exact nine-argument NoTen application',
      'u L k hu hkL hU0 hULNext hEtaJ hThetaJ' in contradiction)
    require('U6 selected equality is concluded rather than assumed','j=selected ∧ Q j=10' in ds['OddSixTerminalExit']['body'] and 'hEqual' not in binders(header)[0])
    require('All current correlated point rows remain in conclusion',all(x in source for x in [
      'OddFourTerminalPoint u L j ∧','OddFiveTerminalPoint u L j ∧',
      'OddSixTerminalPoint u L j ∧ j=selected ∧ Q j=10']))
    require('Both aliases for each matched offset are explicit',all('OddMatchedCases (e j) (carry e (E-j)) (carry e (j+1)) (u j-'+str(c)+')' in source for c in [3,4]))
    require('Parent incoming result survives each generic consumer','OddOneTenIncoming e u E L p ∧ p<selected' in ds['OddTerminalSuccessor']['body'])
    require('Every extension strictly decreases same selected distance','selected-(p+1)<selected-p' in ds['OddTerminalSuccessor']['body'])
    old_args,old_pre,old_result=binders(pd['selected_odd_eight_one_ten_corridor']['header'])
    args,pre,result=binders(ds[PUBLIC[3]]['header'])
    require('All29 public premises remain byte-identical',args==old_args and pre==old_pre)
    require('The complete immediate parent result remains first',result.strip()=='('+old_result.strip()+') ∧\n  '+construction['literal_new_consequence'])
    require('Every retained finite count is universally strengthened','∀ count, OddOneTenStop e u E L m selected count →' in result)
    require('Only a strict final stop receives the new implication','p<selected → OddTerminalSuccessor' in result)
    require('No selected/count witness is replaced','∃' not in construction['literal_new_consequence'])
    selected=ds[PUBLIC[3]]['text']
    require('Old selected theorem called with all original29 arguments','selected_odd_eight_one_ten_corridor e u E L i selected' in selected)
    require('Actual stop incoming fields are projected, not supplied anew','hAtIncoming : OddOneTenIncoming e u E L p := hIncoming' in selected)
    require('Original prefix is transported to the same stop','hPrefix j (Nat.le_trans hStart hj) hBeforeSelected' in selected)
    require('Public transport proof avoids broad-context omega','omega' not in transport and 'omega' not in selected)
    definitions={n:(v['parameters'],v['body']) for n,v in construction['source_definitions'].items()}
    auditdefs,renamings=alpha_definitions(definitions)
    require('Exact alpha-conversion metadata',renamings==construction['audit_local_binder_renamings'])
    for name,(parameters,body) in auditdefs.items():
      require('Complete audit definition '+name,construction['audit_definitions'][name]=={'parameters':parameters,'body':body})
      inverse={v:k for k,v in renamings[name].items()}
      restored=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:inverse.get(m[0],m[0]),body)
      require('Exact audit alpha inverse '+name,restored==definitions[name][1])
    expected='import '+MODULE+'\n\n'+''.join('open '+m+'\n' for m in OPENS)
    expected+='open '+MODULE+'\nset_option autoImplicit false\n\n';examples=[]
    for name,entry in zip(PUBLIC,endpoints['endpoints']):
      h=ds[name]['header'];arguments=binders(h)[0];full,order=expand(h,auditdefs)
      require('Complete literal source type '+name,entry['source_type']==h)
      require('Full expanded type '+name,entry['expanded_type']==full)
      example='example '+full+' := by\n  simpa only ['+','.join(order)+'] using ('+MODULE+'.'+name+' '+' '.join(arguments)+')\n'
      require('Complete imported example '+name,entry['complete_audit_example']==example)
      examples.append(example)
    expected+='\n'.join(examples)+'\n'+''.join('#print axioms '+MODULE+'.'+n+'\n' for n in PUBLIC)
    require('Entire full4 audit reconstructs exactly',audit==expected)
    require('Exactly four full examples plus four fully qualified queries',len(re.findall(r'^example ',audit,re.M))==4 and audit.count('#print axioms ')==4)
    findings=[
      'The finite parent stop, every original premise, selected index, prior pair record, equality arm remain literal.',
      'Each existing count is universally strengthened; no stop or exit is reselected.',
      'U4 reuses the exact public001/010 point, keeping its entire six-row result.',
      'The historical ThreeAdvance24 contract is not substituted at different current ports.',
      'Only U5 low010/back100 plus U6 low011/back110 require new bounded points.',
      'U5 normalizes actual quotient/remainder equations, then splits only the supplied Q cover.',
      'All four U5 rows retain actual inward/outgoing carries and both matched E aliases.',
      'U6 upper15 follows from actual E5/E14 history, not an added consumer premise.',
      'U6 produces only U15/T11/R4 with Q9 or Q10.',
      'U15 forces E9/back1/next-low0, previous E5/back0, actual E-inward1.',
      'The offset10 mismatch is not incorrectly passed to the matched offset1..8 helper.',
      'The stricter continuation derives U<=9 from actual growing E9/back1.',
      'The accepted public NoTen lower14 API is reused; its scalar/physical proof is not repeated.',
      'The first narrow supplier scan missed this stronger API because it lacked a T-low binder; exact pre-freeze history is retained.',
      'U6 therefore has immediate SAME-selected Q10; U4/U5 preserve all equality exits.',
      'Every new actual index and next Q cover derive from the retained selected geometry.',
      'Full4 literal audit expansion freshens local binders with exact inverses.',
      'Supplied row checks do not enumerate carry assignments or assert global occurrence.',
      'All current executions are source/data Python checks; native and independent verification remain separate.'
    ]
    report={'schema':'p196-odd-terminal-departures-author-checks-v1',
      'status':'PASS_SOURCE_DATA_ONLY_NATIVE_PENDING','module':MODULE,'source':pin(source),
      'audit':pin(audit),'full_endpoint_count':4,'argument_counts':[15,16,20,29],
      'check_count':len(checks),'finding_count':len(findings),'checks':checks,'findings':findings,
      'supplied_rows_only':equations,'execution':{'python_data_only':True,'native_processes':0,
        'provider_original_reads':0,'binary_reads':0,'ref_changes':0}}
    (root/'AUTHOR_CHECKS.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'checks':len(checks),'findings':len(findings),
      'source':report['source'],'audit':report['audit']}))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('root',nargs='?',default='.')
    check(Path(ap.parse_args().root))
