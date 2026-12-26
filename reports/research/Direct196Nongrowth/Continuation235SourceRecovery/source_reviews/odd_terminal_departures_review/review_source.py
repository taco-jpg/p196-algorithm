#!/usr/bin/env python3
"""Independent source, API, mathematics and literal-audit review; DATA only."""
from source_parser import *

def review(raw):
 inp=json.loads(raw);praw=inp['source_packet'];p=json.loads(praw);checks=[]
 def ok(name,value):
  if not value:raise AssertionError(name)
  checks.append({'name':name,'pass':True})
 def has(name,body,terms):
  for t in terms:ok(name+' '+t,compact(t) in compact(body))
 ok('genuine complete frozen d4cd packet',pin(praw)=={'bytes':2374923,'sha256':'64cab8d117159fed293a82ded6dbe94a32fc4b7258cfe77909090538aeeb7ea0','git_blob':'d4cd2a777b4e461f57e845e65550bdca3d7d368b'})
 fs=p['files'];ok('complete39 packet files',len(fs)==p['file_count']==39)
 for name,d in fs.items():ok('whole packet member '+name,pin(d['content'])=={k:d[k] for k in ['bytes','sha256','git_blob']})
 text=lambda n:fs[n]['content'];obj=lambda n:json.loads(text(n))
 source=text('OneLowTwoBackOddTerminalDepartures.lean.txt');audit=text('ImportedAudit.lean.txt');meta=obj('ENDPOINTS.json');c=obj('CONSTRUCTION.json');prov=obj('PROVENANCE.json')
 parent=text('context/Parent.lean.txt');current=inp['parent_r1_source'];three=text('context/ThreeAdvance.lean.txt');noten=text('context/NoTen.lean.txt')
 pr=json.loads(inp['parent_full_source_review']);r1=json.loads(inp['parent_r1_source_review']);binding=json.loads(inp['parent_r1_descendant_binding']);tr=json.loads(inp['three_advance_source_review'])
 module='P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures';pm='P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor';tm='P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance';nm='P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen'
 publics=['actual_low_zero_one_zero_back_one_zero_zero','actual_low_zero_one_one_back_one_one_zero','physical_strict_odd_terminal_successor','selected_odd_one_ten_terminal_departures'];counts=[15,16,20,29]
 ds=declarations(source);pd=declarations(parent);cd=declarations(current);td=declarations(three);nd=declarations(noten)
 ok('all current source/audit pins agree',pin(source)==p['source']==meta['source']==c['source'] and pin(audit)==p['audit']==meta['audit']==c['audit'])
 ok('module and full4 scope',p['module']==meta['module']==c['module']==module and p['full_endpoint_count']==meta['full_endpoint_count']==4 and p['argument_counts']==counts)
 ok('three exact literal imports',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==prov['literal_imports']==[pm,tm,nm])
 ok('only four declared public endpoints',[n for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==publics)
 for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('strict source option '+opt,opt in source)
 ok('no new assumption or unsafe/native escape',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque)\b',source) is None)
 ok('available contradiction and Nat interfaces only',not re.search(r'\bby_contra\b|Nat\.strong_induction_on|(?<!\.)\ble_refl\b',source))
 ok('historical parent full review exact',pin(inp['parent_full_source_review'])['git_blob']=='acd75ef779b0ac7c7cb56e341396cb725eb2de2d' and pr['check_count']==406 and pr['finding_count']==23 and pr['source']==pin(parent)==prov['parent']['source'])
 ok('current parent R1 distinct approval',pin(inp['parent_r1_source_review'])['git_blob']=='1ee551edbad74973c784548594387bd317d6cd4f' and r1['check_count']==183 and r1['finding_count']==12 and r1['source']==pin(current))
 ok('current parent exact plus13 proof delta',current==parent.replace('    rw [hTLow]\n','    rw [hTLow,Nat.add_zero]\n',1) and len(current.encode())==len(parent.encode())+13)
 ok('same complete parent public headers',all(d['header']==cd[n]['header'] for n,d in pd.items() if d['kind']=='theorem' and not d['private']))
 ok('current-parent descendant binding is exact',pin(inp['parent_r1_descendant_binding'])==r1['descendant_binding'] and binding['descendant_source']==pin(source) and binding['descendant_audit']==pin(audit) and binding['current_dependency']['source']==pin(current))
 ok('current parent unchanged full4 audit',r1['audit']==pr['audit']==binding['current_dependency']['audit'])
 ok('R1 delta did not approve this new descendant',r1['descendant_new_source_approval']=='SEPARATE_REVIEW_PENDING')
 ok('ThreeAdvance independent source authority exact',pin(inp['three_advance_source_review'])['git_blob']=='5de77874f8c6e6490c96b8700911a40517f0629b' and tr['check_count']==347 and tr['finding_count']==22 and tr['source']==pin(three)==prov['u4_supplier']['source'])
 na=obj('context/NoTenAccepted.json');napi=obj('NoTen_API.json');tapi=obj('SUPPLIER_API.json')
 ok('existing NoTen accepted-source record',na['module_record']['module']==nm and na['module_record']['source']==pin(noten)==prov['u6_obstruction_supplier']['source'] and na['root_admission']==napi['recorded_root_admission']==prov['u6_obstruction_supplier']['saved_root_admission'])
 ok('recorded NoTen root admission locator',na['root_admission']['git_blob']=='de813416985271898a8afbdcb2b8436ff9d997bf')
 nname='actual_one_low_two_reflected_carries_lower_fourteen';tname='actual_low_zero_zero_one_back_zero_one_zero'
 ok('NoTen exact nine-argument public API',nd[nname]['header']==napi['public_endpoint'] and nd[nname]['text']==napi['public_body'] and binders(nd[nname]['header'])[0]==['u','L','i','hu','hi','hU0','hUL','hUB','hTB'])
 ok('NoTen complete accepted type appears in original metadata',compact(nd[nname]['header']) in compact(na['module_record']['original_result']['explicit_type_examples'][0]))
 ok('NoTen lower14 needs no Q or T-low premise','hCover' not in nd[nname]['header'] and 'hTL' not in binders(nd[nname]['header'])[0] and compact(binders(nd[nname]['header'])[2])=='14≤ui')
 ok('ThreeAdvance exact15 supplier API',td[tname]['header']==tapi['public_endpoint'] and len(binders(td[tname]['header'])[0])==15 and td['ThreeNextRows']['text']==tapi['exact_three_rows'])
 copies=obj('COPIED_HELPERS.json');bodies=copies['bodies'];origins=copies['origins']
 pnames=['back_equation','growth_identity','incoming_a_base','matched_balance','matched_incoming','grown_width_lt','predecessor_successor','strict_of_le_ne','strict_departure_rows','matched_cases','same_selected_cover'];tnames=['three_range','three_strict','three_selected','three_offset']
 ok('literal15 helper split11 parent plus4 ThreeAdvance',list(bodies)==pnames+tnames and set(origins)==set(bodies))
 for n in pnames+tnames:
  old=pd if n in pnames else td;path='context/Parent.lean.txt' if n in pnames else 'context/ThreeAdvance.lean.txt';oldsource=parent if n in pnames else three
  ok('whole copied private declaration '+n,ds[n]['text']==old[n]['text']==bodies[n] and ds[n]['private'])
  ok('exact original helper provenance '+n,origins[n]=={'path':path,'source':pin(oldsource)})
  if n in pnames:ok('current repaired parent helper unchanged '+n,cd[n]['text']==bodies[n])
 ok('literal helper include','\n'.join(bodies.values())==text('CopiedHelpers.lean.inc'))
 ok('complete source reassembled from seven literal parts',source==c['header']+'\n'.join(text(n) for n in c['parts'])+'\nend '+module+'\n')
 for n,q in c['part_pins'].items():ok('literal construction part '+n,pin(text(n))==q)
 inherited=pr['definitions'];extra={n:{'parameters':binders(td[n]['header'])[0],'body':td[n]['body']} for n in ['ThreeNextRows','ThreeStrictRows','ThreeExitRows']}
 defs={**inherited,**extra,**{n:{'parameters':binders(d['header'])[0],'body':d['body']} for n,d in ds.items() if d['kind']=='def'}}
 ok('all36 source predicates independently authenticated',len(defs)==36 and defs==c['source_definitions'])
 alpha={};maps={};corpus='\n'.join(d['body'] for d in defs.values())
 for n,d in defs.items():
  local=list(dict.fromkeys(re.findall(r'(?:\blet\s+|[∀∃]\s*)([A-Za-z_][A-Za-z_0-9]*)',d['body'])));mp={k:'audit_'+n+'_'+k for k in local}
  ok('no formal/local shadowing '+n,not set(d['parameters'])&set(local))
  ok('fresh expansion locals '+n,all(re.search(r'\b'+re.escape(v)+r'\b',corpus) is None for v in mp.values()))
  body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:mp.get(m[0],m[0]),d['body']);inv={v:k for k,v in mp.items()}
  ok('exact alpha inverse '+n,re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda m:inv.get(m[0],m[0]),body)==d['body'])
  alpha[n]={'parameters':d['parameters'],'body':body};maps[n]=mp
 ok('complete independent audit substitution map',alpha==c['audit_definitions'] and maps==c['audit_local_binder_renamings'])
 endpoints=[]
 for n,count,e in zip(publics,counts,meta['endpoints']):
  d=ds[n];args,prem,result=binders(d['header']);expanded,order=expand(d['header'],alpha)
  example='example '+expanded+' := by\n  simpa only ['+','.join(order)+'] using ('+module+'.'+n+' '+' '.join(args)+')\n'
  ok('complete source public type '+n,e['source_type']==d['header'] and e['name']==n and e['fully_qualified_name']==module+'.'+n)
  ok('complete literal argument list '+n,args==e['argument_names'] and len(args)==e['argument_count']==count)
  ok('literal fully expanded type '+n,expanded==e['expanded_type'] and order==e['unfolded_definitions'])
  ok('whole full-audit example '+n,example==e['complete_audit_example'])
  ok('all named predicates expanded '+n,not any(re.search(r'\b'+re.escape(x)+r'\b',expanded) for x in defs))
  endpoints.append({'endpoint':module+'.'+n,'argument_count':count,'argument_names':args,'complete_public_header':'theorem '+n+'\n'+d['header'],'complete_literal_audit':example})
 expected='import '+module+'\n\n'+''.join('open '+x+'\n' for x in re.findall(r'^open (.+)$',source,re.M))+'open '+module+'\nset_option autoImplicit false\n\n'+'\n'.join(e['complete_literal_audit'] for e in endpoints)+'\n'+''.join('#print axioms '+e['endpoint']+'\n' for e in endpoints)
 ok('entire137501 byte expanded audit independently regenerated',audit==expected)
 ok('four examples and four exact axiom targets',len(re.findall(r'^example\b',audit,re.M))==4 and re.findall(r'^#print axioms (\S+)',audit,re.M)==[e['endpoint'] for e in endpoints])
 oldargs,oldprem,oldresult=binders(cd['selected_odd_eight_one_ten_corridor']['header']);args,prem,result=binders(ds[publics[-1]]['header'])
 ok('entire original29 premises unchanged',args==oldargs==c['parent_arguments'] and prem==oldprem==c['literal_parent_premises'])
 consequence='(u (i+1)=8 → i+2<selected →\n    let m := ((i+1)+1)+1\n    ∀ count, OddOneTenStop e u E L m selected count →\n      let p := (m+2*count)+1\n      p<selected → OddTerminalSuccessor e u E L p selected)'
 ok('whole parent conclusion plus only strict stop strengthening',result=='\n  ('+oldresult.strip()+') ∧\n  '+consequence and oldresult==c['literal_parent_conclusion'] and consequence==c['literal_new_consequence'])
 rows5=[(10,1,4,9,1,1,1),(11,2,5,10,0,0,0),(11,2,5,11,0,0,1),(11,3,7,14,1,0,0)]
 rows6=[(15,11,4,9,1,1,0),(15,11,4,10,1,1,1)]
 render=lambda rows:' ∨ '.join('('+' ∧ '.join(n+'='+str(v) for n,v in zip(['x','t','r','q','eta','theta','phi'],row))+')' for row in rows)
 ok('all four correlated U5 successor rows literal',compact(defs['OddFiveTerminalRows']['body'])==compact(render(rows5)))
 ok('both correlated U6 successor rows literal',compact(defs['OddSixTerminalRows']['body'])==compact(render(rows6)))
 outgoing={}
 for label,rows,tl,rl,tb in [('five',rows5,1,0,0),('six',rows6,1,1,1)]:
  outgoing[label]=[]
  for index,(x,t,r,q,eta,theta,phi) in enumerate(rows):
   low=(x//10,(t+tl)//10,(r+rl)//10);outgoing[label].append(low)
   for n,v in [('inward bits',all(z in (0,1) for z in [eta,theta,phi])),('U reflected',(x+eta)//10==1),('T reflected',(t+theta)//10==tb),('R reflected',(r+phi)//10==0),('T emission',t==x%10+(x+eta)%10),('R emission',r==(t+tl)%10+(t+theta)%10),('Q emission',q==(r+rl)%10+(r+phi)%10),('retained selected cover',q in (9,10,11,14))]:ok('supplied '+label+' row'+str(index+1)+' '+n,v)
  point=defs['Odd'+label.title()+'TerminalPoint']['body'];fields=split_top(point[point.index('Odd'+label.title()+'TerminalRows'):])
  want=['carry u (j+1)=u j/10','carry T (j+1)=(T j+1)/10','carry R (j+1)='+('R j/10' if label=='five' else '(R j+1)/10')]
  ok('complete '+label+' point with actual three forward carries',len(fields)==4 and [compact(x) for x in fields[1:]]==[compact(x) for x in want])
 ok('six successor outgoing110 in both rows',outgoing['six']==[(1,1,0),(1,1,0)])
 five=ds['five_terminal_scalar']['body'];six=ds['six_terminal_scalar']['body']
 has('five symbolic quotient proof',five,['t+theta≤9','r+phi≤9','t≠9','theta=0','r=9','phi=0','q=18','9≤x ∧ x≤19','x≠9','eta=1','10≤x','x%10=x-10','(x+eta)%10=x+eta-10','t+20=2*x+eta','r=2*t+1+theta','q=2*r+phi','clear hT hR hQ hXM hXEM hTM hTTM hRM hRPM hXB hTB hRB','rcases hCover with h9 | h10 | h11 | h14'])
 has('five four direct row constructors',five,['Or.inl ⟨hx,ht,hr,h9,he,hth,hp⟩','Or.inr (Or.inl ⟨hx,ht,hr,h10,he,hth,hp⟩)','Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h11,he,hth,hp⟩))','Or.inr (Or.inr (Or.inr ⟨hx,ht,hr,h14,he,hth,hp⟩))'])
 has('six symbolic quotient proof',six,['9≤t ∧ t+theta≤19','t≠9','theta=1','r=0','q=1+phi','10≤t','x≠9','10≤x','t+20=2*x+eta','t≤11','r+19=2*t+theta','r≤4','q=2*r+1+phi','9≤q','r=4','t=11','theta=1','x=15','eta=1','by_cases hp : phi=0','Or.inl ⟨hx,ht,hr,hq,he,hth,hp⟩','Or.inr ⟨hx,ht,hr,hq,he,hth,hp1⟩'])
 for index,name in enumerate(publics[:2]):
  d=ds[name];a,h,res=binders(d['header']);expected_args=['u','L','j','hu','hj','hU0','hT0','hR0','hUL','hUB','hTL','hTB','hRL','hRB']+(['hUpper'] if index else [])+['hCover']
  ok('exact point premises '+name,a==expected_args)
  has('actual point ports '+name,h,['hu : Admissible L u','hj : j<L','hUL : carry u j=0','hUB : carry u (L-j)=1','hTL : carry (nextColumns u L) j=1','hTB : carry (nextColumns u L) (L-j)='+str(index),'hRL : carry (nextColumns (nextColumns u L) L) j='+str(index),'hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0'])
  if index:ok('point upper15 explicit only for six','(hUpper : u j≤15)' in h)
  b=d['body'];has('actual point widths and recurrences '+name,b,['exact if_pos (show carry u L=0 from hU0)','exact if_pos (show carry T L=0 from hTNG)','NormalizationBridge.admissible_next u L hu','NormalizationBridge.admissible_next T L hTAdm','back_equation u L j hu hj','back_equation T L j hTAdm hj','back_equation R L j hRAdm hj','L-1-j=L-(j+1)','rw [hIndex,hUL,Nat.add_zero] at hTF','rw [hIndex,hTLow] at hRF','hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF hCoverAt'])
  for q,ad in [('u','hu'),('T','hTAdm'),('R','hRAdm')]:has('actual inward bit and emission '+name+' '+q,b,['carry_bounded '+q+' L '+ad+'.2.2.1 (L-(j+1)) (Nat.sub_le _ _)','folded_emission_no_overflow '+q+' L j hj '+ad+'.2.2.2.1'])
  ok('zero-forward arithmetic normalized '+name,'rw [hUL,Nat.add_zero]' in b and ('rw [hRLow,Nat.add_zero]' in b if not index else 'rw [hRLow]' in b))
 transport=ds[publics[2]]['body'];pa,ph,_=binders(ds[publics[2]]['header'])
 ok('physical20 no additional room/free bits/upper bound',pa==['e','u','E','L','p','selected','he','hu','hEL','heg','heu','hU0','hT0','hR0','hIncoming','hNotNine','hStrict','hSelected','hPrefix','hExit'])
 has('actual strict stop hypotheses',ph,['hIncoming : OddOneTenIncoming e u E L p','hNotNine : u p≠9','hStrict : p<selected','hSelected : selected<E','∀ j, p≤j → j<selected →','Q selected=10 ∨ Q selected=11 ∨ Q selected=14'])
 ok('successor room and rank natural arithmetic header',compact(ds['successor_room']['header'])==compact('(p selected E : Nat) (hStrict : p<selected) (hSelected : selected<E) : p+1≤selected ∧ p+1<E ∧ selected-(p+1)<selected-p'))
 has('all successor geometry internally derived',transport,['let j := p+1','successor_room p selected E hStrict hSelected','j≤selected := hJLe','j<E := hJE','j<L := Nat.lt_trans hjE (grown_width_lt E L hEL)','0<j := Nat.zero_lt_succ p','Q p=9 := hPrefixAt p (Nat.le_refl p) hStrict','same_selected_cover Q p j selected hStart hjLe hPrefixAt hExitAt'])
 has('whole incoming preserved and projected',transport,['have hIncomingCopy := hIncoming','⟨hOldPoint,_hOldLower,_hOldUpper,_hOldBound,_hBackBound,_hInnerBound, _hLowBound,_hOldGrowth,_hOldBalance,hOldValue,hOldLow,_hCase4,_hCase5,_hCase6, _hCase9⟩','⟨hOldRows,hOutU,hOutT,hOutR⟩','strict_departure_rows (u p) (T p) (R p) (Q p)','hRowsAt hQP hNotNine','refine ⟨hIncoming,hStrict,hJLe,hJE,hRank,?_⟩'])
 incoming_fields=split_top(inherited['OddOneTenIncoming']['body'])
 ok('projection matches all15 actual incoming fields',len(incoming_fields)==15 and compact(incoming_fields[9])=='ep=(up-1)+9*carrye(E-p)' and compact(incoming_fields[10])=='carrye(p+1)=carrye(E-p)')
 for u,t,r,eta,theta,phi,low in [(4,9,9,0,1,0,(0,0,1)),(5,12,4,1,0,0,(0,1,0)),(6,14,9,1,1,0,(0,1,1))]:
  ok('actual current U'+str(u)+' outgoing map',((u+1)//10,t//10,(r+1)//10)==low)
  branch=transport.split(':= hFour' if u==4 else ':= hFive' if u==5 else ':= hSix',1)[1];branch=branch.split('  · obtain',1)[0]
  has('actual U'+str(u)+' next six ports',branch,['carry u j='+str(low[0]),'carry T j='+str(low[1]),'carry R j='+str(low[2]),'carry u (L-j)='+str(eta),'carry T (L-j)='+str(theta),'carry R (L-j)='+str(phi),'e p='+str(u-1)+'+9*carry e (E-p)'])
 four_call='OneLowTwoBackThreeAdvance.actual_low_zero_zero_one_back_zero_one_zero u L j hu hjL hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover'
 has('U4 exact existing15 supplier',transport,[four_call,'three_range (u j) (T j) (R j) (Q j)','three_offset (u j) hLower hUpper','matched_incoming e u E L j 3 (u j-3) he hEL heg heu hj0 hjE','three_selected (u j) (T j) (R j) (Q j)','three_strict (u j) (T j) (R j) (Q j)'])
 has('U5 exact new point and matched base4',transport,['actual_low_zero_one_zero_back_one_zero_zero u L j hu hjL hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover','four_offset (u j) hLower hUpper','matched_incoming e u E L j 4 (u j-4) he hEL heg heu hj0 hjE','five_row_selected (u j) (T j) (R j) (Q j)','five_row_strict (u j) (T j) (R j) (Q j)','Or.inr ⟨hEqual,hEleven,hAtExit⟩','Or.inl ⟨hBefore,hQJ,hTen⟩'])
 has('both matched next E alternatives retained',transport,['(u j-3) hEBackJ hMatch.1 hMatch.2','(u j-4) hEBackJ hMatch.1 hMatch.2'])
 for n in ['OddFourTerminalFollowing','OddFiveTerminalFollowing']:
  b=defs[n]['body'];has('both next index alternatives '+n,b,['j<selected','j=selected','OddMatchedCases','carry e (j+1)=carry e (E-j)'])
  ok('whole '+n+' point field retained',('OddFourTerminalPoint' if 'Four' in n else 'OddFiveTerminalPoint')+' u L j' in b)
 has('U6 actual upper15 and full point',transport,['growth_identity e E j he heg hj0 hjE','rw [heu j hjL,hPrevious] at hGrowth','five_previous_upper (u j) (output e j) (carry e (E-(j-1))) (carry e (E-j)) hOutput hEBackJ hGrowth','actual_low_zero_one_one_back_one_one_zero u L j hu hjL hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hUpper hCover','six_row_common (u j) (T j) (R j) (Q j)'])
 has('U6 exact E mismatch uses real equations',transport,['column_equation e j','rw [hCurrentLow] at hColumn','back_equation e E j he hjE','rw [hUJ] at hGrowth','five_fifteen_mismatch (e j) (carry e (E-(j-1))) (carry e (E-j)) (carry e (E-(j+1))) (carry e (j+1)) (output e j)','(he.2.2.1 j hjE) hOldBack hEBackJ hEInner hOutput hGrowth hColumn hBackEquation'])
 mismatch=ds['five_fifteen_mismatch'];has('bounded linear E mismatch premises',mismatch['header'],['hA : a≤18','hAlpha : alpha≤1','hBeta : beta≤1','hDelta : delta≤1','hDigit : digit≤9','15+10*alpha=digit+(5+9*alpha)+beta','digit+10*low=a+alpha','beta=(a+delta)/10','alpha=0 ∧ beta=1 ∧ digit=9 ∧ a=9 ∧ low=0 ∧ delta=1'])
 has('mismatch linear proof order',mismatch['body'],['alpha=0','beta=1','digit=9','low=0','a=9','delta=1','⟨ha0,hb1,hd9,hav9,hl0,hdel1⟩'])
 has('only strict-next contradiction derives new room',transport,['have hEqual : j=selected := by','apply Classical.byContradiction','strict_of_le_ne j selected hjLe hNotEqual','let k := j+1','k≤selected := Nat.succ_le_of_lt hBefore','k<E := Nat.lt_of_le_of_lt hkLe hSelected','k<L := Nat.lt_trans hkE (grown_width_lt E L hEL)','growth_identity e E k he heg hk0 hkE','rw [heu k hkL,hPrevNine,hPrevBackOne,Nat.mul_one] at hNextGrowth','mismatch_nine_upper (u k) (output e k) (carry e (E-k))','(output_bounded e k) hNextBack hNextGrowth'])
 has('accepted NoTen9 same actual successor application',transport,[nm.split('.')[-1]+'.'+nname+' u L k hu hkL hU0 hULNext hEtaJ hThetaJ','fourteen_not_upper_nine (u k) hLarge hSmall'])
 contradiction=transport[transport.index('    have hEqual : j=selected := by'):transport.index('    have hAtExit : Q j=10',transport.index('    have hEqual : j=selected := by'))]
 ok('next contradiction uses no new Q cover or selected choice','hCover' not in contradiction and 'hPrefixAt' not in contradiction and 'choose' not in contradiction)
 sixfields=split_top(defs['OddSixTerminalExit']['body'][defs['OddSixTerminalExit']['body'].index('u p=6'):])
 expected_six=['u p=6','T p=14','R p=9','Q p=9','e p=5+9*carry e (E-p)','carry e j=carry e (E-p)','carry u j=0','carry T j=1','carry R j=1','carry u (L-j)=1','carry T (L-j)=1','carry R (L-j)=0','OddSixTerminalPoint u L j','j=selected','Q j=10','u j=15','T j=11','R j=4','carry u (L-(j+1))=1','carry T (L-(j+1))=1','carry R (L-(j+1))=1','carry u (j+1)=1','carry T (j+1)=1','carry R (j+1)=0','e p=5','carry e (E-p)=0','carry e j=0','e j=9','output e j=9','carry e (E-j)=1','carry e (E-(j+1))=1','carry e (j+1)=0']
 ok('all32 exact U6 equality-profile fields',[compact(x) for x in sixfields]==[compact(x) for x in expected_six])
 has('whole32-field U6 constructor',transport,['six_row_selected (u j) (T j) (R j) (Q j)','⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ, hUBJ,hTBJ,hRBJ,hPoint,hEqual,hQTen,hUJ,hTJ,hRJ,hEtaJ,hThetaJ,hPhiOne, hULNext,hTLNext,hRLNext,hEFive,hOldZeroAt,hELowZero,hENine,hDigitNine, hBackOne,hInnerOne,hNextZero⟩'])
 selected=ds[publics[-1]]['body'];has('selected29 complete original application',selected,['selected_odd_eight_one_ten_corridor '+' '.join(oldargs),'refine ⟨hParent,?_⟩','intro _hEight _hNextStrict','let m := ((i+1)+1)+1','∀ count, OddOneTenStop e u E L m selected count','intro count hStop hStrict','let p := (m+2*count)+1'])
 has('selected29 same stop and entire records preserved',selected,['⟨_hFrame,_hStopLe,_hStopRoom,hNotNine,hIncoming,_hRecords,_hAllNine, _hPosition⟩ := hStop','OddOneTenIncoming e u E L p := hIncoming','u p≠9 := hNotNine','stop_after_start i m count (original_start_before_m i)','hPrefix j (Nat.le_trans hStart hj) hBeforeSelected','physical_strict_odd_terminal_successor e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hAtIncoming hAtNotNine hStrict hSelectedRoom hAtPrefix hExit'])
 ok('selected wrapper introduces no replacement witness',not any(x in selected for x in ['Classical.choose','obtain ⟨count','obtain ⟨selected','∃ selected']))
 ok('only pre-freeze draft supplier correction is claimed',obj('history/SUPPLIER_REUSE_CORRECTION.json') is not None and 'actual_one_low_two_reflected_carries_lower_fourteen' in source)
 findings=[
 'The complete d4cd packet is independently reviewed with no source correction. This is source/API/mathematics review; no new native result or admission is claimed.',
 'Current parent R1 is separately bound by its genuine183+12 delta review. Historical a3a5 source/full406+23 review remains historical; all four public types, all inherited predicates and eleven copied helpers are unchanged.',
 'The four full public statements have15/16/20/29 arguments. All36 predicate definitions, capture-avoiding renamings, four full expanded examples and the entire137501-byte audit are independently regenerated.',
 'Fifteen private declarations are literal copies: eleven from the parent and four from the exact ThreeAdvance supplier. The existing full ThreeAdvance347+22 authority is reused.',
 'The U4 branch uses only the exact15-argument001/010 point. Its entire correlated six-row result, outgoing carries, matched E alternatives and strict/equality subcases are retained.',
 'The U5 scalar proof derives both reflected zero-quotient bounds, excludes T9 and U9, then reduces the actual remainder equations to T+20=2U+eta, R=2T+1+theta and Q=2R+phi.',
 'Splitting the original Q9/10/11/14 cover yields the exact four U5 successor rows. Only these supplied rows were substituted into physical equations; no model census or occurrence claim is made.',
 'The U6 scalar point explicitly takes U<=15. Its consumer derives this bound internally from the actual grown E balance, output<=9 and the actual reflected bit<=1.',
 'For the U6 point, T9 gives Q<=2 and is impossible. The remaining linear equations force U15/T11/R4 with inward11 and the two Q9/Q10 choices; both are retained in the standalone point.',
 'Both new public points derive T/R admissibility at the unchanged width L using the actual nongrowth facts. Every inward bit comes from carry_bounded at the actual reflected index; all three outgoing carries are the true recurrences.',
 'At a strict existing stop p, successor room p+1<=selected and p+1<E is derived from p<selected<E. The selected witness is unchanged and the truncated-natural rank strictly decreases.',
 'The complete original incoming profile is returned unchanged. Its fifteen conjunction fields and three actual forward carries are projected at SAME p; no free-bit replacement is introduced.',
 'Current strict U4/U5/U6 rows give the exact successor ports001/010,010/100 and011/110. The original Q9 prefix and selected Q10/11/14 supply the next cover including equality.',
 'U4 uses previous E base3 and offset U_next-3; U5 uses previous E base4 and offset U_next-4. Both offsets are derived in1..8, so the copied matched-incoming theorem applies with all actual correlations.',
 'U5 strictness gives next U10/Q9, while equality retains U11 and all three Q exit values. The whole four-row point remains present in either case.',
 'In the U6 branch, actual growth, column and reflected recurrence force previous E5/back0, next E9/output9/back1/inner1 and next E-forward0. The six-variable linear helper retains every required bound.',
 'Assuming the next U15 column is still strict derives room for one more actual column. Its grown E balance gives U<=9, while actual U-low1/U-back1/T-back1 invoke the already accepted NoTen nine-argument lower14 theorem.',
 'That contradiction needs neither a new Q cover nor a T-low assumption. The exact NoTen public type, complete saved accepted-source record and de813 Root admission locator are bound without new binary or original reads.',
 'Therefore the U15 successor equals SAME selected. Its retained exit values eliminate the Q9 row and force Q10 with inward111 and outgoing110; all32 correlated equality-profile fields are returned.',
 'The selected29 wrapper preserves the entire prior parent conclusion and every existing count witness. It universally strengthens only strict stops under the existing U8/next-strict guard; terminal equality remains in the original parent.',
 'The wrapper derives the original prefix start<=the actual stop and supplies the physical20 premises internally. There is no replacement count, replacement selected index, extra future room, or induction beyond the retained parent.',
 'Source strictness options and supported Foundation interfaces are retained. Static/Python data checks qualify exact statements and proof structure; they do not replace Lean elaboration or kernel replay.',
 'All previous supplier-search draft history remains explicit and is not described as a native failure. No source edit, native execution, provider-original acquisition, ref update or final Root admission was performed.'
 ]
 return {'schema':'p196-independent-odd-terminal-departures-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS','reviewer':'verification_route','source_author':'support_witness_lean','packet':pin(praw),'module':module,'source':pin(source),'audit':pin(audit),'full_endpoint_count':4,'argument_counts':counts,'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'full_endpoint_table':endpoints,'complete_public_source':source,'complete_literal_audit':audit,'definitions':defs,'copied_helpers':copies,'supplied_correlated_rows':{'five':rows5,'six':rows6},'actual_outgoing_rows':outgoing,'parent':{'historical_source':pin(parent),'historical_full_review':pin(inp['parent_full_source_review']),'current_source':pin(current),'current_r1_review':pin(inp['parent_r1_source_review']),'exact_descendant_binding':binding,'complete_preserved_premises':oldprem,'complete_preserved_conclusion':oldresult,'root_native_admission_claimed':False},'three_advance':{'source':pin(three),'source_review':pin(inp['three_advance_source_review']),'exact_public_supplier':td[tname]['text']},'no_ten':{'source':pin(noten),'exact_public_supplier':nd[nname]['text'],'saved_root_admission_context':na,'new_binary_or_original_reads':0},'source_correction_required':False,'execution':{'python_data_only':True,'native':0,'old_native':0,'provider_original':0,'binary_reads':0,'ref_actions':0},'qualification':'Complete frozen-source, mathematical deductions, exact APIs and literal full audits reviewed. Current parent R1 binding is distinct from historical full review. No new Lean or kernel execution is claimed.'}

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--inputs',required=True);parser.add_argument('--output',required=True);a=parser.parse_args()
 result=review(Path(a.inputs).read_bytes());out=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(out)
 print(json.dumps({'status':result['status'],'checks':result['check_count'],'findings':result['finding_count'],'report':pin(out),'native':0}))
