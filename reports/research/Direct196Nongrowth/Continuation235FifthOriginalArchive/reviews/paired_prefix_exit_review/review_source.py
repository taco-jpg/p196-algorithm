#!/usr/bin/env python3
"""Independent accepted-proof export review. Text/data only; no Lean execution."""
from source_parser import *

def literal(s,n):
 m=re.search(r'^(?:private )?(?:theorem|def) '+re.escape(n)+r'\b',s,re.M);assert m,n
 rest=s[m.end():];z=re.search(r'^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)',rest,re.M)
 return s[m.start():m.end()+z.start()] if z else s[m.start():]

def decls(s):
 out={}
 for m in re.finditer(r'^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z_0-9]*)\b',s,re.M):out[m[1]]=declarations(literal(s,m[1]))[m[1]]
 return out

def review(raw):
 inp=json.loads(raw);praw=inp['source_packet'];p=json.loads(praw);checks=[]
 def ok(n,v):
  if not v:raise AssertionError(n)
  checks.append({'name':n,'pass':True})
 def has(n,b,terms):
  for t in terms:ok(n+' '+t,compact(t) in compact(b))
 ok('genuine88ba whole packet',pin(praw)=={'bytes':227456,'sha256':'3d9ff2d122fed35eaa2a4f9b173897ba92f1806d9280ce0af78d21dc8947b213','git_blob':'88baefb04a7df65b19bb73b0446ac1610184cc3f'})
 fs=p['files'];ok('all24 packet members',len(fs)==p['file_count']==24)
 for n,d in fs.items():ok('whole packet member '+n,pin(d['content'])=={k:d[k] for k in ['bytes','sha256','git_blob']})
 text=lambda n:fs[n]['content'];obj=lambda n:json.loads(text(n))
 source=text('ElevenFiveFourMirroredPairedPrefixExit.lean.txt');audit=text('ImportedAudit.lean.txt');origin=text('context/PairedFirstExit.lean.txt')
 meta=obj('ENDPOINTS.json');c=obj('CONSTRUCTION.json');delta=obj('EXPORT_DELTA.json');prov=obj('PROVENANCE.json');records=obj('context/ACCEPTED_SUPPLIER_RECORDS.json')['accepted']
 module='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedPrefixExit';parent='P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit';pairmodule='P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn'
 name='mirrored_paired_first_non_nine_from_prefix';oldname='mirrored_paired_first_non_nine';ds=decls(source);od=decls(origin)
 ok('exact new source and audit pins',pin(source)==p['source']==meta['source']==c['source']==prov['source'] and pin(audit)==p['audit']==meta['audit']==c['audit']==prov['audit'])
 ok('one new endpoint20 scope',p['module']==meta['module']==c['module']==module and p['full_endpoint_count']==meta['full_endpoint_count']==1 and p['endpoint_argument_counts']==[20])
 ok('sole accepted FirstExit import',re.findall(r'^import (\S+)',source,re.M)==meta['imports']==[parent])
 ok('only one public theorem',[n for n,d in ds.items() if d['kind']=='theorem' and not d['private']]==[name])
 ok('one new four-field predicate',[n for n,d in ds.items() if d['kind']=='def']==['MirroredSelectedPrefix'])
 for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('retained strict option '+option,option in source and option in origin)
 ok('no sorry axiom unsafe native_decide assumption',re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide|opaque)\b',source) is None)
 ok('complete accepted origin source',pin(origin)==delta['origin_source']==c['literal_finite_proof_origin'] and pin(origin)['git_blob']=='f576502bf38b08fdad11601b6569ae6722a59d38')
 accepted=records['five_four_mirrored_paired_first_exit2'];pair=records['five_four_mirrored_seven_five_return2']
 ok('genuine saved Root accepted origin',accepted['module']==parent and {k:accepted['source'][k] for k in ['bytes','sha256','git_blob']}==pin(origin) and accepted['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT')
 ok('exact accepted origin196ca and original12f9 context',accepted['acceptance_blob']==prov['accepted_origin']['admission']=='196ca5ea8c3d57516b86449293795b2a29535df8' and accepted['carrier']==prov['accepted_origin']['custody']=='12f9b046bdc586af0f6b0376bbeae8983007a561')
 for r in accepted['records']:
  ok('retained original supplier record '+r['stage'],r['record']['exit_code']==0 and r['record']['source_sha256']==pin(origin)['sha256'] and r['record']['object_sha256']==accepted['object']['sha256'])
 ok('accepted origin full12/20 types',[(e['endpoint'].split('.')[-1],e['argument_count']) for e in accepted['endpoints']]==[('mirrored_pair_frontier_room',12),(oldname,20)])
 for e in accepted['endpoints']:
  n=e['endpoint'].split('.')[-1];ok('accepted exact public header '+n,od[n]['header']==e['public_header'].strip())
 helper_names=['exit_not_nine','rank_drops_two','shifted_pair_index','advance_start','previous_pair_before_selected','strictly_before','beyond_two_columns','empty_initial_interval','two_nine_columns_before_selected','pair_supplies_next_frame']
 copied=obj('COPIED_HELPERS.json');ok('all and only ten private helpers',[n for n,d in ds.items() if d['private']]==helper_names and list(copied)==c['copied_helpers']==helper_names)
 for n in helper_names:
  b=literal(origin,n);ok('literal accepted helper '+n,literal(source,n)==copied[n]['declaration']==b)
  ok('whole helper origin pin '+n,pin(b)==copied[n]['pin'] and copied[n]['origin']=='context/PairedFirstExit.lean.txt')
 ok('whole helper include',''.join(literal(origin,n) for n in helper_names)==text('CopiedHelpers.lean.inc'))
 old=literal(origin,oldname);new=literal(source,name)
 expected_changes=[{'before':'theorem '+oldname,'after':'theorem '+name,'count':1},{'before':'MirroredSelectedExit','after':'MirroredSelectedPrefix','count':2},{'before':'hSelected.2.2.2.2.2.2.2.2.2.2','after':'hSelected.2.2.2','count':1}]
 ok('exact three export recipes',delta['exact_replacements']==expected_changes)
 result=old
 for i,change in enumerate(expected_changes):
  ok('exact forward occurrence count '+str(i),result.count(change['before'])==change['count']);result=result.replace(change['before'],change['after'])
 ok('whole exported declaration exact forward',result==new==text('PublicPoint.lean.inc')==delta['new_declaration'] and old==delta['original_declaration'])
 for i,change in reversed(list(enumerate(expected_changes))):
  ok('exact inverse occurrence count '+str(i),result.count(change['after'])==change['count']);result=result.replace(change['after'],change['before'])
 ok('whole accepted declaration exact inverse',result==old)
 finite=lambda s:s[s.index('  have hgo :'):s.index('  exact ⟨hSelected,')]
 ok('entire finite induction byte-identical',finite(old)==finite(new)==delta['unchanged_finite_body'])
 ok('complete module assembled from literal parts',source==''.join(text(n) for n in c['source_fragments'])+'end '+module+'\n')
 oldargs,oldprem,oldresult=binders(od[oldname]['header']);args,prem,newresult=binders(ds[name]['header'])
 expected_args=['e','u','E','L','start','k','selected','he','hu','hLE','heg','heu','hU0','hT0','hR0','hTTwo','hFrame','hStart','hBefore','hSelected']
 ok('all original20 arguments and order retained',args==oldargs==expected_args)
 ok('only selected premise type weakened',prem==oldprem.replace('MirroredSelectedExit','MirroredSelectedPrefix'))
 ok('same selected certificate returned plus identical stop',newresult==oldresult.replace('MirroredSelectedExit','MirroredSelectedPrefix'))
 prefix=ds['MirroredSelectedPrefix']['body'];fields=split_top(prefix)
 expected_fields=['start≤selected','selected<L','(MirroredThirdRow u L selected=10 ∨ MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14)','(∀ j, start≤j → j<selected → MirroredThirdRow u L j=9)']
 ok('exact four prefix fields and no hidden cuts',[compact(x) for x in fields]==[compact(x) for x in expected_fields])
 oldselected=od['MirroredSelectedExit']['body'];oldfields=split_top(oldselected[oldselected.index('start≤selected'):])
 ok('old certificate has eleven conjunction fields',len(oldfields)==11)
 normalized=[x.replace('Q ','MirroredThirdRow u L ') for x in [oldfields[0],oldfields[1],oldfields[2],oldfields[-1]]]
 ok('weaker fields exactly old positions1/2/3/11',[compact(x) for x in fields]==[compact(x) for x in normalized])
 ok('previous Q9 and six Q/S/Z cuts removed only from certificate',len(oldfields[3:-1])==7 and 'carry' not in prefix and 'selected-1' not in prefix and not re.search(r'\b(?:S|Z)\b',prefix))
 selected_reads=re.findall(r'\bhSelected(?:\.[12])+',ds[name]['body'])
 ok('all actual selected projections exact',selected_reads==['hSelected.2.1','hSelected.2.2.1','hSelected.2.2.2'])
 ok('no full selected certificate referenced by new executable source','MirroredSelectedExit' not in source)
 ok('start guard and T-low2 remain declared',compact('(hTTwo : carry (nextColumns u L) 2=1)') in compact(prem) and compact('(hStart : start≤k+1) (hBefore : k+1≤selected)') in compact(prem))
 external={n:{'parameters':binders(d['header'])[0],'body':d['body']} for n,d in od.items() if d['kind']=='def' and n!='MirroredThirdRow'}
 own={'MirroredSelectedPrefix':{'parameters':binders(ds['MirroredSelectedPrefix']['header'])[0],'body':prefix}}
 ok('six inherited structural definitions exact',external==c['external_definitions'] and len(external)==6)
 ok('only new prefix definition',own==c['own_definitions'])
 defs={**external,**own};alpha={};maps={};corpus='\n'.join(d['body'] for d in defs.values())
 for n,d in defs.items():
  local=list(dict.fromkeys(re.findall(r'(?:\blet\s+|[∀∃]\s*)([A-Za-z_][A-Za-z_0-9]*)',d['body'])));mp={k:'audit_'+n+'_'+k for k in local}
  ok('no alpha/formal capture '+n,not set(local)&set(d['parameters']))
  ok('fresh local alias names '+n,all(re.search(r'\b'+re.escape(v)+r'\b',corpus) is None for v in mp.values()))
  body=re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda x:mp.get(x[0],x[0]),d['body']);inv={v:k for k,v in mp.items()}
  ok('complete alpha inverse '+n,re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',lambda x:inv.get(x[0],x[0]),body)==d['body'])
  alpha[n]={'parameters':d['parameters'],'body':body};maps[n]=mp
 ok('independent exact expansion map',alpha==c['audit_definitions'] and maps==c['audit_local_binder_renamings'])
 rawtype=new[len('theorem '+name):new.index(':= by')].rstrip();ok('top-level declaration header complete',rawtype.strip()==ds[name]['header'])
 rawargs,rawresult=rawtype.rsplit(' :\n',1)
 ea,ua=expand(rawargs,alpha);er,ur=expand(rawresult.strip(),alpha);expanded=ea+' :\n    '+er;order=list(dict.fromkeys(ua+ur))
 example='example'+expanded+' := by\n  exact '+module+'.'+name+' '+' '.join(args)+'\n'
 e=meta['endpoints'][0]
 ok('whole public endpoint metadata',e['name']==name and e['fully_qualified_name']==module+'.'+name and e['argument_names']==args and e['argument_count']==20 and e['source_type']==rawtype)
 ok('entire expanded endpoint regenerated',e['expanded_type']==expanded and e['unfolded_definitions']==order and e['complete_audit_example']==example)
 opens='\n'.join(re.findall(r'^open .+$',source,re.M))
 expected='import '+module+'\n\n'+opens+'\nopen '+module+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+module+'.'+name+'\n'
 ok('entire9537 byte full audit regenerated',audit==expected)
 ok('all used structural predicates expanded',not any(re.search(r'\b'+re.escape(n)+r'\b',expanded) for n in defs))
 ok('unused stronger selected certificate is not expanded or imported as a premise','MirroredSelectedExit' not in order and 'audit_MirroredSelectedExit' not in expanded and not re.search(r'\b(?:S|Z)\b',expanded))
 third=od['MirroredThirdRow'];ok('remaining transparent third-row function exact',binders(third['header'])[0]==['u','L'] and compact(third['body'])=='nextColumns(nextColumns(nextColumnsuL)L)L')
 thirdexpanded,thirdorder=expand(expanded,{'MirroredThirdRow':{'parameters':['u','L'],'body':third['body']}})
 ok('supplemental full third-row function expansion','MirroredThirdRow' not in thirdexpanded and thirdorder==['MirroredThirdRow'])
 body=ds[name]['body']
 has('accepted finite rank and cursor invariants',body,['∀ d b, selected-(b+1)=d','MirroredPairFrame e u E L b → b+1≤selected → start≤b+1','induction d using Nat.strongRecOn with','| ind d ih =>','b+1<L := Nat.lt_of_le_of_lt hCursor hInside','⟨hEPrevious,hELow,hUL,hUB,hTL,hTB,hRL,hRB⟩ := hAtCopy'])
 ok('frame retains exactly actual E match and six U/T/R ports',len(split_top(od['MirroredPairFrame']['body']))==8)
 room=od['mirrored_pair_frontier_room'];roomargs=binders(room['header'])[0]
 ok('exact accepted public12 room supplier',roomargs==['u','E','L','p','hu','hLE','hp','hU0','hUL','hUB','hTB','hTTwo'])
 has('room reuse from actual frame only',body,['have hRoom : b+2<E := mirrored_pair_frontier_room u E L (b+1) hu hLE hp hU0 hUL hUB hTB hTTwo'])
 has('accepted boundary exclusions remain available',room['body'],['have hEnd : p≠E','carry u 1=1','carry u (E+1)=0','have hPenultimate : p+1≠E'])
 pairname='physical_eight_seventeen_nine_pair';pairtype=pair['full_types'][0];pairheader=pairtype[len('example'):pairtype.index(':= by')].strip();pairargs,_,pairresult=binders(pairheader)
 ok('accepted physical pair full23 authority',pair['module']==pairmodule and pair['status']=='ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT' and pair['acceptance_blob']=='b58865f218d7e5deb7ec35bba1cdca2bccdb82bb' and len(pairargs)==23 and pair['endpoints'][0]==pairmodule+'.'+pairname)
 ok('complete accepted pair result is literal profile',compact(pairresult)==compact(od['MirroredPairProfile']['body']))
 has('same physical23 application',body,['by_cases hUNine : u (b+1)=9',pairmodule.split('.')[-1]+'.'+pairname+' e u E L b he hu hLE heg heu hRoom hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine','pair_supplies_next_frame e u E L b hPair'])
 pairhelper=ds['pair_supplies_next_frame']['body'];has('complete two points and matched next frame',pairhelper,['hPair.1','⟨hSecond,_hPreviousBound,_hBackBound,_hInnerBound,_hLowBound, _hGrowth,_hBalance,hValue,hLow,_hCases⟩ := hPair.2.2','⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩ := hSecond','⟨hFirst,hSecondPoint,hValue,hLow,hUL,hUB,hTL,hTB,hRL,hRB⟩'])
 has('two Q9 columns exclude same selected equality',body,['MirroredThirdRow u L (b+1)=9 := hFirst.2.2.2.1','MirroredThirdRow u L (b+2)=9 := hSecond.2.2.2.1','b+3≤selected','two_nine_columns_before_selected (MirroredThirdRow u L) (b+1) selected hCursor hExitNotNine hFirstQ hSecondQ'])
 has('strictly decreasing truncated-natural rank',body,['rank_drops_two selected b d hSize hNextBefore','ih (selected-((b+2)+1)) hDrop (b+2) rfl hNextFrame hNextBefore (advance_start start b hFrom)'])
 ok('rank helper retains both necessary premises',compact(ds['rank_drops_two']['header'])==compact('(selected k d : Nat) (hSize : selected-(k+1)=d) (hNext : k+3≤selected) : selected-((k+2)+1)<d'))
 has('ordered earlier complete pairs and points preserved',body,['refine ⟨n+1,?_⟩','rw [shifted_pair_index b n]','⟨hAt,hRoom,previous_pair_before_selected b selected hNextBefore,hPair⟩','r<n := Nat.lt_of_succ_lt_succ hr','simpa only [Nat.succ_eq_add_one,shifted_pair_index b r] using hOld','by_cases hFirstIndex : j=b+1','by_cases hSecondIndex : j=b+2','hEarlierPoints j (beyond_two_columns b j hLower hFirstIndex hSecondIndex) hUpper'])
 has('zero-count same-selected stop retains both alternatives',body,['refine ⟨0,?_⟩','b+1≤selected ∧ b+2<E ∧ u (b+1)≠9','False.elim ((Nat.not_lt_zero r) hr)','False.elim (empty_initial_interval b j hLower hUpper)','by_cases hEqual : b+1=selected','Or.inr ⟨hEqual,by simpa only [hEqual] using hExitCases⟩','strictly_before (b+1) selected hCursor hEqual','Or.inl ⟨hStrict,hPrefix (b+1) hFrom hStrict⟩'])
 has('same original selected and starting frame returned',body,['exact ⟨hSelected,hgo (selected-(k+1)) k rfl hFrame hBefore hStart⟩'])
 stop=od['MirroredPairedStop']['body'];stopfields=split_top(stop[stop.index('MirroredPairFrame'):]);pairfields=split_top(od['MirroredPairRecord']['body'])
 ok('all seven complete final stop fields',len(stopfields)==7 and compact(stopfields[1])=='stop≤selected' and compact(stopfields[2])=='stop+1<E' and compact(stopfields[3])=='ustop≠9')
 ok('all four complete prior pair fields',len(pairfields)==4 and compact(pairfields[-1])=='MirroredPairProfileeuELk')
 ok('strict and equality alternatives never removed','stop<selected' in compact(stop) and 'stop=selected' in compact(stop) and all('stop='+str(x) in compact(stop) for x in [9,10,11,14]))
 ok('no new scalar proof or selected replacement',not any(x in source for x in ['Classical.choose','∃ selected','carry S','carry Z','carry Q']) and not any('scalar' in n for n in ds))
 findings=[
 'The complete genuine88ba packet passes independent source/API/mathematics review with no source correction. This new export remains source-only until its own native verification.',
 'The only semantic import is the already accepted FirstExit source f576502b. Its saved196ca admission and12f9 original custody context match the whole retained source and both accepted public types.',
 'All twenty public arguments and their order remain unchanged. Only the selected-certificate type is weakened; the same weaker certificate is returned unchanged alongside the identical paired-stop conclusion.',
 'The new certificate has exactly four fields: start<=selected, selected<L, selected Q10/11/14, and the original Q9 prefix. Previous-Q9 and six selected Q/S/Z carry fields are neither assumed nor synthesized.',
 'The only selected projections used by the proof are .2.1, .2.2.1 and .2.2.2. They now select exactly the inside bound, exit values and prefix; the retained start bound is not secretly strengthened.',
 'Ten private helpers are whole literal accepted copies. The entire finite induction is byte-identical; the complete declaration differs only by its name, two certificate names and the prefix projection, with exact forward/inverse checks.',
 'The actual U/T/R frame and T-low2 premise remain explicit. They invoke the accepted public12 room theorem, which excludes the two end positions and yields cursor+1<E internally.',
 'The U9 branch calls the exact accepted23-argument physical pair theorem. Its complete two-point E/U/T/R/carry profile is definitionally the unchanged MirroredPairProfile.',
 'Both actual Q9 values exclude equality with SAME selected Q10/11/14. This derives the next cursor bound selected>=b+3, making selected-((b+2)+1) strictly smaller than selected-(b+1).',
 'Strong recursion generalizes only the cursor and rank while retaining SAME e/u/E/L/start/selected. The start-prefix lower bound is carried forward; no new selected witness is chosen.',
 'The inductive history keeps every complete earlier pair, both individual complete nine points, and the restored matching frame. Pair indices shift by exactly two and all intervening point records are retained.',
 'The zero-count branch retains stop<=selected, stop+1<E, U_stop!=9 and both final alternatives: strict Q9 or SAME-selected Q10/11/14. Equality is not discarded.',
 'All six inherited structural predicates and the new prefix predicate are authenticated against source text. Fresh local audit names have exact inverse maps and no formal capture.',
 'The complete9537-byte full audit is independently regenerated with its original twenty arguments. All structural predicates are expanded; the fixed transparent MirroredThirdRow function is authenticated separately and an additional fully expanded function view is recorded.',
 'The unused stronger selected predicate remains only in historical/context data. It is absent from the new executable source, used audit expansion, premises and results.',
 'Existing supplier records are reused as accepted provenance; no old binary is fetched or rerun. This review introduces no new scalar census, occurrence claim, native process, provider-original acquisition, ref action or Root admission.'
 ]
 return {'schema':'p196-independent-paired-prefix-exit-source-review-v1','status':'PASS_SOURCE_API_MATHEMATICS','reviewer':'verification_route','source_author':'direct196_frontier','packet':pin(praw),'module':module,'source':pin(source),'audit':pin(audit),'full_endpoint_count':1,'argument_counts':[20],'check_count':len(checks),'checks':checks,'finding_count':len(findings),'findings':findings,'full_endpoint_table':[{'endpoint':module+'.'+name,'argument_count':20,'argument_names':args,'complete_public_header':'theorem '+name+rawtype,'complete_literal_audit':example,'transparent_third_row_expanded_type':thirdexpanded}],'complete_public_source':source,'complete_literal_audit':audit,'exact_declaration_delta':delta,'literal_helper_copies':copied,'definitions':{**external,**own},'accepted_origin':{'source':pin(origin),'root_admission':accepted['acceptance_blob'],'custody':accepted['carrier'],'complete_record':accepted},'accepted_pair_supplier':{'module':pairmodule,'root_admission':pair['acceptance_blob'],'source':pair['source'],'exact_full_type':pairtype},'source_correction_required':False,'execution':{'python_data_only':True,'native':0,'provider_original':0,'binary_reads':0,'ref_actions':0},'qualification':'Exact new source/type export and mathematical use of the accepted finite proof reviewed. Existing accepted original context is reused, not re-collected. New Lean elaboration and kernel verification remain pending.'}

if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();r=review(Path(a.inputs).read_bytes());b=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(b);print(json.dumps({'status':r['status'],'checks':r['check_count'],'findings':r['finding_count'],'report':pin(b),'native':0}))
