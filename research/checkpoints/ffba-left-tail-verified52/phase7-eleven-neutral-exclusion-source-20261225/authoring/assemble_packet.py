#!/usr/bin/env python3
"""Freeze source-only F11 neutral-next exclusion with exact complete-word API evidence."""
from pathlib import Path
import hashlib,json,re
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
HERE=B/'source50/f11_neutral_exclusion';OUT=HERE/'packet'
PARENT=B/'source47/f11_neutral_sources/packet';LEAN=B/'continuation544/lean'
NAME='RootEightThirteenTwelveElevenNeutralExclusion';MODULE='P196.UniformCapLeftTailDynamics.'+NAME
SS='dd67eef5c92edb79ebd0e17bdf845dac8f5a071d2e262677907f96d61b00eef1'
H=lambda b:hashlib.sha256(b).hexdigest()
D=lambda o:(json.dumps(o,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
files={};checks=[]
def ck(name,test):
    checks.append({'check':name,'passed':bool(test)})
    assert test,name
def put(path,data):
    assert path not in files and not path.startswith('/') and '..' not in Path(path).parts
    files[path]=data if isinstance(data,bytes) else D(data)
def exact(path,sha):
    raw=Path(path).read_bytes();ck('exact source '+str(path),H(raw)==sha);return raw
def head(text,name):
    m=re.search(r'(?m)^(?:private )?theorem '+re.escape(name)+r'\b',text);assert m,name
    return text[m.start():text.index(':= by',m.start())+5]
def definition(text,name):
    m=re.search(r'(?m)^(?:private )?(?:def|abbrev) '+re.escape(name)+r'\b',text);assert m,name
    stop=text.find('\n\n',m.start());return text[m.start():stop if stop>=0 else len(text)]
def imports(text):return [x for line in text.splitlines() if line.startswith('import ') for x in line[7:].split()]
def fields(text,name):
    physical=text[text.index('theorem '+name):]
    m=re.search(r'  exact ⟨([^⟨⟩]+)⟩\s*\n\n#print axioms',physical);assert m,name
    return [x.strip() for x in m.group(1).split(',')]
def main():
    assert not OUT.exists()
    raw=exact(HERE/(NAME+'.lean'),SS);text=raw.decode();put(NAME+'.lean',raw)
    ck('frozen10443 source bytes',len(raw)==10443)
    core_raw=exact(B/'accepted554_original_annex/core554.json','4bc3e022f721a672ff32ecd18ddf142aa220b9eb2c43c4763da5308124facd0b')
    core=json.loads(core_raw);by={x['module']:x for x in core['pairs']}
    put('context/core554.json',core_raw)
    put('context/accepted554_review.json',exact(B/'accepted554_original_annex/review.json','0ea411b29d839d2dd8bd1d77f90e63ba33900bf690e85d406ac0b875f3d8da2e'))
    ck('accepted554 exact module count',core['accepted_count']==len(by)==554)
    support_specs=[
      ('P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNeutralSources',PARENT/'RootEightThirteenTwelveElevenNeutralSources.lean','c24b71ff2375a82290e50fe6a217c5465752af584f23e173fc60428c7e760c29'),
      ('P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNeutralNext',PARENT/'support/RootEightThirteenTwelveElevenNeutralNext.lean.txt','47f3482ccecf00d4c26c072ad58d99cfde630838a73c24b69142d491e2925cb6'),
      ('P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNextHead',PARENT/'support/RootEightThirteenTwelveElevenNextHead.lean.txt','85d797bd4934396fabbdf0e88ab7b897ba3740c5554d019e010929aba395cdba'),
      ('P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset',LEAN/'P196/UniformCapLeftTailDynamics/RootEightPhaseFourteenHeadFourteenReset.lean','eb8c7e75f287a7de3751fbc29feb5c73f4b88457e3c60f7df41b62f3df0ca771'),
      ('P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix',LEAN/'P196/UniformCapLeftTailDynamics/ShiftedZeroPrefix.lean','55570b50740158ded345d3f950fc43c61a8cbf967d01810e3caf7474cf62e0d2'),
      ('P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwelveOneEdges',LEAN/'P196/UniformCapLeftTailDynamics/RootEightPhaseSevenTwelveOneEdges.lean','189df94e7dfe4899d3eac8220b48822637dbd0d9539c744fa38c6019e82541e6'),
      ('P196.N152CarrySeparation.NeutralRunInverse',LEAN/'P196/N152CarrySeparation/NeutralRunInverse.lean','bc1a20736048b5e2cc991c62b9ba2a30a13c9c59d114833312a07d62fe81640c'),
      ('P196.N152CarrySeparation.CarrySeparation',LEAN/'P196/N152CarrySeparation/CarrySeparation.lean','082505ab8fd7e4448f4b6a89ea794b0f2b70c3897146b5b451d8eed0d3c06876')]
    bindings=[];texts={}
    for m,p,ss in support_specs:
        r=exact(p,ss);short=m.rsplit('.',1)[1];path='support/'+short+'.lean.txt';put(path,r);texts[short]=r.decode()
        accepted=by.get(m)
        if accepted is not None:
            ck('accepted tuple/source '+m,accepted['source_sha256']==ss)
            ck('accepted literal imports '+m,accepted['imports']==imports(r.decode()))
        else:ck('only disclosed pending F11 support '+m,short in ('RootEightThirteenTwelveElevenNeutralSources','RootEightThirteenTwelveElevenNeutralNext','RootEightThirteenTwelveElevenNextHead'))
        bindings.append({'module':m,'path':path,'source_sha256':ss,'bytes':len(r),'accepted_tuple':accepted,'status':'ACCEPTED554_ORIGINAL' if accepted else 'SOURCE_REVIEWED_OWN_AND_TRANSITIVE_NATIVE_PENDING'})
    direct=['P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveElevenNeutralSources','P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenHeadFourteenReset']
    ck('exact two direct imports',imports(text)==direct)
    put('adopted_reviews/c24b_cap_review.json',exact(HERE/'parent_c24b_peer.json','cefebb6cb1e2a5a6d5de37a4de45d41f1088a559ca1a2767e41dc53bf753ba47'))
    put('adopted_reviews/47f348_cap_review.json',exact(PARENT/'adopted_reviews/parent47_cap_review.json','28e5ef0557e155928fcfaef0befffd9a7634be81d78b02b18234f39ff55dd934'))
    put('adopted_reviews/85d797_cap_review.json',exact(PARENT/'adopted_reviews/eleven85_cap_review.json','5d0f9c53355d388e6205cc208037e1242c5aa435e8d22f922e323380b8091f36'))
    for n in ('manifest.json','registry.json','dependency_bindings.json'):
        put('history/parent_c24b_'+n,(PARENT/n).read_bytes())
    put('history/original_authoring_metadata.json',(HERE/'authoring_metadata.json').read_bytes())
    oldname='returning_phase10_twelve_one_eleven_neutral_next_sources'
    newname='returning_phase10_twelve_one_eleven_neutral_exclusion'
    parent=texts['RootEightThirteenTwelveElevenNeutralSources']
    oldhead=head(parent,oldname);newhead=head(text,newname)
    oldprefix=oldhead.replace(oldname,newname).removesuffix(':= by').rstrip()
    ck('literal full prior physical conclusion prefix',newhead.startswith(oldprefix+' ∧'))
    oldfields=fields(parent,oldname);newfields=fields(text,newname)
    ck('74 original constructor arguments',len(oldfields)==74)
    ck('75 current constructor arguments',len(newfields)==75)
    ck('literal constructor prefix',newfields[:-1]==oldfields and newfields[-1]=='hrestriction')
    ck('same producer selected once',text.count('returning_phase10_twelve_one_eleven_neutral_next_sources Q h R z hz hrow10 V B htrace')==1)
    current_names=['neutral_phase8_reverse_reset','neutral_continuation_impossible','remove_neutral_rows',newname]
    put('complete_headers.json',{n:head(text,n) for n in current_names})
    put('physical_prefix_check.json',{'literal_prefix':True,'old_complete_header':oldhead,'new_complete_header':newhead,'old_constructor_fields':oldfields,'new_constructor_fields':newfields})
    api=[
      {'module':support_specs[0][0],'name':'NeutralContinuation','declaration':definition(parent,'NeutralContinuation')},
      {'module':support_specs[0][0],'name':oldname,'declaration':oldhead},
      {'module':support_specs[3][0],'name':'reverse_shifted_tail','declaration':head(texts['RootEightPhaseFourteenHeadFourteenReset'],'reverse_shifted_tail')},
      {'module':support_specs[3][0],'name':'phase14_four_nine_tail_zero','declaration':head(texts['RootEightPhaseFourteenHeadFourteenReset'],'phase14_four_nine_tail_zero')},
      {'module':support_specs[4][0],'name':'word','declaration':definition(texts['ShiftedZeroPrefix'],'word')},
      {'module':support_specs[4][0],'name':'source_one_target_zero','declaration':head(texts['ShiftedZeroPrefix'],'source_one_target_zero')},
      {'module':support_specs[5][0],'name':'phase8Residual','declaration':definition(texts['RootEightPhaseSevenTwelveOneEdges'],'phase8Residual')},
      {'module':support_specs[2][0],'name':'NineNextRows','declaration':definition(texts['RootEightThirteenTwelveElevenNextHead'],'NineNextRows')},
      {'module':support_specs[2][0],'name':'ElevenBranch','declaration':definition(texts['RootEightThirteenTwelveElevenNextHead'],'ElevenBranch')}]
    put('complete_api_headers.json',api)
    rawhead=head(text,'neutral_phase8_reverse_reset')
    ck('no new nonempty premise on M/H','≠[]' not in rawhead and '≠ []' not in rawhead)
    ck('complete original terminal16 retained','phase8Residual M 0 9=H++[16]' in rawhead and '(H++[16]).reverse' in rawhead)
    ck('actual source reverse0 outlet1 retained','exitCarry M.reverse 0=1' in rawhead)
    ck('actual target reverse1 reset','exitCarry H.reverse 1=0' in rawhead)
    ck('exact accepted private alias','Lean.mkPrivateNameCore' in text and 'UniformCapLeftTailDynamics.PhaseFourteenHeadFourteenReset.reverse_shifted_tail' in text)
    ck('one accepted carry theorem reuse',text.count('ShiftedZeroPrefix.source_one_target_zero M.reverse')==1)
    ck('no new induction or scalar search',not re.search(r'(?m)^\s*(?:induction|native_decide|omega)\b',text))
    ck('no admitted proof',not re.search(r'\b(?:sorry|admit)\b',text))
    rowpattern=r'\(j=(\d+)\s*∧ c=(\d+)\s*∧ g=(\d+)\s*∧ k=(\d+)\s*∧ d=(\d+)\)'
    oldrows=[list(map(int,x)) for x in re.findall(rowpattern,definition(texts['RootEightThirteenTwelveElevenNextHead'],'NineNextRows'))]
    newrows=[list(map(int,x)) for x in re.findall(rowpattern,definition(text,'SevenNextRows'))]
    ck('exact nine historical rows',len(oldrows)==9)
    ck('exact seven rows after removing only14',len(newrows)==7 and newrows==[x for x in oldrows if x[0]!=14])
    audits=re.findall(r'^#print axioms (\S+)$',text,re.M)
    endpoints=['UniformCapLeftTailDynamics.'+x for x in audits]
    ck('three exact public endpoint audits',len(endpoints)==3 and audits==['ThirteenTwelveElevenNeutralExclusion.neutral_phase8_reverse_reset','ThirteenTwelveElevenNeutralExclusion.neutral_continuation_impossible',newname])
    for option in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 10000','set_option maxHeartbeats 4000000']:ck('unchanged option '+option,option in text)
    registry={'module':MODULE,'source_path':NAME+'.lean','source_sha256':SS,'source_utf8_bytes':len(raw),'imports':direct,'endpoints':endpoints,'status':'SOURCE_ONLY_OWN_PEER_AND_TRANSITIVE_NATIVE_PENDING'}
    put('registry.json',registry)
    put('dependency_bindings.json',{'publication_accepted_context_count':554,'core554_sha256':H(core_raw),'source_authored_before_later_acceptance_annexes':True,'direct_imports':direct,'parent_source_commit':'4638c634d7449b1e6611973457ac0c7ae42811fd','parent_review_commit':'500625592a4bf7e44fd2592e79973e33a22f8cee','support':bindings,'native_status':'PENDING_OWN_AND_TRANSITIVE_GATES','original544_unchanged':True})
    put('author_claims.json',{'module':MODULE,'status':'SOURCE_ONLY_NOT_NATIVE_ACCEPTED','raw_result':'Full phase8Residual M 0 9=H++[16] with M.reverse0=1 yields H.reverse1=0 by accepted shifted-zero word factor and carry theorem.','conditional_exclusion':'The same NeutralContinuation provides H.reverse1=1, so F.head11 implies its actual second cell is not14.','surviving_rows_j_c_g_k_d':newrows,'same_witnesses_retained':['Q','B','R','A','T','D','E','F','M','H'],'retained_terminal_cells':[8,16],'full_prior_constructor_fields':74,'current_constructor_fields':75,'new_nonempty_H_or_M_premise':False,'whole_F11_exclusion_claim':False,'new_scalar_enumeration':False,'accepted_proof_calls':0,'native_calls':0,'query_calls':0})
    put('authoring/assemble_packet.py',Path(__file__).read_bytes())
    put('author_text_checks.json',{'status':'PASS_TEXT_DATA_ONLY','checks_passed':len(checks),'checks':checks,'lean_execution':False,'object_reads':0,'accepted_proof_calls':0})
    manifest={'module':MODULE,'module_count':1,'endpoint_count':3,'source_path':NAME+'.lean','source_sha256':SS,'source_utf8_bytes':len(raw),'endpoints':endpoints,'status':'SOURCE_ONLY_PEER_AND_NATIVE_PENDING','files':[{'path':p,'bytes':len(v),'sha256':H(v)} for p,v in sorted(files.items())]}
    put('manifest.json',manifest);OUT.mkdir()
    for path,data in files.items():
        q=OUT/path;q.parent.mkdir(parents=True,exist_ok=True);q.write_bytes(data)
        assert q.read_bytes()==data
    print(json.dumps({'status':'SOURCE_PACKET_EXACT','files':len(files),'bytes':sum(map(len,files.values())),'source_sha256':SS,'checks':len(checks),'manifest_sha256':H(files['manifest.json']),'own_native_status':'PENDING'}))
if __name__=='__main__':main()
