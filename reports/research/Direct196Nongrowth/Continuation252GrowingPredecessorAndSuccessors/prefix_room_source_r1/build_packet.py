#!/usr/bin/env python3
"""Reproduce the two room sources, full literal audits and bounded author DATA checks."""
import argparse, ast, hashlib, json, re
from pathlib import Path

def pin(s):
    b=s.encode('utf-8') if isinstance(s,str) else s
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def names(header):
    out=[];depth=0;start=None
    for i,ch in enumerate(header[header.index('\n')+1:]):
        if ch=='(':
            if depth==0:start=i
            depth+=1
        elif ch==')':
            depth-=1
            if depth==0:
                block=header[header.index('\n')+1:][start+1:i]
                out.extend(block.split(':',1)[0].strip().split())
        elif ch==':' and depth==0:break
    return out

def public_headers(source):
    out=[]
    for m in re.finditer(r'(?m)^theorem (\w+)\n',source):
        end=source.index(' := by',m.start());out.append((m.group(1),source[m.start():end]))
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('inputs');ap.add_argument('output');a=ap.parse_args()
    raw_inputs=Path(a.inputs).read_text();data=json.loads(raw_inputs);fs=data['files'];out=Path(a.output);out.mkdir(parents=True,exist_ok=True)
    checks=[]
    def ck(name,yes,evidence=None):
        r={'check':name,'pass':bool(yes)}
        if evidence is not None:r['evidence']=evidence
        checks.append(r)
        if not yes:raise AssertionError(json.dumps(r,ensure_ascii=False))
    for name,f in fs.items():ck('complete input '+name,pin(f['content'])=={k:f[k] for k in ['bytes','sha256','git_blob']})
    ck('no author native',data['native']==0)
    ck('no original-provider acquisition',data['original_provider_fetches']==0)
    ck('no ref mutation',data['ref_actions']==0)
    expected={
      'context/Clock0111.lean.txt':'97644892fa274ce18f4cbbdb9defc56a3d4296e4',
      'context/Clock0111ImportedAudit.lean.txt':'878811d73e8f2417e7799d5f818736afd1961027',
      'context/ElevenGrandparentGrowth.lean.txt':'0e4dac3a2ec03ffb77c0ff6ebaa10a384601b8c5',
      'context/Growing17R2.lean.txt':'77ce3676fef5a094c6fa7a56eedf967ff6a46fec',
      'context/Growing17R2Audit.lean.txt':'66a8166049d74ad485c96f1e16e39fb167026b33',
      'context/Foundation.lean.txt':'8a865176625283648a8a20dd2411ed77670eb0a2'}
    for name,identity in expected.items():ck('exact supplier identity '+name,fs[name]['git_blob']==identity)
    ck('Growing17 actual admission locator',data['Growing17_admission']=='5c09a8568f4118f79d39400732e667e5f93070d0')
    ck('Growing17 original independent review locator',data['Growing17_original_review']=='568d2fc233703e17973896611ca7c302c2978f94')
    table_text=re.search(r'(?m)^def retainedPairs : List \(Word × Word\) := (\[.*\])$',fs['context/ElevenGrandparentGrowth.lean.txt']['content']).group(1)
    table=ast.literal_eval(table_text);selected=[p[1] for p in table if p[0]==[9,16,11,9,13]]
    ck('literal existing retained table has 48 rows',len(table)==48,{'rows':len(table)})
    ck('literal r6 subfamily has sixteen rows',len(selected)==16,{'rows':len(selected)})
    allowed=[{18},{7,16},{4,13},{5,14},{8,17}]
    for i,row in enumerate(selected):
        ck('existing retained r6 row '+str(i),len(row)==5 and all(row[j] in allowed[j] for j in range(5)) and 9 not in row and 10 not in row,{'row':row})
    ck('r6 position4 excludes7,4,13',not ({7,4,13}&allowed[4]))
    ck('no new assignment census',all(p[0] in ([9,16,11,9,12],[9,16,11,9,13],[9,16,11,9,14],[9,16,11,9,15]) for p in table))
    core=fs['ElevenFiveFourGrowingSeventeenZeroPrefixRoom.lean.txt']['content']
    actual=fs['ElevenSixFourteenActualGrowingSeventeenZeroRoom.lean.txt']['content']
    spec=[('ElevenFiveFourGrowingSeventeenZeroPrefixRoom',core,[14,13]),('ElevenSixFourteenActualGrowingSeventeenZeroRoom',actual,[16])]
    files={};modules=[]
    def add(path,content):files[path]={'path':path,**pin(content),'content':content}
    for short,source,counts in spec:
        module='P196.Direct196Nongrowth.'+short
        hs=public_headers(source)
        ck(short+' public endpoint count',len(hs)==len(counts))
        ck(short+' namespace',('namespace '+module+'\n') in source and source.endswith('end '+module+'\n'))
        clean=re.sub(r'/\-.*?\-/','',source,flags=re.S)
        ck(short+' no holes or native shortcut',re.search(r'\b(sorry|admit|sorryAx|native_decide|unsafe)\b',clean) is None)
        ck(short+' no new axiom',re.search(r'(?m)^\s*(axiom|opaque)\s',clean) is None)
        for opt in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:
            ck(short+' option '+opt,source.count(opt)==1)
        audits=['import '+module]+re.findall(r'(?m)^open .+$',source)+['set_option autoImplicit false','set_option Elab.async false','']
        endpoints=[]
        for i,(name,header) in enumerate(hs):
            args=names(header);ck(short+' full argument count '+name,len(args)==counts[i],{'arguments':args})
            example=header.replace('theorem '+name,'example',1)+' := by\n  exact '+module+'.'+name+' '+' '.join(args)+'\n'
            audits.append(example)
            endpoints.append({'name':name,'fully_qualified_name':module+'.'+name,'argument_count':len(args),'argument_names':args,'complete_public_header':header,'complete_literal_audit':example})
        audits.extend('#print axioms '+e['fully_qualified_name'] for e in endpoints)
        audit='\n'.join(audits)+'\n'
        ck(short+' full audit query list',re.findall(r'(?m)^#print axioms (.+)$',audit)==[e['fully_qualified_name'] for e in endpoints])
        ck(short+' source query list',re.findall(r'(?m)^#print axioms (.+)$',source)==[e['name'] for e in endpoints])
        source_name=short+'.lean.txt';audit_name=short+'.ImportedAudit.lean.txt'
        add(source_name,source);add(audit_name,audit)
        metadata={'schema':'p196-growing17-prefix-room-complete-endpoints-v1','status':'SOURCE_ONLY_NATIVE_PENDING','module':module,'source':pin(source),'audit':pin(audit),'literal_imports':re.findall(r'(?m)^import (.+)$',source),'full_endpoint_count':len(endpoints),'endpoints':endpoints}
        add(short+'.ENDPOINTS.json',json.dumps(metadata,ensure_ascii=False,indent=2)+'\n');modules.append(metadata)
    ck('core literal accepted Growing17 import',modules[0]['literal_imports']==['P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPredecessor'])
    ck('actual literal Clock0111 and new core imports',modules[1]['literal_imports']==['P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111','P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom'])
    for text in ['have hpv : p+1=v','rw [hpv] at hPreviousLow hPreviousBack','rw [hBackV] at hPreviousBack','f p=4+9*carry f v ∧ backCarry f F p=carry f v','have hInterior : v+2<F','hf.2.2.2.1 (v+2) hInterior','hReflection.symm.trans hTen','growing_eleven_seventeen_zero_predecessor f a F A v']:
        ck('core exact actual equation/interface '+text,text in core)
    for text in ['congrArg (List.take 5) hp','actual196_incoming_clock0111','t b f a e d X F A E L 6 hb hf ha he hd hL','canonical_exists (orbit 196 (t-4))','canonical_exists (orbit 196 (t-1))','representation_next (orbit 196 (t-3)) f','(hRep j hjNext).symm.trans (hColumnsNext j hjNext)','retained_six_prefix (columnSum f F) hPairs']:
        ck('actual exact same-row interface '+text,text in actual)
    ah=modules[1]['endpoints'][0]['complete_public_header'];aargs=modules[1]['endpoints'][0]['argument_names']
    ck('actual original leading argument names',aargs[:6]==['t','d','L','hd','hL','hp'])
    ck('actual same supplied canonical F/A',aargs[6:12]==['f','a','F','A','hf','ha'])
    ck('no F prefix or supplied growth premise in actual domain',all(x not in aargs for x in ['hPrefix','hAF','hfg','hfa']))
    ck('A11 remains conclusion-side',ah.index('columnSum a A v=11')>ah.index('columnSum f F v=7'))
    ck('actual preserves original current six values','[1,7,15,11,6,14]' in ah)
    ck('actual derives prefix only from literal retained table','ElevenGrandparentGrowth.retainedPairs.all' in actual and 'List.all_eq_true.mp hChecked' in actual)
    supplier_header=public_headers(fs['context/Growing17R2.lean.txt']['content'])[0][1]
    ck('accepted Growing17 complete twelve-input type',len(names(supplier_header))==12)
    ck('no supplier A11 premise','hEleven' not in names(supplier_header))
    ck('no new G preimage classification',not any(x in core+actual for x in ['nongrowing_seven_nine_ten','normal_family','wrap_family']))
    # Four bit cases justify the small linear proof; these are algebraic residues,
    # not a search over new row assignments or actual orbits.
    ck('previous-bit off-diagonal c0 b1 is impossible',4+10*1>9,{'c':0,'back':1,'f_previous':14,'output_lower':14})
    ck('previous-bit off-diagonal c1 b0 is impossible',4-1+1<10,{'c':1,'back':0,'f_previous':3,'output_plus_ten_upper':4})
    ck('previous-bit diagonal c0 yields4',4-0+10*0==4+9*0)
    ck('previous-bit diagonal c1 yields13',4-1+10*1==4+9*1)
    findings=[
      'The new core preserves every field of the accepted full12 Growing17 result.',
      'The optional A(v)=11 branch is used only with v>0 in the generic predecessor endpoint; the room endpoint derives v>0 from its retained prefix.',
      'Actual growing emission gives output_F(v)+backOutput_F(v-1)=11. The accepted frame gives output_F(v)=7+carry_F(v).',
      'The preceding low/back column equations and actual one-bit bounds force backCarry_F(v-1)=carry_F(v) and F(v-1)=4+9*carry_F(v).',
      'No new nongrowing G-to-F preimage table is proved; that separate source remains Verifier-owned.',
      'Exactly sixteen r=6 rows are projected from the existing forty-eight-row accepted retainedPairs table; this is a literal table extraction, not a new assignment census.',
      'Every selected F prefix avoids9 and10, and its fourth indexed column is8 or17.',
      'F(v+1)=9 excludes v<4; F(v)=7 excludes v=4, so5<=v.',
      'The A(v+2)=0 accepted zero-overflow endpoint derives v+2<F. Symmetry reflects F(v+2)=10; avoidance in the first five columns gives v+7<F.',
      'If A(v)=11, the new preceding4/13 value cannot occupy retained index4, strengthening the lower bound to6<=v.',
      'The actual consumer retains the original leading t,d,L,hd,hL,hp arguments and SAME supplied canonical F/A rows. It adds no F-prefix, growth, old-row choice or clock premise.',
      'Canonical predecessors b and e are supplied internally. Accepted Clock0111 supplies the exact r=6 prefix; representation_next plus canonical_columns_agree derives the actual F-to-A equality.',
      'This small actual consequence has a weaker domain than the full actual13 parent: its future clocks and palindrome premise are unnecessary. It is not a replacement or expansion of that parent and does not claim a global contradiction.',
      'Both new modules are uncompiled source. All three complete public types and imported audits are literal; Root alone may schedule native verification or final admission.'
    ]
    proof='''# Same-frame retained-prefix room

The accepted Growing17 endpoint fixes F(v..v+2)=(7,9,10), low carries (0,0,1), and reflected carries (0,1,1). The retained r=6 F prefixes are exactly [18,7 or16,4 or13,5 or14,8 or17]. This source projects that existing table and preserves the same v.

The first five F entries contain neither9 nor10. The9 at v+1 gives v>=4, and the7 at v excludes v=4; hence v>=5. The zero-overflow API independently derives v+2<F. Reflecting the10 across the F-width and excluding all first-five positions gives v+7<F.

With A(v)=11, delayed growing emission and the two preceding column equations force F(v-1)=4+9*carry_F(v), with matching previous reflected carry. The off-diagonal bit cases would require either output>=14 or output+10<=4. Thus the previous F entry is4 or13. At v=5 that contradicts the retained F(4)=8 or17, so v>=6.

The actual consumer takes the original current six-value prefix, derives Clock0111 using internally chosen canonical b/e rows, retains the supplied canonical F/A witnesses, and derives their pointwise successor relation by the accepted representation APIs. No F-prefix premise is added to this actual interface. The result is a location restriction, not an exclusion of every interior occurrence.

New native executions:0. Original-provider acquisitions:0. Ref mutations:0. The two new modules are SOURCE_ONLY_NATIVE_PENDING.
'''
    report={'schema':'p196-growing17-prefix-room-author-data-v1','status':'PASS_AUTHOR_DATA_SOURCE_ONLY','checks_passed':len(checks),'checks_failed':0,'findings':findings,'finding_count':len(findings),'complete_endpoint_count':3,'argument_counts':[14,13,16],'literal_table_rows':len(table),'selected_existing_rows':selected,'new_assignment_searches':0,'native':0,'provider_originals':0,'refs':0,'checks':checks}
    add('AUTHOR_CHECKS.json',json.dumps(report,ensure_ascii=False,indent=2)+'\n');add('PROOF.md',proof)
    add('INPUTS.json',raw_inputs);add('build_packet.py',Path(__file__).read_text())
    provenance={'schema':'p196-growing17-prefix-room-provenance-v1','Growing17':{'source':{k:fs['context/Growing17R2.lean.txt'][k] for k in ['bytes','sha256','git_blob']},'root_admission':data['Growing17_admission'],'original_review':data['Growing17_original_review']},'Clock0111':{'source':{k:fs['context/Clock0111.lean.txt'][k] for k in ['bytes','sha256','git_blob']},'source_owner':data['Clock0111_source_owner'],'accepted_record':data['Clock0111_accepted_record']},'new_modules':[{'module':m['module'],'source':m['source'],'audit':m['audit'],'imports':m['literal_imports'],'full_endpoint_count':m['full_endpoint_count'],'argument_counts':[e['argument_count'] for e in m['endpoints']]} for m in modules],'source_only_prerequisites':['P196.Direct196Nongrowth.ElevenFiveFourGrowingSeventeenZeroPrefixRoom for the actual consumer'],'no_copied_private_math_helpers':True}
    add('PROVENANCE.json',json.dumps(provenance,ensure_ascii=False,indent=2)+'\n')
    for path,f in files.items():(out/path).write_text(f['content'])
    packet={'schema':'p196-growing17-prefix-room-source-pair-v1','status':'SOURCE_ONLY_NATIVE_PENDING','author':'direct196_frontier','modules':[{'module':m['module'],'source':m['source'],'audit':m['audit'],'full_endpoint_count':m['full_endpoint_count'],'argument_counts':[e['argument_count'] for e in m['endpoints']]} for m in modules],'author_checks':{'passed':len(checks),'findings':len(findings)},'files':list(files.values()),'execution':{'native':0,'provider_originals':0,'refs':0}}
    content=json.dumps(packet,ensure_ascii=False,indent=2)+'\n';(out/'SOURCE_PACKET.json').write_text(content)
    print(json.dumps({'packet':pin(content),'files':len(files),'checks':len(checks),'findings':len(findings),'modules':packet['modules']}))

if __name__=='__main__':main()
