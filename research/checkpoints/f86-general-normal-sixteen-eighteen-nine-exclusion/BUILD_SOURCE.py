import hashlib
import json
import pathlib
import re

B = pathlib.Path(__file__).resolve().parent
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002')
future = pathlib.Path('/workspace/scratch/audit-complementary-future-nine-eighteen-nine-0001')
module = 'NormalSixteenEighteenNineExclusion'
parent_name = 'same_u26_nine_one_nine_repeated_nine_rows'
actual_name = 'same_u26_nine_one_nine_eighteen_excludes_nine'
generic_name = 'fourteen_eight_eighteen_excludes_next_nine'
old = (parent/'NormalSixteenNineReturn.lean').read_text()
old_audit = (parent/'NormalSixteenNineReturnAudit.lean').read_text()


def fp(data):
    if isinstance(data,str): data=data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}


def header(source,name):
    start=source.index('theorem '+name)
    return source[start:source.index(':=',start)].rstrip()


def split(h):
    depth=0
    for i in range(h.index('('),len(h)):
        depth+=(h[i]=='(')-(h[i]==')')
        if h[i]==':' and depth==0:return h[:i],h[i+1:].strip()
    raise ValueError('header')


def args(h):
    s,_=split(h);i=s.index('(');names=[]
    while i<len(s):
        if s[i]!='(':i+=1;continue
        j=i+1;depth=1
        while depth:
            depth+=(s[j]=='(')-(s[j]==')');j+=1
        names.extend(s[i+1:j-1].split(':',1)[0].split());i=j
    return names


def declaration(s,name):
    start=s.index('private theorem '+name)
    m=re.search(r'\n(?:private theorem|theorem|def) ',s[start+1:])
    end=start+1+m.start() if m else len(s)
    return s[start:end].rstrip()+'\n'


prefix=old[:old.index('private theorem row_bit')]
prefix=prefix.replace('import NormalSixteenNextAncestor\nimport P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut',
    'import NormalSixteenNineReturn\nimport ComplementaryFutureNineEighteenNine',1)
prefix=prefix.replace('namespace P196.Research.NormalSixteenNineReturn','namespace P196.Research.'+module,1)
prefix+='open P196.Research.NormalSixteenNineReturn\nopen P196.Research.ComplementaryFutureNineEighteenNine\n\n'
copies=[(n,declaration(old,n)) for n in ['row_bit','row_low','row_high','row_ng','current_nine_port']]
helpers=(B/'NEW_LEMMAS.lean.txt').read_text()
binders,pt=split(header(old,parent_name));_,pl=split(header(old_audit,'literal_'+parent_name))
binders=binders.replace('theorem '+parent_name,'theorem '+actual_name,1)
appendix='(Q U L 30 = 9 → U 31 = 9 → Q U L 32 = 18 → Q U L 33 ≠ 9)'
actual_header=binders+':\n    (\n    '+pt+') ∧\n    '+appendix
source=prefix+'\n'.join(t for _,t in copies)+'\n'+helpers+'\n'+actual_header+' := by\n'+(B/'ACTUAL_BODY.lean.txt').read_text()
source+='\n#print axioms '+generic_name+'\n#print axioms '+actual_name+'\nend P196.Research.'+module+'\n'
gh=header(source,generic_name)
literal_actual=binders.replace('theorem '+actual_name,'theorem literal_'+actual_name,1)+':\n    (\n    '+pl+') ∧\n    '+appendix
literal_generic=gh.replace('theorem '+generic_name,'theorem literal_'+generic_name,1)
audit='import '+module+'\nnamespace P196.Research.'+module+'Audit\nopen DecimalDigits FoldedDecimal Lychrel196\n'
audit+='open P196.Research.SeventeenOneHistory24 P196.Research.'+module+'\nset_option autoImplicit false\nset_option Elab.async false\n\n'
audit+=literal_generic+' :=\n  '+generic_name+' '+' '.join(args(gh))+'\n\n'
audit+=literal_actual+' :=\n  '+actual_name+' '+' '.join(args(actual_header))+'\n\n'
audit+='#print axioms literal_'+generic_name+'\n#print axioms literal_'+actual_name+'\nend P196.Research.'+module+'Audit\n'
for name,text in [(module+'.lean',source),(module+'Audit.lean',audit)]:
    with (B/name).open('x') as f:f.write(text)
interfaces={generic_name:{'header':gh,'literal_audit_header':literal_generic,'argument_names':args(gh)},
            actual_name:{'header':actual_header,'literal_audit_header':literal_actual,'argument_names':args(actual_header)}}
(B/'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces,indent=2)+'\n')
(B/'PARENT_CONCLUSION_RETENTION.json').write_text(json.dumps({
    'schema':1,'parent_commit':'795fb5306286ec20566128ddfab7f41b0fcf8f1f',
    'parent_root':'research/checkpoints/f86-general-normal-sixteen-nine-return',
    'parent_readback':'6da666b16a6a45c5d27a05604b915e1b1c854871',
    'parent_source':fp(old),'parent_audit':fp(old_audit),'source_conclusion':pt,'literal_conclusion':pl,
    'new_appendix':appendix,'new_literal_appendix':appendix,'argument_count':51,'only_added_hypotheses':[],
    'generic_argument_count':len(args(gh)),
    'scope':'The normal-Q16 lane only. The new generic triple obstruction has no ancestor premise and is attached to the existing SAME A/P/U witnesses. It strengthens the retained fixed-history U-next-not-nine consequence to Q-next-not-nine in this selected state.'},indent=2)+'\n')
(B/'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({'schema':1,'supplier_source':fp(old),
    'copies':[{'name':n,'text':t,**fp(t)} for n,t in copies],
    'old_finite_enumeration_reruns':0,'generic_future_reproofs':0},indent=2)+'\n')
future_source=(future/'ComplementaryFutureNineEighteenNine.lean').read_text()
future_name='future_nine_eighteen_nine_forces_eighteen'
future_run=json.loads((future/'LEAN_VERIFICATION.json').read_text())
assert future_run['source']==fp(future_source)
future_object=future/'ComplementaryFutureNineEighteenNine.olean'
assert future_run['object']==fp(future_object.read_bytes())
(B/'FUTURE_API_BINDING.json').write_text(json.dumps({'schema':1,'theorem':future_name,
    'complete_header':header(future_source,future_name),'source_path':str(future/'ComplementaryFutureNineEighteenNine.lean'),
    'source':fp(future_source),'audit':fp((future/'ComplementaryFutureNineEighteenNineAudit.lean').read_bytes()),
    'object_path':str(future_object),'object':fp(future_object.read_bytes()),
    'saved_result_path':str(future/'LEAN_VERIFICATION.json'),'saved_result':fp((future/'LEAN_VERIFICATION.json').read_bytes()),
    'saved_status':future_run['status'],'stage_reexecutions':0,'qualification':'Existing checked generic public theorem applied directly. The fixed-history U26one consumer and its private finite proof are not imported or replayed.'},indent=2)+'\n')
deps=json.loads((parent/'INPUT_OBJECT_BINDINGS.json').read_text())
for obj in [parent/'NormalSixteenNineReturn.olean',future_object]:deps[str(obj)]=hashlib.sha256(obj.read_bytes()).hexdigest()
(B/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
driver=(parent/'verify_three_stages.py').read_text().replace('NormalSixteenNineReturn',module)
driver=driver.replace("names=['same_u26_nine_one_nine_repeated_nine_rows']","names="+repr([generic_name,actual_name]))
driver=driver.replace("foundation_root=root/'namespace_overlay'","foundation_root=pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')")
(B/'verify_three_stages.py').write_text(driver)
(B/'ENVIRONMENT_BINDING.json').write_text(json.dumps({'schema':1,'namespace_overlay':'/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay',
    'overlay_manifest_path':str(parent/'NAMESPACE_OVERLAY.json'),'overlay_manifest':fp((parent/'NAMESPACE_OVERLAY.json').read_bytes()),
    'reuses_existing_exact_two_objects':True,'new_environment_objects':0,'namespace_failure_not_repeated':True,
    'driver':fp(driver),'unchanged_strict_limits':{'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}},indent=2)+'\n')
print(json.dumps({'source':fp(source),'audit':fp(audit),'interfaces':{k:len(v['argument_names']) for k,v in interfaces.items()},'dependencies':len(deps)}))
