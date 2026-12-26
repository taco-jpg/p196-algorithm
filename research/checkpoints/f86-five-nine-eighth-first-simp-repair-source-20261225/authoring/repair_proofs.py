from pathlib import Path
import hashlib,json,re

BASE=Path('/home/agent/root_five_nine38_recdepth_original_51881502003/original')
OUT=Path('/home/agent/root_five_nine_simp_repairs')
OUT.mkdir(exist_ok=True)

def binding(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def repair(label,source,audit,expected,replacements,public_marker,origin):
    assert hashlib.sha256(source).hexdigest()==expected
    original=source.decode(); current=original; spans=[]
    for name,before,after in replacements:
        assert current.count(before)==1,(label,name,current.count(before))
        current=current.replace(before,after,1)
        spans.append({'private_proof':name,'before':before,'after':after})
    restored=current
    for x in reversed(spans):
        assert restored.count(x['after'])==1,(label,x['private_proof'],'inverse')
        restored=restored.replace(x['after'],x['before'],1)
    assert restored==original
    def headers(t):
        return re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',t)
    assert headers(current)==headers(original)
    assert current.split(public_marker,1)[1]==original.split(public_marker,1)[1]
    assert re.findall(r'(?m)^(?:import|set_option) .+$',current)==re.findall(r'(?m)^(?:import|set_option) .+$',original)
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',current)
    dest=OUT/label;dest.mkdir(exist_ok=True)
    (dest/'Source.lean.txt').write_bytes(current.encode())
    if audit is not None:(dest/'ImportedAudit.lean.txt').write_bytes(audit)
    metadata={'schema':1,'status':'UNCOMPILED_TARGETED_PRIVATE_PROOF_REPAIR','origin':origin,'original_source':binding(source),'source':binding(current.encode()),'audit':binding(audit) if audit else None,'spans':spans,'complete_inverse':True,'all_theorem_headers_unchanged':len(headers(current)),'public_suffix_after_marker':binding(original.split(public_marker,1)[1].encode()),'public_suffix_marker':public_marker,'full_public_suffix':binding(original[original.index(public_marker):].encode()),'imports_options_unchanged':True,'kernel_decide_only':True,'Lean_processes':0,'model_evaluations':0,'provider_original_requests':0}
    (dest/'PROOF_DELTA.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+'\n')
    print(label,json.dumps({k:v for k,v in metadata.items() if k!='spans'},ensure_ascii=False))

first=(BASE/'r64-five-nine-eighth-first-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineEighthFirstSupport.lean').read_bytes()
ftext=first.decode()
all_first=list((BASE/'r64-five-nine-eighth-first-bootstrap/source_packet').rglob('*Audit*'))
audit_candidates=[p for p in all_first if p.is_file() and p.stat().st_size==2197]
assert len(audit_candidates)==1,[(str(p),p.stat().st_size) for p in all_first if p.is_file()]
faudit=audit_candidates[0].read_bytes()
first_spans=[]
for name,following,reverts in [('sixth_ports','quotient_one_bounds','hB hq'),('first_nine_impossible','second_nine_impossible','hA hB hC'),('second_nine_impossible','first_digit_relation','hB hC')]:
    start=ftext.index('private theorem '+name)
    end=ftext.index('private theorem '+following,start)
    before=ftext[start:end]
    assert before.count('  all_goals simp_all\n')==1
    after=before.replace('  all_goals simp_all\n','  all_goals revert '+reverts+'\n  all_goals decide\n')
    first_spans.append((name,before,after))
first_spans.append(('seventh_lower','    · subst y\n      exact False.elim (second_nine_impossible b c z hb hc hB hz hC)','    · rw [hy9] at hB hz\n      exact False.elim (second_nine_impossible b c z hb hc hB hz hC)'))
first_spans.append(('scalar_first_eighth','  all_goals simp_all [FirstEighthPairs, Compatible, labelClass]\n','  all_goals revert hA hB hC hGrowth hCompatible\n  all_goals decide\n'))
marker='theorem actual196_'
assert marker in ftext
repair('first38',first,faudit,'ba22590275646b7b035ba2a0661e25d95cdbbf54b67587fe07cc80968aebe536',first_spans,marker,{'run':51881502003,'job':160401660311,'attempt':1,'head':'932bfeebcd8939dfa7973f74be897316a399f957','failure':'Four simp_all recursion failures and one subst y argument mismatch','log_sha256':'c63bf251e6c0bf1257dc2789bdcf3c76744285983f2a8b523c36e9b7e3933dd8'})

second=json.loads(Path('/home/agent/root_five_nine_second_current_source.json').read_text())['source'].encode()
stext=second.decode()
second_spans=[('sixth_ports','  all_goals simp_all\n','  all_goals decide\n'),('scalar_second_eighth','  all_goals simp_all [SecondEighthPorts, SecondEighthPairs, Compatible, labelClass]\n','  all_goals revert hpCases hCompatible5 hCompatible6\n  all_goals decide\n')]
assert marker in stext
repair('second38',second,None,'4474ff1d646cbef5fafb1c9b8db9b40b48e8772c7b95f8cbf16454f79196972b',second_spans,marker,{'source_commit':'9e2487486806156628a06be6f4f747a5f60e1be7','source_review':'2398977926f1d6df27c50309c49b01dc19bb3fae','disabled_controls':'1af83e27c13e42d3224103eb60296d46ae4e0a28','genuine_controls_review':'0316823e5a79017ebb4bc3fda579f2579f389c1f','native_attempts':0,'reason':'Avoid the global simp_all pattern concretely failing in the independently compiled first-support source; same two finite splits, no new census'})
