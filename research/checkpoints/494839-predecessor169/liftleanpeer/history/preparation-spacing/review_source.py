from pathlib import Path
import hashlib, json, re, shutil

ROOT = Path('/workspace/scratch/494839441414')
OUT = ROOT / 'frontier_persistent_one_lift_review'

def pin_bytes(raw):
    return {'git_blob': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}

def pin_text(text):
    return pin_bytes(text.encode())

def write_json(path, value):
    raw=(json.dumps(value, ensure_ascii=False, indent=2)+'\n').encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)
    return pin_bytes(raw)

sources = {
 'PersistentOneLift':('root_fourth_chosen_lift/source/PersistentOneLift.lean.txt','112b2344515c730c61c3bd7f81a9f40c46bd02a1'),
 'ActualPrefixLateForward':('frontier_terminal65_source_review/reference/ActualPrefixLateForward.lean.txt','cd707281daeeaa9b1d585d782b04f3d210141376'),
 'LowCoreSupport':('frontier_terminal65_source_review/reference/LowCoreSupport.lean.txt','e4957969173f4b34a70a5057f0be24f43c5c67bb'),
 'JointPhysical':('frontier_clock_zero_incoming_column/reference/JointPhysical.lean.txt','436c24b761df9842ae6ac4484adfcc4eb3599bd6'),
 'ExceptionalPrefix':('frontier_terminal65_source_review/reference/ExceptionalPrefix.lean.txt','964b3449b2540a42500384fc6acd7d3fcd5ecbaf'),
 'OuterHead':('frontier_terminal65_source_review/reference/OuterHead.lean.txt','77b486505348da592d8383aae5a6f94d5a94be3a'),
 'OuterSecond':('root_phase79_second/reference/OuterSecond.lean.txt','59ad7ca1b90f484db661d13d054aec2eff24b8e4'),
 'Terminal79ClosingCarry':('root_phase79_second/reference/Terminal79ClosingCarry.lean.txt','75a0888a709a7a14eb573954524f83b8d961c81d'),
 'Terminal79Second':('root_phase79_second/source/Terminal79Second.lean.txt','507e1e1f746855baf060e53c952016d769795f64'),
 'Spec':('frontier_terminal65_source_review/reference/Spec.lean.txt','de7351243e4138128234e625253cd72c0a45e6e8'),
}
checks=[]
def check(label, condition, detail=None):
    checks.append({'id':label,'pass':bool(condition),'detail':detail})
    assert condition, label

texts={}; source_records=[]
for name,(relative,expected) in sources.items():
    raw=(ROOT/relative).read_bytes(); p=pin_bytes(raw)
    check('source-pin-'+name,p['git_blob']==expected,p)
    text=raw.decode(); texts[name]=text
    target=OUT/('subject' if name=='PersistentOneLift' else 'reference')/(name+'.lean.txt')
    target.parent.mkdir(parents=True,exist_ok=True); target.write_bytes(raw)
    check('copied-byte-identity-'+name,target.read_bytes()==raw)
    source_records.append({'name':name,'original_local_path':relative,'path':str(target.relative_to(OUT)),
                           'pin':p,'imports':re.findall(r'^import (.+)$',text,re.M)})

def declaration(source,name):
    text=texts[source]
    match=re.search(r'(?m)^(?:(private|protected) )?(theorem|def|structure) '+re.escape(name)+r'(?=\s|:|\()',text)
    assert match,(source,name)
    rest=text[match.start():]
    boundary=re.search(r'(?m)^(/--|/-!|(?:private |protected )?(?:theorem|def|structure) |elab |#print |end )',rest[1:])
    full=rest[:1+boundary.start() if boundary else len(rest)].rstrip()+'\n'
    kind=match.group(2)
    if kind=='theorem':
        split=re.search(r':= by\b',full); assert split,(source,name)
        typ,body=full[:split.start()].rstrip(),full[split.start():]
    elif kind=='structure':
        split=full.index(' where'); typ,body=full[:split],full[split:]
    elif name=='norm':
        split=full.index('\n  |'); typ,body=full[:split],full[split:]
    else:
        split=full.index(':='); typ,body=full[:split].rstrip(),full[split:]
    record={'source':source,'name':name,'kind':kind,'visibility':match.group(1) or 'public',
            'full':full,'type':typ,'body':body,'full_pin':pin_text(full),
            'type_pin':pin_text(typ),'body_pin':pin_text(body)}
    check('complete-declaration-'+source+'-'+name,full in text)
    check('type-body-boundary-'+source+'-'+name,bool(typ) and bool(body))
    return record

own_names=['liftEdgeB','seamGuardB','caps_append_one_prefix78','caps_lift_edge78','caps_seam_guard']
own=[declaration('PersistentOneLift',name) for name in own_names]
needed=[('ActualPrefixLateForward','caps_window_partial_edge78'),('LowCoreSupport','partial_bounds'),
 ('LowCoreSupport','take_succ_getD'),('LowCoreSupport','high_carry_step'),
 ('OuterHead','headDigit'),('OuterHead','HeadData'),('OuterHead','caps_head_data'),
 ('OuterSecond','secondDigit'),('JointPhysical','highCarry'),
 ('ExceptionalPrefix','partialRaw'),('ExceptionalPrefix','partialEdgeB'),
 ('Spec','advance'),('Spec','norm'),('Spec','scalarCarry'),('Spec','capsB'),
 ('Terminal79ClosingCarry','caps_phase79_heads_and_carry'),('Terminal79Second','caps_phase79_second_value')]
called=[declaration(source,name) for source,name in needed]
api_map={(r['source'],r['name']):r for r in called}; own_map={r['name']:r for r in own}
subject=texts['PersistentOneLift']
check('exact-own-declaration-order',re.findall(r'(?m)^(?:def|theorem) (\w+)',subject)==own_names)
check('exact-imports',re.findall(r'^import (.+)$',subject,re.M)==[
 'P196.W20ScalarT240.ActualPrefixLateForward','P196.W20ScalarT240.Terminal79Second'])
check('explicit-carry-and-edge-namespaces','open ExceptionalPrefix JointChargeSupport ActualPrefixLateForward' in subject)
check('explicit-public-wrapper-namespace','open Terminal20ThreeFiveFourteenLowCoreSupport' in subject)
check('no-native-or-placeholder',not re.search(r'\b(sorry|admit|native_decide|run_tac|unsafe)\b',subject))
check('no-new-axiom',not re.search(r'(?m)^axiom\s',subject))
check('exact-three-public-prints',re.findall(r'^#print axioms (.+)$',subject,re.M)==own_names[2:])
for opt in ['autoImplicit false','Elab.async false','maxHeartbeats 2000000','maxRecDepth 10000']:
    check('option-'+opt,('set_option '+opt) in subject)

fragments={
 'carry-link-checker':'decide ((x+eta)/10=oldInward) &&\n    partialEdgeB s (p++[x]) (q++[y]) eta',
 'seam-checker':'decide (q=[8,11] ∨ q=[8,16])',
 'source-index':'let Q := rows.getD (b+s) []',
 'target-index':'let R := rows.getD (b+(s+1)) []',
 'actual-long-inward':'let eta := highCarry (b+s) Q (n+1)',
 'actual-extra':'let x := Q.getD n 0',
 'source-length':'(caps_head_data width rows hc (b+s) ht).source_length',
 'target-length':'(caps_head_data width rows hc (b+(s+1)) ht).source_length',
 'positive-short-depth':'(hn0 : 0<n)',
 'long-depth-width':'(hn : n+1≤width)',
 'actual-source-prefix':'(hp : (rows.getD (b+s) []).take n=p)',
 'short-target-depth':'(R.take (n-advance s))',
 'long-target-depth':'(R.take ((n+1)-advance s))',
 'get-next-target':'(R.getD (n-advance s) 0)',
 'source-append-identity':'simpa only [hp,x] using take_succ_getD Q n hnQ',
 'actual-carry-step':'have hcarry := high_carry_step (b+s) Q n hnQ',
 'long-bounds':'have hbnd := partial_bounds s _ _ _ longEdge',
 'short-same-inward':'rw [hp,hcarry] at shortEdge',
 'target-subtraction-identity':'have hsize : n+1-advance s=(n-advance s)+1 := by omega',
 'long-conjunction-projection':'have he := h.2.2.2.2.2',
 'carry-conjunction-projection':'decide_eq_true_eq.mpr h.2.2.2.1.symm',
 'seam-same-row-head':'(Terminal79ClosingCarry.caps_phase79_heads_and_carry width rows hc b hb).1',
 'seam-same-row-second':'Terminal79Second.caps_phase79_second_value width rows hw hc b hb',
 'head-definitional-change':'change Q.getD 0 0=8 at hh',
 'second-definitional-change':'change Q.getD 1 0=11 ∨ Q.getD 1 0=16 at hx'}
for label,fragment in fragments.items(): check('source-link-'+label,fragment in subject,fragment)
for name in ['caps_append_one_prefix78','caps_lift_edge78']:
    for fragment in ['(hc : capsB width rows=true)','(hb : b=0 ∨ b=80 ∨ b=160)',
                     '(hs : s≤78)','(hn0 : 0<n)','(hn : n+1≤width)',
                     '(hp : (rows.getD (b+s) []).take n=p)']:
        check('binder-'+name+'-'+fragment,fragment in own_map[name]['type'])
check('seam-width-two','(hw : 2≤width)' in own_map['caps_seam_guard']['type'])
check('long-edge-call-count',subject.count('have longEdge := caps_window_partial_edge78')==1)
check('short-edge-call-count',subject.count('have shortEdge := caps_window_partial_edge78')==1)
for name in ['high_carry_step','take_succ_getD','partial_bounds']:
    check('public-wrapper-visibility-'+name,api_map['LowCoreSupport',name]['visibility']=='public')
check('carry-definition-exact','(norm (Q.drop j).reverse (scalarCarry t)).2' in api_map['JointPhysical','highCarry']['body'])
check('head-definition-exact','src.getD 0 0' in api_map['OuterHead','headDigit']['body'])
check('second-definition-exact','src.getD 1 0' in api_map['OuterSecond','secondDigit']['body'])
check('advance-definition-bit','if t % 4 = 0 then 1 else 0' in api_map['Spec','advance']['body'])
check('late-window-bound','(s : Nat) (hs : s ≤ 78)' in api_map['ActualPrefixLateForward','caps_window_partial_edge78']['type'])
check('late-window-depth-premises','(k : Nat) (hk0 : 0 < k) (hkw : k ≤ width)' in api_map['ActualPrefixLateForward','caps_window_partial_edge78']['type'])
check('late-window-inward-definition','(norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2' in api_map['ActualPrefixLateForward','caps_window_partial_edge78']['type'])
check('seam-second-argument-order','(hw : 2≤width) (hc : capsB width rows=true)' in re.sub(r'\s+',' ',api_map['Terminal79Second','caps_phase79_second_value']['type']))
check('no-rw-followed-by-rfl',not re.search(r'(?m)^\s*rw \[[^\n]+\]\s*\n\s*rfl\s*$',subject))

manual=[
 {'topic':'source extension','verdict':'PASS','evidence':'n+1≤width plus actual source_length gives n<Q.length. The retained take_succ_getD appends precisely actual Q[n].'},
 {'topic':'same suffix carry','verdict':'PASS','evidence':'high_carry_step at actual b+s identifies H(n)=(Q[n]+H(n+1))/10. The two edge suppliers use these same actual carries.'},
 {'topic':'source and target bounds','verdict':'PASS','evidence':'The longer actual partialEdgeB gives Q[n]≤18 and H(n+1)≤1 through the public partial_bounds wrapper.'},
 {'topic':'target crop','verdict':'PASS','evidence':'advance(s)≤1 and n>0 justify (n+1)-advance(s)=(n-advance(s))+1. The extra target is exactly R[n-advance(s)].'},
 {'topic':'projection order','verdict':'PASS','evidence':'The six right-associated fields are x bound, eta bound, source append, carry equality, short edge, long edge. The two projection chains select the stated fields.'},
 {'topic':'physical base','verdict':'PASS','evidence':'b∈{0,80,160}, s≤78 gives unwrapped source/target indices below240. The prior supplier performs only port normalization; no unknown-row period is introduced.'},
 {'topic':'seam guard','verdict':'PASS','evidence':'Actual width≥2 supplies take2. Exact headDigit and secondDigit definitions make both change commands definitional; prior closing and second theorems refer to the same Q79.'},
 {'topic':'elaboration visibility','verdict':'PASS','evidence':'ExceptionalPrefix, JointChargeSupport, ActualPrefixLateForward and LowCoreSupport are explicitly open. OuterHead/OuterSecond public declarations reside in the parent namespace.'},
 {'topic':'scope','verdict':'PASS','evidence':'The bridge is necessary for an actual longer prefix. It neither proves arbitrary local witnesses extend to a cap nor turns failure of one chosen path into a root exclusion.'}]
api={'schema':'p196-persistent-one-lift-independent-complete-api-v1','status':'SOURCE_ONLY_NOT_INVOKED',
     'subject':source_records[0]['pin'],'own_declarations':own,'called_declarations':called,'sources':source_records,
     'standard_api_names':['Bool.and_eq_true','decide_eq_true_eq','List.take_zero','List.nil_append','List.cons_append'],
     'dependency_reproofs':0}
api_pin=write_json(OUT/'COMPLETE_API.json',api)
comparison={'schema':'p196-persistent-one-lift-independent-comparison-v1','subject':source_records[0]['pin'],
 'checks':checks,'manual_source_math_checks':manual,'check_count':len(checks),'all_pass':all(c['pass'] for c in checks),
 'complete_api':api_pin,'subject_invocations':0,'query_invocations':0,'dependency_proof_replays':0}
comparison_pin=write_json(OUT/'COMPARISON.json',comparison)
review={'schema':'p196-persistent-one-lift-independent-review-v1','status':'PASS_SOURCE_MATH_API_ONLY_NATIVE_NOT_INVOKED',
 'subject':source_records[0]['pin'],'complete_api':api_pin,'comparison':comparison_pin,
 'complete_own_declarations':len(own),'complete_called_declarations':len(called),'check_count':len(checks),'public_prints':3,
 'verdict':'No concrete source, mathematical or called-API blocker. The same actual carry links source extensions; the target extension index retains the moving crop; actual phase79 take2 lies in {[8,11],[8,16]}.',
 'qualification':'Static independent review only. No Lean, query, model, or previous proof execution. A failed lift of a chosen trajectory remains unresolved at original-root scope.',
 'manual_source_math_checks':manual}
review_pin=write_json(OUT/'REVIEW.json',review)
for relative,target in [
 ('semantic_phase79_second_review/REVIEW.json','prior/TERMINAL79_SECOND_REVIEW.json'),
 ('semantic_phase79_second_review/INDEX.json','prior/TERMINAL79_SECOND_INDEX.json'),
 ('frontier_phase79_closing_carry/INDEX.json','prior/TERMINAL79_CLOSING_INDEX.json')]:
    dst=OUT/target;dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/relative,dst)
paths=[]
for path in sorted(OUT.rglob('*')):
    if path.is_file() and path.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json','UPLOAD_BUNDLE.json']:
        paths.append({'path':str(path.relative_to(OUT)),**pin_bytes(path.read_bytes())})
index_pin=write_json(OUT/'INDEX.json',{'schema':'p196-persistent-one-lift-independent-index-v1','files':paths,
 'subject_status':'NOT_INVOKED','review':review_pin})
handoff_pin=write_json(OUT/'HANDOFF.json',{'schema':'p196-persistent-one-lift-independent-handoff-v1',
 'status':review['status'],'subject':source_records[0]['pin'],'review':review_pin,'comparison':comparison_pin,
 'complete_api':api_pin,'index':index_pin,'files':len(paths),'check_count':len(checks),'queries_invoked':0,
 'Lean_invocations':0,'source_edits':0})
print(json.dumps({'review':review_pin,'comparison':comparison_pin,'api':api_pin,
 'index':index_pin,'handoff':handoff_pin,'checks':len(checks),'files':len(paths)}))
