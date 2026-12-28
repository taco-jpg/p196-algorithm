from pathlib import Path
import json,re,hashlib
root=Path(__file__).resolve().parent;packet=root/'packet'
parent_root=Path('/workspace/scratch/audit-ten-nine50-redundant-simp-retry-native-0001')
generic_draft_root=Path('/workspace/scratch/audit-one-ten-low011-high100-next-ports-0002')
actual_draft_root=Path('/workspace/scratch/audit-seventeen-one-return40-next-ports51-0001')
def read(p):return Path(p).read_text()
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def js(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def spans(text):
 starts=list(re.finditer(r'^(?:private )?theorem ([A-Za-z0-9_]+)',text,re.M))
 return {m.group(1):text[m.start():starts[i+1].start() if i+1<len(starts) else len(text)] for i,m in enumerate(starts)}
def header(text,name):
 pos=text.index('theorem '+name);return text[pos:text.index(':=',pos)].rstrip()
def goal(h):return h.split(' :\n',1)[1]
def telescope(h,name):return h[len('theorem '+name):].split(' :\n',1)[0]
parent_generic=read(parent_root/'source/ThreeTwelveTenSamePredecessorReturn.lean')
parent_actual=read(parent_root/'source/SeventeenOneU26OneReturn40TenNine50.lean')
parent_generic_audit=read(parent_root/'source/ThreeTwelveTenSamePredecessorReturnAudit.lean')
parent_actual_audit=read(parent_root/'source/SeventeenOneU26OneReturn40TenNine50Audit.lean')
parent_descriptor=read(parent_root/'CHECKED_PUBLICATION_COMPLETE.json')
parent=json.loads(parent_descriptor)
assert parent['candidate']['commit']=='4170c3f0dd4dbac34fdb5022e1c7b8dd733e7aee'
assert parent['readback']['commit']=='efbb87b0a97ae67b4d2b0b84ab125c5ba6c49023'
assert parent['all_stages_pass'] and parent['stage_count']==6
old_generic=read(generic_draft_root/'OneTenLow011High100NextPorts.lean')
generic=old_generic
ps=spans(parent_generic);gs=spans(generic)
before_room=gs['room_after_nonhead'];after_room=ps['room_after_nonhead']
assert generic.count(before_room)==1
generic=generic.replace(before_room,after_room)
start=generic.index('private theorem small_plus_bit_div_zero ')
anchor='theorem same_one_ten_low011_high100_next_ports\n'
end=generic.index(anchor)
before_unused=generic[start:end]+anchor
assert generic.count(before_unused)==1
generic=generic.replace(before_unused,anchor)
operations=[{'id':'reuse_exact_checked_terminal_room','before':before_room,'after':after_room},{'id':'omit_three_unused_draft_helpers','before':before_unused,'after':anchor}]
inverse=generic
for op in reversed(operations):
 assert inverse.count(op['after'])==1
 inverse=inverse.replace(op['after'],op['before'])
assert inverse==old_generic
generic_audit=read(generic_draft_root/'OneTenLow011High100NextPortsAudit.lean')
actual=read(actual_draft_root/'SeventeenOneU26OneReturn40NextPorts51.lean')
actual_audit=read(actual_draft_root/'SeventeenOneU26OneReturn40NextPorts51Audit.lean')
gn='same_one_ten_low011_high100_next_ports';an='same_u26_one_return40_next_ports51';pn='same_u26_one_return40_ten_nine50'
gh=header(generic,gn);gah=header(generic_audit,'literal_'+gn);ah=header(actual,an);aah=header(actual_audit,'literal_'+an)
ph=header(parent_actual,pn);pah=header(parent_actual_audit,'literal_'+pn)
checks=[]
def check(name,passed,details=None):
 checks.append({'name':name,'pass':bool(passed),**({'details':details} if details is not None else {})});assert passed,name
check('checked-parent-descriptor',parent['all_stages_pass'] and parent['stage_count']==6)
check('current-parent-source-pair',pin(parent_generic)['sha256']=='c1265ba297b68a453ce713b676bafda79d908e462155d81872462eec98829abd' and pin(parent_actual)['sha256']=='69d1738c3932c9ebcdb98b4172fa1cd90c095377e625e35661de779803479a45')
check('generic-public-declaration-unchanged-from-draft2',spans(generic)[gn]==spans(old_generic)[gn])
check('draft-preparation-whole-inverse',inverse==old_generic)
copies=[]
for name in ['row_bit','row_high','row_low','row_ng','row_grow','room_after_nonhead']:
 a=spans(generic)[name];b=ps[name];check('exact-parent-private:'+name,a==b)
 copies.append({'name':name,'source_file':'generic/OneTenLow011High100NextPorts.lean','parent_file':'reference/ParentGeneric.lean','binding':pin(a),'boundary':'complete declaration through separator before next declaration'})
check('generic-literal-type',gh.replace('theorem '+gn,'theorem literal_'+gn,1)==gah)
check('actual-50-parameter-telescope',telescope(ah,an)==telescope(ph,pn))
check('actual-literal-telescope',telescope(aah,'literal_'+an)==telescope(pah,'literal_'+pn))
oldparts=goal(ph).split('→\n',12);newparts=goal(ah).split('→\n',12)
oldlit=goal(pah).split('→\n',12);newlit=goal(aah).split('→\n',12)
check('twelve-existing-source-guards',len(oldparts)==len(newparts)==13 and oldparts[:12]==newparts[:12])
check('twelve-existing-literal-guards',len(oldlit)==len(newlit)==13 and oldlit[:12]==newlit[:12])
check('complete-parent-source-conclusion',oldparts[12] in newparts[12])
check('complete-parent-literal-conclusion',oldlit[12] in newlit[12])
check('exact-same-50-parent-application',actual.count('  have previous := P196.Research.SeventeenOneU26OneReturn40TenNine50.same_u26_one_return40_ten_nine50\n    A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40\n')==1)
check('P0-ten-derived-in-proof', 'have hP0 : P 0=10 := by' in actual and '(hP0' not in ah)
check('exact-generic-25-argument-call','P U W L 50 hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hi ps pl51\n    ul51 tl51 rl51 uh51 th51 rh51' in actual)
check('strict-width-transport','52≤V ∧ 54≤L' in ah)
check('five-late-guards-retained','intro q4215 q4415 u4 q483 q4910' in actual)
check('new-generic-no-admission-term',not re.search(r'\b(sorry|admit|axiom)\b',generic))
check('new-actual-no-admission-term',not re.search(r'\b(sorry|admit|axiom)\b',actual))
old_interfaces=json.loads(read(parent_root/'repair_source/INTERFACE_RETENTION.json'))
interfaces={'schema':1,'generic_module':'OneTenLow011High100NextPorts','generic_endpoint':'P196.Research.OneTenLow011High100NextPorts.'+gn,'generic_arguments':old_interfaces['generic_arguments'],'complete_generic_source_header':gh,'complete_generic_literal_audit_header':gah,'actual_module':'SeventeenOneU26OneReturn40NextPorts51','actual_endpoint':'P196.Research.SeventeenOneU26OneReturn40NextPorts51.'+an,'actual_arguments':old_interfaces['actual_arguments'],'complete_actual_source_header':ah,'complete_actual_literal_audit_header':aah,'existing_returned_guards':12,'late_conclusion_guards':['Q U L 42=15','Q U L 44=15','U 46=4','Q U L 48=3','Q U L 49=10'],'new_caller_premises':0,'SAME_witnesses':True}
check('argument-counts',len(interfaces['generic_arguments'])==25 and len(interfaces['actual_arguments'])==50)
files={'generic/OneTenLow011High100NextPorts.lean':generic,'generic/OneTenLow011High100NextPortsAudit.lean':generic_audit,'SeventeenOneU26OneReturn40NextPorts51.lean':actual,'SeventeenOneU26OneReturn40NextPorts51Audit.lean':actual_audit,'PUBLIC_INTERFACES.json':js(interfaces),'EXACT_PRIVATE_COPIES.json':js({'schema':1,'copies':copies}),'DRAFT_PREPARATION_DELTA.json':js({'schema':1,'before':pin(old_generic),'after':pin(generic),'operations':operations,'whole_inverse':True,'public_body_and_type_unchanged':True}),'reference/ParentGeneric.lean':parent_generic,'reference/ParentGenericAudit.lean':parent_generic_audit,'reference/ParentActual.lean':parent_actual,'reference/ParentActualAudit.lean':parent_actual_audit,'reference/Parent_PUBLICATION_COMPLETE.json':parent_descriptor,'reference/Parent_LEAN_VERIFICATION.json':read(parent_root/'LEAN_VERIFICATION.json'),'reference/Parent_OBJECT_ENCODING.json':read(parent_root/'OBJECT_ENCODING.json'),'reference/Parent_INPUT_BINDINGS.json':read(parent_root/'INPUT_BINDINGS.json'),'reference/Parent_SOURCE_READBACK.json':read(parent_root/'checked_readback/SOURCE_READBACK.json'),'history/GenericDraft2.lean.txt':old_generic,'history/GenericDraft2_SCOPE.json':read(generic_draft_root/'DRAFT_SCOPE.json'),'history/GenericDraft2_DELTA.json':read(generic_draft_root/'DRAFT_DELTA.json'),'history/ActualDraft_SCOPE.json':read(actual_draft_root/'DRAFT_SCOPE.json')}
files['SOURCE_SCOPE.json']=js({'schema':1,'status':'SOURCE_ONLY_UNCOMPILED_TWO_COMPONENTS','task':'p196-f86-u26-one-sevenrows49-column50-continuation','owner_agent':468,'basis_fence':4,'current_checked_parent':parent['candidate'],'current_checked_parent_readback':parent['readback'],'current_parent_both_three_stage_results':True,'historical_draft_running_or_failed_parent_strings_are_only_creation_phase_snapshots':True,'generic_arguments':25,'actual_arguments':50,'existing_returned_guards':12,'new_caller_premises':0,'full_parent_source_and_literal_conclusions_retained':True,'SAME_A_P_U_V_W_L':True,'six_private_exact_parent_copies':True,'three_new_generic_arithmetic_helpers':['one_ten_upper','one_ten_ports','triple_ports'],'new_generic_public_composition':gn,'actual_private_width_helper':'successor_widths','new_actual_public_composition':an,'new_native_processes':0,'prior_column50_seconds':'797.1953806639926','canonical_pool_admission':False,'full_original17_consumer':False,'uniform_invariant':False,'branch_exclusion':False,'P196':'UNDECIDED'})
files['PARENT_CONCLUSION_PRESERVATION.json']=js({'schema':1,'complete_parent_source_header':ph,'complete_parent_literal_header':pah,'source_body_occurs_exactly_in_new_conclusion':True,'literal_body_occurs_exactly_in_new_conclusion':True,'source_telescope_equal':True,'literal_telescope_equal':True,'all_existing_guards_retained':True})
files['AUTHOR_DATA_REPORT.json']=js({'schema':1,'status':'PASS_CURRENT_BOUNDED_SOURCE_COMPOSITION','passed':len(checks),'failed':0,'checks':checks,'native_processes':0,'historical_suites_rerun':0,'finite_enumeration_reruns':0})
files['BUILD_SOURCE_PACKET.py']=Path(__file__).read_text()
files['SOURCE_MANIFEST.json']=js({'schema':1,'rows':[{'path':k,**pin(v)} for k,v in sorted(files.items())],'self_excluded':True})
assert not packet.exists()
for name,text in files.items():
 p=packet/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(text)
(root/'FILES.json').write_text(js(files))
print(json.dumps({'files':len(files),'checks':len(checks),'generic':pin(generic),'generic_audit':pin(generic_audit),'actual':pin(actual),'actual_audit':pin(actual_audit),'native_processes':0}))
