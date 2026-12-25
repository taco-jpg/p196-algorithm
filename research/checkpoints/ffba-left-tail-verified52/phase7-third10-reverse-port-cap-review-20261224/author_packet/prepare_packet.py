from pathlib import Path
import hashlib,json,re,shutil
B=Path('/workspace/scratch/ffba608bf883/p196-runtime')
P=B/'b10_third10_reverse_port_candidate'
S=(P/'RootEightPhaseSevenTenSixHeadsReversePort.lean').read_text()
sha=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ck(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def write(n,o):
 (P/n).write_text(json.dumps(o,indent=2)+'\n')
copies={
 'support/RootEightPhaseSevenTenSixHeads.lean':B/'b10_third10_six_heads_candidate/RootEightPhaseSevenTenSixHeads.lean',
 'support/RootEightPhaseTenTwoSevenLateHead.lean':B/'b10_late_head_current/RootEightPhaseTenTwoSevenLateHead.lean',
 'reviews/six_heads_root_review.json':B/'root35/b10_six_heads_root_review/review.json',
 'reviews/late_head_cap_review.json':B/'cap35/b10_late_head_review_ca42/review.json',
 'support/RootEightPhaseFifteenHeadTenSecondPhysical.lean':B/'b10_late_head_current/original_author_packet/support/RootEightPhaseFifteenHeadTenSecondPhysical.lean'
}
fp=B/'b10_third10_six_heads_candidate/adopted/fourth_bounds_author/support_sources'
for n in ['RootEightPhaseTenTwoSevenNineHeadBounds','RootEightPhaseTenTwoSevenPhysical','RootEightPhaseTenEarlyTwoBranches','RootEightPhaseSevenNextFronts','NeutralRunInverse','TraceExit']:
 copies['support/'+n+'.lean']=fp/(n+'.lean.txt')
for dst,src in copies.items():
 target=P/dst;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,target)
 ck('exact_copy:'+dst,target.read_bytes()==src.read_bytes())
pins={
 'support/RootEightPhaseSevenTenSixHeads.lean':'2002e735a7a5e87b2e3f38b99f70c757fa61311dd20ef6e89082f8b6b14a0404',
 'support/RootEightPhaseTenTwoSevenLateHead.lean':'ca42c7cc6cfae58060895e9507d79709cdb638d27b1a32c7aa0b66c0fc3407c2',
 'reviews/six_heads_root_review.json':'c309a74430712ca42c0674f5e54ea14528ff45f7e154fe8efaf81f11b82ce525',
 'reviews/late_head_cap_review.json':'4f12d6086c185b4a933c4011950e4551bcf36b0f2f7870c2674eee3005ea8c8e'}
for n,h in pins.items():ck('adopted_pin:'+n,sha((P/n).read_bytes())==h)
cb=(B/'root35/original35_acceptance/accepted501_core.json').read_bytes()
ck('canonical501',sha(cb)=='794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77')
core={x['module']:x for x in json.loads(cb)['pairs']};supports=[]
for rel in copies:
 if not rel.startswith('support/'):continue
 data=(P/rel).read_bytes();text=data.decode();stem=Path(rel).stem
 m=('P196.N152CarrySeparation.' if stem in ['NeutralRunInverse','TraceExit'] else 'P196.UniformCapLeftTailDynamics.')+stem
 row={'module':m,'path':rel,'source_sha256':sha(data),'bytes':len(data),'imports':re.findall(r'(?m)^import (\S+)',text)}
 if m in core:
  ck('accepted_source:'+m,core[m]['source_sha256']==row['source_sha256'])
  ck('accepted_imports:'+m,core[m]['imports']==row['imports'])
  row.update(status='ACCEPTED501',accepted_tuple=core[m])
 else:row['status']='SOURCE_REVIEWED_NATIVE_PENDING'
 supports.append(row)
write('dependency_bindings.json',{'accepted_count':501,'core_sha256':sha(cb),'sources':supports,'projection_limit':'The underlying PhaseFifteenNineteenHeadTrace definition was not reconstructed. Its Q15 projection uses the exact full ca42 pattern independently reviewed at4f12, with the retained accepted f774 consumer; own elaboration remains pending.'})
def header(t,n):
 st=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',t).start()
 en=re.search(r':=\s*by\b',t[st:]).start()+st
 return t[st:en].strip()
oldname='returning_phase10_two_seven_third10_six_heads';newname=oldname+'_reverse_port'
old=header((P/'support/RootEightPhaseSevenTenSixHeads.lean').read_text(),oldname);new=header(S,newname)
ck('literal_full_prior_statement',new.replace('theorem '+newname,'theorem '+oldname,1).startswith(old+' ∧'))
required={
 'prior_fields':'refine ⟨B,hbase,hsource,h9bounds,hfourth,hsix,?_⟩',
 'sameB':'same_early_trace_B Q V B\' B hbase\' hbase',
 'sameA':'hRword\'.symm.trans hRword',
 'actual_reverse_tail':'let c := exitCarry P.reverse 1',
 'full_target':'A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1',
 'reverse_outlet0':'(hDr : exitCarry D.reverse 1=0)',
 'actual_carry_bound':'exit_bound P.reverse 1 (by decide)',
 'A_nonempty':'(hAne : A≠[])',
 'D_nonempty':'(hDne : D≠[])',
 'accounting_open':'open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge',
 'heartbeat':'set_option maxHeartbeats 4000000'}
for n,s in required.items():ck(n,s in S)
ck('one_old_supplier',S.count(oldname+' Q h R z hz hrow10')==1)
ck('one_late_supplier',S.count('returning_phase10_two_seven_late_source_heads Q h R z hz hrow10')==1)
ck('no_new_census',not re.search(r'\b(sorry|admit|native_decide)\b|Fin\s+19|decide\s*\+kernel',S))
names=re.findall(r'(?m)^(?:private )?theorem (\w+)',S)
write('all_headers.json',{n:header(S,n) for n in names})
eps=['UniformCapLeftTailDynamics.PhaseSevenTenSixHeadsReversePort.aligned_zero_source_head_six_reverse_one','UniformCapLeftTailDynamics.'+newname]
ck('two_public_endpoints',len(re.findall(r'(?m)^theorem ',S))==2)
ck('two_prints',len(re.findall(r'(?m)^#print axioms ',S))==2)
write('axiom_registry.json',{'module':'P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTenSixHeadsReversePort','endpoints':eps})
write('interface_preservation.json',{'old_header':old,'current_header':new,'old_result_literal_prefix':True,'old_outer_fields':['B','hbase','hsource','h9bounds','hfourth','hsix'],'new_field':'conditional canonical Q9 word, exact A/D head equation, actual D-head6 reverse-tail carry1','B_identity':'same Q15=11::B','A_identity':'same R=3::9::A'})
write('research_statement.json',{
 'status':'SOURCE_COMPLETE_UNCOMPILED_OUTSIDE_FIXED_COMPLETION36',
 'claim':'In the same actual B10 phase7 third10 branch, Q9=11::4::D and A.head=2*D.head+cD, where cD=exitCarry D.tail.reverse1. The existing same-word A.head!=12 result forces D.head6 -> cD1.',
 'refinement':'The original (F.head,cF,E.head,D.head)=(6,1,14,6) arm now retains cD1. All six original rows, original words and complete residual terminals remain.',
 'argument':['Actual D.reverse1 outlet0 gives d+cD<10, so both aligned low0 head remainders reduce.','ThreeB10Fronts with the actual Q7 third10 forces b4. The full Q9 equation identifies this b with the old supplier coefficient.','The late supplier witness equals the original B by Q15=11::B. Its A equals the original A by R=3::9::A.','At D.head6, carry0 would give the prohibited A.head12; the actual carry is bounded by1.'],
 'limits':['No realization or full branch exclusion.','No change to fixed24-target Completion36.','Own and prerequisite native gates remain pending.'],
 'execution':{'compiler':0,'proof':0,'numeric_query':0,'archive':0,'network':0,'object_reads':0}})
write('author_validation.json',{'status':'PASS_TEXT_AND_BINDING_CHECKS','check_count':len(checks),'checks':checks,'compiler':0,'proof':0,'numeric_query':0,'network':0,'archive':0})
files=[]
for f in sorted(P.rglob('*')):
 if f.is_file() and f.name!='manifest.json':
  b=f.read_bytes();files.append({'path':str(f.relative_to(P)),'bytes':len(b),'sha256':sha(b)})
write('manifest.json',{'status':'SOURCE_ONLY_PENDING_INDEPENDENT_REVIEW','scope':'OUTSIDE_FIXED_COMPLETION36','module':'P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTenSixHeadsReversePort','source_path':'RootEightPhaseSevenTenSixHeadsReversePort.lean','source_sha256':sha(S.encode()),'source_utf8_bytes':len(S.encode()),'endpoints':eps,'files':files})
print(json.dumps({'source_sha256':sha(S.encode()),'source_bytes':len(S.encode()),'check_count':len(checks),'file_count':len(files)+1,'manifest_sha256':sha((P/'manifest.json').read_bytes())}))
